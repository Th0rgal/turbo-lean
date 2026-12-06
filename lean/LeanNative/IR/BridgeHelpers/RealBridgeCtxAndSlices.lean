import LeanNative.IR.BridgeHelpers.HeapAndConstructors
import LeanNative.Runtime.NatConvLowering
import LeanNative.Runtime.ArrayRuntime
import LeanNative.Runtime.ByteArrayRuntime
import LeanNative.Runtime.IntLowering
import LeanNative.Runtime.ReprNameLowering
import LeanNative.Runtime.ConvBaEmptyLowering
import LeanNative.Runtime.PanicLowering
import LeanNative.Runtime.ExprDataLowering
import LeanNative.Runtime.BaStrLowering
import LeanNative.Runtime.StrExtLowering
import LeanNative.Runtime.HostedIoFsLowering
import LeanNative.Runtime.WaveBContainersLowering
import LeanNative.Runtime.MtStTasksLowering
import LeanNative.Runtime.StrCallee
import LeanNative.Runtime.LibClosure
import LeanNative.IR.BoxedWrapper
import LeanNative.IR.BridgeHelpers.PtrEqFusion
import LeanNative.IR.BridgeHelpers.PanicNullaryFusion

set_option autoImplicit true

namespace LeanNative.IR

open Lean
open Lean.Compiler.LCNF

/-- Count AST nodes in `Lean.Compiler.LCNF.Code .impure` to size fuel generously for `RealLCNFBridge`. -/
partial def codeAstFuel (code : Lean.Compiler.LCNF.Code .impure) : Nat :=
  match code with
  | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    codeAstFuel k + 2
  | .fun d k _ => codeAstFuel d.value + codeAstFuel k + 4
  | .jp d k =>
    let dFuel := codeAstFuel d.value + 4
    let kFuel := codeAstFuel k + 4
    dFuel * kFuel + dFuel + kFuel + 8
  | .cases c =>
    c.alts.foldl (fun acc alt => acc + codeAstFuel alt.getCode + 4) (c.alts.size + 4)
  | .jmp _ _ | .return _ | .unreach _ => 4

/-- Number of LCNF nodes `RealLCNFBridge.lowerImpureStepPure` visits once every `Code.jmp` is replaced by
    its join point's body (the lowering inlines join points at each jump). Linear in the code: each join
    point's expanded size is computed once and looked up at its jumps. -/
partial def jpExpandedSize (jps : Std.HashMap Lean.FVarId Nat) : Lean.Compiler.LCNF.Code .impure → Nat
  | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => jpExpandedSize jps k + 1
  | .fun d k _ => jpExpandedSize jps d.value + jpExpandedSize jps k + 1
  | .jp d k => jpExpandedSize (jps.insert d.fvarId (jpExpandedSize jps d.value)) k + 1
  | .jmp f _ => jps.getD f 0 + 1
  | .cases c => c.alts.foldl (fun acc alt => acc + jpExpandedSize jps alt.getCode) 1
  | .return _ | .unreach _ => 1

/-- Budget on `jpExpandedSize`: past it the bridge rejects the declaration instead of inlining join points
    exponentially often (LNIR has no shared join point yet). -/
def jpExpansionBudget : Nat := 100000

private def collectArgFVarsImpure (acc : List Lean.FVarId) : Lean.Compiler.LCNF.Arg .impure → List Lean.FVarId
  | .fvar id => if acc.contains id then acc else acc ++ [id]
  | _ => acc

/-- Collect operand `FVarId`s referenced in `LetValue .impure` (for standalone `BridgeM` callers). -/
def collectLetValueFVarsImpure (acc : List Lean.FVarId) (lv : Lean.Compiler.LCNF.LetValue .impure) : List Lean.FVarId :=
  let add (xs : List Lean.FVarId) (id : Lean.FVarId) := if xs.contains id then xs else xs ++ [id]
  match lv with
  | .lit _ | .erased | .pap .. => acc
  | .fvar id args => args.foldl collectArgFVarsImpure (add acc id)
  | .ctor _ args _ | .fap _ args _ => args.foldl collectArgFVarsImpure acc
  | .reuse slot _ _ args _ => args.foldl collectArgFVarsImpure (add acc slot)
  | .oproj _ id _ | .uproj _ id _ | .sproj _ _ id _ | .box _ id _ | .unbox id _
  | .isShared id _ | .reset _ id _ => add acc id

/-- Collect free operand `FVarId`s in `Code .impure` (excluding `.jmp` join-point targets and locally bound vars). -/
partial def collectFreeCodeFVarsImpure (bound : Std.HashSet Lean.FVarId) (acc : List Lean.FVarId)
    (code : Lean.Compiler.LCNF.Code .impure) : List Lean.FVarId :=
  let addIfFree (xs : List Lean.FVarId) (id : Lean.FVarId) :=
    if bound.contains id || xs.contains id then xs else xs ++ [id]
  let addArg (xs : List Lean.FVarId) : Lean.Compiler.LCNF.Arg .impure → List Lean.FVarId
    | .fvar id => addIfFree xs id
    | _ => xs
  match code with
  | .let decl k =>
    let acc1 := (collectLetValueFVarsImpure [] decl.value).foldl addIfFree acc
    collectFreeCodeFVarsImpure (bound.insert decl.fvarId) acc1 k
  | .jp decl k =>
    let boundJp := decl.params.foldl (fun s p => s.insert p.fvarId) (bound.insert decl.fvarId)
    let acc1 := collectFreeCodeFVarsImpure boundJp acc decl.value
    collectFreeCodeFVarsImpure (bound.insert decl.fvarId) acc1 k
  | .fun decl k _ =>
    let boundFn := decl.params.foldl (fun s p => s.insert p.fvarId) (bound.insert decl.fvarId)
    let acc1 := collectFreeCodeFVarsImpure boundFn acc decl.value
    collectFreeCodeFVarsImpure (bound.insert decl.fvarId) acc1 k
  | .jmp _ args => args.foldl addArg acc
  | .inc id _ _ _ k _ | .dec id _ _ _ _ k _ | .del id k _ | .setTag id _ k _ =>
    collectFreeCodeFVarsImpure bound (addIfFree acc id) k
  | .oset id _ y k _ =>
    collectFreeCodeFVarsImpure bound (addArg (addIfFree acc id) y) k
  | .uset id _ y k _ | .sset id _ _ y _ k _ =>
    collectFreeCodeFVarsImpure bound (addIfFree (addIfFree acc id) y) k
  | .cases c =>
    let acc1 := addIfFree acc c.discr
    c.alts.foldl (fun a alt =>
      let bAlt := match alt with
        | .alt _ ps _ _ => ps.foldl (fun s p => s.insert p.fvarId) bound
        | _ => bound
      collectFreeCodeFVarsImpure bAlt a alt.getCode) acc1
  | .return id => addIfFree acc id
  | .unreach _ => acc

private partial def collectCodeTypeExprs (acc : List Lean.Expr) (code : Lean.Compiler.LCNF.Code .impure) : List Lean.Expr :=
  let addExpr (xs : List Lean.Expr) (e : Lean.Expr) := if xs.contains e then xs else xs ++ [e]
  match code with
  | .let decl k => collectCodeTypeExprs (addExpr acc decl.type) k
  | .jp decl k | .fun decl k _ =>
    let acc1 := decl.params.foldl (fun a p => addExpr a p.type) (addExpr acc decl.type)
    collectCodeTypeExprs (collectCodeTypeExprs acc1 decl.value) k
  | .cases c =>
    c.alts.foldl (fun a alt =>
      let a1 := match alt with
        | .alt _ ps _ _ => ps.foldl (fun s p => addExpr s p.type) a
        | _ => a
      collectCodeTypeExprs a1 alt.getCode) (addExpr acc c.resultType)
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectCodeTypeExprs acc k
  | .jmp _ _ | .return _ | .unreach _ => acc

private def collectLetValueCtorAndCalleeNames (ctors callees : List Lean.Name)
    (lv : Lean.Compiler.LCNF.LetValue .impure) : List Lean.Name × List Lean.Name :=
  let add (xs : List Lean.Name) (n : Lean.Name) := if xs.contains n then xs else xs ++ [n]
  match lv with
  | .ctor info _ _ | .reuse _ info _ _ _ => (add ctors info.name, callees)
  | .fap fn _ _ | .pap fn _ _ => (ctors, add callees fn)
  | _ => (ctors, callees)

private partial def collectCodeCtorAndCalleeNames (ctors callees : List Lean.Name)
    (code : Lean.Compiler.LCNF.Code .impure) : List Lean.Name × List Lean.Name :=
  let add (xs : List Lean.Name) (n : Lean.Name) := if xs.contains n then xs else xs ++ [n]
  match code with
  | .let decl k =>
    let (c1, f1) := collectLetValueCtorAndCalleeNames ctors callees decl.value
    collectCodeCtorAndCalleeNames c1 f1 k
  | .jp decl k | .fun decl k _ =>
    let (c1, f1) := collectCodeCtorAndCalleeNames ctors callees decl.value
    collectCodeCtorAndCalleeNames c1 f1 k
  | .cases c =>
    c.alts.foldl (fun (cs, fs) alt =>
      let cs' := match alt with
        | .ctorAlt info _ _ => add cs info.name
        | .alt cname _ _ _ => add cs cname
        | .default _ => cs
      collectCodeCtorAndCalleeNames cs' fs alt.getCode) (ctors, callees)
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectCodeCtorAndCalleeNames ctors callees k
  | .jmp _ _ | .return _ | .unreach _ => (ctors, callees)

private def mkFreshEmbFVarId : StateM Nat Lean.FVarId := do
  let idx ← get
  set (idx + 1)
  return ⟨Lean.Name.num `_ln_emb_getb idx⟩

/-- Collect `(getBangIdxUses, otherUses)` across `Code .impure` so `normalizeEmbeddedSliceGetBang`
    rewrites `USize.toNat` / `.lit (.nat m)` bindings iff their result `FVarId` is consumed
    exclusively as the index operand of `ByteArray.get!` (plus RC `inc`/`dec`/`del` cleanup). -/
private partial def collectGetBangIdxUsage
    (acc : Lean.FVarIdSet × Lean.FVarIdSet) :
    Lean.Compiler.LCNF.Code .impure → Lean.FVarIdSet × Lean.FVarIdSet
  | .let decl k =>
    let acc' := match decl.value with
      | .fap fn #[.fvar arrFVar, .fvar idxFVar] _ =>
        if fn == ``ByteArray.get! then
          (acc.1.insert idxFVar, acc.2.insert arrFVar)
        else
          (acc.1, (collectLetValueFVarsImpure [] decl.value).foldl (·.insert ·) acc.2)
      | lv =>
        (acc.1, (collectLetValueFVarsImpure [] lv).foldl (·.insert ·) acc.2)
    collectGetBangIdxUsage acc' k
  | .jp decl k =>
    collectGetBangIdxUsage (collectGetBangIdxUsage acc decl.value) k
  | .fun decl k _ =>
    collectGetBangIdxUsage (collectGetBangIdxUsage acc decl.value) k
  | .cases c =>
    let acc1 := (acc.1, acc.2.insert c.discr)
    c.alts.foldl (fun a alt => collectGetBangIdxUsage a alt.getCode) acc1
  | .jmp fvarId args =>
    let acc1 := (acc.1, acc.2.insert fvarId)
    args.foldl (fun a arg => match arg with | .fvar x => (a.1, a.2.insert x) | _ => a) acc1
  | .return fvarId => (acc.1, acc.2.insert fvarId)
  | .oset f _ y k _ =>
    let o2 := match y with | .fvar yf => (acc.2.insert f).insert yf | _ => acc.2.insert f
    collectGetBangIdxUsage (acc.1, o2) k
  | .uset f _ y k _ | .sset f _ _ y _ k _ =>
    collectGetBangIdxUsage (acc.1, (acc.2.insert f).insert y) k
  | .setTag f _ k _ =>
    collectGetBangIdxUsage (acc.1, acc.2.insert f) k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ =>
    collectGetBangIdxUsage acc k
  | .unreach _ => acc

/-- On freestanding embedded targets (`arch.isFreestandingEmbedded`), rewrite impure LCNF
    `let n := USize.toNat i` / small `.lit (.nat m)` feeds into `ByteArray.get! arr n` so
    `ByteArray.get!` lowers to a bounds-guarded zero-copy `ByteArray.usize` + `ByteArray.uget`
    without heap `Nat` allocation or panicking runtime calls. -/
partial def normalizeEmbeddedSliceGetBangAux (eligibleNatIdx : Lean.FVarIdSet)
    (u2n : Std.HashMap Lean.FVarId Lean.FVarId)
    (natFVars : Lean.FVarIdSet) :
    Lean.Compiler.LCNF.Code .impure → StateM Nat (Lean.Compiler.LCNF.Code .impure)
  | .let decl k => do
    match decl.value with
    | .fap fn #[.fvar uFVar] _ =>
      if fn == ``USize.toNat && eligibleNatIdx.contains decl.fvarId then
        normalizeEmbeddedSliceGetBangAux eligibleNatIdx (u2n.insert decl.fvarId uFVar) (natFVars.insert decl.fvarId) k
      else
        return .let decl (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k)
    | .lit (.nat m) =>
      if (decl.type == ImpureType.tobject || decl.type == ImpureType.tagged) &&
         eligibleNatIdx.contains decl.fvarId && m < 0x100000000 then
        let uFVar ← mkFreshEmbFVarId
        let uDecl : Lean.Compiler.LCNF.LetDecl .impure := {
          fvarId := uFVar
          binderName := decl.binderName
          type := ImpureType.usize
          value := .lit (.usize m.toUInt64)
        }
        let k' ← normalizeEmbeddedSliceGetBangAux eligibleNatIdx (u2n.insert decl.fvarId uFVar) (natFVars.insert decl.fvarId) k
        return .let uDecl k'
      else
        return .let decl (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k)
    | .fap fn #[.fvar arrFVar, .fvar idxNatFVar] himp =>
      if fn == ``ByteArray.get! then
        match u2n[idxNatFVar]? with
        | some uIdxFVar =>
          let k' ← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k
          let lenFVar ← mkFreshEmbFVarId
          let cmpFVar ← mkFreshEmbFVarId
          let jpFVar ← mkFreshEmbFVarId
          let gotFVar ← mkFreshEmbFVarId
          let zeroFVar ← mkFreshEmbFVarId
          let jpParam : Lean.Compiler.LCNF.Param .impure := {
            fvarId := decl.fvarId, binderName := decl.binderName, type := ImpureType.uint8, borrow := false
          }
          let jpDecl : Lean.Compiler.LCNF.FunDecl .impure :=
            Lean.Compiler.LCNF.FunDecl.mk jpFVar `_jp_getb #[jpParam] ImpureType.uint8 k'
          let lenDecl : Lean.Compiler.LCNF.LetDecl .impure := {
            fvarId := lenFVar, binderName := `_len, type := ImpureType.usize,
            value := .fap ``ByteArray.usize #[.fvar arrFVar] himp
          }
          let cmpDecl : Lean.Compiler.LCNF.LetDecl .impure := {
            fvarId := cmpFVar, binderName := `_inb, type := ImpureType.uint8,
            value := .fap ``USize.decLt #[.fvar uIdxFVar, .fvar lenFVar] himp
          }
          let gotDecl : Lean.Compiler.LCNF.LetDecl .impure := {
            fvarId := gotFVar, binderName := `_b, type := ImpureType.uint8,
            value := .fap ``ByteArray.uget #[.fvar arrFVar, .fvar uIdxFVar, .erased] himp
          }
          let zeroDecl : Lean.Compiler.LCNF.LetDecl .impure := {
            fvarId := zeroFVar, binderName := `_z, type := ImpureType.uint8,
            value := .lit (.uint8 0)
          }
          let casesNode : Lean.Compiler.LCNF.Cases .impure :=
            Lean.Compiler.LCNF.Cases.mk ``Bool ImpureType.uint8 cmpFVar #[
              Alt.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
                (.let zeroDecl (.jmp jpFVar #[.fvar zeroFVar])) himp,
              Alt.ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
                (.let gotDecl (.jmp jpFVar #[.fvar gotFVar])) himp
            ]
          return .jp jpDecl (.let lenDecl (.let cmpDecl (.cases casesNode)))
        | none =>
          return .let decl (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k)
      else
        return .let decl (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k)
    | _ =>
      return .let decl (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k)
  | .jp decl k => do
    let val' ← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars decl.value
    let k' ← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k
    return .jp (Lean.Compiler.LCNF.FunDecl.mk decl.fvarId decl.binderName decl.params decl.type val') k'
  | .cases c => do
    let alts' : Array (Lean.Compiler.LCNF.Alt .impure) ← c.alts.mapM fun alt => do
      match alt with
      | .ctorAlt info code h => return Alt.ctorAlt info (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars code) h
      | .default code => return Alt.default (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars code)
      | .alt _ _ _ h => nomatch h
    return .cases (c.updateAlts alts')
  | .inc fvarId n check persistent k h => do
    if natFVars.contains fvarId then normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k
    else return .inc fvarId n check persistent (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | .dec fvarId n check persistent del k h => do
    if natFVars.contains fvarId then normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k
    else return .dec fvarId n check persistent del (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | .del fvarId k h => do
    if natFVars.contains fvarId then normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k
    else return .del fvarId (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | .oset fvarId idx y k h => return .oset fvarId idx y (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | .uset fvarId idx y k h => return .uset fvarId idx y (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | .sset fvarId idx offset y ty k h => return .sset fvarId idx offset y ty (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | .setTag fvarId cidx k h => return .setTag fvarId cidx (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | .fun d k h => return .fun d (← normalizeEmbeddedSliceGetBangAux eligibleNatIdx u2n natFVars k) h
  | code => return code

def normalizeEmbeddedSliceGetBang (u2n : Std.HashMap Lean.FVarId Lean.FVarId)
    (natFVars : Lean.FVarIdSet) (code : Lean.Compiler.LCNF.Code .impure) :
    Lean.CoreM (Lean.Compiler.LCNF.Code .impure) := do
  let (gbUses, otherUses) := collectGetBangIdxUsage ({}, {}) code
  let eligible := gbUses.foldl (fun acc f => if otherUses.contains f then acc else acc.insert f) ({} : Lean.FVarIdSet)
  return (normalizeEmbeddedSliceGetBangAux eligible u2n natFVars code).run' 0

private def mkFreshSliceIsEmptyFVarId : StateM Nat Lean.FVarId := do
  let idx ← get
  set (idx + 1)
  return ⟨Lean.Name.num `_ln_slice_isempty idx⟩

/-- H3.2-BA-STR-PTR (Slice 33): when a `.sarray .i8` slice parameter is in scope (freestanding
    embedded targets or Stage 1B zero-copy slice functions), rewrite `ByteArray.isEmpty arr` on
    a slice `FVarId` into `let _len := ByteArray.usize arr; let _z := (0 : usize); USize.decEq _len _z`
    so it lowers to a zero-copy `.sarrayLen` comparison against `0` without calling a boxed runtime shim. -/
partial def normalizeSliceByteArrayIsEmptyAux (sliceFVars : Lean.FVarIdSet) :
    Lean.Compiler.LCNF.Code .impure → StateM Nat (Lean.Compiler.LCNF.Code .impure)
  | .let decl k => do
    let k' ← normalizeSliceByteArrayIsEmptyAux sliceFVars k
    match decl.value with
    | .fap fn #[.fvar arrFVar] himp =>
      if fn == ``ByteArray.isEmpty && decl.type == ImpureType.uint8 && sliceFVars.contains arrFVar then
        let lenFVar ← mkFreshSliceIsEmptyFVarId
        let zeroFVar ← mkFreshSliceIsEmptyFVarId
        let lenDecl : Lean.Compiler.LCNF.LetDecl .impure := {
          fvarId := lenFVar, binderName := `_len, type := ImpureType.usize,
          value := .fap ``ByteArray.usize #[.fvar arrFVar] himp
        }
        let zeroDecl : Lean.Compiler.LCNF.LetDecl .impure := {
          fvarId := zeroFVar, binderName := `_z, type := ImpureType.usize,
          value := .lit (.usize 0)
        }
        let cmpDecl : Lean.Compiler.LCNF.LetDecl .impure := {
          decl with value := .fap ``USize.decEq #[.fvar lenFVar, .fvar zeroFVar] himp
        }
        return .let lenDecl (.let zeroDecl (.let cmpDecl k'))
      else
        return .let decl k'
    | _ => return .let decl k'
  | .jp decl k => do
    let val' ← normalizeSliceByteArrayIsEmptyAux sliceFVars decl.value
    let k' ← normalizeSliceByteArrayIsEmptyAux sliceFVars k
    return .jp (Lean.Compiler.LCNF.FunDecl.mk decl.fvarId decl.binderName decl.params decl.type val') k'
  | .cases c => do
    let alts' : Array (Lean.Compiler.LCNF.Alt .impure) ← c.alts.mapM fun alt => do
      match alt with
      | .ctorAlt info code h => return Alt.ctorAlt info (← normalizeSliceByteArrayIsEmptyAux sliceFVars code) h
      | .default code => return Alt.default (← normalizeSliceByteArrayIsEmptyAux sliceFVars code)
      | .alt _ _ _ h => nomatch h
    return .cases (c.updateAlts alts')
  | .inc x n c p k h => return .inc x n c p (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | .dec x n c p o k h => return .dec x n c p o (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | .del x k h => return .del x (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | .oset x i y k h => return .oset x i y (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | .uset x i y k h => return .uset x i y (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | .sset x i o y t k h => return .sset x i o y t (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | .setTag x i k h => return .setTag x i (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | .fun d k h => return .fun d (← normalizeSliceByteArrayIsEmptyAux sliceFVars k) h
  | code => return code

def normalizeSliceByteArrayIsEmpty (sliceFVars : Lean.FVarIdSet)
    (c : Lean.Compiler.LCNF.Code .impure) : Lean.Compiler.LCNF.Code .impure :=
  if sliceFVars.isEmpty then c else (normalizeSliceByteArrayIsEmptyAux sliceFVars c).run' 0

/-- H3.2-PANIC: does `code` `unbox` `x`? In impure IR a scalar `α` reaches `panicCore` boxed and its
    `tobj` result is `unbox`ed, so this is the fail-closed scalar-`α` detector. -/
partial def codeUnboxes (x : Lean.FVarId) : Lean.Compiler.LCNF.Code .impure → Bool
  | .let decl k =>
    (match decl.value with | .unbox y _ => y == x | _ => false) || codeUnboxes x k
  | .jp decl k => codeUnboxes x decl.value || codeUnboxes x k
  | .fun decl k _ => codeUnboxes x decl.value || codeUnboxes x k
  | .cases c => c.alts.any fun alt => codeUnboxes x alt.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => codeUnboxes x k
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-PANIC-DEFAULTS: values admitted as a panic default when their binder has LCNF type exactly
    `obj`: a constructor with fields, a full application, or a `String` literal. -/
def panicObjDefaultOk : Lean.Compiler.LCNF.LetValue .impure → Bool
  | .ctor info args _ => !args.isEmpty && (info.size > 0 || info.usize > 0 || info.ssize > 0)
  | .fap _ _ _ => true
  | .lit (.str _) => true
  | _ => false

/-- H3.2-PANIC default gate: is the `panicCore` default (its first runtime argument) a guaranteed
    `tobj`? `lean_panic_fn_borrowed` `lean_inc`s it, so it must be a real heap object or a tagged
    scalar. `RealLCNFBridge` lowers a nullary constructor to an untagged `constU64 cidx` and `box` of
    a scalar to the identity, and a parameter, projection, join-point parameter or call result may
    carry either, so only a positive allow-list is admitted: an argument bound (directly or through
    `.fvar` aliases) by a `Nat` literal (a tagged word or a fresh `LeanMPZ`) or a `String` literal (a
    fresh string object) of heap type. `ok` is the set of such binders in scope.

    H3.2-PANIC-DEFAULTS (Slice 31): a binder of LCNF type exactly `obj` (never a tagged scalar, unlike
    `tobj`) is also admitted when its value is a constructor with fields (a fresh heap object), a
    full application `.fap` (a heap result of an `obj` callee) or a `String` literal. `box`, `unbox`,
    erased values, nullary constructors (an untagged word in the bridge), other literals, parameters
    and projections stay rejected. The `cidx = 0` nullary case is served by `PanicNullaryFusion`. -/
partial def checkPanicDefaultsM (ok : Lean.FVarIdSet) : Lean.Compiler.LCNF.Code .impure → BridgeM Unit
  | .let decl k => do
    if let .fap fn args _ := decl.value then
      let needsPanicDefault := (LeanNative.Runtime.panicSymOfLCNFName? fn).isSome ||
        match LeanNative.Runtime.strExtSymOfLCNFName? fn with
        | some r => LeanNative.Runtime.strExtChecksPanicDefault r
        | none => false
      if needsPanicDefault then
        let dflt? := (args.toList.filter RealLCNFBridge.isRuntimeArg).head?
        let isOk := match dflt? with
          | some (.fvar x) => ok.contains x
          | _ => false
        if !isOk then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: the default is not a " ++
            "guaranteed `tobj` (only a `Nat` or `String` literal is admitted)")
    let heapTy ← do
      let t ← lowerBridgeType decl.type
      pure (t == .taggedPtr || t == .objPtr)
    let isObjTy := decl.type.consumeMData == Lean.Compiler.LCNF.ImpureType.object
    let isTobj := heapTy && (match decl.value with
      | .lit (.nat _) | .lit (.str _) => true
      | .fvar y args => args.isEmpty && ok.contains y
      | _ => false) || isObjTy && panicObjDefaultOk decl.value
    checkPanicDefaultsM (if isTobj then ok.insert decl.fvarId else ok) k
  | .jp decl k => do
    checkPanicDefaultsM ok decl.value
    checkPanicDefaultsM ok k
  | .fun decl k _ => do
    checkPanicDefaultsM ok decl.value
    checkPanicDefaultsM ok k
  | .cases c => do
    for alt in c.alts do checkPanicDefaultsM ok alt.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => checkPanicDefaultsM ok k
  | .jmp _ _ | .return _ | .unreach _ => pure ()

/-- Pre-validate `LetDecl .impure` binder types recursively before delegating to `RealLCNFBridge`. -/
partial def checkImpureLetTypesM (code : Lean.Compiler.LCNF.Code .impure) : BridgeM Unit := do
  match code with
  | .let decl k =>
    let allowHeap := (← get).allowStage1DHeap
    let hasStage1DScalarLayout := match decl.value with
      | .ctor info _ _ => allowHeap && (info.usize > 0 || info.ssize > 0)
      | _ => false
    if !hasStage1DScalarLayout then
      let rawDeclTy ← lowerBridgeType decl.type
      if rawDeclTy != .unit then checkBridgeType s!"let binding `{decl.binderName}`" decl.type rawDeclTy true
    if let .fap fn args _ := decl.value then
      let nRt := (args.toList.filter RealLCNFBridge.isRuntimeArg).length
      if !LeanNative.Runtime.arrCallArityOk fn nRt then
        throwError s!"[lean-native] Unsupported `Array` runtime call `{fn}`: {nRt} runtime arguments, lean.h arity {(LeanNative.Runtime.arrRuntimeArity? fn).getD 0}"
      if !LeanNative.Runtime.baCallArityOk fn nRt then
        throwError s!"[lean-native] Unsupported `ByteArray` runtime call `{fn}`: {nRt} runtime arguments, lean.h arity {(LeanNative.Runtime.baRuntimeArity? fn).getD 0}"
      if !LeanNative.Runtime.intCallArityOk fn nRt then
        throwError s!"[lean-native] Unsupported `Int` runtime call `{fn}`: {nRt} runtime arguments, lean.h arity {(LeanNative.Runtime.intRuntimeArity? fn).getD 0}"
      -- H3.2-REPR-NAME: no erased argument, so all arguments are runtime arguments of the exact
      -- `lean.h` arity, and the result type must be the shim's.
      if let some r := LeanNative.Runtime.reprNameSymOfLCNFName? fn then
        if !LeanNative.Runtime.reprNameCallArityOk fn args.size then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: {args.size} arguments, " ++
            s!"lean.h arity {r.sig.args.length}")
        let retTy ← lowerBridgeType decl.type
        if retTy != LeanNative.Runtime.reprNameCalleeRetTy r then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: result `{reprStr retTy}` " ++
            s!"is not `{reprStr (LeanNative.Runtime.reprNameCalleeRetTy r)}`")
      -- H3.2-CONV-BA-EMPTY: same gates (exact `lean.h` arity, no erased argument, exact result type).
      if let some r := LeanNative.Runtime.convBaEmptySymOfLCNFName? fn then
        if !LeanNative.Runtime.convBaEmptyCallArityOk fn args.size then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: {args.size} arguments, " ++
            s!"lean.h arity {r.sig.args.length}")
        let retTy ← lowerBridgeType decl.type
        if retTy != LeanNative.Runtime.convBaEmptyCalleeRetTy r then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: result `{reprStr retTy}` " ++
            s!"is not `{reprStr (LeanNative.Runtime.convBaEmptyCalleeRetTy r)}`")
      -- H3.2-EXPRDATA: exact C arity (no erased argument) and an unboxed `UInt64` result.
      if let some r := LeanNative.Runtime.exprDataSymOfLCNFName? fn then
        if !LeanNative.Runtime.exprDataCallArityOk fn args.size then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: {args.size} arguments, " ++
            s!"C arity {r.sig.args.length}")
        let retTy ← lowerBridgeType decl.type
        if retTy != LeanNative.Runtime.exprDataCalleeRetTy r then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: result `{reprStr retTy}` " ++
            s!"is not `{reprStr (LeanNative.Runtime.exprDataCalleeRetTy r)}`")
      -- H3.2-PANIC: `panicCore` passes exactly the two `lean.h` runtime arguments (after the erased
      -- `α` drop), and only a heap result (`tobj`/`obj`) is admitted: a scalar `α` stays rejected.
      if let some r := LeanNative.Runtime.panicSymOfLCNFName? fn then
        if !LeanNative.Runtime.panicCallArityOk fn nRt then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: {nRt} runtime arguments, " ++
            s!"lean.h arity {r.sig.args.length}")
        let retTy ← lowerBridgeType decl.type
        if !LeanNative.Runtime.panicRetTyOk retTy then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: result `{reprStr retTy}` " ++
            "is not a heap value (`tobj`/`obj`)")
        if codeUnboxes decl.fvarId k then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: scalar `α` (the result is unboxed)")
      -- H3.2-PANIC-DEFAULTS: the fused nullary-default call has the same gates (exactly two runtime
      -- arguments, a heap result, no scalar `α`).
      if (LeanNative.Runtime.panicNullaryCalleeShim? fn).isSome then
        if nRt != 2 || args.size != 2 then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: {args.size} arguments, arity 2")
        let retTy ← lowerBridgeType decl.type
        if !LeanNative.Runtime.panicRetTyOk retTy then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: result `{reprStr retTy}` " ++
            "is not a heap value (`tobj`/`obj`)")
        if codeUnboxes decl.fvarId k then
          throwError (s!"[lean-native] Unsupported runtime call `{fn}`: scalar `α` (the result is unboxed)")
      if let some r := LeanNative.Runtime.strSymOfLCNFName? fn then
        if !LeanNative.Runtime.strCallArityOk fn args.size then
          throwError (s!"[lean-native] Unsupported `String` runtime call `{fn}`: {args.size} arguments, " ++
            s!"lean.h arity {r.sig.args.length}")
        let retTy ← lowerBridgeType decl.type
        if retTy != LeanNative.Runtime.strCalleeRetTy r then
          throwError (s!"[lean-native] Unsupported `String` runtime call `{fn}`: result `{reprStr retTy}` " ++
            s!"is not `{reprStr (LeanNative.Runtime.strCalleeRetTy r)}`")
      -- H3.2-BA-STR-PTR (Slice 33): exact runtime arity, trailing erased proof presence when
      -- required (`String.ofByteArray`, `String.decodeChar`/`Pos.Raw.get'`, `String.Pos.next`/`Pos.Raw.next'`),
      -- and exact LNIR return type (`.taggedPtr` for `Pos.next`, never unboxed `.i64`).
      if let some r := LeanNative.Runtime.baStrSymOfLCNFName? fn then
        let lastArgIsErased := match args.back? with
          | some a => !RealLCNFBridge.isRuntimeArg a
          | none => false
        if !LeanNative.Runtime.baStrCallArgsOk fn args.size nRt lastArgIsErased then
          throwError (s!"[lean-native] Unsupported `ByteArray`/`String` runtime call `{fn}`: " ++
            s!"{args.size} total ({nRt} runtime) arguments, C arity {r.sig.args.length}")
        let retTy ← lowerBridgeType decl.type
        if retTy != LeanNative.Runtime.baStrCalleeRetTy r then
          throwError (s!"[lean-native] Unsupported `ByteArray`/`String` runtime call `{fn}`: " ++
            s!"result `{reprStr retTy}` is not `{reprStr (LeanNative.Runtime.baStrCalleeRetTy r)}`")
      -- H3.2-STR-BASEIO-C12 (Slice 35): exact runtime/total arity, erased argument positions,
      -- exact LNIR return type, and `!codeUnboxes` for `Array.get!Internal` (rejecting scalar `α`).
      if let some r := LeanNative.Runtime.strExtSymOfLCNFName? fn then
        let arch := (← get).arch
        if !(LeanNative.Runtime.strExtHostedOnly r && arch.isFreestandingEmbedded) then
          let firstErased := match args[0]? with
            | some a => !RealLCNFBridge.isRuntimeArg a
            | none => false
          let lastErased := match args.back? with
            | some a => !RealLCNFBridge.isRuntimeArg a
            | none => false
          let secondLastErased :=
            if args.size ≥ 2 then
              match args[args.size - 2]? with
              | some a => !RealLCNFBridge.isRuntimeArg a
              | none => false
            else false
          if !LeanNative.Runtime.strExtCallArgsOk fn args.size nRt firstErased lastErased secondLastErased then
            throwError (s!"[lean-native] Unsupported runtime call `{fn}`: " ++
              s!"{args.size} total ({nRt} runtime) arguments, C arity {r.sig.args.length}")
          let retTy ← lowerBridgeType decl.type
          if retTy != LeanNative.Runtime.strExtCalleeRetTy r then
            throwError (s!"[lean-native] Unsupported runtime call `{fn}`: " ++
              s!"result `{reprStr retTy}` is not `{reprStr (LeanNative.Runtime.strExtCalleeRetTy r)}`")
          if LeanNative.Runtime.strExtChecksPanicDefault r && codeUnboxes decl.fvarId k then
            throwError (s!"[lean-native] Unsupported runtime call `{fn}`: scalar `α` (the result is unboxed)")
      -- H3.2-HOSTED-IO-FS (Slice 37): Wave A hosted-only IO/FS/Process/Sync shims:
      -- exact runtime/total arity, erased/lcVoid positions, and exact LNIR return type (C2, C3, C4).
      if let some r := LeanNative.Runtime.hostedIoFsSymOfLCNFName? fn then
        let arch := (← get).arch
        if !arch.isFreestandingEmbedded then
          let firstErased := match args[0]? with
            | some a => !RealLCNFBridge.isRuntimeArg a
            | none => false
          let lastErased := match args.back? with
            | some a => !RealLCNFBridge.isRuntimeArg a
            | none => false
          if !LeanNative.Runtime.hostedIoFsCallArgsOk fn args.size nRt firstErased lastErased then
            throwError (s!"[lean-native] Unsupported hosted IO/FS runtime call `{fn}`: " ++
              s!"{args.size} total ({nRt} runtime) arguments, C arity {r.sig.args.length}")
          let retTy ← lowerBridgeType decl.type
          if retTy != LeanNative.Runtime.hostedIoFsCalleeRetTy r then
            throwError (s!"[lean-native] Unsupported hosted IO/FS runtime call `{fn}`: " ++
              s!"result `{reprStr retTy}` is not `{reprStr (LeanNative.Runtime.hostedIoFsCalleeRetTy r)}`")
      -- H3.2-WAVE-B-CONTAINERS (Slice 39, Conditions 1, 3, 4, 5): 4 ST-pure hosted container shims:
      -- exact arity (0 erased args) and exact LNIR return type.
      if let some r := LeanNative.Runtime.waveBSymOfLCNFName? fn then
        let st ← get
        if !st.arch.isFreestandingEmbedded && st.allowStage1DHeap then
          if !LeanNative.Runtime.waveBCallArgsOk fn args.size nRt then
            throwError (s!"[lean-native] Unsupported Wave B container runtime call `{fn}`: " ++
              s!"{args.size} total ({nRt} runtime) arguments, C arity {r.sig.args.length}")
          let retTy ← lowerBridgeType decl.type
          if retTy != LeanNative.Runtime.waveBCalleeRetTy r then
            throwError (s!"[lean-native] Unsupported Wave B container runtime call `{fn}`: " ++
              s!"result `{reprStr retTy}` is not `{reprStr (LeanNative.Runtime.waveBCalleeRetTy r)}`")
      -- H3.2-MT-ST-TASKS (Slice 40B, Conditions C1, C3, C8, T6): 8 hosted 64-bit ST.Ref & IO.Promise
      -- shims (BaseIO.asTask & IO.wait fail closed per C3): exact total/runtime arity, erased/lcVoid
      -- positions, and exact LNIR return type.
      if let some r := LeanNative.Runtime.mtStTasksSymOfLCNFName? fn then
        let st ← get
        if !st.arch.isFreestandingEmbedded && !st.arch.isILP32 && st.allowStage1DHeap then
          let firstErased := match args[0]? with
            | some a => !RealLCNFBridge.isRuntimeArg a
            | none => false
          let secondErased := match args[1]? with
            | some a => !RealLCNFBridge.isRuntimeArg a
            | none => false
          let lastErased := match args.back? with
            | some a => !RealLCNFBridge.isRuntimeArg a
            | none => false
          if !LeanNative.Runtime.mtStTasksCallArgsOk fn args.size nRt firstErased secondErased lastErased then
            throwError (s!"[lean-native] Unsupported hosted MT ST/Promise runtime call `{fn}`: " ++
              s!"{args.size} total ({nRt} runtime) arguments, C arity {r.sig.args.length}")
          let retTy ← lowerBridgeType decl.type
          if retTy != LeanNative.Runtime.mtStTasksCalleeRetTy r then
            throwError (s!"[lean-native] Unsupported hosted MT ST/Promise runtime call `{fn}`: " ++
              s!"result `{reprStr retTy}` is not `{reprStr (LeanNative.Runtime.mtStTasksCalleeRetTy r)}`")
    checkImpureLetTypesM k
  | .jp decl k =>
    let jpTy ← lowerBridgeType decl.type
    checkBridgeType "join-point result" decl.type jpTy true
    for p in decl.params do
      let pTy ← lowerBridgeType p.type
      checkBridgeType "parameter" p.type pTy true
    checkImpureLetTypesM decl.value
    checkImpureLetTypesM k
  | .cases c =>
    for alt in c.alts do
      checkImpureLetTypesM alt.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    checkImpureLetTypesM k
  | .fun _ _ _ | .jmp _ _ | .return _ | .unreach _ => pure ()

/-- H3.2-PAP-LIB (Slice 30): closed canonical list of positive-arity, zero-erased runtime-shim
    `pap` target bases across the 7 admitted forwarder shim families (`Nat`, zero-erased `NatConv`,
    `Int`, `mixHash`, `String`, `ConvBaEmpty` excluding zero-arity `ByteArray.empty`, `ReprName`
    excluding `Unit`-param `System.Platform.getNumBits`, `ExprData`).
    Excludes all `erasedDropCallees` families (`Array.*`, `ByteArray.*`, `panicCore`),
    `UInt64.ofNatLT`/`USize.ofNatLT`/`USize.ofNat32`, `ptrEq`, `externNotInTable`, and `IO.*`. -/
def papZeroErasedShimTable : List Lean.Name :=
  (LeanNative.Runtime.natLCNFTable.map Prod.fst) ++
  (LeanNative.Runtime.NatConv.all.map LeanNative.Runtime.NatConv.lcnfName) ++
  (LeanNative.Runtime.intLCNFTable.map Prod.fst) ++
  [``mixHash] ++
  (LeanNative.Runtime.strLCNFTable.map Prod.fst) ++
  ((LeanNative.Runtime.convBaEmptyLCNFTable.map Prod.fst).filter (· != ``ByteArray.empty)) ++
  ((LeanNative.Runtime.reprNameLCNFTable.map Prod.fst).filter (· != ``System.Platform.getNumBits)) ++
  (LeanNative.Runtime.exprDataLCNFTable.map Prod.fst)

/-- H3.2-PAP-LIB (Slice 30): pure zero-erased runtime-shim admission for `pap` targets.
    Admits ONLY bases in `papZeroErasedShimTable` whose environment reason and borrow flags
    satisfy the corresponding shim family admission gate. -/
def papZeroErasedShimAdmit? (base : Lean.Name) (reason : LeanNative.Runtime.InitReason)
    (borrows? : Option (List Bool)) : Option String :=
  if !papZeroErasedShimTable.contains base then none
  else
    let natShim? : Option String :=
      match LeanNative.Runtime.natRtSymOfLCNFName? base with
      | some r => some r.shim
      | none => (LeanNative.Runtime.NatConv.all.find? (fun c => c.lcnfName == base)).map (·.toSym.shim)
    natShim?
      |>.orElse (fun _ => LeanNative.Runtime.intRuntimeCalleeShim? base)
      |>.orElse (fun _ => LeanNative.Runtime.mixHashCalleeShim? base)
      |>.orElse (fun _ => LeanNative.Runtime.strCalleeAdmit? base reason borrows?)
      |>.orElse (fun _ => LeanNative.Runtime.convBaEmptyCalleeAdmit? base reason borrows?)
      |>.orElse (fun _ => LeanNative.Runtime.reprNameCalleeAdmit? base reason borrows?)
      |>.orElse (fun _ => LeanNative.Runtime.exprDataCalleeAdmit? base reason borrows?)

/-- H3.2-PAP-LIB (Slice 30): every parameter of a zero-erased runtime-shim `pap` target must be
    non-`.unit` (exact C arity match, zero erased parameters) and wrapper-admissible, with positive
    arity `≤ 65535`. -/
def papShimParamTysOk (paramTys : List LNIRType) : Bool :=
  !paramTys.isEmpty && paramTys.length ≤ 65535 &&
    paramTys.all fun ty => match ty with
      | .unit => false
      | _ => RealLCNFBridge.boxedWrapperTyOk ty

/-- H3.2-PAP-LIB (Slice 30): true when `e` is `ByteArray` (unfolding `abbrev`/definitions up to
    `fuel` steps; fails closed with `true` on fuel exhaustion or universe arity mismatch). -/
def isByteArrayParamExpr (env : Lean.Environment) : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, e0 =>
    let e := e0.consumeMData.headBeta
    match e.getAppFn with
    | .const n us =>
      if n == ``ByteArray then true
      else match env.find? n with
        | some (.defnInfo dv) =>
          if dv.levelParams.length == us.length then
            isByteArrayParamExpr env fuel ((dv.value.instantiateLevelParams dv.levelParams us).beta e.getAppArgs)
          else true
        | _ => false
    | _ => false

/-- H3.2-PAP-LIB (Slice 30): collect all leading `forallE` parameter domains of a kernel type. -/
def forallParamDomains : Lean.Expr → List Lean.Expr
  | .mdata _ e => forallParamDomains e
  | .forallE _ dom body _ => dom :: forallParamDomains body
  | _ => []

/-- H3.2-PAP-LIB (Slice 30): fail-closed `ByteArray`-parameter gate for `BoxedWrapper` targets
    (prevents `wrapBorrowDec` from emitting `@lean_native_dec_obj` on a `LeanScalarArray`
    `m_tag = 248`). Requires at least one of `monoParams?` or `kernelDoms?`, exact arity agreement
    when `monoParams?` is present, and no parameter type unfolding to `ByteArray`. -/
def papTargetNoBaParam (env : Lean.Environment) (impArity : Nat)
    (monoParams? : Option (List Lean.Expr)) (kernelDoms? : Option (List Lean.Expr)) : Bool :=
  match monoParams?, kernelDoms? with
  | none, none => false
  | some mps, none =>
    mps.length == impArity && !mps.any (isByteArrayParamExpr env 8)
  | none, some kds =>
    !kds.any (isByteArrayParamExpr env 8)
  | some mps, some kds =>
    mps.length == impArity && !mps.any (isByteArrayParamExpr env 8) &&
      !kds.any (isByteArrayParamExpr env 8)

/-- H3.2-PAP-LIB (Slice 30): `CoreM` wrapper for `papTargetNoBaParam`. -/
def papTargetNoBaParamM (base : Lean.Name) (impArity : Nat) : Lean.CoreM Bool := do
  let env ← getEnv
  let monoParams? := (← Lean.Compiler.LCNF.getMonoDecl? base).map (·.params.toList.map (·.type))
  let kernelDoms? := (env.find? base).map (fun ci => forallParamDomains ci.type)
  return papTargetNoBaParam env impArity monoParams? kernelDoms?

/-- H3.2-PAP-LIB (Slice 30): verify a zero-erased runtime-shim `pap` target and return its shim
    symbol (`none` = fail-closed). Enforces `papZeroErasedShimAdmit?`, `papShimParamTysOk`,
    `papTargetNoBaParamM`, and `mkBoxedWrapperDecl?`. -/
def papTargetShimSymM (base : Lean.Name) : Lean.CoreM (Option String) := do
  let env ← getEnv
  if !papZeroErasedShimTable.contains base then return none
  let some sig ← Lean.Compiler.LCNF.getImpureSignature? base | return none
  let paramTys := sig.params.toList.map fun p => lowerImpureType p.type (some env)
  let retTy := lowerImpureType sig.type (some env)
  if !papShimParamTysOk paramTys || !RealLCNFBridge.boxedWrapperTyOk retTy then return none
  let borrows := sig.params.toList.map (·.borrow)
  let some sym := papZeroErasedShimAdmit? base (LeanNative.Runtime.initReasonOf env base) (some borrows)
    | return none
  if !(← papTargetNoBaParamM base sig.params.size) then return none
  let ps := sig.params.toList.map fun p =>
    ({ ty := lowerImpureType p.type (some env), borrow := p.borrow } : RealLCNFBridge.WParam)
  if (RealLCNFBridge.mkBoxedWrapperDecl? 0 sym ps retTy).isNone then return none
  return some sym

/-- H3.2-PAP-LIB (Slice 30) / Slice 32: verify a copied `leanBody` library `pap` target can cross
    `BoxedWrapper` (must be `leanBody`, pass `mkBoxedWrapperDecl?`, and on freestanding embedded
    targets also pass `papTargetNoBaParamM`). -/
def papTargetLibWrapperOkM (base : Lean.Name) (arch : TargetArch := .x86_64) : Lean.CoreM Bool := do
  let env ← getEnv
  if !LeanNative.Runtime.libCalleeAdmit (LeanNative.Runtime.initReasonOf env base) then return false
  let some sig ← Lean.Compiler.LCNF.getImpureSignature? base | return false
  if arch.isFreestandingEmbedded then
    if !(← papTargetNoBaParamM base sig.params.size) then return false
  let ps := sig.params.toList.map fun p =>
    ({ ty := lowerImpureType p.type (some env), borrow := p.borrow } : RealLCNFBridge.WParam)
  let retTy := lowerImpureType sig.type (some env)
  return (RealLCNFBridge.mkBoxedWrapperDecl? 0 (LeanNative.Runtime.libSymbol base) ps retTy).isSome

/-- H3.2-HOSTED-IO-FS (Slice 37, C4 + C7): verify a hosted IO/FS runtime-shim `pap` target and
    return its shim symbol (`none` = fail-closed). Enforces `!arch.isFreestandingEmbedded`,
    `hostedIoFsCalleeAdmitOnArch?`, that every `.unit` param originates from `lcVoid`/`lcErased`
    with `borrow = false`, exact `hostedIoFsCalleeRetTy`, and `mkBoxedWrapperDecl? (dropUnitArgs := true)`. -/
def papTargetHostedIoFsShimSymM (base : Lean.Name) (arch : TargetArch) : Lean.CoreM (Option String) := do
  let env ← getEnv
  if arch.isFreestandingEmbedded then return none
  if !LeanNative.Runtime.papHostedIoFsShimTable.contains base then return none
  let some r := LeanNative.Runtime.hostedIoFsSymOfLCNFName? base | return none
  let some sig ← Lean.Compiler.LCNF.getImpureSignature? base | return none
  let paramInfo := sig.params.toList.map fun p =>
    (p.type.isErased, p.borrow, p.type.consumeMData == .const ``lcVoid [])
  let some sym := LeanNative.Runtime.hostedIoFsCalleeAdmitOnArch? arch base
      (LeanNative.Runtime.initReasonOf env base) (some paramInfo)
    | return none
  let ps := sig.params.toList.map fun p =>
    ({ ty := lowerImpureType p.type (some env), borrow := p.borrow } : RealLCNFBridge.WParam)
  let unitOriginOk := (sig.params.toList.zip ps).all fun (ip, wp) =>
    wp.ty != .unit || ((ip.type.isErased || ip.type.consumeMData == .const ``lcVoid []) && !ip.borrow)
  if !unitOriginOk then return none
  let retTy := lowerImpureType sig.type (some env)
  if retTy != LeanNative.Runtime.hostedIoFsCalleeRetTy r then return none
  if (RealLCNFBridge.mkBoxedWrapperDecl? 0 sym ps retTy (dropUnitArgs := true)).isNone then return none
  return some sym

/-- Build a pure `RealBridgeCtx` from `Lean.Environment` and `BridgeState` for `RealLCNFBridge`. -/
def buildRealBridgeCtxM (typeExprs : List Lean.Expr) (ctorSeeds calleeSeeds : List Lean.Name)
    (paramTypeMap : List (Lean.FVarId × LNIRType) := [])
    (knownFVarCtors : List (Lean.FVarId × Lean.Name) := []) : BridgeM RealLCNFBridge.RealBridgeCtx := do
  let env ← getEnv
  let st ← get
  let mut allCtors : List Lean.Name := []
  let mut ctorSiblings : List (Lean.Name × Nat × Lean.Name) := []
  for seed in ctorSeeds do
    if !allCtors.contains seed then allCtors := allCtors ++ [seed]
    if let some (.ctorInfo cval) := env.find? seed then
      if let some (.inductInfo ival) := env.find? cval.induct then
        for sib in ival.ctors do
          if !allCtors.contains sib then allCtors := allCtors ++ [sib]
        for (sib, idx) in ival.ctors.zipIdx do
          if !ctorSiblings.any (fun (c, i, _) => c == seed && i == idx) then
            ctorSiblings := ctorSiblings ++ [(seed, idx, sib)]
  let mut ctorLayouts : List (Lean.Name × RcCtorLayoutSpec) := []
  let mut nullaryCtors : List (Lean.Name × Nat) := []
  let mut tupleStructCtors : List (Lean.Name × Nat) := []
  for cname in allCtors do
    if let some (.ctorInfo cval) := env.find? cname then
      if cval.numFields == 0 then
        nullaryCtors := nullaryCtors ++ [(cname, cval.cidx)]
      if let some (.inductInfo ival) := env.find? cval.induct then
        if ival.ctors.length == 1 && !ival.isRec && ival.numIndices == 0 && cval.numFields ≥ 1 && cval.numFields ≤ 8 then
          tupleStructCtors := tupleStructCtors ++ [(cname, cval.numFields)]
      if st.allowStage1DHeap && cval.numFields ≥ 1 && cval.numFields ≤ stage1DMaxCtorFields then
        -- H3.1-C1: a heap layout only for a constructor Lean really boxes; a trivial structure
        -- (unboxed to its one relevant field) or an unknown verdict gets none.
        let single := match env.find? cval.induct with
          | some (.inductInfo ival) => ival.ctors.length == 1
          | _ => false
        let boxed ← if !single then pure true else try
            let mono ← Lean.Compiler.LCNF.hasTrivialStructure? cval.induct
            let imp ← Lean.Compiler.LCNF.hasTrivialImpureStructure? cval.induct
            pure (mono.isNone && imp.isNone)
          catch _ => pure false
        if boxed then
          if let some spec ← (try some <$> getRcCtorLayoutSpecM cname catch _ => pure none) then
            ctorLayouts := ctorLayouts ++ [(cname, spec)]
  let mut typeOverrides : List (Lean.Expr × LNIRType) := []
  for e in typeExprs do
    let tyEnv := lowerImpureType e (some env)
    let tyPure := RealLCNFBridge.lowerGroundImpureType e
    if tyEnv != tyPure then
      typeOverrides := typeOverrides ++ [(e, tyEnv)]
  let localNames := (st.localDeclNames.push st.selfDeclName).toList.filter (· != .anonymous)
  let mut gfSimdIntrinsics : List (Lean.Name × BinOp) := []
  for fn in calleeSeeds do
    if let some op := trustedGfSimdIntrinsicOp env fn then
      if !gfSimdIntrinsics.any (fun (n, _) => n == fn) then
        gfSimdIntrinsics := gfSimdIntrinsics ++ [(fn, op)]
  let mut localCallees : List (Lean.Name × String) := []
  for fn in localNames do
    -- H3.2-X: only a `leanBody` constant is compiled from its Lean body as a local callee.
    if !st.libDeclNames.contains fn && LeanNative.Runtime.initClassOf env fn == .leanBody &&
       (RealLCNFBridge.lowerCanonicalIntrinsicPure? fn [0, 1] .i64 [.i64, .i64] true st.arch gfSimdIntrinsics).isNone &&
       (trustedGfSimdIntrinsicOp env fn).isNone then
      if !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, mangleDeclNameInEnv env fn)]
  -- H3.2-N1/N2: `Nat` operations and conversions call their non-extern runtime shims.
  for fn in calleeSeeds do
    if let some sym := LeanNative.Runtime.natRuntimeCalleeShim? fn then
      if !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-INT: the six admitted `Int` operations call their non-extern forwarders (no erased argument).
  for fn in calleeSeeds do
    if let some sym := LeanNative.Runtime.intRuntimeCalleeShim? fn then
      if !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-X 10a′: an admitted `String` operation (`runtime_table` reason for its own symbol and the
  -- exact `lean.h` borrow flags in its impure signature) calls its H3.2-S1 forwarder.
  for fn in calleeSeeds do
    if (LeanNative.Runtime.strSymOfLCNFName? fn).isSome then
      let borrows? ← (do
        let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
        pure (some (sig.params.toList.map (·.borrow))))
      if let some sym := LeanNative.Runtime.strCalleeAdmit? fn (LeanNative.Runtime.initReasonOf env fn) borrows? then
        if !localCallees.any (fun (n, _) => n == fn) then
          localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-REPR-NAME: `Nat.pow`, `String.ofList`, `USize.repr`, `Lean.Name.beq` and
  -- `System.Platform.getNumBits` call their forwarders when the `runtime_table` reason names their
  -- own symbol and the impure signature carries the exact `lean.h` borrow flags.
  for fn in calleeSeeds do
    if (LeanNative.Runtime.reprNameSymOfLCNFName? fn).isSome then
      let borrows? ← (do
        let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
        pure (some (sig.params.toList.map (·.borrow))))
      if let some sym := LeanNative.Runtime.reprNameCalleeAdmit? fn (LeanNative.Runtime.initReasonOf env fn) borrows? then
        if !localCallees.any (fun (n, _) => n == fn) then
          localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-CONV-BA-EMPTY: `UInt8.toNat`, `UInt32.toNat` and `ByteArray.emptyWithCapacity` call their
  -- forwarders under the same three admission facts.
  for fn in calleeSeeds do
    if (LeanNative.Runtime.convBaEmptySymOfLCNFName? fn).isSome then
      let borrows? ← (do
        let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
        pure (some (sig.params.toList.map (·.borrow))))
      if let some sym := LeanNative.Runtime.convBaEmptyCalleeAdmit? fn (LeanNative.Runtime.initReasonOf env fn) borrows? then
        if !localCallees.any (fun (n, _) => n == fn) then
          localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-EXPRDATA: `Lean.Expr.mkData`, `Lean.Level.mkData` and `Lean.Expr.mkAppData` call their
  -- derived shims under the same three admission facts (all arguments owned or unboxed).
  for fn in calleeSeeds do
    if (LeanNative.Runtime.exprDataSymOfLCNFName? fn).isSome then
      let borrows? ← (do
        let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
        pure (some (sig.params.toList.map (·.borrow))))
      if let some sym := LeanNative.Runtime.exprDataCalleeAdmit? fn (LeanNative.Runtime.initReasonOf env fn) borrows? then
        if !localCallees.any (fun (n, _) => n == fn) then
          localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-X 10b: `mixHash` calls its exact non-extern forwarder on its two `UInt64` arguments.
  for fn in calleeSeeds do
    if let some sym := LeanNative.Runtime.mixHashCalleeShim? fn then
      if !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-P1: the fused `ptrAddrUnsafe` comparison (`PtrEqFusion`) calls its `lean_ptr_addr` shim.
  for fn in calleeSeeds do
    if let some sym := LeanNative.Runtime.ptrEqCalleeShim? fn then
      if !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-X 10a: a copied library constant (`leanBody` only) calls its private module copy.
  for fn in st.libDeclNames do
    if LeanNative.Runtime.libCalleeAdmit (LeanNative.Runtime.initReasonOf env fn) then
      if !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, LeanNative.Runtime.libSymbol fn)]
  -- H3.2-A1: admitted `Array` operations call their non-extern runtime shims on the runtime arguments.
  let mut erasedDropCallees : List Lean.Name := []
  for fn in calleeSeeds do
    if let some sym := LeanNative.Runtime.arrRuntimeCalleeShim? fn then
      if !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, sym)]
        erasedDropCallees := erasedDropCallees ++ [fn]
  -- H3.2-PANIC: `panicCore` calls `lean_native_rt_panic_fn_borrowed` on its runtime arguments (the
  -- erased `α` is dropped) when the `runtime_table` reason names `lean_panic_fn_borrowed` and the
  -- runtime parameters carry the `lean.h` borrow flags (`@&inst`, owned `msg`).
  for fn in calleeSeeds do
    if (LeanNative.Runtime.panicSymOfLCNFName? fn).isSome then
      let borrows? ← (do
        let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
        pure (some ((sig.params.toList.filter (!·.type.isErased)).map (·.borrow))))
      if let some sym := LeanNative.Runtime.panicCalleeAdmit? fn (LeanNative.Runtime.initReasonOf env fn) borrows? then
        if !localCallees.any (fun (n, _) => n == fn) then
          localCallees := localCallees ++ [(fn, sym)]
          erasedDropCallees := erasedDropCallees ++ [fn]
  -- H3.2-PANIC-DEFAULTS: the fused nullary-default `panicCore` (`PanicNullaryFusion`) calls its
  -- derived shim on its two runtime arguments, under the same `panicCore` admission facts.
  for fn in calleeSeeds do
    if let some sym := LeanNative.Runtime.panicNullaryCalleeShim? fn then
      let borrows? ← (do
        let some sig ← Lean.Compiler.LCNF.getImpureSignature? ``panicCore | pure none
        pure (some ((sig.params.toList.filter (!·.type.isErased)).map (·.borrow))))
      let admitted := LeanNative.Runtime.panicCalleeAdmit? ``panicCore
        (LeanNative.Runtime.initReasonOf env ``panicCore) borrows?
      if admitted.isSome && !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-BA: admitted `ByteArray` reads call their forwarders on the runtime arguments (a boxed
  -- `lean_object *`). I2: no shim is registered when a `.sarray` slice type is in scope, so the
  -- zero-copy `.sarrayLen`/`.sarrayGet` intrinsic (non-local callees only) keeps precedence and no
  -- slice value reaches a forwarder.
  let sliceInScope := paramTypeMap.any (fun (_, t) => RealLCNFBridge.isSupportedSliceType t) ||
    typeOverrides.any (fun (_, t) => RealLCNFBridge.isSupportedSliceType t)
  for fn in calleeSeeds do
    if let some sym := LeanNative.Runtime.baRuntimeCalleeShim? fn then
      if !sliceInScope && !localCallees.any (fun (n, _) => n == fn) then
        localCallees := localCallees ++ [(fn, sym)]
        erasedDropCallees := erasedDropCallees ++ [fn]
  -- H3.2-BA-STR-PTR (Slice 33): hosted `ByteArray`/`String` shims gated on exact impure signature
  -- `(isErased, borrow)` shape, expected `InitReason`, non-freestanding target, and `!sliceInScope`
  -- for every `ByteArray`-involving entry. Only the three proof-bearing ops enter `erasedDropCallees`.
  for fn in calleeSeeds do
    if let some r := LeanNative.Runtime.baStrSymOfLCNFName? fn then
      let targetOk := !st.arch.isFreestandingEmbedded &&
        (!LeanNative.Runtime.baStrNeedsBoxedBa r || !sliceInScope)
      if targetOk && !localCallees.any (fun (n, _) => n == fn) then
        let paramInfo? ← (do
          let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
          pure (some (sig.params.toList.map fun p => (p.type.isErased, p.borrow))))
        if let some sym := LeanNative.Runtime.baStrCalleeAdmit? fn (LeanNative.Runtime.initReasonOf env fn) paramInfo? then
          localCallees := localCallees ++ [(fn, sym)]
          if LeanNative.Runtime.baStrHasTrailingErasedProof r then
            erasedDropCallees := erasedDropCallees ++ [fn]
  -- H3.2-STR-BASEIO-C12 (Slice 35): 20 extended String / BaseIO / Nat / Array / Expr shims,
  -- gated on exact impure `(isErased, borrow, isVoid)` signature, expected `InitReason`,
  -- `!arch.isFreestandingEmbedded` for hosted-only ops, and `!sliceInScope` for `ByteArray.get!`.
  for fn in calleeSeeds do
    if let some r := LeanNative.Runtime.strExtSymOfLCNFName? fn then
      let targetOk :=
        (!LeanNative.Runtime.strExtHostedOnly r || !st.arch.isFreestandingEmbedded) &&
        (!LeanNative.Runtime.strExtNeedsBoxedBa r || !sliceInScope)
      if targetOk && !localCallees.any (fun (n, _) => n == fn) then
        let paramInfo? ← (do
          let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
          pure (some (sig.params.toList.map fun p =>
            (p.type.isErased, p.borrow, p.type.consumeMData == .const ``lcVoid []))))
        if let some sym := LeanNative.Runtime.strExtCalleeAdmit? fn (LeanNative.Runtime.initReasonOf env fn) paramInfo? then
          localCallees := localCallees ++ [(fn, sym)]
          if LeanNative.Runtime.strExtDropsErased r then
            erasedDropCallees := erasedDropCallees ++ [fn]
  -- H3.2-HOSTED-IO-FS (Slice 37, C2 + C4): 15 Wave A hosted-only IO/FS/Process/Sync shims,
  -- gated on `!arch.isFreestandingEmbedded`, exact `InitReason`, and exact impure `(isErased, borrow, isVoid)`.
  for fn in calleeSeeds do
    if let some _ := LeanNative.Runtime.hostedIoFsSymOfLCNFName? fn then
      if !st.arch.isFreestandingEmbedded && !localCallees.any (fun (n, _) => n == fn) then
        let paramInfo? ← (do
          let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
          pure (some (sig.params.toList.map fun p =>
            (p.type.isErased, p.borrow, p.type.consumeMData == .const ``lcVoid []))))
        if let some sym := LeanNative.Runtime.hostedIoFsCalleeAdmitOnArch? st.arch fn
            (LeanNative.Runtime.initReasonOf env fn) paramInfo? then
          localCallees := localCallees ++ [(fn, sym)]
          erasedDropCallees := erasedDropCallees ++ [fn]
  -- H3.2-WAVE-B-CONTAINERS (Slice 39, Conditions 1, 3, 4, 5): 4 ST-pure hosted container shims,
  -- gated on `!arch.isFreestandingEmbedded`, `allowStage1DHeap` (Slice 38 boxed representation),
  -- `!sliceInScope` for ByteArray ops, exact `InitReason`, and exact impure `(isErased, borrow, isVoid)`.
  for fn in calleeSeeds do
    if (LeanNative.Runtime.waveBSymOfLCNFName? fn).isSome then
      if !localCallees.any (fun (n, _) => n == fn) then
        let paramInfo? ← (do
          let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
          pure (some (sig.params.toList.map fun p =>
            (p.type.isErased, p.borrow, p.type.consumeMData == .const ``lcVoid []))))
        if let some sym := LeanNative.Runtime.waveBCalleeAdmitOnArch? st.arch st.allowStage1DHeap sliceInScope fn
            (LeanNative.Runtime.initReasonOf env fn) paramInfo? then
          localCallees := localCallees ++ [(fn, sym)]
  -- H3.2-MT-ST-TASKS (Slice 40B, C1, C3, C8): 8 hosted 64-bit ST.Ref & IO.Promise shims,
  -- gated on `!arch.isFreestandingEmbedded && !arch.isILP32 && allowStage1DHeap`, exact `InitReason`,
  -- and exact impure `(isErased, borrow, isVoid)` signature (with `erasedDropCallees` dropping
  -- leading `lcErased` and trailing `lcVoid` args).
  for fn in calleeSeeds do
    if (LeanNative.Runtime.mtStTasksSymOfLCNFName? fn).isSome then
      if !localCallees.any (fun (n, _) => n == fn) then
        let paramInfo? ← (do
          let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | pure none
          pure (some (sig.params.toList.map fun p =>
            (p.type.isErased, p.borrow, p.type.consumeMData == .const ``lcVoid []))))
        if let some sym := LeanNative.Runtime.mtStTasksCalleeAdmitOnArch? st.arch st.allowStage1DHeap fn
            (LeanNative.Runtime.initReasonOf env fn) paramInfo? then
          localCallees := localCallees ++ [(fn, sym)]
          erasedDropCallees := erasedDropCallees ++ [fn]
  let mut papTargets : List (Lean.Name × Nat × Nat) := []
  if st.allowClosures then
    for r in LeanNative.Runtime.ClosureRtSym.all do
      let key? : Option Lean.Name := match r with
        | .allocClosure => some RealLCNFBridge.closureAllocCallee
        | .closureSet => some RealLCNFBridge.closureSetCallee
        | _ => r.fixedApplyArity?.map RealLCNFBridge.closureApplyCallee
      if let some key := key? then
        if !localCallees.any (fun (n, _) => n == key) then
          localCallees := localCallees ++ [(key, r.shim)]
    let localList := st.localDeclNames.toList
    let localBase := Nat.max st.papLocalBase localList.length
    let libList := (st.papLibNames?.getD st.libDeclNames).toList
    let shimList := papZeroErasedShimTable
    let hostedShimList := LeanNative.Runtime.papHostedIoFsShimTable
    for fn in calleeSeeds do
      if !papTargets.any (fun (n, _, _) => n == fn) then
        if let some (tier, base, funId) :=
            RealLCNFBridge.papTargetFunIdWithHostedAt? localBase localList libList shimList hostedShimList fn then
          if let some sig ← Lean.Compiler.LCNF.getImpureSignature? base then
            let ps := sig.params.toList.map fun p =>
              ({ ty := lowerImpureType p.type (some env), borrow := p.borrow } : RealLCNFBridge.WParam)
            let retTy := lowerImpureType sig.type (some env)
            let targetOk ← match tier with
              | .localDecl =>
                if st.arch.isFreestandingEmbedded then papTargetNoBaParamM base sig.params.size
                else pure true
              | .libCopy =>
                if st.libDeclNames.contains base &&
                   LeanNative.Runtime.libCalleeAdmit (LeanNative.Runtime.initReasonOf env base) &&
                   (RealLCNFBridge.mkBoxedWrapperDecl? funId (LeanNative.Runtime.libSymbol base) ps retTy).isSome then
                  if st.arch.isFreestandingEmbedded then papTargetNoBaParamM base sig.params.size
                  else pure true
                else pure false
              | .rtShim => pure (← papTargetShimSymM base).isSome
              | .hostedIoFsShim => pure (← papTargetHostedIoFsShimSymM base st.arch).isSome
            if targetOk then
              if let some e := RealLCNFBridge.papTargetEntryWithHostedAt? localBase localList libList shimList hostedShimList
                  (fun n => if n == base then some sig.params.size else none) fn then
                papTargets := papTargets ++ [e]
  -- H3.2 Batch 2B (Slice 38, C2 + C4): per-callee `(isPtrAbi, isBorrowed)` parameter ABI table
  -- aligned with `localCallArgs ctx fnName args` so pointer-ABI escape sites box `rawImm` values
  -- and borrowed (`@&`) heap-width boxes receive a post-call `decRef`.
  let mut calleeParamAbi : List (Lean.Name × List (Bool × Bool)) := []
  for (fn, _) in localCallees do
    if !calleeParamAbi.any (fun (n, _) => n == fn) then
      if fn == LeanNative.Runtime.ptrEqCallee then
        calleeParamAbi := calleeParamAbi ++ [(fn, [(true, true), (true, true)])]
      else if fn == LeanNative.Runtime.panicNullaryCallee then
        calleeParamAbi := calleeParamAbi ++ [(fn, [(true, true), (true, false)])]
      else if let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn then
        let ps :=
          if erasedDropCallees.contains fn then
            sig.params.toList.filter fun p =>
              !p.type.isErased && p.type.consumeMData != .const ``lcVoid []
          else
            sig.params.toList
        let abi := ps.map fun p =>
          (RealLCNFBridge.isPtrSlotType (lowerImpureType p.type (some env)), p.borrow)
        calleeParamAbi := calleeParamAbi ++ [(fn, abi)]
  return {
    arch := st.arch
    allowStage1DHeap := st.allowStage1DHeap
    allowClosures := st.allowClosures
    papTargets := papTargets
    ctorLayouts := ctorLayouts
    nullaryCtors := nullaryCtors
    tupleStructCtors := tupleStructCtors
    ctorSiblings := ctorSiblings
    typeOverrides := typeOverrides
    paramTypeMap := paramTypeMap
    localCallees := localCallees
    gfSimdIntrinsics := gfSimdIntrinsics
    knownFVarCtors := knownFVarCtors
    erasedDropCallees := erasedDropCallees
    calleeParamAbi := calleeParamAbi
  }

partial def pureCodeAstFuel : Lean.Compiler.LCNF.Code .pure → Nat
  | .let _ k => 1 + pureCodeAstFuel k
  | .fun d k _ | .jp d k => 1 + pureCodeAstFuel d.value + pureCodeAstFuel k
  | .cases c => 1 + c.alts.foldl (fun acc a => acc + pureCodeAstFuel a.getCode) 0
  | .return _ | .jmp .. | .unreach _ => 1

def isWordFactTy : LNIRType → Bool
  | .i64 | .usize => true
  | _ => false

def isRawPtrFactTy : LNIRType → Bool
  | .rawPtr _ => true
  | _ => false

def isExclFactTy : LNIRType → Bool
  | .sarray _ | .objPtr => true
  | _ => false

def factVarsInScope (varTys : List (VarId × LNIRType)) : RetainedFact → Bool
  | .idxLt i n =>
    match varTys.lookup i, varTys.lookup n with
    | some ti, some tn => isWordFactTy ti && isWordFactTy tn
    | _, _ => false
  | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
    match varTys.lookup a, varTys.lookup b with
    | some ta, some tb => isWordFactTy ta && isWordFactTy tb
    | _, _ => false
  | .alignedPtr p _ =>
    match varTys.lookup p with
    | some tp => isRawPtrFactTy tp || isWordFactTy tp
    | none => false
  | .disjointSlices a b la lb =>
    match varTys.lookup a, varTys.lookup b, varTys.lookup la, varTys.lookup lb with
    | some ta, some tb, some tla, some tlb =>
      isRawPtrFactTy ta && isRawPtrFactTy tb && isWordFactTy tla && isWordFactTy tlb
    | _, _, _, _ => false
  | .exclusiveObj o =>
    match varTys.lookup o with
    | some to => isExclFactTy to
    | none => false

partial def collectDeclVarTys (acc : List (VarId × LNIRType)) : LNIRCode → List (VarId × LNIRType)
  | .letBind dst ty _ k => collectDeclVarTys ((dst, ty) :: acc) k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => collectDeclVarTys acc k
  | .ite _ t e => collectDeclVarTys (collectDeclVarTys acc t) e
  | .seqFor idx _ _ accV _ accTy body k =>
    collectDeclVarTys (collectDeclVarTys ((idx, .i64) :: (accV, accTy) :: acc) body) k
  | .parFor out _ _ elemTy _ k => collectDeclVarTys ((out, .sarray elemTy) :: acc) k
  | .ret _ | .unreachable => acc

def attachBaseDeclFactsM (declName : Lean.Name) (d : LNIRDecl) : Lean.CoreM LNIRDecl := do
  let env ← getEnv
  let paramVars := d.params.map (·.id)
  let paramTys := d.params.map fun p => (p.id, p.ty)
  let nextVar := paramVars.foldl max 0 + 64
  let sigFacts := match env.find? declName with
    | none => []
    | some cinfo =>
      (LeanNative.Frontend.ProofRetention.retainedForallParamFacts paramVars nextVar cinfo.type).filter
        (factVarsInScope paramTys)
  let baseFacts ← match ← Lean.Compiler.LCNF.getBaseDecl? declName with
    | none => pure []
    | some baseDecl =>
      let paramSeed :=
        if baseDecl.params.size == d.params.length then
          (baseDecl.params.toList.zip d.params).map fun (bp, lp) => (bp.fvarId, lp.id)
        else []
      if paramSeed.isEmpty then pure []
      else
        let fuel := baseDecl.params.size +
          (match baseDecl.value with | .code c => pureCodeAstFuel c | .extern _ => 0) + 128
        let rawFacts := LeanNative.Frontend.ProofRetention.retainedPureDeclFactsWithSeed
          fuel paramSeed nextVar baseDecl
        pure (rawFacts.filter (factVarsInScope paramTys))
  let merged := (sigFacts ++ baseFacts).foldl LeanNative.IR.consFact d.retainedFacts
  return { d with retainedFacts := merged }

/-- H3.1 Slice 5: `typeName` is a sum type with a payload (≥ 2 constructors, one of them with
    fields), so its values are always heap objects (`Option`, `List`, `Except`, …), never a
    scalar, a tuple or a slice. -/
def isPayloadSumType (env : Lean.Environment) (typeName : Lean.Name) : Bool :=
  match env.find? typeName with
  | some (.inductInfo ival) =>
    typeName != ``Bool && ival.numIndices == 0 && ival.ctors.length ≥ 2 &&
      ival.ctors.any fun c => match env.find? c with
        | some (.ctorInfo cval) => cval.numFields ≥ 1
        | _ => false
  | _ => false

/-- H3.1 Slice 5: the impure body builds a payload constructor of, or dispatches on, a payload sum
    type (`isPayloadSumType`). -/
partial def codeHasHeapAdtOp (env : Lean.Environment) : Lean.Compiler.LCNF.Code .impure → Bool
  | .let decl k =>
    let here := match decl.value with
      | .ctor info args _ =>
        !args.isEmpty && match env.find? info.name with
          | some (.ctorInfo cval) => isPayloadSumType env cval.induct
          | _ => false
      | _ => false
    here || codeHasHeapAdtOp env k
  | .jp decl k | .fun decl k _ => codeHasHeapAdtOp env decl.value || codeHasHeapAdtOp env k
  | .cases c => isPayloadSumType env c.typeName || c.alts.any fun alt => codeHasHeapAdtOp env alt.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => codeHasHeapAdtOp env k
  | .jmp .. | .return _ | .unreach _ => false

/-- H3.1 Slice 5: Stage 1D qualification of a declaration from its signature classes (`none` when a
    parameter or the return type is inadmissible, `some hasHeap` otherwise, see
    `stage1DSignatureClass`) and whether its body has a heap ADT operation. A slice (`ByteArray`,
    `FloatArray`) or scalar tuple slot is always inadmissible, so such a declaration stays Stage 1B
    and keeps its `.sarray`/`.tuple` parameters. -/
def stage1DQualifies (sigClass : Option Bool) (bodyHasHeapOp : Bool) : Bool :=
  match sigClass with
  | some hasHeap => hasHeap || bodyHasHeapOp
  | none => false

/-- H3.2-PAP-CLOSED (Slice 23): peel exact `n` leading `forallE` binders (consuming metadata),
    failing closed with `none` if fewer than `n` binders are present. Unlike `Expr.getForallBody`,
    any remaining arrows after the `n` parameters belong to the return type (e.g. a closure
    returned by `_closed_N` or a curried helper). -/
def peelForallN : Nat → Lean.Expr → Option Lean.Expr
  | 0, e => some e
  | n + 1, e =>
    match e.consumeMData with
    | .forallE _ _ body _ => peelForallN n body
    | _ => none

/-- H3.2-PAP-CLOSED (Slice 23): `e` is a Lean impure heap-object type (`object` or `tobject`),
    confirming Lean represents the slot as a boxed heap closure object rather than a scalar,
    `tagged`, `erased`, or `void`. -/
def isImpureClosureObjType (e : Lean.Expr) : Bool :=
  match e.consumeMData with
  | .const n [] => n == `obj || n == `tobj
  | _ => false

/-- H3.2-PAP-CLOSED (Slice 23): classify one `(monoTy, impTy)` signature slot of a
    compiler-synthesised declaration (`_redArg`, `_closed_N`, `_lam_N`, specialisations).
    Closure-typed slots are gated BEFORE the generic `.objPtr`/`.taggedPtr` check: they require
    `allowClosures = true`, positive evidence (`isKnownClosureSigSlotExpr`), AND Lean impure
    heap-object agreement (`isImpureClosureObjType impTy`). -/
def auxDeclSlotClass (env : Lean.Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoTy impTy : Lean.Expr) (isRet : Bool := false) : Option Bool :=
  let ty := lowerImpureType monoTy (some env)
  -- H3.2-BA-SIG (Slice 27) / Slice 32: a hosted `ByteArray` slot whose impure type is `obj`/`tobj`
  -- is a boxed object (`some false` for a parameter so pure Stage 1B slices keep `.sarray .i8`,
  -- `some true` for a return so a `ByteArray`-returning declaration qualifies as Stage 1D).
  if stage1DByteArrayParamSlot arch monoTy true isRet && isImpureClosureObjType impTy then
    some isRet
  else if isSupportedSliceType ty || ty matches .tuple _ then none
  else if ty == .unit || isErasedFieldExpr env monoTy then some false
  else if closureSigClassAux env 8 monoTy.consumeMData == .knownClosure || isClosureTypeExpr monoTy then
    if allowClosures && isKnownClosureSigSlotExpr env monoTy && isImpureClosureObjType impTy then
      some true
    else none
  else if ty == .objPtr || ty == .taggedPtr then
    if isRuntimeNatTypeExpr monoTy || isRuntimeIntTypeExpr monoTy then some false else some true
  else stage1DSigSlotClass env arch monoTy allowClosures

/-- H3.2-PAP-CLOSED (Slice 23): pure mono+impure signature classifier for a compiler-synthesised
    declaration (`_redArg`, `_closed_N`, `_lam_N`, specialisations). Requires exact parameter
    count agreement (`monoParamTys.length == impParamTys.length`), peels exact `monoParamTys.length`
    binders from `monoType` via `peelForallN` (failing closed on `none`), and classifies every
    parameter and the peeled return slot with `auxDeclSlotClass`. -/
def auxDeclStage1DSigClass (env : Lean.Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoParamTys impParamTys : List Lean.Expr) (monoType impRetTy : Lean.Expr) : Option Bool :=
  if monoParamTys.length != impParamTys.length then none
  else match peelForallN monoParamTys.length monoType with
    | none => none
    | some retMonoTy =>
      let paramClasses := (monoParamTys.zip impParamTys).map fun (mTy, iTy) =>
        auxDeclSlotClass env arch allowClosures mTy iTy
      let all := paramClasses ++ [auxDeclSlotClass env arch allowClosures retMonoTy impRetTy (isRet := true)]
      all.foldl (fun acc c => acc.bind fun h => c.map (h || ·)) (some false)

/-- H3.1 Slice 5 / H3.2-PAP-CLOSED (Slice 23): the signature class of a compiler-synthesised
    declaration (`_redArg`, `_closed_N`, `_lam_N`, specialisations), which has no kernel constant,
    read from its mono-phase and impure-phase LCNF signatures (`auxDeclStage1DSigClass`):
    `none` if a parameter or the peeled return type lowers to a slice or a scalar tuple, if a
    closure slot lacks `allowClosures` or impure `object`/`tobject` agreement, if `peelForallN`
    cannot peel `md.params.size` binders, or if the mono/impure declaration is unavailable. -/
def auxDeclStage1DSigClassM (declName : Lean.Name) (arch : TargetArch)
    (allowClosures : Bool := false)
    (impDecl? : Option (Lean.Compiler.LCNF.Decl .impure) := none) :
    Lean.CoreM (Option Bool) := do
  let env ← getEnv
  let some md ← Lean.Compiler.LCNF.getMonoDecl? declName | return none
  let (impParamTys, impRetTy) ← match impDecl? with
    | some d => pure (d.params.toList.map (·.type), d.type)
    | none =>
      let some sig ← Lean.Compiler.LCNF.getImpureSignature? declName | return none
      pure (sig.params.toList.map (·.type), sig.type)
  return auxDeclStage1DSigClass env arch allowClosures
    (md.params.toList.map (·.type)) impParamTys md.type impRetTy

/-- Pure Stage 1D export/foreign qualification gate (Slice 37 C6):
    `ignoreExport` is passed `true` ONLY at the `libCopy` callsite (where the declaration is emitted
    under its private `libSymbol`, never the `@[export]` name); `hasForeign` is ALWAYS unconditional. -/
def stage1DExportForeignAllowed (ignoreExport hasExport hasForeign : Bool) : Bool :=
  !((!ignoreExport && hasExport) || hasForeign)

/-- Slice 39 (Condition 6): Stage 1B zero-copy `ByteArray` slice intrinsics. -/
def isSliceBaIntrinsicName (fn : Lean.Name) : Bool :=
  fn == ``ByteArray.usize || fn == ``ByteArray.uget || fn == ``ByteArray.uset

/-- Slice 39 (Condition 6): hosted boxed-`ByteArray` runtime shims that have NO Stage 1B zero-copy
    `.sarray .i8` slice lowering (explicitly excludes `ByteArray.usize`/`uget`/`uset` slice
    intrinsics and `ByteArray.isEmpty`, which `normalizeSliceByteArrayIsEmpty` lowers on slices). -/
def isHostedBoxedBaShimName (fn : Lean.Name) : Bool :=
  !isSliceBaIntrinsicName fn &&
  ((LeanNative.Runtime.baRuntimeCalleeShim? fn).isSome ||
   (match LeanNative.Runtime.baStrSymOfLCNFName? fn with
    | some r => LeanNative.Runtime.baStrNeedsBoxedBa r && r != .byteArrayIsEmpty
    | none => false) ||
   (match LeanNative.Runtime.strExtSymOfLCNFName? fn with
    | some r => LeanNative.Runtime.strExtNeedsBoxedBa r
    | none => false) ||
   (match LeanNative.Runtime.waveBSymOfLCNFName? fn with
    | some r => LeanNative.Runtime.waveBNeedsBoxedBa r
    | none => false) ||
   (LeanNative.Runtime.convBaEmptySymOfLCNFName? fn == some .byteArrayEmpty))

/-- Slice 39 (Condition 6): whether an impure code block directly calls a hosted boxed-`ByteArray`
    runtime shim (`isHostedBoxedBaShimName`). -/
partial def codeHasHostedBaShimCall : Lean.Compiler.LCNF.Code .impure → Bool
  | .let d k =>
    (match d.value with | .fap fn _ _ => isHostedBoxedBaShimName fn | _ => false) ||
      codeHasHostedBaShimCall k
  | .jp d k | .fun d k _ => codeHasHostedBaShimCall d.value || codeHasHostedBaShimCall k
  | .cases cs => cs.alts.any fun alt => codeHasHostedBaShimCall alt.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    codeHasHostedBaShimCall k
  | .jmp _ _ | .return _ | .unreach _ => false

/-- Slice 39 (Condition 6): whether an impure code block calls a Stage 1B zero-copy `ByteArray`
    slice intrinsic (`usize`/`uget`/`uset`). -/
partial def codeHasSliceBaIntrinsic : Lean.Compiler.LCNF.Code .impure → Bool
  | .let d k =>
    (match d.value with | .fap fn _ _ => isSliceBaIntrinsicName fn | _ => false) ||
      codeHasSliceBaIntrinsic k
  | .jp d k | .fun d k _ => codeHasSliceBaIntrinsic d.value || codeHasSliceBaIntrinsic k
  | .cases cs => cs.alts.any fun alt => codeHasSliceBaIntrinsic alt.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    codeHasSliceBaIntrinsic k
  | .jmp _ _ | .return _ | .unreach _ => false

/-- Slice 39 (Condition 6): pure gate deciding whether `hasHostedBaShimCall` triggers Stage 1D heap
    classification for a declaration: hosted only (`!isFreestanding`), non-exported (`!isExported`),
    non-foreign (`!hasForeign`), `allowBoxed = true`, and no Stage 1B slice intrinsic in the body. -/
def stage1DHostedBaTrigger (allowBoxed isFreestanding isExported hasForeign
    hasSliceIntrinsic hasHostedBaCall : Bool) : Bool :=
  allowBoxed && !isFreestanding && !isExported && !hasForeign &&
    !hasSliceIntrinsic && hasHostedBaCall

/-- Slice 39 (Condition 6): call-site vs callee `ByteArray` argument compatibility:
    - A slice caller (`callerIsSlice = true`, `.sarray .i8`) MUST ONLY call a slice callee
      (`calleeIsSlice = true`); calling a hosted heap callee (`calleeIsSlice = false`) from a
      slice caller is ALWAYS rejected (never implicitly converted).
    - A hosted heap caller (`callerIsSlice = false`, `.objPtr`) may call a hosted heap callee
      (`calleeIsSlice = false`), or a borrowed (`calleeParamBorrow = true`) zero-copy `.sarray .i8`
      slice leaf (`calleeIsSlice = true`), since on hosted targets both share the `lean_sarray_object *`
      (`ptr` / `Val.sarrayId`) representation and the slice leaf only reads the borrowed buffer. -/
def baCallSiteClassMatch (callerIsSlice calleeIsSlice calleeParamBorrow : Bool) : Bool :=
  if callerIsSlice then calleeIsSlice
  else !calleeIsSlice || calleeParamBorrow

private partial def collectImpureFapNames (acc : List Lean.Name) :
    Lean.Compiler.LCNF.Code .impure → List Lean.Name
  | .let d k =>
    let acc' := match d.value with
      | .fap fn _ _ => if acc.contains fn then acc else acc ++ [fn]
      | _ => acc
    collectImpureFapNames acc' k
  | .jp d k | .fun d k _ => collectImpureFapNames (collectImpureFapNames acc d.value) k
  | .cases cs => cs.alts.foldl (fun a alt => collectImpureFapNames a alt.getCode) acc
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectImpureFapNames acc k
  | .jmp _ _ | .return _ | .unreach _ => acc

private partial def collectMonoCalleeNames (acc : List Lean.Name) :
    Lean.Compiler.LCNF.Code .pure → List Lean.Name
  | .let d k =>
    let acc' := match d.value with
      | .const fn _ _ => if acc.contains fn then acc else acc ++ [fn]
      | _ => acc
    collectMonoCalleeNames acc' k
  | .jp d k | .fun d k => collectMonoCalleeNames (collectMonoCalleeNames acc d.value) k
  | .cases cs => cs.alts.foldl (fun a alt => collectMonoCalleeNames a alt.getCode) acc
  | .jmp _ _ | .return _ | .unreach _ => acc

private partial def monoCodeHasHeapAdtOp (env : Lean.Environment) :
    Lean.Compiler.LCNF.Code .pure → Bool
  | .let d k =>
    let isHeap := match d.value with
      | .const fn _ _ =>
        match env.find? fn with
        | some (.ctorInfo cv) => cv.numFields > 0
        | _ => false
      | .proj _ _ _ => true
      | .fvar _ args => !args.isEmpty
      | _ => false
    isHeap || monoCodeHasHeapAdtOp env k
  | .jp d k | .fun d k => monoCodeHasHeapAdtOp env d.value || monoCodeHasHeapAdtOp env k
  | .cases cs => cs.alts.any fun alt => monoCodeHasHeapAdtOp env alt.getCode
  | .jmp _ _ | .return _ | .unreach _ => false

/-- Slice 39 (Condition 6): inspect a `leanBody` callee by name (using `impureExt` when present,
    else `monoExt`) to compute its exact Stage 1D heap classification consistently with
    `declQualifiesForStage1DHeapM`. Uses a shared `NameSet` accumulator so transitive callee
    inspection is linear in the reachable `ByteArray` subgraph. -/
private def declQualifiesForStage1DHeapByNameAuxM (declName : Lean.Name) (arch : TargetArch)
    (allowClosures : Bool) (allowBoxed : Bool) (ignoreExport : Bool) (fuel : Nat) :
    StateT Lean.NameSet Lean.CoreM Bool := do
  let env ← getEnv
    let hasExport := (Lean.getExportNameFor? env declName).isSome
    let hasForeign := LeanNative.Runtime.hasForeignImpl env declName
    if !stage1DExportForeignAllowed ignoreExport hasExport hasForeign then
      return false
    let sigCls ← match env.find? declName with
      | some cinfo => pure (stage1DSignatureClass env arch cinfo.type allowClosures allowBoxed)
      | none => auxDeclStage1DSigClassM declName arch allowClosures
    match sigCls with
    | none => return false
    | some true => return true
    | some false =>
      let some md ← Lean.Compiler.LCNF.getMonoDecl? declName | return false
      let some impSig ← Lean.Compiler.LCNF.getImpureSignature? declName | return false
      let hasOwnedBaParam :=
        allowBoxed && !arch.isFreestandingEmbedded && md.params.size == impSig.params.size &&
          (impSig.params.toList.zip (md.params.toList.map (·.type.consumeMData.isConstOf ``ByteArray))).any
            fun (p, isBa) => isBa && !p.borrow
      if hasOwnedBaParam then return true
      let impDecl? := (Lean.Compiler.LCNF.impureExt.getState env).find? declName
      let (bodyHeap, hasSliceIntr, directHostedBa, callees) : Bool × Bool × Bool × List Lean.Name :=
        match impDecl? with
        | some id =>
          match id.value with
          | .code c => (codeHasHeapAdtOp env c, codeHasSliceBaIntrinsic c,
                        codeHasHostedBaShimCall c, collectImpureFapNames [] c)
          | .extern _ => (false, false, false, [])
        | none =>
          match md.value with
          | .code mc =>
            let cs := collectMonoCalleeNames [] mc
            (monoCodeHasHeapAdtOp env mc, cs.any isSliceBaIntrinsicName,
             cs.any isHostedBoxedBaShimName, cs)
          | .extern _ => (false, false, false, [])
      if bodyHeap then return true
      if stage1DHostedBaTrigger allowBoxed arch.isFreestandingEmbedded hasExport hasForeign
          hasSliceIntr directHostedBa then
        return true
      match fuel with
      | 0 => return false
      | fuel' + 1 =>
        if !stage1DHostedBaTrigger allowBoxed arch.isFreestandingEmbedded hasExport
            hasForeign hasSliceIntr true then
          return false
        modify (·.insert declName)
        for fn in callees do
          let seen ← get
          if fn != declName && fn != ``ByteArray.isEmpty && !isSliceBaIntrinsicName fn &&
              !seen.contains fn && LeanNative.Runtime.initClassOf env fn == .leanBody then
            modify (·.insert fn)
            if let some cmd ← Lean.Compiler.LCNF.getMonoDecl? fn then
              if cmd.params.any (fun p => p.type.consumeMData.isConstOf ``ByteArray) then
                if ← declQualifiesForStage1DHeapByNameAuxM fn arch allowClosures allowBoxed false
                    fuel' then
                  return true
        return false
termination_by fuel

def declQualifiesForStage1DHeapByNameM (declName : Lean.Name) (arch : TargetArch)
    (allowClosures : Bool := false) (allowBoxed : Bool := false)
    (ignoreExport : Bool := false) (fuel : Nat := 4) :
    Lean.CoreM Bool :=
  (declQualifiesForStage1DHeapByNameAuxM declName arch allowClosures allowBoxed ignoreExport fuel).run'
    ({} : Lean.NameSet)

/-- H3.1 Slice 5 / Slice 39 (Condition 6): whether `decl` lowers as Stage 1D (`allowRcAdt` and not
    exported assumed by the caller). A kernel declaration qualifies by its signature
    (`declQualifiesForStage1DHeap`), or by an admissible heap-free signature together with a heap
    ADT op, owned `ByteArray` param, or (non-exported hosted only) `hasHostedBaShimCall`. -/
def declQualifiesForStage1DHeapM (decl : Lean.Compiler.LCNF.Decl .impure) (arch : TargetArch)
    (allowClosures : Bool := false) (allowBoxed : Bool := false)
    (ignoreExport : Bool := false) : Lean.CoreM Bool := do
  let env ← getEnv
  let hasExport := (Lean.getExportNameFor? env decl.name).isSome
  let hasForeign := LeanNative.Runtime.hasForeignImpl env decl.name
  if !stage1DExportForeignAllowed ignoreExport hasExport hasForeign then
    return false
  let sigCls ← match env.find? decl.name with
    | some cinfo => pure (stage1DSignatureClass env arch cinfo.type allowClosures allowBoxed)
    | none => auxDeclStage1DSigClassM decl.name arch allowClosures (some decl)
  match sigCls with
  | none => return false
  | some true => return true
  | some false =>
    let bodyHeap := match decl.value with
      | .code c => codeHasHeapAdtOp env c
      | .extern _ => false
    if bodyHeap then return true
    let hasOwnedBaParam ← if allowBoxed && !arch.isFreestandingEmbedded then
      match ← Lean.Compiler.LCNF.getMonoDecl? decl.name with
      | some md =>
        if md.params.size == decl.params.size then
          pure ((decl.params.toList.zip (md.params.toList.map (·.type.consumeMData.isConstOf ``ByteArray))).any
            fun (p, isBa) => isBa && !p.borrow)
        else pure false
      | none => pure false
    else pure false
    if hasOwnedBaParam then return true
    match decl.value with
    | .extern _ => return false
    | .code c =>
      let hasSliceIntr := codeHasSliceBaIntrinsic c
      let direct := codeHasHostedBaShimCall c
      if stage1DHostedBaTrigger allowBoxed arch.isFreestandingEmbedded hasExport hasForeign
          hasSliceIntr direct then
        return true
      if !stage1DHostedBaTrigger allowBoxed arch.isFreestandingEmbedded hasExport hasForeign
          hasSliceIntr true then
        return false
      let mut seen : Lean.NameSet := ({} : Lean.NameSet).insert decl.name
      for fn in collectImpureFapNames [] c do
        if fn != decl.name && fn != ``ByteArray.isEmpty && !isSliceBaIntrinsicName fn &&
            !seen.contains fn && LeanNative.Runtime.initClassOf env fn == .leanBody then
          seen := seen.insert fn
          if let some cmd ← Lean.Compiler.LCNF.getMonoDecl? fn then
            if cmd.params.any (fun p => p.type.consumeMData.isConstOf ``ByteArray) then
              let (ok, seen') ← (declQualifiesForStage1DHeapByNameAuxM fn arch allowClosures allowBoxed false 4).run seen
              seen := seen'
              if ok then return true
      return false

/-- Slice 39 (Condition 6): enforce that every local/library `leanBody` call passing or returning a
    `ByteArray` agrees on zero-copy `.sarray .i8` slice vs hosted `.objPtr` heap classification
    between caller and callee (fail closed on any slice ↔ heap mismatch; never implicitly convert). -/
private partial def checkLocalCalleeBaClassificationAuxM (env : Lean.Environment)
    (selfName : Lean.Name) (arch : TargetArch) (allowRcAdt allowClosures callerIsStage1D : Bool)
    (localCallees : List (Lean.Name × String)) (libDeclNames : Array Lean.Name)
    (paramTypeMap : List (Lean.FVarId × LNIRType)) :
    Lean.Compiler.LCNF.Code .impure → StateT (Lean.NameMap (List (Bool × Bool) × Bool × Bool)) Lean.CoreM Unit
  | .let d k => do
    if let .fap fn args _ := d.value then
      if fn != selfName && localCallees.any (fun (n, _) => n == fn) &&
          LeanNative.Runtime.initClassOf env fn == .leanBody then
        let info? ← match (← get).find? fn with
          | some cached => pure (some cached)
          | none =>
            match ← Lean.Compiler.LCNF.getMonoDecl? fn with
            | none => pure none
            | some cmd =>
              let impBorrows ← match ← Lean.Compiler.LCNF.getImpureSignature? fn with
                | some impSig =>
                  if impSig.params.size == cmd.params.size then
                    pure (impSig.params.toList.map (·.borrow))
                  else pure (cmd.params.toList.map (fun _ => false))
                | none => pure (cmd.params.toList.map (fun _ => false))
              let baMask := (cmd.params.toList.map (·.type.consumeMData.isConstOf ``ByteArray)).zip impBorrows
              let retIsBa := match peelForallN cmd.params.size cmd.type with
                | some r => r.consumeMData.isConstOf ``ByteArray
                | none => false
              let calleeBaIsSlice ← if baMask.any Prod.fst || retIsBa then
                let isLib := libDeclNames.contains fn
                let calleeIsExported := !isLib && (Lean.getExportNameFor? env fn).isSome
                let calleeIsStage1D ← if allowRcAdt && !calleeIsExported then
                    declQualifiesForStage1DHeapByNameM fn arch (allowClosures && allowRcAdt)
                      (allowBoxed := true) (ignoreExport := isLib)
                  else pure false
                pure (!calleeIsStage1D || arch.isFreestandingEmbedded)
              else pure false
              let entry := (baMask, retIsBa, calleeBaIsSlice)
              modify (·.insert fn entry)
              pure (some entry)
        if let some (baMask, retIsBa, calleeBaIsSlice) := info? then
          if baMask.any Prod.fst || retIsBa then
            let callerDefaultIsSlice := !callerIsStage1D || arch.isFreestandingEmbedded
            for ((isBa, paramBorrow), arg) in baMask.zip args.toList do
              if isBa then
                let callerArgIsSlice := match arg with
                  | .fvar x =>
                    match paramTypeMap.find? (fun (fv, _) => fv == x) with
                    | some (_, ty) => ty == .sarray .i8
                    | none => callerDefaultIsSlice
                  | _ => callerDefaultIsSlice
                if !baCallSiteClassMatch callerArgIsSlice calleeBaIsSlice paramBorrow then
                  Lean.throwError (s!"[lean-native] ByteArray representation mismatch calling `{fn}` from `{selfName}`: " ++
                    s!"caller is {if callerArgIsSlice then "slice (.sarray .i8)" else "heap (.objPtr)"}, " ++
                    s!"callee `{fn}` is {if calleeBaIsSlice then "slice (.sarray .i8)" else "heap (.objPtr)"}")
            if retIsBa && callerDefaultIsSlice != calleeBaIsSlice then
              Lean.throwError (s!"[lean-native] ByteArray return representation mismatch calling `{fn}` from `{selfName}`: " ++
                s!"caller is {if callerDefaultIsSlice then "slice (.sarray .i8)" else "heap (.objPtr)"}, " ++
                s!"callee `{fn}` is {if calleeBaIsSlice then "slice (.sarray .i8)" else "heap (.objPtr)"}")
    checkLocalCalleeBaClassificationAuxM env selfName arch allowRcAdt allowClosures callerIsStage1D
      localCallees libDeclNames paramTypeMap k
  | .jp d k | .fun d k _ => do
    checkLocalCalleeBaClassificationAuxM env selfName arch allowRcAdt allowClosures callerIsStage1D
      localCallees libDeclNames paramTypeMap d.value
    checkLocalCalleeBaClassificationAuxM env selfName arch allowRcAdt allowClosures callerIsStage1D
      localCallees libDeclNames paramTypeMap k
  | .cases cs => do
    for alt in cs.alts do
      checkLocalCalleeBaClassificationAuxM env selfName arch allowRcAdt allowClosures callerIsStage1D
        localCallees libDeclNames paramTypeMap alt.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    checkLocalCalleeBaClassificationAuxM env selfName arch allowRcAdt allowClosures callerIsStage1D
      localCallees libDeclNames paramTypeMap k
  | .jmp _ _ | .return _ | .unreach _ => pure ()

def checkLocalCalleeBaClassificationM (env : Lean.Environment)
    (selfName : Lean.Name) (arch : TargetArch) (allowRcAdt allowClosures callerIsStage1D : Bool)
    (localCallees : List (Lean.Name × String)) (libDeclNames : Array Lean.Name)
    (paramTypeMap : List (Lean.FVarId × LNIRType))
    (code : Lean.Compiler.LCNF.Code .impure) : Lean.CoreM Unit :=
  if localCallees.isEmpty then pure ()
  else
    (checkLocalCalleeBaClassificationAuxM env selfName arch allowRcAdt allowClosures callerIsStage1D
      localCallees libDeclNames paramTypeMap code).run' {}

/-- H3.1 Slice 5: the lowered type of a parameter whose impure type lowers to `rawTy`, given its
    kernel-signature type `envTy?`. A `FloatArray` slice always recovers its `.sarray` type; a scalar
    tuple recovers `.tuple` only outside Stage 1D (a Stage 1D declaration keeps the boxed pair it
    receives). H3.2-BA-SIG (Slice 27): so does a `ByteArray` on a hosted target (a Stage 1D
    declaration keeps the boxed object; `embedded` keeps the `.sarray .i8` slice). -/
def recoverParamType (isStage1DHeap : Bool) (rawTy : LNIRType) (envTy? : Option LNIRType)
    (embedded : Bool := false) : LNIRType :=
  if rawTy == .objPtr || rawTy == .taggedPtr then
    match envTy? with
    | some (.tuple fs) => if isStage1DHeap then rawTy else .tuple fs
    | some (.sarray .i8) => if isStage1DHeap && !embedded then rawTy else .sarray .i8
    | some (.sarray .f64) => .sarray .f64
    | _ => rawTy
  else rawTy

/-- H3.2-BA-SIG (Slice 27): a parameter lowers to a Stage 1D boxed `ByteArray` when it is boxed
    (`.objPtr`/`.taggedPtr`) and its kernel/mono type is the `ByteArray` slice. -/
def isStage1DBaParam (pTy : LNIRType) (envTy? : Option LNIRType) : Bool :=
  (pTy == .objPtr || pTy == .taggedPtr) && envTy? == some (.sarray .i8)

/-- H3.2-BA-SIG (Slice 27): parameter admission: a Stage 1D boxed `ByteArray` must be `@&`. -/
def baParamAdmit (pTy : LNIRType) (envTy? : Option LNIRType) (borrow : Bool) : Bool :=
  !isStage1DBaParam pTy envTy? || borrow

/-- H3.2-BA-SIG (Slice 27): the `ByteArray` parameters of `decl`, by position, read from its
    mono-phase signature (whose parameters align with the impure ones, erased type parameters
    included; the explicit kernel binders do not when the kernel type has implicit binders).
    `none` (fail closed) when the mono declaration is missing or its arity differs. -/
def baParamMaskM (decl : Lean.Compiler.LCNF.Decl .impure) : Lean.CoreM (Option (List Bool)) := do
  let some md ← Lean.Compiler.LCNF.getMonoDecl? decl.name | return none
  if md.params.size != decl.params.size then return none
  return some (md.params.toList.map (·.type.consumeMData.isConstOf ``ByteArray))

/-- H3.2-BA-SIG (Slice 27): an argument list mentions one of the tracked `ByteArray` binders. -/
def baArgHits (xs : Lean.FVarIdSet) (args : Array (Lean.Compiler.LCNF.Arg .impure)) : Bool :=
  args.any fun | .fvar y => xs.contains y | _ => false

/-- H3.2-BA-SIG (Slice 27): a `let` value through which a tracked `ByteArray` escapes or is
    released: stored in a constructor or a reused cell, captured by a partial application, applied
    or passed to a closure, aliased (`.fvar x #[]`), or `reset`/`reuse`d. A `fap` argument is not an
    escape by itself: when the callee slot is owned, Lean's RC pass inserts an `inc`, which
    `baBorrowOnly` rejects. -/
def baLetValueEscapes (xs : Lean.FVarIdSet) : Lean.Compiler.LCNF.LetValue .impure → Bool
  | .ctor _ args _ | .pap _ args _ => baArgHits xs args
  | .reuse x _ _ args _ => xs.contains x || baArgHits xs args
  | .reset _ x _ => xs.contains x
  | .fvar f args => xs.contains f || baArgHits xs args
  | _ => false

/-- H3.2-BA-SIG (Slice 27): the tracked binders after a `let`, once a `ByteArray` parameter is
    tracked: a full application of a function whose result may be or contain a `ByteArray`
    (`baFn`, decided fail-closed by `calleeMayReturnBaM`), a closure application (whose result
    type is not visible here) and an object projection of a tracked binder may hold an owned
    `ByteArray`, so they are tracked too and their release or transfer fails closed. -/
def baTrackLet (baFn : Lean.Name → Bool) (xs : Lean.FVarIdSet)
    (decl : Lean.Compiler.LCNF.LetDecl .impure) : Lean.FVarIdSet :=
  match decl.value with
  | .fap fn _ _ => if !xs.isEmpty && baFn fn then xs.insert decl.fvarId else xs
  | .oproj _ x _ => if xs.contains x then xs.insert decl.fvarId else xs
  | .fvar _ args => if !xs.isEmpty && !args.isEmpty then xs.insert decl.fvarId else xs
  | _ => xs

/-- H3.2-BA-SIG (Slice 27): a Stage 1D `ByteArray` parameter is the boxed `lean_object *`
    (`LeanScalarArray`, `m_tag = 248`). The `--allow-rc-adt-llvm` `@lean_native_dec_obj` reads
    `m_other` as the object-field count, which for a scalar array is `elem_size`, so releasing one
    there is undefined behaviour. The declaration therefore must never own it: the parameter is
    `@&` (`baParamAdmit`) and the body never transfers or releases a tracked binder of `xs`: no
    `inc`/`dec`/`del`, no escaping `let` value (`baLetValueEscapes`), no `oset`, `return` or `jmp`
    argument. Lean's RC pass inserts an `inc` whenever a borrowed value is consumed, so a borrowed
    parameter with none of these uses is only ever passed to borrowed callee slots
    (`ByteArray.size`/`get`, `@&` callees). Total by `fuel`; running out of fuel rejects. -/
def baBorrowOnly (baFn : Lean.Name → Bool) : Nat → Lean.FVarIdSet → Lean.Compiler.LCNF.Code .impure → Bool
  | 0, _, _ => false
  | fuel + 1, xs, c =>
    match c with
    | .let decl k => !baLetValueEscapes xs decl.value && baBorrowOnly baFn fuel (baTrackLet baFn xs decl) k
    | .jp decl k => baBorrowOnly baFn fuel xs decl.value && baBorrowOnly baFn fuel xs k
    | .fun decl k _ => baBorrowOnly baFn fuel xs decl.value && baBorrowOnly baFn fuel xs k
    | .cases cs => cs.alts.all fun alt => baBorrowOnly baFn fuel xs alt.getCode
    | .inc x _ _ _ k _ | .dec x _ _ _ _ k _ | .del x k _ => !xs.contains x && baBorrowOnly baFn fuel xs k
    | .oset _ _ y k _ => !baArgHits xs #[y] && baBorrowOnly baFn fuel xs k
    | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => baBorrowOnly baFn fuel xs k
    | .return x => !xs.contains x
    | .jmp _ args => !baArgHits xs args
    | .unreach _ => true

/-- H3.2-BA-SIG (Slice 27): ground types whose values can never be or contain a `ByteArray`. -/
def baGroundTypeNames : List Lean.Name :=
  [``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Float, ``Float32, ``Char, ``Unit,
   ``PUnit, ``Nat, ``Int, ``String]

/-- H3.2-BA-SIG (Slice 27): the field domains of a constructor type whose parameters are already
    instantiated, each later field instantiated with `lcErased` (so a field depending on an earlier
    type field fails closed). A constructor type with fewer binders than fields yields `lcErased`. -/
def baCtorFieldDoms : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | k + 1, e =>
    match e.consumeMData with
    | .forallE _ dom body _ => dom :: baCtorFieldDoms k (body.instantiate1 (Lean.mkConst ``lcErased))
    | _ => [Lean.mkConst ``lcErased]

/-- H3.2-BA-SIG (Slice 27): fail-closed check that a value of type `e` may be or contain a
    `ByteArray`. It is `false` only on positive evidence: a proposition or a type (erased), a ground
    type of `baGroundTypeNames`, `Void σ`, or an inductive (applied to at least its parameters)
    every constructor field of which, after instantiating the parameters with the actual arguments,
    is again `false` (an inductive application already on `visited` is assumed `false`, which
    covers recursive types such as `List Nat`); a definition (`abbrev Bytes := ByteArray`) is
    unfolded. It is `true` on `ByteArray`, `lcErased`, `lcAny`, a bound or free variable, a function
    type (a closure may capture it), an opaque, `axiomInfo` or missing constant, any other
    expression and fuel exhaustion. -/
def exprMayContainBa (env : Lean.Environment) : Nat → List Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => true
  | fuel + 1, visited, e0 =>
    let e := e0.consumeMData.headBeta
    match e.getAppFn with
    | .sort _ => false
    | .const n us =>
      if n == ``ByteArray || n == ``lcErased || n == ``lcAny then true
      else if baGroundTypeNames.contains n || n == ``Void || exprCodomainIsProp (some env) e then false
      else
        let args := e.getAppArgs
        match env.find? n with
        | some (.inductInfo iv) =>
          if visited.contains e then false
          else if args.size < iv.numParams then true
          else iv.ctors.any fun c =>
            match env.find? c with
            | some (.ctorInfo cv) =>
              let cty := instantiateInductExprParams (args.toList.take cv.numParams) cv.numParams
                (cv.type.instantiateLevelParams cv.levelParams us)
              (baCtorFieldDoms cv.numFields cty).any fun d =>
                !(d.consumeMData.headBeta.getForallBody.isSort) &&
                  exprMayContainBa env fuel (e :: visited) d
            | _ => true
        | some (.defnInfo dv) =>
          if dv.levelParams.length == us.length then
            exprMayContainBa env fuel visited
              ((dv.value.instantiateLevelParams dv.levelParams us).beta args)
          else true
        | _ => true
    | _ => true

/-- H3.2-BA-SIG (Slice 27): fuel of `exprMayContainBa` for callee return types. -/
def baTypeFuel : Nat := 32

/-- H3.2-BA-SIG (Slice 27): a callee's result may be or contain a `ByteArray`, given its return
    type (`none` when it could not be read): fail closed on a missing type. -/
def calleeRetMayContainBa (env : Lean.Environment) : Option Lean.Expr → Bool
  | none => true
  | some ret => exprMayContainBa env baTypeFuel [] ret

/-- H3.2-BA-SIG (Slice 27): whether a callee's result may be or contain a `ByteArray`, from its
    mono-phase type (peeling its own parameters), or, without a mono declaration, from its kernel
    type peeled by its impure arity. Fail closed (`true`) when neither is available, when the type
    has fewer arrows than parameters, and on every `exprMayContainBa` uncertainty (a polymorphic
    `lcAny` result such as `borrowId._redArg`, an `Option ByteArray`, an alias of `ByteArray`). -/
def calleeMayReturnBaM (fn : Lean.Name) : Lean.CoreM Bool := do
  let env ← Lean.getEnv
  match ← Lean.Compiler.LCNF.getMonoDecl? fn with
  | some md => return calleeRetMayContainBa env (peelForallN md.params.size md.type)
  | none =>
    match env.find? fn, ← Lean.Compiler.LCNF.getImpureSignature? fn with
    | some ci, some sig => return calleeRetMayContainBa env (peelForallN sig.params.size ci.type)
    | _, _ => return true

/-- H3.2-BA-SIG (Slice 27): run `baBorrowOnly` on `c` (fuel `codeAstFuel c + 1`) when a Stage 1D
    `ByteArray` parameter is tracked. -/
def checkBaBorrowOnlyM (declName : Lean.Name) (xs : Lean.FVarIdSet)
    (c : Lean.Compiler.LCNF.Code .impure) : Lean.CoreM Unit := do
  if xs.isEmpty then return
  let mut baFns : List Lean.Name := []
  for fn in (collectCodeCtorAndCalleeNames [] [] c).2 do
    if ← calleeMayReturnBaM fn then baFns := fn :: baFns
  if !baBorrowOnly (fun fn => baFns.contains fn) (codeAstFuel c + 1) xs c then
    Lean.throwError (s!"[lean-native] Unsupported owned or escaping Stage 1D `ByteArray` in `{declName}` " ++
      "(only a borrowed `@&` parameter passed to borrowed slots is admitted)")

/-- H3.1 Slice 5: a parameter of single-constructor type is seeded into `knownFVarCtors` only when
    the type is a Stage 1D heap record and Lean does not unbox it (`trivial`: `hasTrivialStructure?`
    or `hasTrivialImpureStructure?` is `some`, or the check failed). -/
def recordParamSeedable (isHeapRecord trivial : Bool) : Bool :=
  isHeapRecord && !trivial

/-- H3.1 Slice 5: `(p, C)` for each parameter whose mono-phase type is a Stage 1D record (a
    single-constructor heap ADT `T` with constructor `C`, which Lean does not unbox:
    `hasTrivialStructure? T` and `hasTrivialImpureStructure? T` are `none`), so `.sproj`/`.uproj`
    on the parameter resolves its layout without an enclosing `cases`. -/
def collectRecordParamCtorsM (decl : Lean.Compiler.LCNF.Decl .impure) (arch : TargetArch) :
    Lean.CoreM (List (Lean.FVarId × Lean.Name)) := do
  let env ← getEnv
  let some md ← Lean.Compiler.LCNF.getMonoDecl? decl.name | return []
  if md.params.size != decl.params.size then return []
  let mut out : List (Lean.FVarId × Lean.Name) := []
  for (p, mp) in decl.params.toList.zip md.params.toList do
    let some typeName := mp.type.getAppFn.constName? | continue
    let some (.inductInfo ival) := env.find? typeName | continue
    let [ctorName] := ival.ctors | continue
    let trivial ← try
        let mono ← Lean.Compiler.LCNF.hasTrivialStructure? typeName
        let imp ← Lean.Compiler.LCNF.hasTrivialImpureStructure? typeName
        pure (mono.isSome || imp.isSome)
      catch _ => pure true
    if recordParamSeedable (isSupportedStage1DHeapAdtExpr env arch mp.type) trivial then
      out := out ++ [(p.fvarId, ctorName)]
  return out

/-- H3.2-SIG-C12 (Slice 34): `some ctorName` iff `ty` (after fuel-bounded unfolding of `defnInfo`
    abbreviations) is a safe, non-builtin, non-trivial single-constructor inductive whose layout
    spec (`getRcCtorLayoutSpecM`) has at least one real heap slot (object, usize, or scalar — never
    a zero-field `lean_box(0)`). Multi-ctor inductives always return `none`. -/
def singleCtorBoxedCtorM (ty : Lean.Expr) : Lean.CoreM (Option Lean.Name) := do
  let env ← getEnv
  let ty' := unfoldMonoType env 4 ty
  let some typeName := ty'.getAppFn.constName? | return none
  let some (.inductInfo ival) := env.find? typeName | return none
  let [ctorName] := ival.ctors | return none
  if ival.isUnsafe || Lean.Compiler.LCNF.isRuntimeBuiltinType typeName then return none
  let trivial ← try
      let mono ← Lean.Compiler.LCNF.hasTrivialStructure? typeName
      let imp ← Lean.Compiler.LCNF.hasTrivialImpureStructure? typeName
      pure (mono.isSome || imp.isSome)
    catch _ => pure true
  if trivial then return none
  let some spec ← (try some <$> getRcCtorLayoutSpecM ctorName catch _ => pure none) | return none
  if singleCtorBoxedAdmit ival.isUnsafe ival.ctors.length
      (Lean.Compiler.LCNF.isRuntimeBuiltinType typeName) trivial
      spec.objSlots spec.usizeSlots spec.scalarSlots.length then
    return some ctorName
  else
    return none

/-- H3.2-SIG-C12 (Slice 34, Rule B): forward propagation of mono types and single-ctor seeds
    across `Code .impure`. `scopeKnown` tracks branch-local ctor facts (including `cases` alt
    scrutinees, which NEVER escape into `outKnown`); `outKnown` collects SSA-unique `let` / param
    seeds and erases any variable touched by `setTag`. -/
partial def propagateSingleCtorCodeM (env : Lean.Environment)
    (scopeMono : Std.HashMap Lean.FVarId Lean.Expr)
    (scopeKnown : Std.HashMap Lean.FVarId Lean.Name)
    (outKnown : Std.HashMap Lean.FVarId Lean.Name)
    (code : Lean.Compiler.LCNF.Code .impure) :
    Lean.CoreM (Std.HashMap Lean.FVarId Lean.Expr × Std.HashMap Lean.FVarId Lean.Name) := do
  match code with
  | .let decl k =>
    let mut sm := scopeMono
    let mut sk := scopeKnown
    let mut ok := outKnown
    match decl.value with
    | .ctor info _ _ | .reuse _ info _ _ _ =>
      sk := sk.insert decl.fvarId info.name
      ok := ok.insert decl.fvarId info.name
      if let some (.ctorInfo cval) := env.find? info.name then
        if cval.numParams == 0 && cval.levelParams.isEmpty then
          sm := sm.insert decl.fvarId (.const cval.induct [])
    | .fvar y args =>
      if args.isEmpty then
        if let some ty := sm[y]? then sm := sm.insert decl.fvarId ty
        if let some cn := sk[y]? then
          sk := sk.insert decl.fvarId cn
          ok := ok.insert decl.fvarId cn
    | .oproj i x _ =>
      if let some ctorName := sk[x]? then
        -- Slice 35 Part 3: propagate `.oproj` field mono types ONLY from a known closed mono
        -- type of the scrutinee (never from the generic ctor type).
        if let some xTy := sm[x]? then
          if !xTy.hasLooseBVars then
            if let some lay ← (try some <$> Lean.Compiler.LCNF.getCtorLayout ctorName catch _ => pure none) then
              if let some fieldPos := layoutOprojFieldIndex? lay.fieldInfo i then
                if let some fieldTy := ctorFieldTypeAt? env xTy ctorName fieldPos then
                  if !fieldTy.hasLooseBVars then
                    sm := sm.insert decl.fvarId fieldTy
                    if isImpureClosureObjType decl.type then
                      if let some fc ← singleCtorBoxedCtorM fieldTy then
                        sk := sk.insert decl.fvarId fc
                        ok := ok.insert decl.fvarId fc
    | .fap fn args _ =>
      -- Strictly saturated calls only (never partial applications).
      if let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn then
        if args.size == sig.params.size then
          let mut resolvedTy? : Option Lean.Expr := none
          if let some arrIdx := arrayReadArgIndex? fn then
            if let some (.fvar arrFv) := args[arrIdx]? then
              if let some arrTy := sm[arrFv]? then
                let arrTy' := unfoldMonoType env 4 arrTy
                if arrTy'.isAppOfArity ``Array 1 then
                  let elemTy := arrTy'.appArg!.consumeMData.headBeta
                  if !elemTy.hasLooseBVars then
                    resolvedTy? := some elemTy
          if resolvedTy?.isNone then
            if let some arrIdx := arrayPreserveArgIndex? fn then
              if let some (.fvar arrFv) := args[arrIdx]? then
                if let some arrTy := sm[arrFv]? then
                  let arrTy' := unfoldMonoType env 4 arrTy
                  if arrTy'.isAppOfArity ``Array 1 && !arrTy'.hasLooseBVars then
                    resolvedTy? := some arrTy'
          if resolvedTy?.isNone then
            if let some md ← Lean.Compiler.LCNF.getMonoDecl? fn then
              if args.size == md.params.size then
                if let some rawRet := peelForallN md.params.size md.type then
                  let retTy := rawRet.consumeMData.headBeta
                  if !retTy.hasLooseBVars then
                    resolvedTy? := some retTy
                  else if isImpureClosureObjType decl.type then
                    -- Slice 35 Part 3: loose-bvar saturated `.fap` return seeds ONLY the single-ctor
                    -- name when `singleCtorBoxedCtorM` accepts the head inductive — NEVER insert a
                    -- loose-bvar type into `sm`!
                    if let some rc ← singleCtorBoxedCtorM retTy then
                      sk := sk.insert decl.fvarId rc
                      ok := ok.insert decl.fvarId rc
          if let some rTy := resolvedTy? then
            if !rTy.hasLooseBVars then
              sm := sm.insert decl.fvarId rTy
              if isImpureClosureObjType decl.type then
                if let some rc ← singleCtorBoxedCtorM rTy then
                  sk := sk.insert decl.fvarId rc
                  ok := ok.insert decl.fvarId rc
    | _ => pure ()
    propagateSingleCtorCodeM env sm sk ok k
  | .jp decl k =>
    let (sm1, ok1) ← propagateSingleCtorCodeM env scopeMono scopeKnown outKnown decl.value
    let (sm2, ok2) ← propagateSingleCtorCodeM env scopeMono scopeKnown ok1 k
    return (sm1.fold (fun m f t => if sm2.contains f || !scopeMono.contains f then m.insert f t else m) sm2, ok2)
  | .cases cs =>
    let mut smAcc := scopeMono
    let mut okAcc := outKnown
    for alt in cs.alts do
      match alt with
      | .ctorAlt info code _ =>
        -- Slice 35 Part 3: keep scrutinee ctor facts strictly branch-local (`skAlt` only) and
        -- never fabricate a generic mono type when `cs.discr` is absent from `scopeMono`.
        let skAlt := scopeKnown.insert cs.discr info.name
        let (sm1, ok1) ← propagateSingleCtorCodeM env scopeMono skAlt okAcc code
        smAcc := sm1.fold (fun m f t => if f == cs.discr && !scopeMono.contains cs.discr then m else m.insert f t) smAcc
        okAcc := ok1
      | _ =>
        let (sm1, ok1) ← propagateSingleCtorCodeM env scopeMono scopeKnown okAcc alt.getCode
        smAcc := sm1.fold (fun m f t => m.insert f t) smAcc
        okAcc := ok1
    return (smAcc, okAcc)
  | .setTag x _ k _ =>
    propagateSingleCtorCodeM env (scopeMono.erase x) (scopeKnown.erase x) (outKnown.erase x) k
  | .fun _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ =>
    propagateSingleCtorCodeM env scopeMono scopeKnown outKnown k
  | .jmp .. | .return _ | .unreach _ => return (scopeMono, outKnown)

/-- H3.2-SIG-C12 (Slice 34, Rules A+B+C): seed `knownFVarCtors` for Stage 1D declarations.
    Rule A seeds parameters from `singleCtorBoxedCtorM` ONLY when mono param `FVarId`s line up
    with impure param `FVarId`s; Rule B propagates mono types and single-ctor seeds across
    `.fvar y #[]`, layout-indexed `.oproj`, and saturated `.fap`; Rule C feeds the seed into
    `collectFVarCtors` so unanimous-`jmp` join-point params inherit seeded ctors (with one
    refinement pass for `.oproj` inside resolved join points). -/
def collectKnownFVarCtorsM (decl : Lean.Compiler.LCNF.Decl .impure)
    (code : Lean.Compiler.LCNF.Code .impure) (isStage1DHeap : Bool) :
    Lean.CoreM (Std.HashMap Lean.FVarId Lean.Name) := do
  if !isStage1DHeap then
    return collectFVarCtors code
  let env ← getEnv
  let mut monoTypes : Std.HashMap Lean.FVarId Lean.Expr := {}
  let mut seed : Std.HashMap Lean.FVarId Lean.Name := {}
  if let some md ← Lean.Compiler.LCNF.getMonoDecl? decl.name then
    if md.params.size == decl.params.size &&
        (decl.params.toList.zip md.params.toList).all (fun (p, mp) => p.fvarId == mp.fvarId) then
      for (p, mp) in decl.params.toList.zip md.params.toList do
        if !mp.type.hasLooseBVars then
          monoTypes := monoTypes.insert p.fvarId mp.type
        if isImpureClosureObjType p.type then
          if let some ctorName ← singleCtorBoxedCtorM mp.type then
            seed := seed.insert p.fvarId ctorName
  let (mono1, seed1) ← propagateSingleCtorCodeM env monoTypes seed seed code
  let known1 := collectFVarCtors code seed1
  if known1.size > seed1.size then
    let (_, seed2) ← propagateSingleCtorCodeM env mono1 known1 known1 code
    return collectFVarCtors code seed2
  else
    return known1

/-- H3.2-X 10a: metadata of a module-private library copy. Its symbol is `libSymbol` (never the
    stock `l_<c>`), and it is never a simple ground (persistent, statically initialised) value: a
    copied closed term is recomputed by its copy at each use. -/
def libCopyMetadata (m : LCNFDeclMetadata) : LCNFDeclMetadata :=
  { m with mangledSymbol := LeanNative.Runtime.libSymbol m.declName, isSimpleGround := false }

/-- Delegate `Decl .impure` lowering to `RealLCNFBridge.lowerRealLCNFDeclWithState`, whose declaration is
    `lowerRealLCNFDecl`'s (`lowerRealLCNFDeclWithState_fst`, backed by `lowerRealLCNFDecl_sound`). -/
def ingestImpureDeclViaReal (decl : Lean.Compiler.LCNF.Decl .impure)
    (localDeclNames : Array Lean.Name := #[]) (arch : TargetArch := .x86_64)
    (allowRcAdt : Bool := false) (allowClosures : Bool := false)
    (libDeclNames : Array Lean.Name := #[]) (libCopy : Bool := false)
    (papLocalBase : Nat := localDeclNames.size)
    (papLibNames? : Option (Array Lean.Name) := none) : Lean.CoreM LNIRDecl := do
  let env ← getEnv
  if ← declUsesSignedScalarLocally decl then
    Lean.throwError s!"[lean-native] Unsupported signed integer type (`Int*` / `ISize`) in `{decl.name}`"
  let metaInfo0 := getLCNFDeclMetadata env decl.name
  let metaInfo := if libCopy then libCopyMetadata metaInfo0 else metaInfo0
  if libCopy && !LeanNative.Runtime.libCalleeAdmit metaInfo.initReason then
    Lean.throwError (s!"[lean-native] Library callee `{decl.name}` is not compiled from its Lean body " ++
      s!"({metaInfo.initReason.tag})")
  if metaInfo.isExtern then
    Lean.throwError s!"[lean-native] Unsupported `@[extern]` declaration `{decl.name}` in Stage 1B"
  if metaInfo.hasForeignImpl then
    Lean.throwError s!"[lean-native] Unsupported declaration `{decl.name}` with a foreign implementation ({metaInfo.initReason.tag}) in Stage 1B"
  let isExported := !libCopy && (Lean.getExportNameFor? env decl.name).isSome
  -- H3.2-S1: boxed-pointer signature slots come with Stage 1D heap lowering: they are only
  -- consulted for a non-exported declaration under `allowRcAdt` that qualifies as Stage 1D.
  let isStage1DHeap ← if allowRcAdt && !isExported then
      declQualifiesForStage1DHeapM decl arch (allowClosures && allowRcAdt) (allowBoxed := true) (ignoreExport := libCopy)
    else pure false
  let closuresOn := allowClosures && isStage1DHeap
  checkEnvConstSignatureM env decl.name arch isExported isStage1DHeap closuresOn (allowBoxed := true)
  let initSt : BridgeState := {
    mangledSymbol := metaInfo.mangledSymbol, isSimpleGround := metaInfo.isSimpleGround,
    selfDeclName := decl.name, localDeclNames := if libCopy then #[] else localDeclNames,
    papLocalBase := if libCopy then papLocalBase else localDeclNames.size,
    papLibNames? := papLibNames?,
    libDeclNames := libDeclNames, arch := arch,
    allowStage1DHeap := isStage1DHeap, allowClosures := closuresOn }
  let action : BridgeM LNIRDecl := do
    let envParamTys ← collectDeclExplicitParamTypesM env decl.name
    let mut paramTypeMap : List (Lean.FVarId × LNIRType) := []
    let mut paramTypesList : List LNIRType := []
    let mut paramIds : List VarId := []
    let mut embeddedExportSliceFVars : Lean.FVarIdSet := {}
    let mut normParams : Array (Lean.Compiler.LCNF.Param .impure) := #[]
    let mut pIdx : Nat := 0
    for p in decl.params do
      let rawPTy ← lowerBridgeType p.type
      let pTy := recoverParamType isStage1DHeap rawPTy envParamTys[pIdx]? arch.isFreestandingEmbedded
      let forceEmbeddedBorrow := isSupportedSliceType pTy && isExported && arch.isFreestandingEmbedded
      if isSupportedSliceType pTy && !p.borrow && !forceEmbeddedBorrow then
        Lean.throwError s!"[lean-native] Non-borrowed slice parameter `{p.binderName}` in `{decl.name}` requires borrow (@&)"
      if forceEmbeddedBorrow then
        embeddedExportSliceFVars := embeddedExportSliceFVars.insert p.fvarId
      normParams := normParams.push (if forceEmbeddedBorrow then { p with borrow := true } else p)
      checkBridgeType s!"parameter `{p.binderName}` of `{decl.name}`" p.type pTy true (!isExported || arch.isFreestandingEmbedded)
      let vid ← internFVar p.fvarId pTy true
      paramTypeMap := paramTypeMap ++ [(p.fvarId, pTy)]
      paramTypesList := paramTypesList ++ [pTy]
      paramIds := paramIds ++ [vid]
      pIdx := pIdx + 1
    let retTy ← lowerBridgeType decl.type
    checkBridgeType s!"return type of `{decl.name}`" decl.type retTy true
    match decl.value with
    | .extern _ =>
      Lean.throwError s!"[lean-native] Unsupported `@[extern]` declaration `{decl.name}` in Stage 1B"
    | .code rawC0 =>
      -- H3.2-P1: fuse admitted `ptrAddrUnsafe`/`USize.decEq` triples (trusted pre-pass).
      -- H3.2-PANIC-DEFAULTS: fuse `panicCore` calls on a `cidx = 0` nullary default (trusted pre-pass).
      let rawC := PanicNullaryFusion.fusePanicNullaryCode {} (PtrEqFusion.fusePtrEqCode rawC0)
      let baSliceFVars : Lean.FVarIdSet := paramTypeMap.foldl (fun acc (fv, ty) =>
        if ty == .sarray .i8 then acc.insert fv else acc) {}
      let rawC1 := if !arch.isWasm && !baSliceFVars.isEmpty then
        normalizeSliceByteArrayIsEmpty baSliceFVars rawC
      else rawC
      let c ← if arch.isFreestandingEmbedded then
        normalizeEmbeddedSliceGetBang {} embeddedExportSliceFVars rawC1
      else pure rawC1
      let decl : Lean.Compiler.LCNF.Decl .impure := { decl with params := normParams, value := .code c }
      if let some intrExpr := tryLowerGfSimdIntrinsic env decl.name paramIds retTy paramTypesList then
        let retVar ← freshBridgeVar retTy
        let lnirParams := (decl.params.toList.zip (paramIds.zip paramTypesList)).map fun (p, (vid, pTy)) =>
          { id := vid, name := p.binderName.toString, ty := pTy, borrow := p.borrow : LNIRParam }
        return {
          name := metaInfo.mangledSymbol, params := lnirParams, retTy := retTy,
          body := .letBind retVar retTy intrExpr (.ret retVar), assurance := .tested,
          isGpuCand := lnirParams.all (fun p => p.ty.isGpuCompatible) && retTy.isGpuCompatible }
      -- H3.1: direct self-recursion lowers to an `LNIR` `.call` of the declaration's own symbol
      -- (`selfDeclName` is a `localCallees` entry); `H1.recRefinement` covers self cycles exactly
      -- like mutual ones, since `ModuleCallees` only requires the callee be a module symbol.
      checkImpureLetTypesM c
      checkPanicDefaultsM {} c
      let expanded := jpExpandedSize {} c
      if expanded > jpExpansionBudget then
        Lean.throwError s!"[lean-native] Unsupported join-point expansion in `{decl.name}`: inlining every jump yields {expanded} LCNF nodes (budget {jpExpansionBudget})"
      let knownCtors ← collectKnownFVarCtorsM decl c isStage1DHeap
      let typeExprs := decl.type :: (decl.params.toList.map (·.type) ++ collectCodeTypeExprs [] c)
      let (ctors, callees) := collectCodeCtorAndCalleeNames [] [] c
      let ctx ← buildRealBridgeCtxM typeExprs (ctors ++ knownCtors.toList.map Prod.snd)
        callees paramTypeMap knownCtors.toList
      checkLocalCalleeBaClassificationM env decl.name arch allowRcAdt allowClosures isStage1DHeap
        ctx.localCallees libDeclNames paramTypeMap c
      let fuel := codeAstFuel c + decl.params.size + 64
      -- One lowering: `lowerRealLCNFDeclWithState_fst` makes `d` exactly `lowerRealLCNFDecl`'s result.
      match RealLCNFBridge.lowerRealLCNFDeclWithState fuel ctx decl metaInfo.mangledSymbol with
      | .ok (d, rstEnd) =>
        let (nextAfter, endVarTypes) := (rstEnd.nextVarId, rstEnd.varTypes)
        modify fun s => {
          s with
          varTypes := endVarTypes.foldl (fun m v t => m.insert v t) s.varTypes
          nextVarId := max s.nextVarId (nextAfter + 4) }
        let compressedCand ← compressScalarCode d.body
        let candRetTy := match inferReturnedType compressedCand with | some (.tuple fs) => .tuple fs | _ => d.retTy
        let baseRetTy := match inferReturnedType d.body with | some (.tuple fs) => .tuple fs | _ => d.retTy
        let baseDecl : LNIRDecl := { d with retTy := baseRetTy }
        let candDecl : LNIRDecl := { d with body := compressedCand, retTy := candRetTy }
        let useCompressed :=
          compressedCand != d.body && (LeanNative.Proofs.validateTranslationDecl baseDecl candDecl 64).passed
        let finalBody := if useCompressed then compressedCand else d.body
        let effRetTy := if useCompressed then candRetTy else baseRetTy
        let effAssurance :=
          if useCompressed then AssuranceLevel.combine d.assurance .translationValidated else d.assurance
        let dOut : LNIRDecl := { d with
          body := finalBody
          retTy := effRetTy
          assurance := effAssurance
          isGpuCand := d.params.all (fun p => p.ty.isGpuCompatible) && effRetTy.isGpuCompatible }
        attachBaseDeclFactsM decl.name dOut
      | .error msg => Lean.throwError msg
  Prod.fst <$> action.run initSt

end LeanNative.IR
