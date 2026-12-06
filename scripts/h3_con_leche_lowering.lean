import Lean
import Lean.Compiler.LCNF
import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.IR.BridgeHelpers.MutualScc

/-!
H3.4 real-lowering driver for the pinned con-leche `exe_closure`
(invoked by `scripts/h3_con_leche_lowering.py`; not part of the Lake build).

Arguments: `<con-leche oleans dir> <skip file> <module>...`.

Every non-auxiliary impure LCNF declaration of the named modules is passed to
`LeanNative.IR.ingestLCNFImpureDecl` (the same entry, local-callee table and
`allowRcAdt := true` as `scripts/lcnf_coverage.py`). The group is the whole
module list, so a call to another con-leche declaration is a local call.

stdout, one line per declaration:
  `D\t<module>\t<name>\t<status>\t<reason>\t<calls_self>\t<local_callees_csv>\t<uses_trusted_prepass>\t<shim_families_csv>` with status
  `proved` | `proved_nat` | `proved_arr` | `proved_closure` | `proved_str` | `proved_lib` | `lowered_unproved` |
  `rejected` | `mutual_cycle` | `skipped`.
Provenance columns (aligned with `#608` strict `fully_proved` accounting):
  - `calls_self`: `true` iff `d.name` appears in its own body (`collectLocalCalleesInto` before self-filtering).
  - `local_callees_csv`: sorted comma-separated non-self in-closure callees (including `pap F._boxed` aliases).
  - `uses_trusted_prepass`: `true` iff `PtrEqFusion`, `PanicNullaryFusion`, or `JpOutline` rewrote/outlined `d`.
  - `shim_families_csv`: sorted comma-separated runtime shim families (`arr`, `ba`, `closure`, `int`, `lib`, `nat`, `str`).
`proved_nat` = no local callee, but admitted `Nat` operation/conversion calls: covered by
`lowerRealLCNFDecl_sound_nat` (the `Nat` reference/shim tables), not by `lowerRealLCNFDecl_sound`.
`proved_arr` = no local callee, but admitted `Array` operation or `ByteArray` read (H3.2-BA) calls
(and possibly `Nat` ones): covered by `lowerRealLCNFDecl_sound_nat_arr` (the `Nat` + `Array` tables),
or `lowerRealLCNFDecl_sound_nat_arr_ba` when a `ByteArray` read is called.
`proved_closure` = no local callee, but closure applications (`lean_apply_n`), possibly with `Nat`
and `Array` calls: covered by `lowerRealLCNFDecl_sound_nat_arr_closure`. A `pap` of a local
declaration names a local callee, so it stays `lowered_unproved`. Since H3.2-C1b, `pap F._boxed`
of a local `F` names `F` (the closure reuses `F`'s `funId`, its code is the `F___boxed` wrapper);
a closure is not a call, so the `mutual_cycle` graph keeps the call edges only.
`proved_str` = no local callee, but admitted `String` (H3.2-X 10a′) or `mixHash` (10b) calls, possibly
with the families above: covered by `lowerRealLCNFDecl_sound_rt_all` (every runtime shim table); with an
H3.2-REPR-NAME shim call, by `lowerRealLCNFDecl_sound_rt_rn` (every table plus REPR-NAME); with an
H3.2-CONV-BA-EMPTY shim call, by `lowerRealLCNFDecl_sound_rt_cb` (every table plus CONV-BA-EMPTY); with an
H3.2-PANIC `panicCore` call, by `lowerRealLCNFDecl_sound_rt_panic` (every table plus PANIC); with an
H3.2-EXPRDATA shim call, by `lowerRealLCNFDecl_sound_rt_exprdata` (every table plus EXPRDATA). A
`ByteArray` read next to a closure application is also `proved_str`: covered by
`lowerRealLCNFDecl_sound_rt_ba` (every runtime shim table, `ptrEq` and `ByteArray`).
`proved_lib` = no local callee, but calls copied library constants (H3.2-X 10a: `leanBody` closure
under private `_lean_native_lib_*` symbols), possibly with runtime shims: covered by
`lowerRealLCNFDecl_sound_lib_rt` (`lowerRealLCNFDecl_sound_lib_rt_ba` with `ByteArray` reads,
`lowerRealLCNFDecl_sound_lib_rt_rn` with H3.2-REPR-NAME shims, e.g. the `Nat.reprFast` closure,
`lowerRealLCNFDecl_sound_lib_rt_cb` with H3.2-CONV-BA-EMPTY shims, `lowerRealLCNFDecl_sound_lib_rt_panic`
with the H3.2-PANIC shim, `lowerRealLCNFDecl_sound_lib_rt_exprdata` with H3.2-EXPRDATA shims). A library closure that does not fully lower is not copied, so its
caller is rejected (fail-closed).
stderr carries `L\t<module>\t<name>` (flushed) before each lowering so the Python
watchdog can name a declaration whose lowering does not return.
Names listed in the skip file (already recorded, or timed out) are not lowered.
-/

open Lean Lean.Compiler.LCNF LeanNative.IR

/-- Local callees of `c`. With `boxedAlias`, `pap F._boxed` of a local `F` names `F` (H3.2-C1b). -/
partial def collectLocalCalleesInto (localSet : Std.HashSet Name) (acc : Std.HashSet Name)
    (c : Code .impure) (boxedAlias : Bool := false) : Std.HashSet Name :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .pap (.str f "_boxed") _ _ =>
        if boxedAlias && localSet.contains f then acc.insert f
        else if localSet.contains (.str f "_boxed") then acc.insert (.str f "_boxed") else acc
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => if localSet.contains fn then acc.insert fn else acc
      | _ => acc
    collectLocalCalleesInto localSet acc k boxedAlias
  | .fun d k _ | .jp d k =>
    collectLocalCalleesInto localSet (collectLocalCalleesInto localSet acc d.value boxedAlias) k boxedAlias
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectLocalCalleesInto localSet acc k boxedAlias
  | .cases cs => cs.alts.foldl (fun a alt => collectLocalCalleesInto localSet a alt.getCode boxedAlias) acc
  | .jmp _ _ | .return _ | .unreach _ => acc

/-- H3.2-N1: does the body call or partially apply an admitted `Nat` operation/conversion? -/
partial def callsNatRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.natRuntimeCalleeShim? fn).isSome
      | .pap fn _ _ => (LeanNative.Runtime.natRuntimeCalleeShim? (RealLCNFBridge.stripBoxedSuffix fn)).isSome
      | _ => false) || callsNatRuntime k
  | .fun d k _ | .jp d k => callsNatRuntime d.value || callsNatRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsNatRuntime k
  | .cases cs => cs.alts.any (fun alt => callsNatRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-A1: does the body call an admitted `Array` operation (a bridge shim callee)? -/
partial def callsArrRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.arrRuntimeCalleeShim? fn).isSome
      | _ => false) || callsArrRuntime k
  | .fun d k _ | .jp d k => callsArrRuntime d.value || callsArrRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsArrRuntime k
  | .cases cs => cs.alts.any (fun alt => callsArrRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-BA: does the body call an admitted `ByteArray` read (a bridge shim callee)? -/
partial def callsBaRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.baRuntimeCalleeShim? fn).isSome
      | _ => false) || callsBaRuntime k
  | .fun d k _ | .jp d k => callsBaRuntime d.value || callsBaRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsBaRuntime k
  | .cases cs => cs.alts.any (fun alt => callsBaRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-INT: does the body call one of the six admitted `Int` operations (a bridge shim callee)? -/
partial def callsIntRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.intRuntimeCalleeShim? fn).isSome
      | _ => false) || callsIntRuntime k
  | .fun d k _ | .jp d k => callsIntRuntime d.value || callsIntRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsIntRuntime k
  | .cases cs => cs.alts.any (fun alt => callsIntRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-X 10a′/10b, H3.2-P1, H3.2-REPR-NAME, H3.2-PAP-LIB: does the body call (or partially apply,
    stripping `._boxed`) an admitted `String` operation, `mixHash`, fused `ptrEq`, `Int` (in `pap`),
    H3.2-REPR-NAME, H3.2-CONV-BA-EMPTY, H3.2-PANIC (nullary default included), or H3.2-EXPRDATA shim? -/
partial def callsStrRuntime (c : Code .impure) : Bool :=
  let isStrShim (fn : Name) : Bool :=
    (LeanNative.Runtime.strSymOfLCNFName? fn).isSome || (LeanNative.Runtime.mixHashCalleeShim? fn).isSome ||
      (LeanNative.Runtime.ptrEqCalleeShim? fn).isSome ||
      (LeanNative.Runtime.reprNameRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.convBaEmptyRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.panicRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.panicNullaryCalleeShim? fn).isSome ||
      (LeanNative.Runtime.exprDataRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.baStrRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.strExtRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.hostedIoFsRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.waveBRuntimeCalleeShim? fn).isSome
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .const fn _ _ _ => isStrShim fn
      | .pap fn _ _ =>
        let base := RealLCNFBridge.stripBoxedSuffix fn
        isStrShim base || (LeanNative.Runtime.intRuntimeCalleeShim? base).isSome
      | _ => false) || callsStrRuntime k
  | .fun d k _ | .jp d k => callsStrRuntime d.value || callsStrRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsStrRuntime k
  | .cases cs => cs.alts.any (fun alt => callsStrRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-C1a: does the body apply a closure or build a partial application (a closure shim callee)? -/
partial def callsClosureRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fvar _ args => !args.isEmpty
      | .pap _ _ _ => true
      | _ => false) || callsClosureRuntime k
  | .fun d k _ | .jp d k => callsClosureRuntime d.value || callsClosureRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsClosureRuntime k
  | .cases cs => cs.alts.any (fun alt => callsClosureRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- True iff `c` contains a call to a `PtrEqFusion` or `PanicNullaryFusion` synthetic shim. -/
partial def callsTrustedFusionShim (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .const fn _ _ _ =>
        (LeanNative.Runtime.ptrEqCalleeShim? fn).isSome ||
        (LeanNative.Runtime.panicNullaryCalleeShim? fn).isSome
      | .pap fn _ _ =>
        let base := RealLCNFBridge.stripBoxedSuffix fn
        (LeanNative.Runtime.ptrEqCalleeShim? base).isSome ||
        (LeanNative.Runtime.panicNullaryCalleeShim? base).isSome
      | _ => false) || callsTrustedFusionShim k
  | .fun d k _ | .jp d k => callsTrustedFusionShim d.value || callsTrustedFusionShim k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsTrustedFusionShim k
  | .cases cs => cs.alts.any (fun alt => callsTrustedFusionShim alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

def sortStrings (xs : List String) : List String :=
  (xs.toArray.qsort (· < ·)).toList

def csvStrings (xs : List String) : String :=
  ",".intercalate (sortStrings xs)

def declRawCallees (localSet : Std.HashSet Name) (d : Decl .impure) : Std.HashSet Name :=
  match d.value with
  | .code c => collectLocalCalleesInto localSet {} c (boxedAlias := true)
  | _ => {}

def declCallsSelf (localSet : Std.HashSet Name) (d : Decl .impure) : Bool :=
  (declRawCallees localSet d).contains d.name

def declLocalCalleesCsv (localSet : Std.HashSet Name) (d : Decl .impure) : String :=
  let raw := declRawCallees localSet d
  csvStrings ((raw.toList.filter (· != d.name)).map Name.toString)

def declUsesTrustedFusion (d : Decl .impure) : Bool :=
  match d.value with
  | .code c =>
    let cFused := LeanNative.IR.PanicNullaryFusion.fusePanicNullaryCode {}
      (LeanNative.IR.PtrEqFusion.fusePtrEqCode c)
    callsTrustedFusionShim cFused
  | _ => false

def declShimFamilies (d : Decl .impure) (ld? : Option LNIRDecl) (copies : List LNIRDecl) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × List String :=
  let cFused? : Option (Code .impure) := match d.value with
    | .code c =>
      some (LeanNative.IR.PanicNullaryFusion.fusePanicNullaryCode {}
        (LeanNative.IR.PtrEqFusion.fusePtrEqCode c))
    | _ => none
  let usesNat := match d.value with | .code c => callsNatRuntime c | _ => false
  let usesArr := match d.value with | .code c => callsArrRuntime c | _ => false
  let usesBa := match d.value, ld? with
    | .code c, some ld =>
      callsBaRuntime c &&
      (let r := toString (repr ld)
       LeanNative.Runtime.BaSym.all.any fun b => r.contains s!"\"{b.shim}\"")
    | _, _ => false
  let usesInt := match d.value with | .code c => callsIntRuntime c | _ => false
  let usesClosure := match d.value with | .code c => callsClosureRuntime c | _ => false
  let usesStr := match cFused? with | some cf => callsStrRuntime cf | none => false
  let usesLib := copies.any (fun h => !LeanNative.IR.JpOutline.isJpHelperSymbol h.name)
  let fams : List String :=
    (if usesArr then ["arr"] else []) ++
    (if usesBa then ["ba"] else []) ++
    (if usesClosure then ["closure"] else []) ++
    (if usesInt then ["int"] else []) ++
    (if usesLib then ["lib"] else []) ++
    (if usesNat then ["nat"] else []) ++
    (if usesStr then ["str"] else [])
  (usesNat, usesArr, usesBa, usesInt, usesClosure, usesStr, usesLib, fams)

def formatRow (m : Name) (d : Decl .impure) (st reason : String)
    (localSet : Std.HashSet Name) (usesJpOutline : Bool) (fams : List String) : String :=
  let callsSelf := declCallsSelf localSet d
  let calleesCsv := declLocalCalleesCsv localSet d
  let usesPrepass := usesJpOutline || declUsesTrustedFusion d
  s!"D\t{m}\t{d.name}\t{st}\t{reason}\t{callsSelf}\t{calleesCsv}\t{usesPrepass}\t{csvStrings fams}"

partial def declInMutualCycle (declMap : Std.HashMap Name (List Name)) (target : Name) : Bool :=
  let rec reaches (visited : Std.HashSet Name) (frontier : Array Name) : Bool :=
    match frontier.back? with
    | none => false
    | some cur =>
      let rest := frontier.pop
      if cur == target then true
      else if visited.contains cur then reaches visited rest
      else reaches (visited.insert cur) ((declMap.getD cur []).foldl (·.push ·) rest)
  reaches {} (declMap.getD target []).toArray

def runCoreOnEnv (env : Environment) (x : CoreM α) : IO (Except String α) := do
  let ctx : Core.Context := { fileName := "<h3.4>", fileMap := default, maxHeartbeats := 0 }
  let res ← (x.run' ctx { env := env }).toIO'
  match res with
  | .ok v => return .ok v
  | .error e => return .error (← e.toMessageData.toString)

def toImpureDecls (env : Environment) (decls : Array (Decl .pure)) : IO (Array (Decl .impure)) := do
  let res ← runCoreOnEnv env (CompilerM.run (phase := .mono) do
    let decls ← decls.mapM (fun d => d.internalize)
    let mut impDecls : Array (Decl .impure) ← toImpure.run decls
    for p in builtinPassManager.impurePasses do
      if h : p.phase.toPurity = .impure ∧ p.phaseOut.toPurity = .impure then
        let declsCast : Array (Decl p.phase.toPurity) := h.1.symm ▸ impDecls
        let next ← (withPhase .impure (p.run declsCast) : CompilerM _)
        impDecls := h.2 ▸ next
    return impDecls)
  match res with
  | .ok d => return d
  | .error e => throw (IO.userError s!"module toImpure conversion failed: {e}")

def clean (s : String) : String :=
  ((s.splitOn "\n").headD "").replace "\t" " "

unsafe def main (args : List String) : IO Unit := do
  let oleanDir :: skipFile :: modArgs := args
    | throw (IO.userError "usage: <oleans> <skip file> <module>...")
  enableInitializersExecution
  initSearchPath (← findSysroot) [oleanDir]
  let mods := modArgs.toArray.map String.toName
  let mut skip : Std.HashSet String := {}
  for l in (← IO.FS.lines skipFile) do
    if !l.isEmpty then skip := skip.insert l
  let env ← importModules (mods.map (fun m => { module := m })) {} (loadExts := true)
  let err ← IO.getStderr
  let mut group : Array (Name × Decl .impure) := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throw (IO.userError s!"module `{m}` not found in the imported environment")
    for d in (← toImpureDecls env (monoExt.getModuleEntries env idx)) do
      if !isCompilerGeneratedAuxDecl env d.name then group := group.push (m, d)
  let mut localSet : Std.HashSet Name := {}
  for (_, d) in group do localSet := localSet.insert d.name
  let mut callGraph : Std.HashMap Name (List Name) := {}
  let mut calleeMap : Std.HashMap Name (List Name) := {}
  for (_, d) in group do
    if let .code c := d.value then
      callGraph := callGraph.insert d.name ((collectLocalCalleesInto localSet {} c).toList.filter (· != d.name))
      calleeMap := calleeMap.insert d.name
        ((collectLocalCalleesInto localSet {} c (boxedAlias := true)).toList.filter (· != d.name))
  err.putStrLn s!"G\t{group.size}"; err.flush
  let mut handledMutual : Std.HashSet Name := {}
  for (m, d) in group do
    let n := d.name.toString
    if skip.contains n || handledMutual.contains d.name then continue
    if declInMutualCycle callGraph d.name then
      let scc := LeanNative.IR.MutualScc.collectMutualSccEntries callGraph group d.name
      for (_, dm) in scc do
        handledMutual := handledMutual.insert dm.name
      if scc.any (fun (_, dm) => skip.contains dm.name.toString) then
        let msg := "[lean-native] mutual SCC atomic rejection: sibling timed out"
        for (m2, dm) in scc do
          let n2 := dm.name.toString
          if !skip.contains n2 then
            IO.println (formatRow m2 dm "rejected" msg localSet false [])
        (← IO.getStdout).flush
        continue
      match ← runCoreOnEnv env (scc.toList.mapM fun (_, dm) =>
          LeanNative.IR.MutualScc.readSccMemberSpecM dm .x86_64) with
      | .error e =>
        let msg := clean s!"[lean-native] mutual SCC atomic rejection: precheck error: {e}"
        for (m2, dm) in scc do
          IO.println (formatRow m2 dm "rejected" msg localSet false [])
      | .ok specs =>
        match LeanNative.IR.MutualScc.sccAtomicPrecheck specs with
        | .error rej =>
          let msg := clean rej.describe
          for (m2, dm) in scc do
            IO.println (formatRow m2 dm "rejected" msg localSet false [])
        | .ok () =>
          let sccNames := scc.map (·.2.name)
          let mut results : List (Name × Except String Unit) := []
          let mut sccMeta : Std.HashMap Name (Bool × List String) := {}
          for (m2, dm) in scc do
            let n2 := dm.name.toString
            err.putStrLn s!"L\t{m2}\t{n2}"; err.flush
            let callees := LeanNative.IR.MutualScc.buildSccMemberCallees sccNames
              (calleeMap.getD dm.name []).toArray
            match ← runCoreOnEnv env (ingestImpureDeclWithLibM dm callees .x86_64 true true) with
            | .ok (ld, copies) =>
              let usesJp := copies.any (fun h => LeanNative.IR.JpOutline.isJpHelperSymbol h.name)
              let (_, _, _, _, _, _, _, fams) := declShimFamilies dm (some ld) copies
              sccMeta := sccMeta.insert dm.name (usesJp, fams)
              results := results ++ [(dm.name, .ok ())]
            | .error e => results := results ++ [(dm.name, .error (clean e))]
          let outcome := LeanNative.IR.MutualScc.sccAtomicFinalize results
          let st := LeanNative.IR.MutualScc.mutualSccOutcomeStatus outcome
          match outcome with
          | .ok _ =>
            for (m2, dm) in scc do
              let (usesJp, fams) := sccMeta.getD dm.name (false, [])
              IO.println (formatRow m2 dm st "" localSet usesJp fams)
          | .error rej =>
            let msg := clean rej.describe
            for (m2, dm) in scc do
              IO.println (formatRow m2 dm st msg localSet false [])
      (← IO.getStdout).flush
      continue
    err.putStrLn s!"L\t{m}\t{n}"; err.flush
    let callees := (calleeMap.getD d.name []).toArray
    match ← runCoreOnEnv env (ingestImpureDeclWithLibM d callees .x86_64 true true) with
    | .ok (ld, copies) =>
      let (usesNat, usesArr, usesBa, usesInt, usesClosure, usesStr, _, fams) :=
        declShimFamilies d (some ld) copies
      let usesJpOutline := copies.any (fun h => LeanNative.IR.JpOutline.isJpHelperSymbol h.name)
      let st := if !callees.isEmpty || usesJpOutline then "lowered_unproved"
        else if !copies.isEmpty then "proved_lib"
        else if usesStr || (usesBa && usesClosure) then "proved_str"
        else if usesClosure then "proved_closure"
        else if usesArr || usesBa then "proved_arr"
        else if usesNat || usesInt then "proved_nat" else "proved"
      IO.println (formatRow m d st "" localSet usesJpOutline fams)
    | .error e => IO.println (formatRow m d "rejected" (clean e) localSet false [])
    (← IO.getStdout).flush
  err.putStrLn "DONE"; err.flush
