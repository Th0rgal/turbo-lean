/-
  H2-MCP-5 prototype: sticky tactic-state session worker (`turbo-session`).

  JSON-lines protocol on stdin/stdout, one request per line, one reply per line.
  * `open`    {prefix, decl, name}: imports and elaborates the file prefix (cached by text), then
              elaborates `<decl> := by all_goals sorry` once. Node 0 is the goal state at the
              marker `all_goals` (its TacticInfo goals/MetavarContext/env).
  * `step`    {session, node, tactic, timeout_ms}: arm B. Runs one tactic with `evalTactic` from an
              immutable stored node; success stores a new node. Rollback = step from an older node.
  * `replay`  {session, tactics, timeout_ms}: arm A. Re-elaborates
              `<decl> := by <t1> .. <tk> all_goals sorry` from the cached prefix `Command.State`
              and reads the goals from the marker's TacticInfo.
  * `certify` {session, script}: re-elaborates `<decl> := by <script>` from the unmodified prefix
              (file options, default heartbeats, 120 s) and returns the kernel evidence: errors,
              sorry warnings, new `thmInfo`, statement hash vs. the open stub, independent kernel
              replay, `auditNewKernelDecls` (no stub exemption), `collectDeclAxioms`.
  * `close`   {session}; `stats`; `shutdown`.

  Search elaboration in both arms uses the prefix options with `maxHeartbeats 0` and
  `Elab.async false`, and a per-call `IO.CancelToken` deadline. The worker writes no files: no
  olean, CAS or cache writes. Idle TTL and an RSS cap terminate the process.
-/
import Lean.Elab.Frontend
import Lake.Load.Lean.Elab
import Lean.Replay
import TurboLean.ZygoteWorker.KernelAudit

open Lean Elab

namespace TurboLean.SessionWorker

open TurboLean.ZygoteWorker

-- Copied from `TurboLean.ZygoteWorker` (same definitions; see note on `kernelReplayNewDecls`).
def eqConstantInfo (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
  match a, b with
  | .axiomInfo a, .axiomInfo b => a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
    a.value == b.value && a.safety == b.safety && a.all == b.all &&
      (match a.hints, b.hints with
       | .opaque, .opaque | .abbrev, .abbrev => true
       | .regular a, .regular b => a == b
       | _, _ => false)
  | .thmInfo a, .thmInfo b => a.value == b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b =>
    a.value == b.value && a.isUnsafe == b.isUnsafe && a.all == b.all
  | .quotInfo a, .quotInfo b =>
    match a.kind, b.kind with
    | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
    | _, _ => false
  | .inductInfo a, .inductInfo b =>
    a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all &&
    a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
    a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
    a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k &&
    a.isUnsafe == b.isUnsafe && a.rules.length == b.rules.length &&
    (a.rules.zip b.rules).all fun (a, b) => a.ctor == b.ctor && a.nfields == b.nfields && a.rhs == b.rhs
  | _, _ => false

/-- Independent kernel replay (copied from `ZygoteWorker.kernelReplayNewDecls`; importing that module
    would clash with its root `main`). `IO.processCommands` honors source-level options such as
    `set_option debug.skipKernelTC true` (or `set_option … in`), and these options persist in cached
    prefix `Command.State`s. So every declaration added since `beforeEnv` is sent to the kernel again,
    starting from `beforeEnv`'s kernel environment with checking forced on and ignoring all elaboration
    options (`Lean.Environment.replay` replays against `toKernelEnv` via `addDeclCore` directly). Inductive types are re-added
    and their constructors and recursors must match the regenerated ones exactly. The replay skips
    non-safe declarations (`auditNewKernelDecls` rejects them) and `partial` ones (the kernel never
    lets a safe declaration refer to them). Changing a constant that existed before the request also
    fails the check. Returns the errors; an empty list means the replay succeeded. -/
def kernelReplayNewDecls (beforeEnv afterEnv : Environment) : IO (List String) := do
  let beforeMap := beforeEnv.constants.map₂
  let afterMap := afterEnv.constants.map₂
  let mut errs : List String := []
  for (name, oldInfo) in beforeMap.toList do
    match afterMap.find? name with
    | some newInfo =>
      if !eqConstantInfo newInfo oldInfo then
        errs := errs ++ [s!"[TurboLean.KernelReplay] declaration `{name}` from the checked prefix was replaced"]
    | none =>
      errs := errs ++ [s!"[TurboLean.KernelReplay] declaration `{name}` from the checked prefix is missing"]
  let newConsts : Std.HashMap Name ConstantInfo := afterMap.foldl (fun acc name cinfo =>
    if beforeMap.contains name then acc else acc.insert name cinfo) {}
  for (name, _) in newConsts.toList do
    if beforeEnv.contains name then
      errs := errs ++ [s!"[TurboLean.KernelReplay] declaration `{name}` redeclares an imported constant"]
  if !errs.isEmpty || newConsts.isEmpty then
    return errs
  try
    let _ ← Kernel.Environment.replay newConsts beforeEnv.toKernelEnv
    return []
  catch e =>
    return [s!"[TurboLean.KernelReplay] independent kernel re-check failed: {e}"]

def kernelStatementHash (c : ConstantInfo) (localMod? : Option Name := none) : String :=
  let j := TurboLean.StatementHash.statement c (TurboLean.StatementHash.normalizeLocalPrivateName localMod?)
  TurboLean.Blake3.blake3Bytes j.compress.toUTF8

structure Node where
  env   : Environment
  mctx  : MetavarContext
  ngen  : NameGenerator
  goals : List MVarId

/-- One printing context shared by both arms, so equal goals give equal `goals_pp` and fingerprints. -/
structure PrintCtx where
  env           : Environment
  opts          : Options
  currNamespace : Name
  openDecls     : List OpenDecl

structure Session where
  prefixState : Command.State
  printCtx    : PrintCtx
  declCode    : String
  name        : Name
  stubHash    : String
  nodes       : Std.HashMap Nat Node := {}
  nextNode    : Nat := 0

structure WState where
  envs     : Std.HashMap String Environment := {}
  prefixes : Std.HashMap String (Command.State × Nat) := {}
  sessions : Std.HashMap Nat Session := {}
  nextSess : Nat := 1

def maxNodes : Nat := 512

def sorryWord : String := "sor" ++ "ry"

def isSorryWarning (txt : String) : Bool :=
  (txt.splitOn ("declaration uses `" ++ sorryWord ++ "`")).length > 1 ||
  (txt.splitOn ("declaration uses '" ++ sorryWord ++ "'")).length > 1

/-- `(VmRSS, VmHWM)` in KiB from `/proc/self/status`. -/
def readRss : IO (Nat × Nat) := do
  let txt ← try IO.FS.readFile "/proc/self/status" catch _ => pure ""
  let field (key : String) : Nat :=
    match (txt.splitOn "\n").find? (·.startsWith key) with
    | some l => ((l.drop key.length).toString.trimAscii.toString.splitOn " ").head!.toNat?.getD 0
    | none => 0
  return (field "VmRSS:", field "VmHWM:")

def searchOpts (opts : Options) : Options :=
  Elab.async.set (maxHeartbeats.set opts 0) false

/-- Sets `tk` once `ms` milliseconds have passed, unless the returned flag is set first. -/
def armTimer (tk : IO.CancelToken) (ms : Nat) : IO (IO.Ref Bool) := do
  let done ← IO.mkRef false
  let deadline := (← IO.monoMsNow) + ms
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      if ← done.get then break
      if (← IO.monoMsNow) ≥ deadline then
        tk.set
        break
      IO.sleep 5
  return done

/-- Elaborate one command `code` on top of `st` (never mutated), with a deadline. -/
def elabDecl (st : Command.State) (code : String) (timeoutMs : Nat) (opts? : Option Options)
    (infoEnabled : Bool) : IO (Command.State × Bool × Nat) := do
  let st := match opts? with
    | some o => { st with scopes := st.scopes.modifyHead fun sc => { sc with opts := o } }
    | none => st
  let scope := st.scopes.head!
  let fileName := "<h2m5-session>"
  let ictx := Parser.mkInputContext code fileName
  let pmctx : Parser.ParserModuleContext :=
    { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (stx, _, parseMsgs) := Parser.parseCommand ictx pmctx {} {}
  let tk ← IO.CancelToken.new
  let ref ← IO.mkRef ({ st with
    messages := parseMsgs, traceState := {}, snapshotTasks := #[],
    infoState := { enabled := infoEnabled } } : Command.State)
  let ctx : Command.Context := { fileName := fileName, fileMap := ictx.fileMap, cmdPos := 0, snap? := none, cancelTk? := some tk }
  let t0 ← IO.monoMsNow
  let done ← armTimer tk timeoutMs
  let _ ← IO.FS.withIsolatedStreams (isolateStderr := false) (m := IO) do
    let _ ← (EIO.toBaseIO (Command.withLoggingExceptions (Command.elabCommandTopLevel stx) ctx ref) : BaseIO _)
    pure ()
  done.set true
  let t1 ← IO.monoMsNow
  return (← ref.get, ← tk.isSet, t1 - t0)

def errorTexts (msgs : MessageLog) : IO (List String × List String) := do
  let mut errs := []
  let mut sorryWarns := []
  for m in msgs.toList do
    let txt ← m.data.toString
    if m.severity == .error then errs := errs ++ [s!"{m.pos.line}:{m.pos.column}: {txt}"]
    else if m.severity == .warning && isSorryWarning txt then sorryWarns := sorryWarns ++ [txt]
  return (errs, sorryWarns)

/-- Marker `all_goals` TacticInfo with the largest position, with its context. -/
def findMarker (st : Command.State) : Option (ContextInfo × TacticInfo) := Id.run do
  let infoSt := st.infoState.substituteLazy.get
  let mut best : Option (ContextInfo × TacticInfo) := none
  for t in infoSt.trees.toList do
    best := t.foldInfo (init := best) fun ci i acc =>
      match i with
      | .ofTacticInfo ti =>
        if ti.stx.isOfKind ``Lean.Parser.Tactic.allGoals then
          let p := ti.stx.getPos?.getD 0
          match acc with
          | some (_, b) => if (b.stx.getPos?.getD 0) ≤ p then some (ci, ti) else acc
          | none => some (ci, ti)
        else acc
      | _ => acc
  return best

def ppGoals (pc : PrintCtx) (mctx : MetavarContext) (ngen : NameGenerator) (goals : List MVarId) : IO (List String) :=
  ({ env := pc.env, fileMap := default, mctx := mctx, options := pc.opts, currNamespace := pc.currNamespace,
     openDecls := pc.openDecls, ngen := ngen } : ContextInfo).runMetaM {} do
    goals.mapM fun g => return toString (← Meta.ppGoal g)

/-- Constants that the goals (targets and local contexts) mention but `env` lacks. -/
def foreignConsts (env : Environment) (mctx : MetavarContext) (goals : List MVarId) : List Name := Id.run do
  let mut out : List Name := []
  for g in goals do
    if let some d := mctx.findDecl? g then
      let es := d.lctx.foldl (init := [d.type]) fun acc ld => ld.type :: (ld.value?.toList ++ acc)
      for e in es do
        for c in (instantiateMVarsCore mctx e).1.getUsedConstants do
          if !env.contains c && !out.contains c then out := c :: out
  return out

def findNewThm (before after : Environment) (name : Name) : Option ConstantInfo :=
  let beforeMap := before.constants.map₂
  after.constants.map₂.foldl (init := none) fun acc n c =>
    if acc.isSome || beforeMap.contains n then acc
    else if (c matches .thmInfo _) && (n == name || Lean.privateToUserName n == name) then some c
    else acc

def stmtHash (env : Environment) (c : ConstantInfo) : String :=
  kernelStatementHash c (if env.mainModule.isAnonymous then none else some env.mainModule)

def markerCode (decl : String) (tactics : Array String) : String :=
  decl ++ " := by\n" ++ String.join (tactics.toList.map (fun t => "  " ++ t ++ "\n")) ++ "  all_goals " ++ sorryWord ++ "\n"

def goalsJson (pp : List String) : List (String × Json) :=
  [("goal_count", toJson pp.length), ("goals_pp", toJson pp)]

/-- Arm A observation / node 0: elaborate the marker command and read its goals. -/
def observeMarker (prefixSt : Command.State) (decl : String) (tactics : Array String) (timeoutMs : Nat) :
    IO (Except String (ContextInfo × TacticInfo × Command.State) × Bool × Nat) := do
  let opts := searchOpts prefixSt.scopes.head!.opts
  let (st, timedOut, ms) ← elabDecl prefixSt (markerCode decl tactics) timeoutMs (some opts) true
  let (errs, _) ← errorTexts st.messages
  if timedOut then return (.error "timeout", true, ms)
  if !errs.isEmpty then return (.error (errs.head!), false, ms)
  match findMarker st with
  | none => return (.error "marker TacticInfo not found", false, ms)
  | some (ci, ti) => return (.ok (ci, ti, st), false, ms)

/-- Arm B step: one tactic from an immutable node. -/
def runStep (sess : Session) (node : Node) (tacText : String) (timeoutMs : Nat) :
    IO (Except String (Node × List String) × Bool × Nat) := do
  let scope := sess.prefixState.scopes.head!
  let opts := searchOpts scope.opts
  let t0 ← IO.monoMsNow
  match Parser.runParserCategory node.env `tactic tacText "<h2m5-tactic>" with
  | .error e => return (.error s!"parse: {e}", false, (← IO.monoMsNow) - t0)
  | .ok tac =>
    let tk ← IO.CancelToken.new
    let coreCtx : Core.Context := {
      fileName := "<h2m5-tactic>", fileMap := FileMap.ofString tacText, options := opts,
      currNamespace := scope.currNamespace, openDecls := scope.openDecls,
      maxHeartbeats := 0, cancelTk? := some tk }
    let coreSt : Core.State := { env := node.env, ngen := node.ngen }
    let x : TermElabM (List MVarId × MetavarContext) := Term.withoutErrToSorry do
      let (_, s) ← ((Tactic.evalTactic tac *> Tactic.pruneSolvedGoals : Tactic.TacticM Unit)
        { elaborator := .anonymous }).run { goals := node.goals }
      Term.synthesizeSyntheticMVarsNoPostponing
      let gs ← s.goals.filterM fun g => return !(← g.isAssigned)
      return (gs, ← getMCtx)
    let done ← armTimer tk timeoutMs
    let res ← try
        let ((((gs, mctx), _), _), coreS) ←
          ((x.run { declName? := some sess.name }).run Command.mkMetaContext { mctx := node.mctx }).toIO coreCtx coreSt
        pure (Except.ok (gs, mctx, coreS))
      catch e => pure (Except.error (toString e))
    done.set true
    let ms := (← IO.monoMsNow) - t0
    let timedOut ← tk.isSet
    match res with
    | .error e => return (.error (if timedOut then "timeout" else e), timedOut, ms)
    | .ok (gs, mctx, coreS) =>
      let (errs, _) ← errorTexts coreS.messages
      if timedOut then return (.error "timeout", true, ms)
      if !errs.isEmpty then return (.error errs.head!, false, ms)
      let n : Node := { env := coreS.env, mctx := mctx, ngen := coreS.ngen, goals := gs }
      let pp ← ppGoals sess.printCtx mctx coreS.ngen gs
      return (.ok (n, pp), false, ms)

def forbiddenScriptToken (script : Array String) : Option String :=
  let toks := [sorryWord, "ad" ++ "mit", "native" ++ "_decide", "set" ++ "_option", "dbg_", "debug.",
    "#ev" ++ "al", "unsa" ++ "fe", "imple" ++ "mented_by", "ext" ++ "ern"]
  toks.find? fun t => script.any fun s => (s.splitOn t).length > 1

def certify (sess : Session) (script : Array String) : IO Json := do
  let st0 := sess.prefixState
  let code := sess.declCode ++ " := by\n" ++ String.join (script.toList.map (fun t => "  " ++ t ++ "\n"))
  let strict := ((← IO.getEnv "TURBO_LEAN_STRICT_STANDARD_AXIOMS").getD "") == "1"
  let (st, timedOut, ms) ← elabDecl st0 code 120000 none false
  let (errs, sorryWarns) ← errorTexts st.messages
  let thm? := findNewThm st0.env st.env sess.name
  let hash := thm?.map (stmtHash st.env)
  let replayErrs ← kernelReplayNewDecls st0.env st.env
  let (auditFlag, auditErrs, sorryDecls) ← auditNewKernelDecls st0.env st.env (fun _ => false) false
  let axioms := match thm? with
    | some c => collectDeclAxioms st0.env.constants.map₂ st.env c.name
    | none => #[]
  let badAxioms := axioms.filter (!isAllowedStandardAxiom ·)
  let tok := forbiddenScriptToken script
  let pass := strict && !timedOut && errs.isEmpty && sorryWarns.isEmpty && thm?.isSome &&
    hash == some sess.stubHash && replayErrs.isEmpty && auditErrs.isEmpty && sorryDecls.isEmpty &&
    badAxioms.isEmpty && tok.isNone
  return Json.mkObj [
    ("certified", toJson pass), ("certify_ms", toJson ms), ("timed_out", toJson timedOut),
    ("strict_standard_axioms", toJson strict),
    ("errors", toJson errs), ("sorry_warnings", toJson sorryWarns.length),
    ("new_thm", toJson (thm?.map (·.name.toString))),
    ("statement_hash", toJson hash), ("stub_statement_hash", toJson sess.stubHash),
    ("statement_pin_ok", toJson (hash == some sess.stubHash)),
    ("kernel_replay_errors", toJson replayErrs),
    ("audit_flag", toJson auditFlag), ("audit_errors", toJson auditErrs), ("audit_sorry_decls", toJson sorryDecls),
    ("axioms", toJson (axioms.map (·.toString))), ("nonstandard_axiom_count", toJson badAxioms.size),
    ("forbidden_script_token", toJson tok)]

/-- Import (cached by import list) and elaborate the file prefix (cached by text). -/
def loadPrefix (ws : IO.Ref WState) (prefixText : String) : IO (Except String (Command.State × Nat)) := do
  if let some r := (← ws.get).prefixes[prefixText]? then return .ok r
  let t0 ← IO.monoMsNow
  let ictx := Parser.mkInputContext prefixText "<h2m5-prefix>"
  let (header, mps, hmsgs) ← Parser.parseHeader ictx
  let hs : HeaderSyntax := header
  let imports := hs.imports
  let key := ",".intercalate (imports.toList.map (·.module.toString))
  let env ← match (← ws.get).envs[key]? with
    | some e => pure e
    | none =>
      let level : OLeanLevel := if hs.isModule then .exported else .private
      try discard <| Lake.importModulesUsingCache #[{ module := .anonymous }] {} 0 catch _ => pure ()
      let e ← Lean.importModules imports {} 1025 #[] false true level
      ws.modify fun s => { s with envs := s.envs.insert key e }
      pure e
  let opts ← withToolchainSatSolver {}
  let (_, fst) ← IO.FS.withIsolatedStreams (isolateStderr := false)
    (IO.processCommands ictx mps (Command.mkState env hmsgs opts))
  let st := fst.commandState
  let (errs, _) ← errorTexts st.messages
  if !errs.isEmpty then return .error s!"prefix errors: {errs}"
  let st := { st with messages := {}, infoState := { enabled := false } }
  let ms := (← IO.monoMsNow) - t0
  ws.modify fun s => { s with prefixes := s.prefixes.insert prefixText (st, ms) }
  return .ok (st, ms)

def reply (fields : List (String × Json)) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (Json.mkObj fields).compress
  out.flush

def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def getNat (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k

def handle (ws : IO.Ref WState) (j : Json) : IO (List (String × Json)) := do
  let op := (getStr j "op").toOption.getD ""
  match op with
  | "open" =>
    let .ok pre := getStr j "prefix" | return [("error", toJson "missing prefix")]
    let .ok decl := getStr j "decl" | return [("error", toJson "missing decl")]
    let .ok nm := getStr j "name" | return [("error", toJson "missing name")]
    let name := nm.toName
    match ← loadPrefix ws pre with
    | .error e => return [("error", toJson e)]
    | .ok (pst, prefixMs) =>
      let (r, _, openMs) ← observeMarker pst decl #[] 120000
      match r with
      | .error e => return [("error", toJson s!"open: {e}"), ("open_ms", toJson openMs)]
      | .ok (ci, ti, st) =>
        let some stub := findNewThm pst.env st.env name
          | return [("error", toJson s!"open: no new theorem named {name}")]
        let ngen : NameGenerator := { namePrefix := ci.ngen.namePrefix.str "h2m5s", idx := 1 }
        -- Node 0 runs in the PREFIX environment: the marker's saved context environment already
        -- holds the stubbed declaration itself (and its attributes), which must never be visible.
        let foreign := foreignConsts pst.env ti.mctxBefore ti.goalsBefore
        if !foreign.isEmpty then
          return [("error", toJson s!"open: goals mention constants outside the prefix env: {foreign}")]
        let pcOpts := searchOpts pst.scopes.head!.opts
        let pc : PrintCtx := {
          env := pst.env, opts := pcOpts, currNamespace := ci.currNamespace, openDecls := ci.openDecls }
        -- Drop the recursive auxDecl `name` from the goal contexts: arm A can never use it (the
        -- replayed declaration fails its termination check), so arm B must not either.
        let ci0 : ContextInfo := {
          env := pst.env, fileMap := default, mctx := ti.mctxBefore, options := pc.opts,
          currNamespace := pc.currNamespace, openDecls := pc.openDecls, ngen := ci.ngen }
        let (goals0, mctx0) ← ci0.runMetaM {} do
          let gs ← ti.goalsBefore.mapM fun g => do
            let aux := (← g.getDecl).lctx.foldl (init := #[]) fun acc d => if d.isAuxDecl then acc.push d.fvarId else acc
            aux.foldlM (init := g) fun g fv => g.clear fv
          return (gs, ← getMCtx)
        let pp ← ppGoals pc mctx0 ci.ngen goals0
        let node0 : Node := { env := pst.env, mctx := mctx0, ngen := ngen, goals := goals0 }
        let s ← ws.get
        let sid := s.nextSess
        let sess : Session := {
          prefixState := pst, printCtx := pc, declCode := decl, name := name, stubHash := stmtHash st.env stub,
          nodes := ({} : Std.HashMap Nat Node).insert 0 node0, nextNode := 1 }
        ws.set { s with sessions := s.sessions.insert sid sess, nextSess := sid + 1 }
        return [("ok", toJson true), ("session", toJson sid), ("node", toJson 0), ("prefix_ms", toJson prefixMs),
          ("open_ms", toJson openMs), ("stub_statement_hash", toJson sess.stubHash)] ++ goalsJson pp
  | "step" =>
    let .ok sid := getNat j "session" | return [("error", toJson "missing session")]
    let .ok nid := getNat j "node" | return [("error", toJson "missing node")]
    let .ok tac := getStr j "tactic" | return [("error", toJson "missing tactic")]
    let timeout := (getNat j "timeout_ms").toOption.getD 5000
    let some sess := (← ws.get).sessions[sid]? | return [("error", toJson "unknown session")]
    let some node := sess.nodes[nid]? | return [("error", toJson "unknown node")]
    let (r, timedOut, ms) ← runStep sess node tac timeout
    match r with
    | .error e => return [("ok", toJson true), ("step_ok", toJson false), ("timed_out", toJson timedOut), ("ms", toJson ms), ("step_error", toJson e)]
    | .ok (n, pp) =>
      if sess.nodes.size ≥ maxNodes then
        return [("error", toJson "node_limit"), ("ms", toJson ms)]
      let id := sess.nextNode
      let sess' : Session := { sess with nodes := sess.nodes.insert id n, nextNode := id + 1 }
      ws.modify fun s => { s with sessions := s.sessions.insert sid sess' }
      return [("ok", toJson true), ("step_ok", toJson true), ("node", toJson id), ("ms", toJson ms)] ++ goalsJson pp
  | "replay" =>
    let .ok sid := getNat j "session" | return [("error", toJson "missing session")]
    let .ok tacs := j.getObjValAs? (Array String) "tactics" | return [("error", toJson "missing tactics")]
    let timeout := (getNat j "timeout_ms").toOption.getD 5000
    let some sess := (← ws.get).sessions[sid]? | return [("error", toJson "unknown session")]
    let (r, timedOut, ms) ← observeMarker sess.prefixState sess.declCode tacs timeout
    match r with
    | .error e => return [("ok", toJson true), ("step_ok", toJson false), ("timed_out", toJson timedOut), ("ms", toJson ms), ("step_error", toJson e)]
    | .ok (ci, ti, _) =>
      let pp ← ppGoals sess.printCtx ti.mctxBefore ci.ngen ti.goalsBefore
      return [("ok", toJson true), ("step_ok", toJson true), ("ms", toJson ms)] ++ goalsJson pp
  | "certify" =>
    let .ok sid := getNat j "session" | return [("error", toJson "missing session")]
    let .ok script := j.getObjValAs? (Array String) "script" | return [("error", toJson "missing script")]
    let some sess := (← ws.get).sessions[sid]? | return [("error", toJson "unknown session")]
    return [("ok", toJson true), ("evidence", ← certify sess script)]
  | "close" =>
    let .ok sid := getNat j "session" | return [("error", toJson "missing session")]
    ws.modify fun s => { s with sessions := s.sessions.erase sid }
    return [("ok", toJson true)]
  | "stats" =>
    let (rss, hwm) ← readRss
    let s ← ws.get
    return [("ok", toJson true), ("rss_kb", toJson rss), ("peak_rss_kb", toJson hwm),
      ("sessions", toJson s.sessions.size), ("prefixes", toJson s.prefixes.size)]
  | _ => return [("error", toJson s!"unknown op {op}")]

end TurboLean.SessionWorker

open TurboLean.SessionWorker in
def main (_args : List String) : IO Unit := do
  let leanCmd := (← IO.getEnv "LEAN").getD "lean"
  let sysroot ← Lean.findSysroot leanCmd
  Lean.initSearchPath sysroot
  let cadical := (sysroot / "bin" / "cadical").withExtension System.FilePath.exeExtension
  if ← cadical.pathExists then TurboLean.ZygoteWorker.satSolverRef.set cadical.toString
  let rssCapMb := ((← IO.getEnv "TURBO_LEAN_REPLAY_WORKER_RSS_MB").bind String.toNat?).getD 4096
  let ttlMs := (((← IO.getEnv "TURBO_LEAN_SESSION_IDLE_TTL_S").bind String.toNat?).getD 600) * 1000
  let lastActive ← IO.mkRef (← IO.monoMsNow)
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      IO.sleep 1000
      if (← IO.monoMsNow) - (← lastActive.get) > ttlMs then
        IO.eprintln "[turbo-session] idle TTL expired"
        -- `IO.Process.exit` deadlocks while the main thread is blocked in `getLine` (stdio lock
        -- taken at exit), so the watchdog terminates the process with SIGTERM instead.
        let pid ← IO.Process.getPID
        let _ ← IO.Process.spawn { cmd := "kill", args := #["-TERM", toString pid] }
        IO.sleep 10000
        IO.Process.exit 4
  let ws ← IO.mkRef ({} : WState)
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    lastActive.set (← IO.monoMsNow)
    match Json.parse line with
    | .error e => reply [("error", toJson s!"bad json: {e}")]
    | .ok j =>
      let rid := j.getObjValD "id"
      if (getStr j "op").toOption == some "shutdown" then
        reply [("id", rid), ("ok", toJson true)]
        break
      let fields ← try handle ws j catch e => pure [("error", toJson (toString e))]
      let (rss, hwm) ← readRss
      reply ([("id", rid)] ++ fields ++ [("rss_kb", toJson rss), ("peak_rss_kb", toJson hwm)])
      if rss > rssCapMb * 1024 then
        IO.eprintln s!"[turbo-session] RSS {rss} KiB above cap {rssCapMb} MiB"
        IO.Process.exit 3
    lastActive.set (← IO.monoMsNow)
  -- The idle-TTL watchdog task would otherwise keep the process alive.
  IO.Process.exit 0
