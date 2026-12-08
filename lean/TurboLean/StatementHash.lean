/- Kernel statement material from built oleans. The host hashes this canonical,
   versioned encoding with BLAKE3; Lean's non-cryptographic Expr.hash is never used.
   This is reporting data, never a certificate that permits skipping kernel checks. -/
import Lean.Environment
import Lean.Data.Json
import Lean.Util.CollectAxioms
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.LCNF.Util
import Lean.DeclarationRange

open Lean
namespace TurboLean.StatementHash

private instance : MonadEnv (ReaderT Environment Id) where
  getEnv := read
  modifyEnv _ := pure ()

def node (tag : String) (xs : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ xs)

def nameJson (normName : Name → Name := id) : Name → Json
  | n =>
    let rec go : Name → Json
      | .anonymous => node "anonymous"
      | .str p s => node "str" #[go p, toJson s]
      | .num p k => node "num" #[go p, toJson k]
    go (normName n)

def levelJson (normName : Name → Name := id) : Level → Json
  | .zero => node "zero"
  | .succ l => node "succ" #[levelJson normName l]
  | .max a b => node "max" #[levelJson normName a, levelJson normName b]
  | .imax a b => node "imax" #[levelJson normName a, levelJson normName b]
  | .param n => node "param" #[nameJson normName n]
  | .mvar n => node "mvar" #[nameJson normName n.name]

-- Binder display names and elaborator metadata do not affect kernel types.
partial def exprJson (normName : Name → Name := id) : Expr → Json
  | .bvar i => node "bvar" #[toJson i]
  | .fvar n => node "fvar" #[nameJson normName n.name]
  | .mvar n => node "mvar" #[nameJson normName n.name]
  | .sort l => node "sort" #[levelJson normName l]
  | .const n ls => node "const" #[nameJson normName n, toJson (ls.map (levelJson normName))]
  | .app f a => node "app" #[exprJson normName f, exprJson normName a]
  | .lam _ t b bi => node "lam" #[toJson (reprStr bi), exprJson normName t, exprJson normName b]
  | .forallE _ t b bi => node "forall" #[toJson (reprStr bi), exprJson normName t, exprJson normName b]
  | .letE _ t v b nd => node "let" #[exprJson normName t, exprJson normName v, exprJson normName b, toJson nd]
  | .lit (.natVal n) => node "nat" #[toJson n]
  | .lit (.strVal s) => node "string" #[toJson s]
  | .mdata _ e => exprJson normName e
  | .proj n i e => node "proj" #[nameJson normName n, toJson i, exprJson normName e]

private def hintsJson : ReducibilityHints → Json
  | .opaque => node "opaque"
  | .abbrev => node "abbrev"
  | .regular h => node "regular" #[toJson h.toNat]

private def quotJson : QuotKind → Json
  | .type => node "type"
  | .ctor => node "ctor"
  | .lift => node "lift"
  | .ind => node "ind"

def statement (c : ConstantInfo) (normName : Name → Name := id) : Json :=
  node "statement-v1" #[toJson (c.levelParams.map (nameJson normName)), exprJson normName c.type]

private def moduleToSuffix : Name → String
  | .anonymous => ""
  | .num n _ => moduleToSuffix n
  | .str n s => moduleToSuffix n ++ "_" ++ s.decapitalize

private def isAnonInstIndexTail (post : String) : Bool :=
  post.isEmpty ||
    (post.startsWith "_" &&
      (((post.drop 1).toString.splitOn "_").all fun seg => !seg.isEmpty && seg.all Char.isDigit))

private def normalizeLocalAnonInstance (localMod? : Option Name) (n : Name) : Name :=
  match localMod? with
  | none => n
  | some mod =>
    let modSuffix := moduleToSuffix mod.getRoot
    let fixLeaf : Name → Name
      | .str p s =>
        if !modSuffix.isEmpty && s.startsWith "inst" then
          match (s.splitOn modSuffix).reverse with
          | post :: revPre =>
            if !revPre.isEmpty then
              let pre := String.intercalate modSuffix revPre.reverse
              if pre.length > "inst".length && isAnonInstIndexTail post then
                .str p (pre ++ post)
              else
                .str p s
            else
              .str p s
          | [] => .str p s
        else
          .str p s
      | other => other
    let n1 := n.modifyBase fixLeaf
    if n1.hasMacroScopes then
      let view := Lean.extractMacroScopes n1
      if view.ctx == mod then { view with ctx := .anonymous }.review else n1
    else
      n1

def normalizeLocalPrivateName (localMod? : Option Name) (n : Name) : Name :=
  match Lean.privatePrefix? n with
  | some pfx =>
    let isLocal := match localMod? with
      | some m => pfx == Lean.mkPrivateNameCore m .anonymous || pfx == Lean.mkPrivateNameCore .anonymous .anonymous
      | none => pfx == Lean.mkPrivateNameCore .anonymous .anonymous
    if isLocal then
      Lean.mkPrivateNameCore .anonymous (normalizeLocalAnonInstance localMod? (Lean.privateToUserName n))
    else
      n
  | none => normalizeLocalAnonInstance localMod? n

-- Theorems contribute their type, never their proof (proof irrelevance).
-- Recursor reduction rules and inductive/constructor metadata are kernel inputs too.
private def interface (c : ConstantInfo) (normName : Name → Name := id) : Json × Array Name := Id.run do
  let mut deps := c.type.getUsedConstants
  let kind ← match c with
    | .defnInfo v =>
      deps := deps ++ v.value.getUsedConstants
      pure <| node "definition" #[exprJson normName v.value, hintsJson v.hints, toJson (reprStr v.safety)]
    | .opaqueInfo v =>
      deps := deps ++ v.value.getUsedConstants
      pure <| node "opaque" #[exprJson normName v.value, toJson v.isUnsafe]
    | .thmInfo _ => pure <| node "theorem"
    | .axiomInfo v => pure <| node "axiom" #[toJson v.isUnsafe]
    | .quotInfo v => pure <| node "quotient" #[quotJson v.kind]
    | .inductInfo v =>
      deps := deps ++ v.all.toArray ++ v.ctors.toArray
      pure <| node "inductive" #[toJson v.numParams, toJson v.numIndices,
        toJson (v.all.map (nameJson normName)), toJson (v.ctors.map (nameJson normName)),
        toJson v.numNested, toJson v.isRec, toJson v.isUnsafe, toJson v.isReflexive]
    | .ctorInfo v =>
      deps := deps.push v.induct
      pure <| node "constructor" #[nameJson normName v.induct, toJson v.cidx,
        toJson v.numParams, toJson v.numFields, toJson v.isUnsafe]
    | .recInfo v =>
      deps := deps ++ v.all.toArray
      for r in v.rules do
        deps := deps.push r.ctor ++ r.rhs.getUsedConstants
      pure <| node "recursor" #[toJson (v.all.map (nameJson normName)), toJson v.numParams,
        toJson v.numIndices, toJson v.numMotives, toJson v.numMinors, toJson v.k,
        toJson v.isUnsafe, toJson (v.rules.map fun r =>
          node "rule" #[nameJson normName r.ctor, toJson r.nfields, exprJson normName r.rhs])]
  return (node "interface-v1" #[statement c normName, kind], deps)

private def emit (j : Json) : IO Unit := do (← IO.getStdout).putStrLn j.compress

private def isWhitelistedInitExecUnsafe (env : Environment) (idx : ModuleIdx) (c : ConstantInfo) : Bool :=
  if !c.isUnsafe then false
  else match c.value? with
    | some (.const ``Lean.enableInitializersExecution []) =>
      c.type == .app (.const ``BaseIO []) (.const ``Unit []) &&
      env.getModuleIdxFor? c.name == some idx
    | _ => false

private def isWhitelistedInitExecBridge (env : Environment) (idx : ModuleIdx) (declName : Name) : Bool :=
  if Lean.isExtern env declName then false
  else match Lean.Compiler.getImplementedBy? env declName with
    | some implName =>
      match env.find? implName, env.find? declName with
      | some implInfo, some declInfo =>
        declInfo.type == implInfo.type &&
        isWhitelistedInitExecUnsafe env idx implInfo
      | _, _ => false
    | none => false

private def safeUnsafeCallWrapperParent? (env : Environment) (idx : ModuleIdx) (c : ConstantInfo) : Option ConstantInfo :=
  let rec suffixName (nm : Name) : Option (Name × String) :=
    match nm with
    | .str p s =>
      if s.startsWith "unsafe_" && !(s.startsWith "unsafe_impl_") && (s.drop 7).toNat?.isSome then
        some (p, s)
      else
        none
    | _ => none
  if !c.isUnsafe ||
     Lean.isExtern env c.name ||
     (Lean.Compiler.getImplementedBy? env c.name).isSome ||
     env.getModuleIdxFor? c.name != some idx then
    none
  else
    match suffixName (Lean.privateToUserName c.name) with
    | some (parentUser, _) =>
      (env.header.moduleData[idx.toNat]?).bind fun mdata =>
        mdata.constants.find? fun pc =>
          pc.name != c.name &&
          !(Lean.isExtern env pc.name) &&
          (Lean.Compiler.getImplementedBy? env pc.name).isNone &&
          (pc.name == parentUser || Lean.privateToUserName pc.name == parentUser)
    | none => none

private def safeUnsafeCallWrapperBridgeParent? (env : Environment) (idx : ModuleIdx) (declName : Name) : Option ConstantInfo :=
  let isImplSuffix (nm : Name) : Bool :=
    match nm with
    | .str _ s => s.startsWith "unsafe_impl_" && (s.drop 12).toNat?.isSome
    | _ => false
  if Lean.isExtern env declName || !(isImplSuffix (Lean.privateToUserName declName)) then none
  else match Lean.Compiler.getImplementedBy? env declName with
    | some implName =>
      match env.find? implName, env.find? declName with
      | some implInfo, some declInfo =>
        if !declInfo.isUnsafe && declInfo.type == implInfo.type then
          safeUnsafeCallWrapperParent? env idx implInfo
        else
          none
      | _, _ => none
    | none => none

/-- Check that after stripping `k` leading `forallE` binders (the inductive's parameters and
    indices), the resulting type is a non-`Prop` sort (`Sort l` with `l.normalize ≠ 0`).
    Fails closed on unreduced/non-sort codomains (e.g. an `abbrev` hiding `Prop`). -/
def isNonPropSortAfter (k : Nat) : Expr → Bool
  | .forallE _ _ body _ =>
    match k with
    | 0 => false
    | k' + 1 => isNonPropSortAfter k' body
  | .sort l => k == 0 && !l.normalize.isZero
  | _ => false

/-- Build `Ind.{us} (#(n-1+shift)) ... (#(0+shift))` for an inductive with `n` params+indices. -/
def mkExpectedIndApp (indName : Name) (us : List Level) (n shift : Nat) : Expr := Id.run do
  let mut acc := Expr.const indName us
  for i in [:n] do
    acc := .app acc (.bvar (n - 1 - i + shift))
  return acc

/-- Verify `ctorIdx`'s type matches the shape emitted by `Lean.Meta.Constructions.CtorIdx.mkCtorIdx`:
    `n = numParams + numIndices` binders followed by `(x : Ind.{us} params indices) → Nat`. -/
def ctorIdxTypeMatches (indName : Name) (indInfo : InductiveVal) (ty : Expr) : Bool :=
  let n := indInfo.numParams + indInfo.numIndices
  let us := indInfo.levelParams.map Level.param
  let expectedInd := mkExpectedIndApp indName us n 0
  let rec stripForalls (k : Nat) (e : Expr) : Bool :=
    match k, e with
    | 0, .forallE _ dom (.const ``Nat []) _ => dom == expectedInd
    | k' + 1, .forallE _ _ body _ => stripForalls k' body
    | _, _ => false
  stripForalls n ty

/-- Verify `ctorIdx._impl`'s value matches the exact AST emitted by `mkCtorIdxImpl`:
    `n + 1` lambdas whose body is `getObjTagNat.{_} (Ind.{us} params indices) #0`. -/
def ctorIdxImplValueMatches (indName : Name) (indInfo : InductiveVal) (val : Expr) : Bool :=
  let n := indInfo.numParams + indInfo.numIndices
  let us := indInfo.levelParams.map Level.param
  let expectedInd := mkExpectedIndApp indName us n 1
  let rec stripLams (k : Nat) (e : Expr) : Bool :=
    match k, e with
    | 0, .app (.app (.const fnName [_]) indArg) (.bvar 0) =>
      fnName == Name.mkSimple "getObjTagNat" && indArg == expectedInd
    | k' + 1, .lam _ _ body _ => stripLams k' body
    | _, _ => false
  stripLams (n + 1) val

/-- Strip leading lambdas (and `letE` binders, if any) to check that a `casesOn` branch in
    `ctorIdx`'s kernel definition is a constant constructor-index literal. -/
def ctorIdxAltMatches (expectedCidx : Nat) : Expr → Bool
  | .lam _ _ body _ => ctorIdxAltMatches expectedCidx body
  | .letE _ _ _ body _ => ctorIdxAltMatches expectedCidx body
  | .lit (.natVal k) => k == expectedCidx
  | _ => false

/-- Verify `ctorIdx`'s safe kernel definition matches the `casesOn` tag-dispatch body emitted by
    `mkCtorIdx` (for `numCtors ≠ 1`), preventing a `set_option genCtorIdx false` hand-written
    `ctorIdx` whose kernel value disagrees with `getObjTagNat`. -/
def ctorIdxValueMatches (env : Environment) (indName : Name) (indInfo : InductiveVal)
    (val : Expr) : Bool :=
  let p := indInfo.numParams
  let idx := indInfo.numIndices
  let n := p + idx
  let us := indInfo.levelParams.map Level.param
  let rec stripLams (k : Nat) (e : Expr) : Option Expr :=
    match k, e with
    | 0, body => some body
    | k' + 1, .lam _ _ body _ => stripLams k' body
    | _, _ => none
  let rec isConstNatMotive (k : Nat) (e : Expr) : Bool :=
    match k, e with
    | 0, .const ``Nat [] => true
    | k' + 1, .lam _ _ body _ => isConstNatMotive k' body
    | _, _ => false
  match stripLams (n + 1) val with
  | none => false
  | some body =>
    let fn := body.getAppFn
    let args := body.getAppArgs
    if fn != .const (Lean.mkCasesOnName indName) (Level.one :: us) then
      false
    else if args.size != p + 1 + idx + 1 + indInfo.numCtors then
      false
    else Id.run do
      for i in [:p] do
        if args[i]! != .bvar (n - i) then
          return false
      if !isConstNatMotive (idx + 1) args[p]! then
        return false
      for j in [:idx] do
        if args[p + 1 + j]! != .bvar (idx - j) then
          return false
      if args[p + 1 + idx]! != .bvar 0 then
        return false
      let mut k := 0
      for ctorName in indInfo.ctors do
        match env.find? ctorName with
        | some (.ctorInfo ctorInfo) =>
          if !ctorIdxAltMatches ctorInfo.cidx args[p + 1 + idx + 1 + k]! then
            return false
        | _ => return false
        k := k + 1
      return true

/-- Structural check that `(c, implName)` is the exact `ctorIdx` / `ctorIdx._impl` pair
    auto-derived by Lean v4.36's `Lean.Meta.Constructions.CtorIdx`:
    - `implName == c._impl` and `c == <Ind>.ctorIdx` for a safe, non-`Prop`, non-builtin
      inductive with `numCtors ≠ 1` whose `casesOn` eliminates into `Type`;
    - `c` is a safe `defnInfo` with the derived `Ind → Nat` type and `casesOn` tag-dispatch body;
    - `implName` is an unsafe `defnInfo` with identical `levelParams` and `type`, whose value is
      exactly `fun params indices discr => getObjTagNat (Ind params indices) discr`. -/
def isDerivedCtorIdxCore (env : Environment) (c implName : Name) : Bool :=
  if implName != Lean.Name.mkStr c "_impl" then
    false
  else
    match c with
    | .str indName "ctorIdx" =>
      match env.find? indName with
      | some (.inductInfo indInfo) =>
        if indInfo.isUnsafe || indInfo.numCtors == 1 ||
           Lean.Compiler.LCNF.isRuntimeBuiltinType indInfo.name ||
           !isNonPropSortAfter (indInfo.numParams + indInfo.numIndices) indInfo.type then
          false
        else
          match env.find? (Lean.mkCasesOnName indInfo.name), env.find? c, env.find? implName with
          | some casesOnInfo, some (.defnInfo cDef), some (.defnInfo implDef) =>
            casesOnInfo.levelParams.length > indInfo.levelParams.length &&
            cDef.safety == .safe &&
            cDef.levelParams == indInfo.levelParams &&
            ctorIdxTypeMatches indInfo.name indInfo cDef.type &&
            ctorIdxValueMatches env indInfo.name indInfo cDef.value &&
            (ConstantInfo.defnInfo implDef).isUnsafe &&
            implDef.levelParams == indInfo.levelParams &&
            implDef.type == cDef.type &&
            ctorIdxImplValueMatches indInfo.name indInfo implDef.value
          | _, _, _ => false
      | _ => false
    | _ => false

/-- The `implemented_by` half of the pair Lean v4.36 auto-derives for an inductive's
    `ctorIdx` (`Lean.Meta.Constructions.CtorIdx`): `c` and `tgt = c._impl` match the
    exact compiler-synthesized shape (`isDerivedCtorIdxCore`). The audits apply this
    exemption to the `implemented_by` conjunct of the bridge check only; an `@[extern]`
    on a derived `ctorIdx` still violates. -/
def isDerivedCtorIdxImplPair (env : Environment) (c tgt : Name) : Bool :=
  isDerivedCtorIdxCore env c tgt

/-- The unsafe `_impl` half of the same derived pair: `n = c._impl` matches
    `isDerivedCtorIdxCore` and `c`'s `implemented_by` points back at exactly `n`
    (the pair direction). A free-standing `c._impl` that `c` never names is not admitted. -/
def isDerivedCtorIdxImplDecl (env : Environment) (n : Name) : Bool :=
  match n with
  | .str c "_impl" =>
    isDerivedCtorIdxCore env c n &&
    Lean.Compiler.getImplementedBy? env c == some n
  | _ => false

/-- Whether `StatementHash` should report `c` in `unsafe_decls` (after whitelisted init-exec
    and compiler-derived `ctorIdx._impl` exemptions). -/
def shouldReportUnsafeDecl (env : Environment) (idx? : Option ModuleIdx) (c : ConstantInfo) : Bool :=
  c.isUnsafe &&
  !(match idx? with | some idx => isWhitelistedInitExecUnsafe env idx c | none => false) &&
  !isDerivedCtorIdxImplDecl env c.name

/-- Whether `StatementHash` should report `declName` as an `implemented_by` bypass (after
    whitelisted init-exec bridge and compiler-derived `ctorIdx` pair exemptions). -/
def shouldReportImplementedBy (env : Environment) (idx? : Option ModuleIdx) (declName : Name) : Bool :=
  match Lean.Compiler.getImplementedBy? env declName with
  | some implTgt =>
    !(match idx? with | some idx => isWhitelistedInitExecBridge env idx declName | none => false) &&
    !isDerivedCtorIdxImplPair env declName implTgt
  | none => false

structure AxiomMemo where
  seen   : NameMap (Array Name) := {}
  axioms : NameSet := {}

private def insertAxiomArray (s : NameSet) (axs : Array Name) : NameSet :=
  axs.foldl (init := s) fun acc ax => acc.insert ax

private partial def collectAxiomsMemo (env : Environment) (c : Name) : StateM AxiomMemo Unit := do
  let s ← get
  if let some axs := s.seen.find? c then
    modify fun s => { s with axioms := insertAxiomArray s.axioms axs }
    return
  let savedAxioms := s.axioms
  modify fun s => { s with axioms := {}, seen := s.seen.insert c #[] }
  let collectExpr (e : Expr) : StateM AxiomMemo Unit :=
    e.getUsedConstants.forM (collectAxiomsMemo env)
  match env.find? c with
  | some (.axiomInfo v)  =>
      let exportedAxs : Array Name :=
        Id.run ((Lean.collectAxioms c : ReaderT Environment Id (Array Name)).run env)
      modify fun s => { s with axioms := insertAxiomArray s.axioms exportedAxs }
      collectExpr v.type
  | some (.defnInfo v)   => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v)    => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _)   => pure ()
  | some (.ctorInfo v)   => collectExpr v.type
  | some (.recInfo v)    => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (collectAxiomsMemo env)
  | none                 => pure ()
  let collected := (← get).axioms
  let result := collected.toArray.qsort Name.lt
  modify fun s => { s with
    seen   := s.seen.insert c result
    axioms := insertAxiomArray savedAxioms result
  }

def collectAxiomsCached (env : Environment) (c : Name) (memo : AxiomMemo) : Array Name × AxiomMemo :=
  let (_, memo) := (collectAxiomsMemo env c).run { memo with axioms := {} }
  (memo.seen.find? c |>.getD #[], { memo with axioms := {} })

-- Import the union once: repeated importModules calls keep mapped olean regions alive.
-- The encoding uses constant names, never import-order-dependent module indices.
private def isAuxiliaryTheorem (env : Environment) (mod : Name) (n : Name) : Bool :=
  -- Source ranges distinguish escaped user names (e.g. «_proof_1») from auxiliaries.
  -- Strip private prefixes so private theorems remain statement-pinned.
  let sourceDeclared := (declRangeExt.find? env n <|>
    declRangeExt.find? (level := .server) env n).isSome
  let userName := Lean.privateToUserName n
  !sourceDeclared && (internal userName || match userName with
    | .str p s =>
      -- Lean 4.36 realization suffixes (Meta/{Eqns,CongrTheorems}, FunInd,
      -- PartialFixpoint/Induction, BVDecide/Normalize/Enums, CtorIdxHInj).
      -- isReservedName uses mkEqLikeNameFor's anonymous env.mainModule here.
      (env.contains p || env.contains (mkPrivateNameCore mod p)) &&
        (s ∈ ["eq_def", "eq_unfold", "congr_simp", "induct", "induct_unfolding",
          "mutual_induct", "mutual_induct_unfolding", "fun_cases", "fun_cases_unfolding",
          "fixpoint_induct", "mutual_fixpoint_induct", "partial_correctness",
          "eq_iff_enumToBitVec_eq", "enumToBitVec_le", "eq_cond_enumToBitVec", "hinj"] ||
          (s.startsWith "hcongr_" && (s.drop 7).toNat?.isSome))
    | _ => false)
where
  internal (n : Name) : Bool :=
    n.isInternalDetail || n.hasMacroScopes || match n with
      | .str p _ | .num p _ => internal p
      | .anonymous => false

def dumpWithState (env : Environment) (mod : Name) (seenInit : NameSet := {})
    (axMemoInit : AxiomMemo := {}) : IO (NameSet × AxiomMemo) := do
  let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"missing module {mod}"
  let normName := normalizeLocalPrivateName (some mod)
  let mut pending : Array Name := #[]
  let mut unsafeDecls : Array (String × String) := #[]
  let mut unsafeInductives : Array String := #[]
  let mut implByDecls : Array (String × String) := #[]
  let mut externDecls : Array String := #[]
  let mut axiomDecls : Array String := #[]
  let mut axMemo : AxiomMemo := axMemoInit
  let mdata := env.header.moduleData[idx.toNat]!
  for c in mdata.constants do
    let (axioms, axMemoNext) := collectAxiomsCached env c.name axMemo
    axMemo := axMemoNext
    emit <| Json.mkObj [("audit", toJson c.name.toString),
      ("axioms", toJson (axioms.map Name.toString))]
    if let .axiomInfo _ := c then
      axiomDecls := axiomDecls.push c.name.toString
    if let .inductInfo iVal := c then
      if iVal.isUnsafe then
        unsafeInductives := unsafeInductives.push c.name.toString
    if shouldReportUnsafeDecl env (some idx) c then
      match safeUnsafeCallWrapperParent? env idx c with
      | some pc =>
        unsafeDecls := unsafeDecls.push (pc.name.toString, (Lean.privateToUserName pc.name).toString)
      | none =>
        unsafeDecls := unsafeDecls.push (c.name.toString, (Lean.privateToUserName c.name).toString)
    if Lean.isExtern env c.name then
      externDecls := externDecls.push c.name.toString
    if shouldReportImplementedBy env (some idx) c.name then
      match safeUnsafeCallWrapperBridgeParent? env idx c.name with
      | some pc =>
        unsafeDecls := unsafeDecls.push (pc.name.toString, (Lean.privateToUserName pc.name).toString)
      | none =>
        implByDecls := implByDecls.push (c.name.toString, (Lean.privateToUserName c.name).toString)
    if c.isTheorem && !isAuxiliaryTheorem env mod c.name then
      emit <| Json.mkObj [("theorem", toJson c.name.toString),
        ("statement", statement c normName), ("deps", toJson (c.type.getUsedConstants.map Name.toString))]
      pending := pending ++ c.type.getUsedConstants
  for extraName in mdata.extraConstNames do
    if Lean.isExtern env extraName then
      externDecls := externDecls.push extraName.toString
    if shouldReportImplementedBy env (some idx) extraName then
      match safeUnsafeCallWrapperBridgeParent? env idx extraName with
      | some pc =>
        unsafeDecls := unsafeDecls.push (pc.name.toString, (Lean.privateToUserName pc.name).toString)
      | none =>
        implByDecls := implByDecls.push (extraName.toString, (Lean.privateToUserName extraName).toString)
  let mut seen : NameSet := seenInit
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"missing constant {n}"
    let cNormName := match env.getModuleIdxFor? n with
      | some cIdx =>
        match env.header.moduleNames[cIdx.toNat]? with
        | some cMod => normalizeLocalPrivateName (some cMod)
        | none => id
      | none => id
    let (payload, deps) := interface c cNormName
    emit <| Json.mkObj [("constant", toJson n.toString), ("interface", payload),
      ("deps", toJson (deps.map Name.toString))]
    pending := pending ++ deps
  let csimpEntries := (Compiler.CSimp.ext.ext.getModuleEntries env idx).map fun entry =>
    match entry with
    | .global e | .scoped _ e =>
        #[e.thmName.toString, e.fromDeclName.toString, e.toDeclName.toString]
  let csimp := csimpEntries.map fun e => e[0]!
  emit <| Json.mkObj [("module", toJson mod.toString), ("complete", toJson true),
    ("csimp", toJson csimp),
    ("csimp_entries", toJson csimpEntries),
    ("axiom_decls", toJson axiomDecls),
    ("unsafe_decls", toJson unsafeDecls),
    ("unsafe_inductives", toJson unsafeInductives),
    ("implemented_by", toJson implByDecls),
    ("extern_decls", toJson externDecls)]
  return (seen, axMemo)

def dump (env : Environment) (mod : Name) : IO Unit := do
  let _ ← dumpWithState env mod {} {}

end TurboLean.StatementHash

def statementHashCliMain (args : List String) : IO Unit := do
  let leanCmd := (← IO.getEnv "LEAN").getD "lean"
  initSearchPath (← findSysroot leanCmd)
  let imports : Array Import := args.toArray.map fun mod => { module := mod.toName, importAll := true }
  -- importAll + .private load .olean.server/.private too: module-header private
  -- user declarations need their ranges to override auxiliary-looking names.
  let env ← importModules imports {} 0 #[] true false .private
  let mut seen : NameSet := {}
  let mut axMemo : TurboLean.StatementHash.AxiomMemo := {}
  for mod in args do
    let (s, m) ← TurboLean.StatementHash.dumpWithState env mod.toName seen axMemo
    seen := s
    axMemo := m
