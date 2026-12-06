import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.LCNF.PhaseExt
import LeanNative.Runtime.IORuntime
import LeanNative.Runtime.ArrayRuntime
import LeanNative.Runtime.ByteArrayRuntime
import LeanNative.Runtime.IntRuntime
import LeanNative.Runtime.MixHash
import LeanNative.Runtime.ReprNameRuntime
import LeanNative.Runtime.ConvBaEmptyRuntime
import LeanNative.Runtime.PanicRuntime
import LeanNative.Runtime.ExprDataRuntime
import LeanNative.Runtime.BaStrRuntime
import LeanNative.Runtime.StrExtRuntime
import LeanNative.Runtime.HostedIoFsRuntime
import LeanNative.Runtime.WaveBContainersRuntime
import LeanNative.Runtime.MtStTasksRuntime

/-!
# H3.2-X `Init` call classification (`docs/H3_RUNTIME_OBJECTS.md` §3.4)

Every constant `c` called from a declaration the lowerer sees gets `initClass c ∈ {tableEntry,
leanBody, unsupported}`:

* `tableEntry` iff `c` has `@[extern]` with a plain C symbol `sym` (`ExternEntry.standard` for
  backend `all`/`c`) and `sym` is a key of a closed runtime table (R2);
* `leanBody` iff `c` has neither `@[extern]` nor `@[implemented_by]` and has LCNF, so the proved
  path compiles it as an ordinary callee;
* `unsupported` otherwise, with a reason.

The classifier is a total pure function of an `InitCallFact` (`initClassify`), so its contract is
kernel-checked once (`initClassify_leanBody_iff`, `initClassify_tableEntry_iff`). `readInitCallFact`
is the only `Environment` reader: it uses `Lean.isExtern`, `Lean.getExternAttrData?` and
`Lean.Compiler.implementedByAttr`, and nothing else decides the class. `hasExtern` and
`externSym?` are separate fields: an `@[extern]` with no plain C symbol (`adhoc`, `inline`,
`opaque`, backend-specific) has `hasExtern = true, externSym? = none` and is `unsupported`, never
`leanBody` (`initClassify_extern_ne_leanBody`).
-/

namespace LeanNative.Runtime

/-- What the environment says about a called constant. -/
structure InitCallFact where
  /-- `c` is a kernel constant, or a compiler-generated LCNF declaration (`f._redArg`, `f._lam_0`). -/
  inEnv : Bool
  /-- `Lean.isExtern env c`: any `@[extern]` attribute, whatever its entries. -/
  hasExtern : Bool
  /-- The plain C symbol of the `@[extern]` entry for the C backend (`standard all/c sym`). -/
  externSym? : Option String
  /-- `@[implemented_by impl]`. -/
  implementedBy? : Option Lean.Name
  /-- `c` has LCNF (impure signature, mono declaration or local impure declaration). -/
  hasLCNF : Bool
  deriving Repr, Inhabited, BEq

/-- The three classes of §3.4. -/
inductive InitClass where
  | tableEntry | leanBody | unsupported
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Why a constant has its class (the `reason` of `benchmarks/h3_init_call_classes.json`). -/
inductive InitReason where
  | runtimeTable (sym : String)
  | leanBody
  | notInEnv
  | implementedBy (impl : Lean.Name)
  | externNotInTable (sym : String)
  | externNoCSymbol
  | externSymWithoutAttr
  | noLCNF
  deriving Repr, DecidableEq, Inhabited, BEq

def InitReason.cls : InitReason → InitClass
  | .runtimeTable _ => .tableEntry
  | .leanBody => .leanBody
  | _ => .unsupported

def InitClass.tag : InitClass → String
  | .tableEntry => "tableEntry" | .leanBody => "leanBody" | .unsupported => "unsupported"

def InitReason.tag : InitReason → String
  | .runtimeTable s => s!"runtime_table:{s}"
  | .leanBody => "lean_body"
  | .notInEnv => "not_in_env"
  | .implementedBy i => s!"implemented_by:{i}"
  | .externNotInTable s => s!"extern_not_in_table:{s}"
  | .externNoCSymbol => "extern_no_c_symbol"
  | .externSymWithoutAttr => "extern_sym_without_attr"
  | .noLCNF => "no_lcnf"

/-- Total fail-closed classifier. `@[implemented_by]` is checked before `@[extern]`, and the C
    symbol is consulted only under `hasExtern`; a fact with a symbol but no attribute is malformed
    and fails closed. -/
def initClassify (inTable : String → Bool) (f : InitCallFact) : InitReason :=
  if !f.inEnv then .notInEnv
  else match f.implementedBy? with
    | some impl => .implementedBy impl
    | none =>
      if f.hasExtern then
        match f.externSym? with
        | some s => if inTable s then .runtimeTable s else .externNotInTable s
        | none => .externNoCSymbol
      else if f.externSym?.isSome then .externSymWithoutAttr
      else if f.hasLCNF then .leanBody
      else .noLCNF

/-- `initClass c` of §3.4, relative to a table predicate. -/
def initClassWith (inTable : String → Bool) (f : InitCallFact) : InitClass :=
  (initClassify inTable f).cls

/-! ## Contract -/

/-- Case split on every field of the fact and on the table verdict, then normalise. -/
local macro "init_cases" f:ident inTable:ident : tactic =>
  `(tactic| (rcases $f:ident with ⟨_ | _, _ | _, _ | s, _ | i, _ | _⟩ <;>
    simp only [initClassWith, initClassify] <;> (try cases hs : $inTable:ident s) <;>
    simp_all [InitReason.cls]))

theorem initClassify_leanBody_iff (inTable : String → Bool) (f : InitCallFact) :
    initClassWith inTable f = .leanBody ↔
      f.inEnv = true ∧ f.implementedBy? = none ∧ f.hasExtern = false ∧ f.externSym? = none ∧
        f.hasLCNF = true := by
  init_cases f inTable

theorem initClassify_tableEntry_iff (inTable : String → Bool) (f : InitCallFact) :
    initClassWith inTable f = .tableEntry ↔
      f.inEnv = true ∧ f.implementedBy? = none ∧ f.hasExtern = true ∧
        ∃ s, f.externSym? = some s ∧ inTable s = true := by
  init_cases f inTable

/-- Fail-closed: any `@[extern]` (with or without a C symbol) is never `leanBody`. -/
theorem initClassify_extern_ne_leanBody (inTable : String → Bool) (f : InitCallFact)
    (h : f.hasExtern = true) : initClassWith inTable f ≠ .leanBody := fun hb => by
  simp [(initClassify_leanBody_iff inTable f).1 hb] at h

/-- Fail-closed: `@[extern]` with no plain C symbol (`adhoc`/`inline`/`opaque`) is `unsupported`. -/
theorem initClassify_extern_noSym (inTable : String → Bool) (f : InitCallFact)
    (h : f.hasExtern = true) (hs : f.externSym? = none) :
    initClassWith inTable f = .unsupported := by
  init_cases f inTable

/-- Fail-closed: `@[implemented_by]` is never `leanBody` nor `tableEntry`. -/
theorem initClassify_implementedBy (inTable : String → Bool) (f : InitCallFact) {i : Lean.Name}
    (h : f.implementedBy? = some i) : initClassWith inTable f = .unsupported := by
  init_cases f inTable

/-- `tableEntry` only for table keys (R2). -/
theorem initClassify_tableEntry_mem (inTable : String → Bool) (f : InitCallFact) {s : String}
    (h : initClassify inTable f = .runtimeTable s) : f.externSym? = some s ∧ inTable s = true := by
  rcases f with ⟨_ | _, _ | _, _ | s', _ | i, _ | _⟩ <;> (try cases hs : inTable s') <;>
    simp_all [initClassify]

/-! ## Concrete runtime tables -/

/-- Union of the closed runtime tables (H3.2-0, N1, S1, A1, BA, C1, IO, X-10b `mixHash`, REPR-NAME,
    CONV-BA-EMPTY, PANIC, EXPRDATA, BA-STR-PTR). -/
def inInitRuntimeTable (s : String) : Bool :=
  inRuntimeTable s || inNatRuntimeTable s || (StrSym.ofSym? s).isSome || (ArrSym.ofSym? s).isSome ||
    (BaSym.ofSym? s).isSome || inIntRuntimeTable s || inClosureRuntimeTable s || inIORuntimeTable s || inMixHashRuntimeTable s ||
    inReprNameRuntimeTable s || inConvBaEmptyRuntimeTable s || inPanicRuntimeTable s || inExprDataRuntimeTable s ||
    inBaStrRuntimeTable s || inStrExtRuntimeTable s || inHostedIoFsRuntimeTable s ||
    inWaveBContainersRuntimeTable s || inMtStTasksRuntimeTable s

def initClassOfFact (f : InitCallFact) : InitClass := initClassWith inInitRuntimeTable f

/-! ## Environment reader -/

/-- The plain C symbol of an `@[extern]` attribute (`standard` entry for `c` or `all`). -/
def externCSymbol? (d : Lean.ExternAttrData) : Option String :=
  match Lean.getExternEntryFor d `c with
  | some (.standard _ s) => some s
  | _ => none

/-- Whether `c` has LCNF the proved path can lower. -/
def hasLCNFDecl (env : Lean.Environment) (c : Lean.Name) : Bool :=
  (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt c).isSome ||
  (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt c).isSome ||
  ((Lean.Compiler.LCNF.impureExt.getState env).find? c).isSome

/-- The only `Environment` reader of H3.2-X. -/
def readInitCallFact (env : Lean.Environment) (c : Lean.Name) : InitCallFact where
  inEnv := env.contains c || hasLCNFDecl env c
  hasExtern := Lean.isExtern env c
  externSym? := (Lean.getExternAttrData? env c).bind externCSymbol?
  implementedBy? := Lean.Compiler.implementedByAttr.getParam? env c
  hasLCNF := hasLCNFDecl env c

def initReasonOf (env : Lean.Environment) (c : Lean.Name) : InitReason :=
  initClassify inInitRuntimeTable (readInitCallFact env c)

def initClassOf (env : Lean.Environment) (c : Lean.Name) : InitClass := (initReasonOf env c).cls

/-- `c` carries a foreign implementation (`@[extern]` or `@[implemented_by]`): its compiled
    behaviour is not its Lean body. -/
def hasForeignImpl (env : Lean.Environment) (c : Lean.Name) : Bool :=
  let f := readInitCallFact env c
  f.hasExtern || f.implementedBy?.isSome

theorem readInitCallFact_hasExtern (env : Lean.Environment) (c : Lean.Name) :
    (readInitCallFact env c).hasExtern = Lean.isExtern env c := rfl

theorem readInitCallFact_implementedBy (env : Lean.Environment) (c : Lean.Name) :
    (readInitCallFact env c).implementedBy? = Lean.Compiler.implementedByAttr.getParam? env c := rfl

/-- Fail-closed on the real environment: a `leanBody` constant has no `@[extern]` and no
    `@[implemented_by]`, is in the environment and has LCNF. -/
theorem initClassOf_leanBody (env : Lean.Environment) (c : Lean.Name)
    (h : initClassOf env c = .leanBody) :
    (readInitCallFact env c).inEnv = true ∧ Lean.isExtern env c = false ∧
      Lean.Compiler.implementedByAttr.getParam? env c = none ∧ hasLCNFDecl env c = true := by
  obtain ⟨h1, h2, h3, -, h5⟩ := (initClassify_leanBody_iff _ _).1 h
  exact ⟨h1, h3, h2, h5⟩

theorem initClassOf_leanBody_noForeign (env : Lean.Environment) (c : Lean.Name)
    (h : initClassOf env c = .leanBody) : hasForeignImpl env c = false := by
  obtain ⟨-, h2, h3, -⟩ := initClassOf_leanBody env c h
  simp [hasForeignImpl, readInitCallFact, h2, h3]

end LeanNative.Runtime
