import Lean
import LeanNative.Proofs.H3.InitCallSoundness

/-!
# H3.2-X `Init` call classification tests

Every expected fact below is read from the elaborating `v4.36.0` environment by
`readInitCallFact` and compared with the expected value; a toolchain whose attributes differ fails
the build. Local fixtures cover the `@[extern]` shapes that `Init` does not use at `v4.36.0`
(`inline`, backend-specific), which must never be `leanBody`; a bare `@[extern]` (`adhoc`) cannot
be C-emitted by `lake build`, so that shape is covered by `extern_noSym_unsupported`.
-/

namespace LeanNative.Tests.H3InitClassTests

open Lean LeanNative.Runtime LeanNative.Proofs.H3.InitCallSoundness

/-! ## Fixtures

Both the source hygiene gate (`turbo-lean ci-verify`) and the in-kernel `.olean` soundness gate
(`[TurboLean.KernelGate]`) forbid foreign-implementation attributes in project `.olean` artifacts.
The foreign fixtures are therefore added programmatically inside `Lean.withoutModifyingEnv`:
`addFixture` adds the declaration, sets the attribute data (`externAttr.setParam` /
`Compiler.setImplementedBy`), and compiles it in the order `def`/`opaque` elaboration uses, then
all attribute and classification checks run in-memory and the environment rolls back so zero
foreign fixtures persist into `LeanNative.Tests.H3InitClassTests.olean`. -/

/-- Add `n : type := value` (an `opaque` when `opaq`, else a `def`), attach `ext?` / `impl?`, compile. -/
def addFixture (n : Name) (type value : Expr) (opaq : Bool)
    (ext? : Option ExternAttrData := none) (impl? : Option Name := none) : CoreM Unit := do
  let decl : Declaration :=
    if opaq then
      .opaqueDecl { name := n, levelParams := [], type, value, isUnsafe := false, all := [n] }
    else
      .defnDecl { name := n, levelParams := [], type, value, hints := .regular 1,
                  safety := .safe, all := [n] }
  addDecl decl
  if let some d := ext? then
    match externAttr.setParam (← getEnv) n d with
    | .ok env => setEnv env
    | .error e => throwError e
  if let some impl := impl? then
    match Compiler.setImplementedBy (← getEnv) n impl with
    | .ok env => setEnv env
    | .error e => throwError e
  compileDecl decl

def natTy : Expr := mkConst ``Nat
def natFn1 : Expr := .forallE `n natTy natTy .default
def natFn2 : Expr := .forallE `a natTy natFn1 .default
def const0Fn1 : Expr := .lam `n natTy (mkNatLit 0) .default
def fxName (s : String) : Name := (`LeanNative.Tests.H3InitClassTests).str s

/-- The `ExternAttrData` of each foreign fixture, as the attribute syntax in its comment parses. -/
def externFixtures : List (String × Expr × Expr × List ExternEntry) := [
  -- `extern "lean_nat_add"` (`standard all`), a key of `natRuntimeTable`.
  ("fxStdInTable", natFn2, .lam `a natTy const0Fn1 .default, [.standard `all "lean_nat_add"]),
  -- `extern "my_unknown_c_sym"` (`standard all`), not a table key.
  ("fxStdNotInTable", natFn1, const0Fn1, [.standard `all "my_unknown_c_sym"]),
  -- `extern c inline "#1 + 1"`: no plain C symbol.
  ("fxInline", natFn1, const0Fn1, [.inline `c "#1 + 1"]),
  -- `extern cpp "foo_cpp"`: backend-specific, no entry for `c`.
  ("fxCppOnly", natFn1, const0Fn1, [.standard `cpp "foo_cpp"])]

def fxImpl (n : Nat) : Nat := n + 1
def fxPlain (n : Nat) : Nat := n * 2

/-! ## Environment checks -/

/-- Fail the build unless `c` reads as `expected` and classifies as `cls`. -/
def expectFact (c : Name) (expected : InitCallFact) (cls : InitClass) : CoreM Unit := do
  let f := readInitCallFact (← getEnv) c
  unless f == expected do
    throwError "readInitCallFact {c}: got {repr f}, expected {repr expected}"
  unless initClassOfFact f == cls do
    throwError "initClass {c}: got {repr (initClassOfFact f)}, expected {repr cls}"

/-- Fail the build unless `c` classifies as `cls`, and check the fail-closed invariant. -/
def expectClass (c : Name) (cls : InitClass) : CoreM Unit := do
  let env ← getEnv
  let got := initClassOf env c
  unless got == cls do
    throwError "initClass {c}: got {repr got} ({(initReasonOf env c).tag}), expected {repr cls}"
  if got == .leanBody && (isExtern env c || (Compiler.getImplementedBy? env c).isSome) then
    throwError "initClass {c}: leanBody with a foreign implementation"

def factOf (ext : Bool) (sym : Option String) (impl : Option Name) (lcnf : Bool) : InitCallFact :=
  { inEnv := true, hasExtern := ext, externSym? := sym, implementedBy? := impl, hasLCNF := lcnf }

-- Run all foreign fixture registrations, attribute checks, §3.4 differential check (`fxSpec`
-- kernel body `fun _ => 0` vs `implemented_by` `fxImpl` where `fxImpl 5 = 6`), and `expectFact`
-- assertions inside `withoutModifyingEnv` so no foreign fixtures persist into the `.olean`.
#eval show CoreM Unit from Lean.withoutModifyingEnv do
  for (s, ty, v, es) in externFixtures do
    addFixture (fxName s) ty v true (ext? := some { entries := es })
  -- Lean body `0`, compiled implementation `fxImpl` (`n + 1`): the two bodies differ.
  addFixture (fxName "fxSpec") natFn1 const0Fn1 false (impl? := some ``fxImpl)
  let env ← getEnv
  for (s, _, _, d) in externFixtures do
    unless (getExternAttrData? env (fxName s)).map (·.entries) == some d do
      throwError "fixture {s}: foreign attribute data not set"
  unless Compiler.getImplementedBy? env (fxName "fxSpec") == some ``fxImpl do
    throwError "fixture fxSpec: implementation not set"
  -- Differential vector killing the §3.4 mutant: kernel reduces `fxSpec 5` to `0`, while the
  -- `implemented_by` target `fxImpl` evaluates `fxImpl 5 == 6`.
  let (defEq0, _) ← (Lean.Meta.isDefEq
    (mkApp (mkConst (fxName "fxSpec")) (mkNatLit 5)) (mkNatLit 0)).run {} {}
  unless defEq0 do
    throwError "fixture fxSpec: kernel reduction fxSpec 5 = 0 failed"
  unless fxImpl 5 == 6 do
    throwError "fixture fxImpl: compiled value fxImpl 5 == 6 failed"
  -- Local fixtures: every `@[extern]` and `@[implemented_by]` shape.
  expectFact (fxName "fxStdInTable") (factOf true (some "lean_nat_add") none true) .tableEntry
  expectFact (fxName "fxStdNotInTable") (factOf true (some "my_unknown_c_sym") none true) .unsupported
  expectFact (fxName "fxInline") (factOf true none none true) .unsupported
  expectFact (fxName "fxCppOnly") (factOf true none none true) .unsupported
  expectFact (fxName "fxSpec") (factOf false none (some ``fxImpl) false) .unsupported

-- Guard: none of the foreign fixtures leaked into the persistent module environment / `.olean`.
#eval show CoreM Unit from do
  let env ← getEnv
  for s in ["fxStdInTable", "fxStdNotInTable", "fxInline", "fxCppOnly", "fxSpec"] do
    if env.contains (fxName s) then
      throwError "fixture {s} leaked into persistent environment"

-- `Array.foldlM` is `@[implemented_by Array.foldlMUnsafe]`, has no LCNF of its own and is
-- `unsupported`; the proof-side fact `arrayFoldlMFact` is exactly what the environment says.
#eval expectFact ``Array.foldlM (factOf false none (some ``Array.foldlMUnsafe) false) .unsupported
#eval show CoreM Unit from do
  unless readInitCallFact (← getEnv) ``Array.foldlM == arrayFoldlMFact do
    throwError "arrayFoldlMFact drifted from the environment"

-- `IO.FS.Handle.putStr` is `@[extern "lean_io_prim_handle_put_str"]`, a key of `ioRuntimeTable`.
#eval expectFact ``IO.FS.Handle.putStr
  (factOf true (some "lean_io_prim_handle_put_str") none true) .tableEntry

-- `Nat.add` is `@[extern "lean_nat_add"]`, a key of `natRuntimeTable`.
#eval expectFact ``Nat.add (factOf true (some "lean_nat_add") none true) .tableEntry

-- Non-foreign local declarations and missing constant.
#eval expectFact ``fxImpl (factOf false none none true) .leanBody
#eval expectFact ``fxPlain (factOf false none none true) .leanBody
#eval expectFact `LeanNative.Tests.H3InitClassTests.noSuchConstant
  { inEnv := false, hasExtern := false, externSym? := none, implementedBy? := none, hasLCNF := false }
  .unsupported

-- Census qualifiers (§1.1): one or more real constants per qualifier, classes read from the
-- environment (no attribute is assumed here: `expectClass` re-checks the fail-closed invariant).
#eval show CoreM Unit from do
  for (c, cls) in [
      (``Std.HashMap.insert, InitClass.leanBody), (``List.length, .leanBody), (``List.map, .leanBody),
      (``IO.println, .leanBody), (``IO.getStdout, .tableEntry), (``Nat.sub, .tableEntry),
      (``Nat.repr, .unsupported), (``USize.ofNat, .unsupported), (``System.FilePath.join, .leanBody),
      (``Array.foldl, .leanBody), (``Array.push, .tableEntry), (``Array.size, .tableEntry),
      (``Array.mapM, .unsupported), (``Lean.Name.hash, .unsupported),
      (``String.append, .tableEntry), (``String.length, .tableEntry), (``Bool.and, .unsupported),
      (``Prod.fst, .unsupported), (``ByteArray.push, .tableEntry), (``ByteArray.get!, .tableEntry),
      (``Nat.log2, .unsupported)] do
    expectClass c cls

/-! ## Kernel-checked classifier facts -/

theorem extern_noSym_unsupported (inTable : String → Bool) (b : Bool) (impl : Option Name) :
    initClassWith inTable (factOf true none impl b) = .unsupported :=
  initClassify_extern_noSym inTable _ rfl rfl

theorem implementedBy_unsupported (inTable : String → Bool) (e : Bool) (s : Option String) (i : Name)
    (b : Bool) : initClassWith inTable (factOf e s (some i) b) = .unsupported :=
  initClassify_implementedBy inTable _ rfl

theorem malformed_sym_unsupported :
    initClassOfFact (factOf false (some "lean_nat_add") none true) = .unsupported := by decide

theorem lean_nat_add_in_table : inInitRuntimeTable "lean_nat_add" = true := by decide

theorem unknown_not_in_table : inInitRuntimeTable "my_unknown_c_sym" = false := by decide

end LeanNative.Tests.H3InitClassTests
