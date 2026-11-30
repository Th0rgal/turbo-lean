import Lean
import LeanNative.Proofs.H3.InitCallSoundness

/-!
# H3.2-X `Init` call classification tests

Every expected fact below is read from the elaborating `v4.35.0` environment by
`readInitCallFact` and compared with the expected value; a toolchain whose attributes differ fails
the build. Local fixtures cover the `@[extern]` shapes that `Init` does not use at `v4.35.0`
(`inline`, backend-specific), which must never be `leanBody`; a bare `@[extern]` (`adhoc`) cannot
be C-emitted by `lake build`, so that shape is covered by `extern_noSym_unsupported`.
-/

namespace LeanNative.Tests.H3InitClassTests

open Lean LeanNative.Runtime LeanNative.Proofs.H3.InitCallSoundness

/-! ## Fixtures -/

@[extern "lean_nat_add"] opaque fxStdInTable : Nat → Nat → Nat
@[extern "my_unknown_c_sym"] opaque fxStdNotInTable : Nat → Nat
@[extern c inline "#1 + 1"] opaque fxInline : Nat → Nat
@[extern cpp "foo_cpp"] opaque fxCppOnly : Nat → Nat
def fxImpl (n : Nat) : Nat := n + 1
/-- Lean body `0`, compiled implementation `n + 1`: the two bodies differ. -/
@[implemented_by fxImpl] def fxSpec (_n : Nat) : Nat := 0
def fxPlain (n : Nat) : Nat := n * 2

/-! ## Differential vector killing the §3.4 mutant

The kernel (the Lean body a `leanBody` classification would compile) and the compiled evaluator
(the `@[implemented_by]` body Lean actually runs) disagree on `fxSpec 5`. -/

theorem fxSpec_kernel : fxSpec 5 = 0 := rfl
#guard fxSpec 5 == 6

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

-- Local fixtures: every `@[extern]` shape.
#eval expectFact ``fxStdInTable (factOf true (some "lean_nat_add") none true) .tableEntry
#eval expectFact ``fxStdNotInTable (factOf true (some "my_unknown_c_sym") none true) .unsupported
#eval expectFact ``fxInline (factOf true none none true) .unsupported
#eval expectFact ``fxCppOnly (factOf true none none true) .unsupported
#eval expectFact ``fxSpec (factOf false none (some ``fxImpl) false) .unsupported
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
      (``Prod.fst, .unsupported), (``ByteArray.push, .unsupported)] do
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
