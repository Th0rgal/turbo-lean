import LeanNative.Runtime.ConvBaEmptyRuntime

/-!
# H3.2-PANIC runtime entry (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-PANIC)

One leaf `@[extern]` constant of the pinned `v4.35.0` `Init`, served by the non-extern forwarder
`lean_native_rt_panic_fn_borrowed`:

| Lean name   | C symbol                 | prototype                                                       |
|-------------|--------------------------|-----------------------------------------------------------------|
| `panicCore` | `lean_panic_fn_borrowed` | `lean_object * (b_lean_obj_arg, lean_object *)` (`lean.h:424`)  |

`Init/Prelude.lean`: `@[never_extract, extern "lean_panic_fn_borrowed"] def panicCore {α : Sort u}
[@&Inhabited α] (msg : String) : α := default`. Its impure signature is
`(α : ◾, @&inst : tobj, msg : obj) → tobj`; the erased `α` is dropped (`erasedDropCallees`), so the
shim receives exactly the two `lean.h` arguments.

**`object.cpp` (pinned `v4.35.0`).** `lean_panic_fn_borrowed(d, msg)` is `lean_inc(d); return
lean_panic_fn(d, msg)`, and `lean_panic_fn(d, msg)` is `lean_panic_impl(cstr msg); lean_dec(msg);
return d`. The model `rtPanicFnBorrowed` is exactly the heap part: `inc d`, `dec msg`, return `d`.

**Unmodelled side effects (trusted base T9).** `lean_panic_impl` prints the message on stderr
(unless `lean_set_panic_messages(false)`), may print a backtrace (`LEAN_BACKTRACE`), calls `abort()`
under `LEAN_ABORT_ON_PANIC`, and `std::exit(1)` under `lean_set_exit_on_panic(true)`. None of these
is observable in the LNIR value/heap semantics; a run that aborts or exits produces no result, so
the model over-approximates it by the returned default.

**Ownership.** `d` is borrowed (the caller keeps its reference; the result is a fresh reference
obtained by `lean_inc`), `msg` is owned (consumed). A tagged scalar default (`lean_box(n)`) is a
valid `tobj`: `lean_inc` of a scalar is a no-op. Any other value is a `typeError` (fail-closed).
The non-borrowed `lean_panic_fn` (which consumes `d`) is deliberately *not* an entry.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- A `tobj` value accepted as a panic default: a heap reference or a tagged scalar word. -/
def panicDefaultOk : Val → Bool
  | .objPtr _ => true
  | .u64 w => w &&& 1 == 1
  | _ => false

/-- `lean_panic_fn_borrowed` (`object.cpp:204`): `inc` the borrowed default, consume the owned
    message, return the default. Stderr / abort / exit effects are unmodelled (T9). -/
def rtPanicFnBorrowed : FnSem := fun args st =>
  match args with
  | [d, .objPtr m] =>
    if panicDefaultOk d then
      match incRefVal st d with
      | .ok st₁ =>
        match decRefVal st₁ (.objPtr m) with
        | .ok st₂ => .ok (d, st₂)
        | .error e => .error e
      | .error e => .error e
    else .error (.typeError "lean_panic_fn_borrowed: default is not a tobj")
  | [_, _] => .error (.typeError "lean_panic_fn_borrowed: message is not an object")
  | _ => .error (.typeError "lean_panic_fn_borrowed expects 2 arguments")

/-! ## Closed `PanicSym` enumeration -/

/-- Closed enumeration of the H3.2-PANIC entries. -/
inductive PanicSym where
  | panicFnBorrowed
  deriving Repr, DecidableEq, Inhabited

namespace PanicSym

/-- C name without the `lean_` prefix. -/
def stem : PanicSym → String
  | .panicFnBorrowed => "panic_fn_borrowed"

def sym (r : PanicSym) : String := "lean_" ++ r.stem

def shim (r : PanicSym) : String := "lean_native_rt_" ++ r.stem

/-- C prototype (pinned `v4.35.0`, `lean.h:424`): borrowed default, owned message, owned result. -/
def sig : PanicSym → AbiSig
  | .panicFnBorrowed => ⟨[.borrowed, .owned], .owned⟩

/-- Reference semantics. -/
def sem : PanicSym → FnSem
  | .panicFnBorrowed => rtPanicFnBorrowed

def entry (r : PanicSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem⟩

def all : List PanicSym := [.panicFnBorrowed]

theorem mem_all (r : PanicSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option PanicSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : PanicSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

def cHead (r : PanicSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : PanicSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

/-- A plain forwarder. -/
def cDef (r : PanicSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py` (`entries`). -/
def json (r : PanicSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end PanicSym

/-- The closed H3.2-PANIC table. -/
def panicRuntimeTable : RuntimeTable :=
  fun s => (PanicSym.ofSym? s).map PanicSym.entry

/-- Decidable membership of a `lean.h` symbol (`lean_panic_fn` is not a member). -/
def inPanicRuntimeTable (s : String) : Bool := (PanicSym.ofSym? s).isSome

/-! ## Drift-checked C shim with the H3.2-PANIC forwarder -/

/-- Lines of `lean_native_rt.c`: the H3.2-CONV-BA-EMPTY shim, then one forwarder per `PanicSym`. -/
def emitShimLinesPanic : List String :=
  shimHeader ++ shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ shimFooter

def emitShimPanic : String := "\n".intercalate emitShimLinesPanic ++ "\n"

/-- The `sig` export with the `Int`, H3.2-REPR-NAME, H3.2-CONV-BA-EMPTY and H3.2-PANIC entries. -/
def emitTableJsonPanic : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json) ++ "\n]}\n"

/-- Every H3.2-PANIC shim definition is emitted. -/
theorem emitShimPanic_defs (r : PanicSym) : r.cDef ∈ emitShimLinesPanic := by
  cases r <;> simp [emitShimLinesPanic, PanicSym.all]

/-- The H3.2-CONV-BA-EMPTY shim definitions are kept. -/
theorem emitShimPanic_cb_defs (r : CbSym) : r.cDef ∈ emitShimLinesPanic := by
  cases r <;> simp [emitShimLinesPanic, CbSym.all]

/-! ## H3.2-PANIC-DEFAULTS (Slice 31): the nullary-constructor default shim

`RealLCNFBridge` lowers a nullary constructor (`Name.anonymous`, `Option.none`, `List.nil`,
`Unit.unit`, all `ctor_0`) to the untagged word `cidx` (`.u64 0`), which `lean_panic_fn_borrowed`
must never `lean_inc`. The trusted pre-pass `PanicNullaryFusion` therefore rewrites
`panicCore ◾ d msg`, with `d` bound to a `cidx = 0` nullary constructor, to the synthetic callee
`panicNullaryCallee d msg`, served by the derived shim

```
lean_native_rt_panic_fn_nullary(b_lean_obj_arg a0, lean_obj_arg a1)
  { (void)lean_panic_fn(lean_box(0), a1); return a0; }
```

`lean_panic_fn(d, msg)` (`object.cpp`) reports the message, `lean_dec(msg)` and returns `d`; with
`d = lean_box(0)` (a scalar) nothing else is reference-counted. `a0` is borrowed and returned as is
(no `lean_inc`; the bridge word `0` is not a heap pointer). The model `rtPanicFnNullary` is exactly
the heap part: only the default word `0` is accepted, the owned message is consumed, the default is
returned. The stderr / abort / exit effects are those of T9. -/

/-- The derived nullary-default shim: accept only the bridge word `0` (a `cidx = 0` nullary
    constructor), consume the owned message, return the default unchanged (no `inc`). -/
def rtPanicFnNullary : FnSem := fun args st =>
  match args with
  | [.u64 w, .objPtr m] =>
    if w == 0 then
      match decRefVal st (.objPtr m) with
      | .ok st₁ => .ok (.u64 0, st₁)
      | .error e => .error e
    else .error (.typeError "lean_native_rt_panic_fn_nullary: default is not the nullary word 0")
  | [_, .objPtr _] => .error (.typeError "lean_native_rt_panic_fn_nullary: default is not the nullary word 0")
  | [_, _] => .error (.typeError "lean_native_rt_panic_fn_nullary: message is not an object")
  | _ => .error (.typeError "lean_native_rt_panic_fn_nullary expects 2 arguments")

/-- The `lean.h` helper the derived shim is built from. -/
def panicNullaryUses : String := "lean_panic_fn"

/-- The non-extern derived shim. -/
def panicNullaryShim : String := "lean_native_rt_panic_fn_nullary"

/-- Shim prototype: borrowed default, owned message, owned result. -/
def panicNullarySig : AbiSig := ⟨[.borrowed, .owned], .owned⟩

def panicNullaryCHead : String :=
  s!"LEAN_EXPORT {panicNullarySig.ret.cName} {panicNullaryShim}({cParams panicNullarySig.args})"

def panicNullaryCDef : String :=
  s!"{panicNullaryCHead} \{ (void){panicNullaryUses}(lean_box(0), a1); return a0; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py` (`derived`): `lean_panic_fn` consumes
    both its arguments (`lean.h:423`, unannotated `lean_object *`). -/
def panicNullaryJson : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (panicNullarySig.args.map (q ∘ ArgMode.cName))
  s!"\{\"shim\": {q panicNullaryShim}, \"uses\": {q panicNullaryUses}, " ++
    s!"\"uses_args\": [\"lean_obj_arg\", \"lean_obj_arg\"], \"args\": [{args}], " ++
    s!"\"ret\": {q panicNullarySig.ret.cName}}"

#guard panicNullaryCDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_panic_fn_nullary(b_lean_obj_arg a0, lean_obj_arg a1) " ++
    "{ (void)lean_panic_fn(lean_box(0), a1); return a0; }"

#guard PanicSym.cDef .panicFnBorrowed ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_panic_fn_borrowed(b_lean_obj_arg a0, lean_obj_arg a1) { return lean_panic_fn_borrowed(a0, a1); }"
#guard inPanicRuntimeTable "lean_panic_fn_borrowed" && !inPanicRuntimeTable "lean_panic_fn" &&
  !inPanicRuntimeTable "lean_panic"

end LeanNative.Runtime
