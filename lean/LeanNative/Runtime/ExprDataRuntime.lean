import LeanNative.Runtime.PanicRuntime
import LeanNative.Runtime.MixHash

/-!
# H3.2-EXPRDATA runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-EXPRDATA)

Three `extern` constants of the pinned `v4.35.0` `Lean` core that pack the cached `Expr.Data` /
`Level.Data` word. Their C symbols are exported by `libleanshared` (`T` in `nm -D`) but have **no**
`lean.h` prototype, so each is served by a derived shim `lean_native_rt_<stem>` whose body is built
from `lean.h` primitives only (`lean_is_scalar`, `lean_unbox`, `lean_internal_panic`,
`lean_uint64_mix_hash`), the pattern of the derived `lean_native_rt_system_platform_nbits`:

| Lean name          | C symbol                 | C signature (`Lean/Expr.lean`, `Lean/Level.lean`)                     |
|--------------------|--------------------------|-----------------------------------------------------------------------|
| `Lean.Expr.mkData` | `lean_expr_mk_data`      | `uint64_t (uint64_t, lean_obj_arg, uint32_t, uint8_t ×4)`             |
| `Lean.Level.mkData`| `lean_level_mk_data`     | `uint64_t (uint64_t, lean_obj_arg, uint8_t, uint8_t)`                 |
| `Lean.Expr.mkAppData` | `lean_expr_mk_app_data` | `uint64_t (uint64_t, uint64_t)`                                     |

**Layout (`Lean/Expr.lean:119-131`).** `Expr.Data` is `hash:32 | approxDepth:8 | hasFVar | hasExprMVar
| hasLevelMVar | hasLevelParam | (4 unused) | looseBVarRange:20`; `Level.Data` is `hash:32 | hasMVar |
hasParam | (6 unused) | depth:24`.

* `mkData h lbr d f₀ f₁ f₂ f₃` = `(h & 0xffffffff) | (min d 255) << 32 | f₀ << 40 | f₁ << 41 | f₂ << 42
  | f₃ << 43 | unbox lbr << 44`.
* `Level.mkData h depth m p` = `(h & 0xffffffff) | m << 32 | p << 33 | unbox depth << 40`.
* `mkAppData f a` = `(mixHash f a & 0xffffffff) | (min (max dF dA) 254 + 1) << 32 | (f | a) & 0xf << 40
  | max (f >> 44) (a >> 44) << 44`, with `dX = (X >> 32) & 0xff`.

The three formulas were checked against the real `libleanshared` symbols on 2·10⁶ random inputs (and
every depth edge `0/254/255`) with zero disagreements; `scripts/h3_runtime_sig_check.py` (step 11)
repeats a differential on every run.

**Fail-closed domain.** The real functions call `lean_internal_panic` (process exit, rc 1) on a
`looseBVarRange ≥ 2^20` ("too many bound variables") or a `depth ≥ 2^24` ("universe level depth is
too big"); the model rejects those inputs, a non-scalar `Nat` (a big `Nat` is far above either
bound), and a flag word other than `0/1` (the real function does not mask it: a flag `2` would
corrupt the neighbouring bit). The derived shims panic on the same inputs, so a run that the model
accepts never reaches a panic. `mkAppData` is total.

`Lean.Expr.data` is **not** an entry: `lean.h:3426` declares `lean_expr_data(lean_obj_arg)` (owned)
while the Lean declaration borrows its `@& Expr` (impure borrow flags `[true]`).
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Word formulas -/

/-- A `uint8_t` Boolean flag word: `0`/`1` (or an `i1` value); anything else is out of the domain. -/
def edFlag? : Val → Option UInt64
  | .u64 w => if w ≤ 1 then some w else none
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-- `lean_expr_mk_data` on in-range arguments. -/
def exprMkDataWord (h lbr d f₀ f₁ f₂ f₃ : UInt64) : UInt64 :=
  (h &&& (0xffffffff : UInt64)) ||| ((if d < 255 then d else 255) <<< 32) ||| (f₀ <<< 40) ||| (f₁ <<< 41) |||
    (f₂ <<< 42) ||| (f₃ <<< 43) ||| (lbr <<< 44)

/-- `lean_level_mk_data` on in-range arguments. -/
def levelMkDataWord (h depth m p : UInt64) : UInt64 :=
  (h &&& (0xffffffff : UInt64)) ||| (m <<< 32) ||| (p <<< 33) ||| (depth <<< 40)

/-- `lean_expr_mk_app_data` (total). -/
def exprMkAppDataWord (f a : UInt64) : UInt64 :=
  let df : UInt64 := (f >>> 32) &&& 0xff
  let da : UInt64 := (a >>> 32) &&& 0xff
  let d := if df < da then da else df
  let d' := if d < 254 then d else 254
  let rf := f >>> 44
  let ra := a >>> 44
  (mixHashExact f a &&& (0xffffffff : UInt64)) ||| ((d' + 1) <<< 32) ||| ((f ||| a) &&& (0x00000f0000000000 : UInt64)) |||
    ((if rf < ra then ra else rf) <<< 44)

/-! ## Reference semantics -/

/-- `lean_expr_mk_data`: owned tagged `looseBVarRange` (`< 2^20`), `uint32_t` depth, four flags. -/
def rtExprMkData (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [.u64 h, l, .u64 d, a, b, c, e] =>
    match idxOf arch l, edFlag? a, edFlag? b, edFlag? c, edFlag? e with
    | some n, some f₀, some f₁, some f₂, some f₃ =>
      if n < 2 ^ 20 then
        if d.toNat < 2 ^ 32 then .ok (.u64 (exprMkDataWord h n.toUInt64 d f₀ f₁ f₂ f₃), st)
        else .error (.typeError "lean_expr_mk_data: approxDepth exceeds uint32_t")
      else .error (.typeError "lean_expr_mk_data: too many bound variables")
    | none, _, _, _, _ => .error (.typeError "lean_expr_mk_data: non-scalar looseBVarRange")
    | _, _, _, _, _ => .error (.typeError "lean_expr_mk_data: flag is not 0/1")
  | _ => .error (.typeError "lean_expr_mk_data expects 7 arguments")

/-- `lean_level_mk_data`: owned tagged depth (`< 2^24`), two flags. -/
def rtLevelMkData (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [.u64 h, dp, a, b] =>
    match idxOf arch dp, edFlag? a, edFlag? b with
    | some n, some m, some p =>
      if n < 2 ^ 24 then .ok (.u64 (levelMkDataWord h n.toUInt64 m p), st)
      else .error (.typeError "lean_level_mk_data: universe level depth is too big")
    | none, _, _ => .error (.typeError "lean_level_mk_data: non-scalar depth")
    | _, _, _ => .error (.typeError "lean_level_mk_data: flag is not 0/1")
  | _ => .error (.typeError "lean_level_mk_data expects 4 arguments")

/-- `lean_expr_mk_app_data`: two `uint64_t` words. -/
def rtExprMkAppData : FnSem := fun args st =>
  match args with
  | [.u64 f, .u64 a] => .ok (.u64 (exprMkAppDataWord f a), st)
  | _ => .error (.typeError "lean_expr_mk_app_data expects two uint64_t arguments")

/-! ## Closed `ExprDataSym` enumeration -/

/-- Closed enumeration of the three H3.2-EXPRDATA entries. -/
inductive ExprDataSym where
  | exprMkData | levelMkData | exprMkAppData
  deriving Repr, DecidableEq, Inhabited

namespace ExprDataSym

/-- C name without the `lean_` prefix. -/
def stem : ExprDataSym → String
  | .exprMkData => "expr_mk_data" | .levelMkData => "level_mk_data" | .exprMkAppData => "expr_mk_app_data"

def sym (r : ExprDataSym) : String := "lean_" ++ r.stem

def shim (r : ExprDataSym) : String := "lean_native_rt_" ++ r.stem

/-- C signature of the exported symbol (pinned `v4.35.0`): the `Nat` argument is owned (no `@&`),
    `UInt64`/`UInt32`/`Bool` are unboxed. -/
def sig : ExprDataSym → AbiSig
  | .exprMkData =>
    ⟨[.scalar .u64, .owned, .scalar .u32, .scalar .u8, .scalar .u8, .scalar .u8, .scalar .u8], .scalar .u64⟩
  | .levelMkData => ⟨[.scalar .u64, .owned, .scalar .u8, .scalar .u8], .scalar .u64⟩
  | .exprMkAppData => ⟨[.scalar .u64, .scalar .u64], .scalar .u64⟩

/-- Reference semantics. -/
def sem (arch : TargetArch) : ExprDataSym → FnSem
  | .exprMkData => rtExprMkData arch
  | .levelMkData => rtLevelMkData arch
  | .exprMkAppData => rtExprMkAppData

/-- Every entry is derived: the symbols have no `lean.h` prototype. -/
def isDerived (_ : ExprDataSym) : Bool := true

/-- The `lean.h` helper the derived body is checked against (`h3_runtime_sig_check.py`). -/
def uses : ExprDataSym → String × List String
  | .exprMkData | .levelMkData => ("lean_unbox", ["b_lean_obj_arg"])
  | .exprMkAppData => ("lean_uint64_mix_hash", ["uint64_t", "uint64_t"])

def entry (arch : TargetArch) (r : ExprDataSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List ExprDataSym := [.exprMkData, .levelMkData, .exprMkAppData]

theorem mem_all (r : ExprDataSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option ExprDataSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : ExprDataSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

def cHead (r : ExprDataSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

/-- The derived body: the layout formula, and `lean_internal_panic` outside the model's domain. -/
def cBody : ExprDataSym → String
  | .exprMkData =>
    "if (!lean_is_scalar(a1) || lean_unbox(a1) >= ((size_t)1 << 20) || (a3 | a4 | a5 | a6) > 1) " ++
    "lean_internal_panic(\"lean_native_rt_expr_mk_data: argument out of range\"); " ++
    "return (a0 & 0xffffffffULL) | ((uint64_t)(a2 < 255 ? a2 : 255) << 32) | ((uint64_t)a3 << 40) | " ++
    "((uint64_t)a4 << 41) | ((uint64_t)a5 << 42) | ((uint64_t)a6 << 43) | ((uint64_t)lean_unbox(a1) << 44);"
  | .levelMkData =>
    "if (!lean_is_scalar(a1) || lean_unbox(a1) >= ((size_t)1 << 24) || (a2 | a3) > 1) " ++
    "lean_internal_panic(\"lean_native_rt_level_mk_data: argument out of range\"); " ++
    "return (a0 & 0xffffffffULL) | ((uint64_t)a2 << 32) | ((uint64_t)a3 << 33) | " ++
    "((uint64_t)lean_unbox(a1) << 40);"
  | .exprMkAppData =>
    "uint64_t df = (a0 >> 32) & 0xff, da = (a1 >> 32) & 0xff; uint64_t d = df < da ? da : df; " ++
    "if (d > 254) d = 254; uint64_t rf = a0 >> 44, ra = a1 >> 44; " ++
    "return (lean_uint64_mix_hash(a0, a1) & 0xffffffffULL) | ((d + 1) << 32) | " ++
    "((a0 | a1) & 0x00000f0000000000ULL) | ((rf < ra ? ra : rf) << 44);"

def cDef (r : ExprDataSym) : String := s!"{r.cHead} \{ {r.cBody} }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py` (`derived`, with the `lean.h` helper the
    body uses and the exported symbol it must agree with in the ABI probe). -/
def json (r : ExprDataSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  let usesArgs := ", ".intercalate (r.uses.2.map q)
  s!"\{\"shim\": {q r.shim}, \"uses\": {q r.uses.1}, \"uses_args\": [{usesArgs}], " ++
    s!"\"args\": [{args}], \"ret\": {q r.sig.ret.cName}, \"exported\": {q r.sym}}"

end ExprDataSym

/-- The closed H3.2-EXPRDATA table. -/
def exprDataRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (ExprDataSym.ofSym? s).map (·.entry arch)

/-- Decidable membership of an exported symbol (`lean_expr_data` is not a member). -/
def inExprDataRuntimeTable (s : String) : Bool := (ExprDataSym.ofSym? s).isSome

/-! ## Drift-checked C shim with the H3.2-EXPRDATA derived shims -/

/-- Lines of `lean_native_rt.c`: the H3.2-PANIC shim, then one derived shim per `ExprDataSym`, then
    the H3.2-PANIC-DEFAULTS nullary-default shim (Slice 31). -/
def emitShimLinesExprData : List String :=
  shimHeader ++ shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ ExprDataSym.all.map (·.cHead ++ ";") ++
    [panicNullaryCHead ++ ";"] ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ ExprDataSym.all.map ExprDataSym.cDef ++
    [panicNullaryCDef] ++ shimFooter

def emitShimExprData : String := "\n".intercalate emitShimLinesExprData ++ "\n"

/-- The `sig` export with every family up to H3.2-EXPRDATA (all three under `derived`) and the
    H3.2-PANIC-DEFAULTS derived shim (built from `lean_panic_fn`). -/
def emitTableJsonExprData : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json ++ ExprDataSym.all.map ExprDataSym.json ++
      [panicNullaryJson]) ++ "\n]}\n"

/-- Every H3.2-EXPRDATA shim definition is emitted. -/
theorem emitShimExprData_defs (r : ExprDataSym) : r.cDef ∈ emitShimLinesExprData := by
  cases r <;> simp [emitShimLinesExprData, ExprDataSym.all]

/-- H3.2-PANIC-DEFAULTS: the derived nullary-default shim is emitted. -/
theorem emitShimExprData_panic_nullary_def : panicNullaryCDef ∈ emitShimLinesExprData := by
  simp [emitShimLinesExprData]

/-- The H3.2-PANIC shim definition is kept. -/
theorem emitShimExprData_panic_defs (r : PanicSym) : r.cDef ∈ emitShimLinesExprData := by
  cases r <;> simp [emitShimLinesExprData, PanicSym.all]

/-! ### Test vectors (the real `libleanshared` symbols, pinned `v4.35.0`) -/

#guard exprMkDataWord 0 0 0 0 0 0 0 == 0
#guard exprMkDataWord 0xdeadbeefcafebabe 3 300 1 0 1 0 == 0x35ffcafebabe
#guard levelMkDataWord 2221 0 0 0 == 2221
#guard levelMkDataWord 0xffffffffffffffff 0xffffff 1 1 == 0xffffff03ffffffff
#guard (exprMkAppDataWord 0 0 >>> 32) &&& 0xff == 1
#guard (exprMkAppDataWord ((255 : UInt64) <<< 32) 0 >>> 32) &&& 0xff == 255
#guard inExprDataRuntimeTable "lean_expr_mk_data" && !inExprDataRuntimeTable "lean_expr_data"

end LeanNative.Runtime
