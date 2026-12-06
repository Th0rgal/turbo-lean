# H3.2 / H3.3 runtime objects: architecture spec (`docs/H3_RUNTIME_OBJECTS.md`)

> **Purpose**: the decision record for how `LNIR` represents Lean runtime objects (`Nat`, `String`,
> `Array`/`HashMap`, closures and partial applications, the `IO` world token), where the trusted base
> stops for each, and the acceptance gate of every H3.2/H3.3 leaf PR. It is the design input to the H3
> step "runtime objects (`Nat`, `Array`, `String`, external `Init` calls), where the trusted base is
> really decided; closures and partial application; `IO`" (`roadmap/HORIZONS.md`, "H3 — Later").
>
> **Status**: proposed. It changes no theorem contract in `roadmap/VALIDATION_CONTRACTS.md`, no line of
> `docs/TRUSTED_BASE.md` and no row of `roadmap/HORIZONS.md`. §7 lists the trusted-base entries this
> design adds. They are to be merged into `docs/TRUSTED_BASE.md` §7 by the first leaf that lands code
> (H3.2-0), not here.
>
> **Provenance** (2026-11-28):
> - Code facts are from `main` at `e7097d6e`.
> - Census facts are from `benchmarks/h3_con_leche_census.json` (PR `#509`, scope `exe_closure`,
>   `leanprover/con-leche@501589f5`, `leanprover/lean4:v4.35.0`).
> - Runtime ABI facts are from the pinned toolchain's `include/lean/lean.h` and `src/lean/Init/**`, and
>   from `lean -c` output for a probe file (§1.3).
> - Every claim cites a file and line, or the command that shows it.

---

## 0. Decisions at a glance

| Family | `LNIRType` | `Val` / heap model | Proved in Lean | Trusted C ABI (shim → `lean.h`) | Leaves |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Nat` | `.taggedPtr` (unchanged) | **new** `Val.nat : Nat → Val`, width-free, non-owning, RC no-op | lowering; `rt` entry = `Nat.*` Lean definition (`rfl` laws); RC no-op is sound because no `lean_nat_*` mutates in place | `lean_nat_{add,sub,mul,div,mod,dec_eq,dec_lt,dec_le}`, `lean_uint64_of_nat`, `lean_usize_of_nat`, `lean_uint64_to_nat`, `lean_usize_to_nat`; GMP | H3.2-N1, N2 |
| `String` | `.objPtr` | `HeapObj` with **new** `kind := .string`, `scalarFields = [.str s]` (**new** non-owning payload `Val.str : String → Val`) | lowering; RC/ownership per signature table; `rt` entry = Lean definition where one exists | `lean_mk_string_unchecked`/static literal, `lean_string_{append,push,length,utf8_byte_size,dec_eq,dec_lt,utf8_get,utf8_next,utf8_extract}`; `lean_string_hash` (**opaque oracle**) | H3.2-S1, S2 |
| `Array` (objects) | `.objPtr` (**fixes** today's `.sarray α`) | `HeapObj` with `kind := .array`, elements = `objFields` (owning edges) | lowering; copy-on-write = `lean_ensure_exclusive_array`; release via existing `decRefValsFuel` | `lean_mk_empty_array`, `lean_array_{get_size,fget,get_borrowed,fset,set,push}`, `lean_copy_expand_array` | H3.2-A1 |
| `HashMap`/`HashSet` | none of its own | ordinary Lean code over A1 + recursive inductives (H3.1) + `hash` | the same as any user code (L2/L3 calls) | none beyond A1, S1 (`lean_string_hash`), N2 | H3.2-A2 |
| external `Init` calls | — | closed `RuntimeTable` (§2.2) | classification is total and fail-closed | only names in `RuntimeTable` | H3.2-X |
| Closures / PAP | `.objPtr` | `HeapObj` with `kind := .closure`, `scalarFields = [.fnRef sym, .u64 arity]`, `objFields` = fixed args; **new** `Val.fnRef : String → Val` | lowering of `LetValue.pap` / `.fvar` application; `applyClosure` model; `___boxed` wrapper refines its native function | `lean_alloc_closure`, `lean_closure_set`, `lean_apply_1`…`lean_apply_16`, `lean_apply_n` / `lean_apply_m` (refused in C1) | H3.3-C1, C2 |
| `IO` world | `.unit` (erased) | `EST.Out` = ordinary `.ctor` `HeapObj`; **new** `HeapState.world : WorldModel` | erasure of `Void σ`; `EST.Out` layout; `bind` sequencing | `lean_get_stdout` + stream closure, `lean_io_prim_handle_put_str`; all other IO prims `Unsupported` | H3.3-IO1, IO2 |

Each "new" item is an additive constructor or field with a default, so existing construction sites and
proofs need no change (§2.1). Everything outside the table returns `Unsupported` and goes to the stock
backend, per the H1 rule (`roadmap/HORIZONS.md`, H1: "what the proof does not cover returns
`Unsupported` and is compiled by the stock backend").

---

## 1. Ground truth

### 1.1 What `con-leche` needs (census, `exe_closure`)

1,875 computational declarations out of 3,691, in 124 modules and 56,202 lines. 21 are blocker-free.

| Blocker | Decls | Share | Subcategories (overlapping) | Consequence for this spec |
| :--- | ---: | ---: | :--- | :--- |
| `big_nat` | 1,753 | 93.5% | `nat_type_or_op` 855, `via_type` 1,647 | Most `Nat` is carried in structure fields (`with_nat_field` 95 types), so storing and passing must work before arithmetic does. N1 covers both. |
| `string` | 1,529 | 81.6% | `string` 115, `string_literal` 373, `char` 8, `via_type` 1,472 | Strings are mostly carried, through `ConLeche.Name`. S1 (literals, carry, `==`, `<`, `hash`, `append`) comes first; UTF-8 position ops (S2) come later. |
| `recursive_inductive` | 1,481 | 79.0% | `local` 969 (`ConLeche.{Expr,Level,Name}`), `core_list` 227, `via_type` 1,363 | Prerequisite H3.1 (PR `#508`, reset/reuse core calculus) plus the bridge. This spec assumes it and does not specify it. |
| `array_hashmap` | 1,005 | 53.6% | `array` 208, `byte_array` 185, `hash_map` 41, `hash_set` 7, `via_type` 821 | `ByteArray` is already `.sarray .i8` (`TypesAndSigs.lean:208`). `Array` of objects is the gap (§3.3). |
| `closure_pap` | 718 | 38.3% | `lambda` 383, `higher_order_binder` 193, `via_type` 326 | H3.3-C1/C2. |
| `external_init_call` | 251 | 13.4% | `Std` 53, `List` 44, `IO` 42, `Nat` 34, `USize` 32, `System` 19, `Array` 18, `Lean` 18, `String` 11, `Bool` 10, `Prod` 10, `ByteArray` 7 | A lower bound: dot calls are not resolved. H3.2-X classifies them. |
| `reset_reuse` | 201 | 10.7% | `match_and_rebuild` 199, `manual_exclusive` 2 | H3.1. The array copy-on-write (§3.3) uses the same exclusivity rule. |
| `io` | 86 | 4.6% | `IO` 53, `IO.FS` 13, `IO.Ref` 5, `IO.Promise` 2, `Elab.*` 4, `Std.Mutex`/`Std.Async`/`IO.Process` 1 each, `via_type` 62 | IO1/IO2 cover plain `IO` and stdout. `IO.Ref`, `IO.Promise`, `IO.FS`, `IO.Process`, `Std.Mutex`, `Std.Async` and `Elab` stay `Unsupported`. |

`categories_per_declaration` = `{0: 21, 1: 92, 2: 187, 3: 520, 4: 488, 5: 401, 6: 123, 7: 41, 8: 2}`.
So 1,854 of 1,875 (98.9%) hit at least one blocker and 1,055 (56.3%) hit four or more. **No single
family unlocks a large share on its own.** Leaves are therefore ranked by what they unblock for the
families after them, and each leaf is accepted on its own corpus, not on `con-leche` lowering counts.
The `con-leche` number is the H3 exit metric (§6), not a per-leaf gate.

### 1.2 What `main` has today (`e7097d6e`)

- `LNIRType` (`lean/LeanNative/IR/Types.lean:479`) has `objPtr`, `taggedPtr`, `sarray elem` and
  `rawPtr elem`. It has no string, closure or boxed-array type.
- `Val` (`lean/LeanNative/Semantics/Value.lean:10`) has nine constructors: `u64`, `u256`, `bool`,
  `tuple`, `objPtr`, `sarrayId`, `rawPtrId`, `storageMapId`, `unit`. It has no `Nat`, string or code
  pointer.
- `HeapObj` (`Value.lean:167`) is `{ id, tag, objFields, scalarFields }`. Release is
  `decRefValsFuel` (`Value.lean:392`), which is total-or-error (HEAPOBJ_CONTRACT C5).
- `evalExpr` refuses every extern call: `.call fnName args _retTy isExtern` → `if isExtern then .error
  (.unsupportedCall fnName)` (`lean/LeanNative/Semantics/Eval.lean:392-396`). Non-extern calls go
  through `FuncTable := String → Option FnSem` (`Eval.lean:219`). Ten runtime intrinsics are interpreted
  before that (`builtinCallNames`, `Eval.lean:222`).
- Type lowering (`lowerImpureType`, `lean/LeanNative/IR/BridgeHelpers/TypesAndSigs.lean:177`) maps
  `Nat ↦ .taggedPtr` (`:200`), `ByteArray ↦ .sarray .i8` (`:208`) and **`Array α ↦ .sarray (lower α)`**
  (`:210`). `validateSupportedTypeM` rejects runtime `Nat`, `tobject` and function types with
  `Unsupported` (`TypesAndSigs.lean:339-342`).
- **Finding.** `Array α ↦ .sarray _` is wrong for every `α`. In the runtime, `Array α` is always a
  `lean_array_object` (kind tag `LeanArray = 246`) of boxed `lean_object*` elements, even for
  `Array UInt64`. Only `ByteArray`/`FloatArray` are `LeanScalarArray = 248` (`lean.h:116,118`). An
  `Array`-typed value modelled as an `ArrayBuffer` of packed `UInt64` (`Value.lean:110`) has the wrong
  element layout. This document does not establish whether such a value can reach LLVM emission today.
  H3.2-A1 removes the mapping and adds a regression test (§3.3).
- Closures: `lean/LeanNative/IR/ClosureADT.lean` defunctionalizes *statically known* closures into
  `.allocCtor` plus tag dispatch (C8). It does not model the `lean_closure_object` runtime layout. It
  stays as an optimization for known closures (§3.5).

### 1.3 What the pinned runtime actually does (`v4.36.0`)

Facts from `include/lean/lean.h`:

- Object kinds:
  - `LeanMaxCtorTag 243`, `LeanClosure 245`, `LeanArray 246`, `LeanScalarArray 248`, `LeanString 249`,
    `LeanMPZ 250` (`lean.h:113-120`).
  - `LEAN_MAX_SMALL_NAT = SIZE_MAX >> 1` (`lean.h:1670`): `2^63 − 1` on LP64 and `2^31 − 1` on ILP32
    (`TargetArch.isILP32`).
  - `LEAN_CLOSURE_MAX_ARGS 16` (`lean.h:43`).
- Some ABI entry points are `static inline` and are **not linkable symbols**:
  - `lean_nat_add`, `lean_nat_sub`, `lean_nat_mul`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_dec_*`
    (`lean.h:1713-1831`);
  - `lean_array_get_size`, `lean_array_fget`, `lean_array_get_borrowed`, `lean_array_fset`,
    `lean_array_set` (`lean.h:1075-1176`);
  - `lean_string_length`, `lean_string_utf8_byte_size`, `lean_string_dec_eq`, `lean_string_dec_lt`
    (`lean.h:1513-1559`);
  - `lean_alloc_closure`, `lean_closure_set` (`lean.h:974,988`);
  - `lean_io_result_mk_ok`, `lean_io_mk_world` (`lean.h:3223,3245`).

  Only `lean_nat_big_*`, `lean_array_push`, `lean_copy_expand_array`, `lean_string_{append,push,
  utf8_get,utf8_next,utf8_extract,lt,hash}` and `lean_apply_*` are `LEAN_EXPORT`.

Ownership, from `lean_obj_arg` (owned) vs `b_lean_obj_arg` (borrowed) in `lean.h`, matched by `@&` in
`Init`:

- `Nat.add : (@& Nat) → (@& Nat) → Nat` (`Init/Prelude.lean:1887`).
- `String.append : String → (@& String) → String` (`Init/Data/String/Defs.lean:93`).
- `Array.set! (xs : Array α) (i : @& Nat) (v : α)` (`Init/Data/Array/Set.lean:54`).
- `String.hash` is `opaque`, with no Lean body (`Init/Prelude.lean:4829`). So is
  `Array.get!InternalBorrowed` (`Prelude.lean:3456`).

Calling convention, from `lean -c` on a probe (`def hello (s : String) : IO Unit := IO.println (s ++
"!")`, `def mkAdder (k : Nat) : Nat → Nat := fun x => x + k`, an `Array.set!` use):

- The native `IO` function takes **no world argument**: `lean_object* l_hello(lean_object*)`.
- Its `l_hello___boxed(lean_object*, lean_object*)` takes and ignores the world.
- Through a closure, the world is passed as `lean_box(0)`: `lean_apply_2(putStr, s, lean_box(0))`, where
  `putStr` is field 4 of the `lean_get_stdout()` stream.
- `l_mkAdder___boxed` calls `l_mkAdder` and then `lean_dec`s both args. The native function borrows them
  (inferred), and the boxed wrapper owns them.
- `Array.set!` lowers to `lean_array_set` and `a[i]!` to `lean_array_get_borrowed`. Both are
  `static inline`.
- `EST ε σ α := Void σ → EST.Out ε σ α`, with `EST.Out.ok : α → Void σ → _` and `.error : ε → Void σ → _`
  (`Init/System/ST.lean:68-76`). `Void σ` is erased, so `ok a` is ctor 0 with one object field, which is
  exactly `lean_io_result_mk_ok` (`lean_alloc_ctor(0, 1, 0)`, `lean.h:3245`).

---

## 2. Cross-cutting design

### 2.1 One object model: `HeapObj.kind`

All runtime objects except `Nat` are `HeapObj`s, distinguished by a new field:

```lean
inductive ObjKind where | ctor | closure | array | string
  deriving Repr, DecidableEq, Inhabited, BEq
def ObjKind.leanTag : ObjKind → Option Nat   -- lean.h m_tag of the kind
  | .ctor => none | .closure => some 245 | .array => some 246 | .string => some 249

structure HeapObj where
  id : Nat; tag : Nat; objFields : List Val; scalarFields : List Val
  kind : ObjKind := .ctor          -- NEW, defaulted: every existing `{ id, tag, objFields, scalarFields }` is unchanged
```

```lean
inductive Val where
  | ... (nine existing constructors, unchanged)
  | nat   : Nat → Val      -- NEW (H3.2-N1)
  | str   : String → Val   -- NEW (H3.2-S1), payload only: appears only inside a `.string` object's scalarFields
  | fnRef : String → Val   -- NEW (H3.3-C1), payload only: the code symbol of a `.closure` object
```

Rules:

- **K1.** `Val.owns` is unchanged. `nat`, `str` and `fnRef` own nothing, so `decRefValsFuel` releases
  arrays and closures through `objFields` with no new code.
- **K2.** `lean_native_ctor_tag`, `ctorGetObj`, `ctorGetScalar`, `isExclusive` and reset/reuse accept only
  `kind = .ctor`. Any other kind is `.typeError`. A reuse token from a `.ctor` cell can never become an
  array or closure.
- **K3.** Each new `Val` constructor adds one arm to `Val.beq`, `HeapObj.decEqVal` (with its cross arms)
  and `beq_refl`.
  - `evalIncRef`/`evalDecRef` on `.nat` already take the `some _ => .ok st` branch, so they need no edit.
  - `.str`/`.fnRef` in an environment variable are a `.typeError` in every consuming position. Only
    `.objPtr` of the right kind is a string or closure value.
- **K4.** Model `rc` keeps the HEAPOBJ_CONTRACT "Model vs. runtime" caveat. A string literal or other
  closed constant evaluates to a fresh `rc = 1` object, while the runtime uses a persistent
  `m_rc = 0` static (probe: `l_hello___closed__0_value … .m_rc = 0`). Because every consumer of a
  persistent object copies and never mutates it, the two are observationally equal. The emitter must not
  turn model `rc` into an `m_rc` test.

### 2.2 External calls: a closed `RuntimeTable`

```lean
/-- Reference semantics of one Lean runtime entry point. -/
structure RuntimeEntry where
  sym   : String               -- the lean.h / Init @[extern] name, e.g. "lean_nat_add"
  shim  : String               -- linkable symbol the LLVM backend calls, e.g. "lean_native_rt_nat_add"
  sig   : List ArgMode × RetMode  -- ArgMode := owned | borrowed | scalar ty; RetMode := owned | scalar ty
  sem   : FnSem                -- List Val → HeapState → Except UBError (Val × HeapState)
abbrev RuntimeTable := String → Option RuntimeEntry
```

- **R1.** `evalExpr` handles `.call f args _ true` as `match rt f with | some e => e.sem vals st | none =>
  .error (.unsupportedCall f)`. The `RuntimeTable` is a new explicit argument next to `funcs`. The table
  is a single `def leanRuntimeTable` in a new `lean/LeanNative/Semantics/Runtime/` directory, with one
  file per family. `RealLCNFSemantics` consults **the same** `rt`. The bridge theorem becomes
  `lowerRealLCNFDecl_sound_rt (rt) …`, in the shape of `lowerRealLCNFDecl_sound`
  (`Proofs/RealLCNFBridgeProofs.lean:507`) with `rt` universally quantified. It is therefore relative to
  the runtime, by construction, and does not depend on any entry being correct.
- **R2.** The lowerer emits `isExtern := true` only for `sym ∈ leanRuntimeTable` (one decidable
  membership check). An `@[extern]`/`@[implemented_by]` callee outside the table is `Unsupported`.
- **R3. Ownership is in the table and is proved, not assumed.** For each entry, `sem` must:
  - consume each `owned` argument exactly once, by a `decRef` or by moving it into the result;
  - leave `borrowed` arguments' `rc` unchanged;
  - return a result with exactly one fresh reference.

  This is `theorem rt_respects_sig (e ∈ leanRuntimeTable)`. The lowerer's RC insertion reads `sig`, the
  same object, so the two cannot disagree.
- **R4. `sig` is checked against `lean.h` and `Init`.** `scripts/h3_runtime_sig_check.py` (H3.2-0)
  parses the pinned `lean.h` prototypes (`lean_obj_arg` / `b_lean_obj_arg` / `u_lean_obj_arg` / scalar)
  and the `@&` binders of the matching `Init` `@[extern]` declarations. It fails on any disagreement
  with the exported `sig` JSON (`lean-native runtime-table --json`). This takes signature agreement out
  of the trusted base.
- **R5. Shim.** The LLVM backend never calls a `lean.h` name directly, because the `static inline` ones
  have no symbol (§1.3). It calls `lean_native_rt_<name>`, defined once in
  `crates/turbo-lean/runtime/lean_native_rt.c` (H3.2-0). Each definition is one line that forwards to the
  `lean.h` function of the same name, compiled with `#include <lean/lean.h>` from the pinned toolchain.
  The shim is generated from the table (`lean-native runtime-table --emit-shim`) and is in the trusted
  base (§7, T2).
- **R6. Opaque entries.** Some entries have no Lean definition: `String.hash`, every IO primitive,
  `Array.get!InternalBorrowed`. Their `sem` is a field of an **oracle record** `RtOracle` that is passed to
  `leanRuntimeTable`, for example `hashStr : String → UInt64`. Theorems quantify over the oracle. The
  differential harness instantiates it by calling the real runtime through `@[extern]` from the Lean
  evaluator side. No law about an opaque entry is stated or assumed beyond determinism.

### 2.3 Assurance accounting

By the existing definition, `AssuranceLevel.unverifiedFallback` is "Uses external C/Rust FFI
(`@[extern]`)" (`Types.lean`, `AssuranceLevel`). A declaration whose body calls any `RuntimeTable` entry
is therefore `unverifiedFallback`, and this spec does not redefine that. Coverage reports add one
column, `proved_modulo_runtime`. It holds the declarations whose lowering is covered by
`lowerRealLCNFDecl_sound_rt` and that call only table entries, each listed in
`runtime_externs_assumed`. The H3 exit (§6) counts this column. It is never reported as L4.

### 2.4 Calling convention

- **CC1.** Each lowered decl `f` whose params are not all `owned`-boxed also gets `f___boxed`. In the
  boxed wrapper, every param is `lean_object*` and owned. It unboxes scalars, calls `f` and `decRef`s each
  param that `f` borrows. This matches the probe's `l_mkAdder___boxed`. The wrapper is ordinary `LNIRCode`
  and is proved by the existing call simulation (L2). Only a `___boxed` symbol may appear in `.fnRef`.
- **CC2.** IO decls take no world parameter natively. In `f___boxed`, the world is one extra `.unit`
  param that is ignored. At a closure call site, the world is the immediate `.tuple [.u64 0]`
  (`lean_box(0)`, HEAPOBJ C2.1).

---

## 3. Families

Each subsection gives the representation, the split between proved and trusted, and the leaves. The
gate template that every leaf instantiates is in §4.

### 3.1 `Nat` (93.5%)

**Representation.**
- `LNIRType.taggedPtr`, unchanged. `Val.nat n` for every `n`, with no small/big split in the model: the
  split is a runtime representation (`lean_box` iff `n ≤ LEAN_MAX_SMALL_NAT`, else `LeanMPZ`) that LNIR
  semantics does not observe.
- The type validation rejection of `Nat` (`TypesAndSigs.lean:341`) is lifted for `Nat` only.
- Literals: `LitValue.nat n` lowers to `.call "lean_native_rt_nat_lit" [] .taggedPtr true` when
  `n > LEAN_MAX_SMALL_NAT(arch)`, with `n` carried in the decl's constant pool. Otherwise it lowers to
  `boxScalar` of the `u64`.

**Proved in Lean.**
- Each `rt` entry is the `Init` definition:
  - `rt_nat_add : sem [.nat a, .nat b] st = .ok (.nat (a + b), st)`, and likewise `sub`
    (saturating: `a - b = 0` when `b > a`), `mul`, `div` (`n / 0 = 0`), `mod` (`n % 0 = n`),
    `dec_eq`/`dec_lt`/`dec_le` → `.bool`.
  - All are `rfl`/`simp` facts, which pin the model to `Nat`'s Lean definition.
- **RC is a no-op on `.nat`, and this is sound.** No `lean_nat_*` entry has a `u_lean_obj_arg` or tests
  exclusivity: all `Nat` arguments are `b_lean_obj_arg` (`lean.h:1713-1831`), so sharing is unobservable.
  The obligation is `theorem nat_entries_borrow_all : ∀ e ∈ natEntries, e.sig.1.all (· = .borrowed)`,
  checked against `lean.h` by R4.
- Lowering: `LetValue.fap Nat.add [a, b]` ↦ `.call "lean_nat_add" [a, b] .taggedPtr true`, covered by
  `lowerRealLCNFDecl_sound_rt`.

**Trusted** (§7 T1, T4):
- the small-nat fast paths of `lean.h` and `lean_nat_big_*` / `lean_nat_overflow_mul` on GMP agree with
  `Nat`;
- `lean_uint64_of_nat` is `n % 2^64` (big path `lean_uint64_of_big_nat`);
- `lean_usize_of_nat` is `n % 2^w`.

**Not covered in H3.2 (stays `Unsupported`).** `Nat.pow`, `Nat.log2`, `Nat.testBit`, `Nat.gcd`,
`Nat.repr`. Each is one later table row with the same gate. `Nat.shiftLeft`/`shiftRight` and
`Nat.land`/`lor`/`xor` landed in H3.2-N3 Slice 17 (§6.1).

**Leaves.**
- **H3.2-N1 Nat core.** `Val.nat`; entries `add sub mul div mod dec_eq dec_lt dec_le`; literals; `Nat`
  fields in ctors.
  - Corpus: `tests/h3/nat_core.lean`, ≥ 40 decls. It must include the operand vectors
    `{0, 1, 2^63−2, 2^63−1, 2^63, 2^64−1, 2^64, 2^128+1, 10^40}` × the eight ops, so that every
    small→big and big→small transition is hit, plus `sub` underflow, `div`/`mod` by zero, and a structure
    with two `Nat` fields stored, projected and compared.
  - Mutants: `add→sub` in `rt_nat_add`; `sub` non-saturating; `div0 = 1`.
  - ILP32 leg: `wasm32` evaluator only, with vectors around `2^31`.
- **H3.2-N2 Nat conversions.** `lean_uint64_of_nat`, `lean_usize_of_nat`, `lean_uint64_to_nat`,
  `lean_usize_to_nat`; `Nat.toUInt64`, `UInt64.toNat`, `USize.ofNat`, `USize.toNat`.
  - These unblock `qualified:USize` (32) and the HashMap index (A2).
  - Vectors: `2^64 + 5` → `5`, and `2^64 − 1` round trip.
  - Mutant: `of_nat` saturating instead of wrapping.

### 3.2 `String` (81.6%)

**Representation.**
- `LNIRType.objPtr`. A string value is `.objPtr id`, with
  `HeapObj { kind := .string, tag := 0, objFields := [], scalarFields := [.str s] }`.
- `lowerImpureType` gains `String ↦ .objPtr` and `Char ↦ .i32`. `Char` is `uint32_t` in the ABI
  (`lean_string_push(lean_obj_arg, uint32_t)`, `lean.h:1478`).
- Literals become fresh `rc = 1` objects (K4). The LLVM side emits a persistent static `lean_string_object`
  with the probe's layout (`m_tag = 249`, `m_rc = 0`, `m_size`, `m_capacity`, `m_length`, `m_data`). The
  size and length fields come from a proved Lean function `utf8Layout : String → (size × length)`.

**Ownership.** Taken from `lean.h`:
- `append`: `(owned, borrowed) → owned` (`lean.h:1512`);
- `push`: `(owned, u32) → owned` (`:1456`);
- `length`, `utf8_byte_size`, `dec_eq`, `dec_lt`, `hash`: all borrowed;
- `utf8_get`: `(borrowed, borrowed Nat) → u32` (`:1461`);
- `utf8_next`: `(borrowed, borrowed) → owned Nat`;
- `utf8_extract`: `(borrowed, borrowed, borrowed) → owned` (`:1479,1494`).

**Proved in Lean.**
- Each non-opaque entry equals its `Init` definition on `.str` payloads: `String.append`, `String.push`,
  `String.length`, `String.utf8ByteSize`, `==`, `<`, `String.Pos.Raw.get`, `.next`, `String.extract`.
- `rt_respects_sig` for the `owned` first argument of `append`/`push`. In the model, `rc = 1` mutates the
  payload in place and `rc > 1` copies: inc nothing, dec the source once, allocate a fresh object. This
  mirrors `lean_string_append`'s exclusivity check without trusting it.
- `utf8Layout` matches `String.utf8ByteSize` and `String.length`.

**Trusted.**
- The C implementations agree with the `Init` definitions on valid UTF-8 (T1).
- `lean_string_hash` is an opaque oracle (R6). No law is stated, so `HashMap` correctness never depends
  on a hash law, only on determinism.

**Leaves.**
- **H3.2-S1 String carry + compare + build.** Covers: kind `.string`; `Val.str`; literals (static emit);
  `append`, `push`, `length`, `utf8_byte_size`, `dec_eq`, `dec_lt`, `hash`; `String` fields in ctors (the
  `Name` shape).
  - Corpus: `tests/h3/string_core.lean`, ≥ 40 decls. It must include `""`, ASCII, 2-, 3- and 4-byte
    UTF-8 code points, a 1 MiB built string (push loop, which exercises in-place growth when exclusive),
    an `append` on a shared string (the copy path, with `rc = 2` forced by keeping the original live),
    lexicographic `<` on common prefixes, and `hash` of equal strings built two ways.
  - Mutants: `append` ignores exclusivity (mutates a shared string); `dec_lt` on byte length;
    `utf8Layout` length = byte size.
- **H3.2-S2 UTF-8 positions.** `utf8_get`, `utf8_next`, `utf8_extract`; `String.Pos.Raw` as
  `.taggedPtr` `Nat`.
  - Vectors: positions inside a multi-byte code point (the runtime returns `default`/rounds; the
    reference is the `Init` definition), past-the-end, `extract` with `b > e`.
  - Mutant: `next` += 1 byte instead of the code-point width.

### 3.3 `Array` (objects) and `HashMap` (53.6%)

**Representation.**
- `LNIRType.objPtr`. An array value is `.objPtr id`, with
  `HeapObj { kind := .array, tag := 0, objFields := elems, scalarFields := [] }`.
- `lowerImpureType` line `:210` becomes `Array _ ↦ .objPtr`. `ByteArray`/`FloatArray` stay `.sarray`.
- Elements are owning edges when they are `.objPtr` and immediates otherwise (`.nat`, boxed scalars as
  `.u64` per HEAPOBJ C2). C3 multiplicity holds as is: an array holding the same object twice holds two
  references.

**Ownership** (`lean.h:1075-1215`):
- `get_size`, `fget`, `get_borrowed` borrow the array and the index. `fget` returns an **owned** element
  (an inc of the field). `get_borrowed` returns a borrowed one, and the lowerer must not `decRef` it.
- `fset`/`set` take `(owned arr, borrowed idx, owned val) → owned`;
- `push` takes `(owned, owned) → owned`.

**Copy-on-write model.**
`arrayEnsureExclusive st a`: when `rc a = 1`, it is `a`. Otherwise it allocates `a'` with the same
`objFields`, `incRef`s each owning element once, and `decRef`s `a` once. This is
`lean_ensure_exclusive_array` / `lean_copy_expand_array` (`lean.h:1137-1142`). `fset` is
`ensureExclusive` followed by an in-place slot write. The old element is released through
`decRefValsFuel`.

- Out of bounds: `fset` with `h : i < size` cannot fail. `set!` out of bounds returns the array unchanged
  (the `Init` definition). `get!` out of bounds returns the `Inhabited` default and **does not** model
  the runtime's `lean_panic_fn` message. `panic` output is excluded from the differential comparison.
  Only the value is compared.

**Proved in Lean.**
- Each entry equals the `Init` `Array` definition (`Array.set`, `Array.push`, `Array.size`,
  `Array.getInternal`) on the element list.
- `rt_respects_sig`.
- `arrayEnsureExclusive` preserves the C3 owning-edge count of every object other than `a`.
- Release of an array releases each element exactly once (an instance of C5 totality).

**HashMap / HashSet.**
- No dedicated runtime. `Std.HashMap` is Lean code over `Array` of `AssocList` buckets (recursive
  inductive, H3.1), a `Nat` size, `USize` indexing and `Hashable.hash`.
- A2 adds **no** table entries beyond A1 + N2 + S1 (`lean_string_hash`) and, if a decl calls it,
  `lean_hashmap_mk_idx` (`lean.h:3641`, `(owned Nat, u64) → usize`).
- Correctness is the L2/L3 call proofs applied to `Std` code that lowers through this path.

**Leaves.**
- **H3.2-A1 Object arrays.** Covers: kind `.array`; entries `mk_empty_array`, `get_size`, `fget`,
  `get_borrowed`, `fset`, `set`, `push`, `copy_expand_array`; the `:210` fix.
  - Regression `array_uint64_is_boxed`: lowering `def f (a : Array UInt64) : UInt64 := a[0]!` must
    produce `.objPtr`-typed `a`, never `.sarray`.
  - Corpus: `tests/h3/array_core.lean`, ≥ 40 decls. It must include an exclusive `set` loop (in place,
    which LSan proves leak-free), a shared `set` (copy; the original is unchanged and observed after),
    `push` past capacity, `Array (Array Nat)` nested release, `Array String`, an array holding one object
    twice, and `get!` out of bounds on `Array Nat`.
  - Mutants: `fset` skips `ensureExclusive`; `fget` returns borrowed (missing inc, so ASan
    heap-use-after-free); copy forgets element inc.
- **H3.2-A2 HashMap/HashSet.** Corpus: `tests/h3/hashmap_core.lean`, ≥ 20 decls.
  - Keys `Nat`, `String`, `UInt64`. Covers `insert`, `get?`, `contains`, `erase`, `fold`, and resize past
    the initial bucket count. It includes a `HashMap String Nat` keyed by `Name`-like strings.
  - Mutant: bucket index ignores the high hash bits (still correct: the differential must **agree**, as a
    test that the oracle carries no law); `insert` drops the size increment (must be killed).

### 3.4 External `Init` calls (13.4%)

**H3.2-X Init call classification.**
- For every constant `c` called from a decl that the lowerer sees, the lowerer computes `initClass c ∈`:
  - `{tableEntry, leanBody, unsupported}`.
  - `tableEntry` iff `c` has `@[extern sym]` with `sym ∈ leanRuntimeTable`.
  - `leanBody` iff `c` has no `@[extern]`/`@[implemented_by]` and its LCNF lowers through the proved
    path. It is then compiled **by this compiler** as an ordinary L2/L3 callee in the same module, not
    linked to the stock `libInit` symbol `l_<c>`.
  - `unsupported` otherwise: the caller is `Unsupported`.
- Linking the stock `libInit` `l_<c>` would put Lean's own code generator in the trusted base. That is a
  separate, opt-in fallback, `stock_init_link`, with assurance `unverifiedFallback`. It is **not** part of
  H3.2.
- Gate:
  - `lean-native eval-lcnf --json` on `tests/h3/init_calls.lean` (≥ 1 decl per census qualifier: `Std`,
    `List`, `Nat`, `USize`, `Array`, `String`, `Bool`, `Prod`, `ByteArray`) gives `mismatch_count == 0`.
  - A generated `benchmarks/h3_init_call_classes.json` lists `{c, class, reason}` for every `Init`
    constant reachable from `con-leche` `exe_closure`, with no entry missing (schema check).
- Mutant: `initClass` returns `leanBody` for an `@[implemented_by]` constant (must be killed by a
  differential vector where the two bodies differ, e.g. `Array.foldl` / `implemented_by` loop).
- Status (H3.2-X landed):
  - Classifier: `lean/LeanNative/Runtime/InitCalls.lean`. `readInitCallFact` is the only
    `Environment` reader (`Lean.isExtern`, `getExternAttrData?`, `implementedByAttr`); `hasExtern` and
    `externSym?` are separate, so an `@[extern]` without a plain C symbol is never `leanBody`
    (`initClassify_extern_ne_leanBody`). `initClassify_leanBody_iff` / `_tableEntry_iff` state the
    contract; `initClassOf_leanBody_noForeign` lifts it to the real environment.
  - Bridge: `buildRealBridgeCtxM` admits a local callee only when `initClassOf = leanBody`;
    `LCNFDeclMetadata` carries `hasForeignImpl` / `initReason`, and a declaration with
    `@[implemented_by]` is rejected like an `@[extern]` one.
  - Mutant: `Proofs/H3/InitCallSoundness.mutantImplLeanBody_killed` (on the environment-checked fact of
    `Array.foldlM`), plus the differential vector `fxSpec 5` (kernel `0`, compiled `6`) in
    `Tests/H3InitClassTests.lean`.
  - Gate 1: `tests/h3/init_calls.lean` gives `mismatch_count == 0` (4 decls compared; the other 9 are
    refused by the proved path, never miscompiled).
  - Gate 2: `benchmarks/h3_init_call_classes.json` (`scripts/h3_init_call_classes.{lean,py}`, checked by
    contract step 3c) walks the LCNF call graph from every `con-leche` declaration with LCNF in the
    `Main` closure and classifies each reached non-`con-leche` constant with the bridge's classifier.

### 3.5 Closures and partial application (38.3%)

**Representation.**
- `LNIRType.objPtr`. A closure value is `.objPtr id`, with
  `HeapObj { kind := .closure, tag := 0, objFields := fixed, scalarFields := [.fnRef sym, .u64 arity] }`.
  Here `sym` is a `___boxed` symbol (CC1) and `fixed.length < arity ≤ 16`.
- Function types are lifted from the `validateSupportedTypeM` rejection (`TypesAndSigs.lean:341`).
- `LetValue.pap f args` ↦ `.call "lean_native_rt_alloc_closure" …` followed by `closure_set` of each
  arg.
- `LetValue.fvar g args` (applying an unknown function value) ↦ `.call "lean_apply_<n>" (g :: args)
  .objPtr true` for `1 ≤ n ≤ 16`.
- Known closures keep `ClosureADT.specializeKnownClosure`. The proof obligation is that the specialized
  direct call refines `applyClosure` on the allocated closure.

**Apply model** (`applyClosure fuel funcs rt st c args`, Lean, total-or-error). Let `k = fixed.length`,
`a = arity`, `n = args.length`, all args owned, `c` owned.
- `k + n < a`: allocate a new closure with `fixed ++ args`, `incRef` each `fixed` owning edge, and
  `decRef c`.
- `k + n = a`: `incRef` each `fixed` owning edge, `decRef c`, then call `funcs sym (fixed ++ args)`.
  The callee is a `___boxed` wrapper, which owns all args.
- `k + n > a`: saturate with the first `a − k` args as above, then `applyClosure` the result to the
  remaining args. This uses one fuel unit, and a non-closure result is `.typeError`.

**Proved in Lean.**
- Lowering of `pap`/`fvar`-application.
- `applyClosure` respects ownership (each arg consumed once, `c` consumed once).
- `___boxed` wrapper refinement (CC1).
- `specializeKnownClosure` refinement.
- `applyClosure` with `k + n = a` and `fixed = []` equals a direct call. This lemma links H3.3 to L2.

**Trusted** (T1): `lean_apply_<n>` dispatch in `libleanrt` implements `applyClosure`, including the
under- and over-application split. `lean_alloc_closure` / `lean_closure_set` layout (inline, through the
shim).

**Leaves.**
- **H3.3-C1 Exact-arity closures.**
  - Covers: kind `.closure`; `Val.fnRef`; `___boxed` emission; `alloc_closure`, `closure_set`,
    `apply_1`…`apply_16` restricted to `k + n = a`. Every other case is `Unsupported` at lowering when
    `k`, `n` and `a` are static. When they are not static, the model's `applyClosure` still handles all
    cases. Arity above 16 is `Unsupported`.
  - Corpus: `tests/h3/closure_exact.lean`, ≥ 30 decls. It must include a closure capturing a `Nat`, a
    `String` and an `Array`; `List.map`/`Array.map` with a lambda; a closure stored in a structure field
    and applied twice (shared, `rc = 2`); a closure over a borrowed param (the boxed wrapper must `dec`);
    and arity 16.
  - Mutants: boxed wrapper omits the `dec` of a borrowed param (LSan leak); `applyClosure` forgets the
    `fixed` inc (ASan UAF on the shared closure).
- **H3.3-C2 Partial and over-application.** Removes the `k + n = a` restriction. Adds `lean_apply_n` /
  `lean_apply_m` for `n > 16` only if the corpus needs it; otherwise they stay `Unsupported`.
  - Corpus: `tests/h3/closure_pap.lean`, ≥ 30 decls. It must include a curried 3-arg function applied
    1+1+1, 2+1 and 1+2; over-application returning a closure (`fun x => fun y => …` applied to 2 args);
    and a PAP of a PAP.
  - Mutant: under-application appends args before `fixed`.

### 3.6 `IO` world token (4.6%)

**Representation.**
- `IO.RealWorld` / `Void σ` ↦ `.unit` (`lowerImpureType` already maps `lcVoid ↦ .unit`,
  `TypesAndSigs.lean`). It is erased from native signatures (CC2).
- `EST.Out.ok a` / `.error e` are ordinary `.ctor` `HeapObj`s: tag 0 or 1, one object field (§1.3). They
  need no new kind.
- New field `HeapState.world : WorldModel := {}`, with
  `structure WorldModel where stdout : ByteArray := .empty; stderr : ByteArray := .empty`.
  Additive and defaulted, like `storageMaps`.

**Entries.**
- `lean_get_stdout : () → owned FS.Stream`. The stream is a `.ctor` object whose field 4 (`putStr`,
  as the probe shows) is a `.closure` over the `___boxed` symbol `lean_native_rt_stdout_put_str`.
- That symbol appends the UTF-8 bytes of its string argument to `world.stdout` and returns
  `EST.Out.ok ()`.
- `lean_io_prim_handle_put_str : (borrowed Handle, borrowed String) → owned EST.Out` only for
  the stdout/stderr handles. Any other handle is `.unsupportedCall`.
- Through the closure path, IO1 depends on C1.

**Proved in Lean.**
- Erasure: a decl with a `Void σ` param lowers to a native signature without it, and its `___boxed`
  wrapper ignores it (CC1/CC2).
- The `EST.Out` layout equals `lean_io_result_mk_ok`/`mk_error` (ctor tag, one field).
- `bind` sequencing: `world.stdout` after `a >>= b` = after `a`, then after `b`. This follows from
  ordinary ANF order in `evalCode`, so there is no new proof machinery.

**Trusted** (T5): `libleanrt`'s stdout stream writes exactly the bytes it is given, with no
reordering, through `fwrite`/libuv. Buffering and flush timing are outside the model. The differential
compares the full stdout after exit.

**Out of scope (`Unsupported`).** `IO.Ref` (`ST.Ref`, `lean_st_ref_*`), `IO.Promise`, `IO.FS` beyond
stdout/stderr, `IO.Process`, `Std.Mutex`, `Std.Async`, every `Elab.*` monad, `IO.monoNanosNow`
(nondeterministic), `IO.getRandomBytes`. Their direct census subcategories sum to 27 of the 86 IO decls
(13 + 5 + 4 + 2 + 1 + 1 + 1, overlapping). Each is a later table row with its own world-model field.

**Leaves.**
- **H3.3-IO1 Stdout IO.** Covers the world erasure, `EST.Out`, `lean_get_stdout`, `IO.print`/`println`,
  and `main : IO Unit` / `IO UInt32` exit code.
  - Corpus: `tests/h3/io_stdout.lean`, ≥ 15 decls/executables. It must include `println` in a
    `for … in` loop over an `Array String`, non-ASCII output, and a 1 MiB output.
  - Mutant: two `println`s swapped in the lowering of `bind` (must be killed: stdout differs).
- **H3.3-IO2 IO errors.** Covers `EST.Out.error`, `throw (IO.userError s)`, `try … catch`, and
  `main` returning an error (exit code 1, message on stderr).
  - Corpus: `tests/h3/io_error.lean`, ≥ 10 decls.
  - Mutant: `catch` drops the error payload.

---

## 4. Leaf acceptance gate (template)

Every leaf above is one PR and is accepted only when **all** of G1–G6 hold at the PR's head SHA.
Leaf-specific corpora, vectors and mutants are given in §3.

| # | Gate | Command | Pass condition |
| :- | :--- | :--- | :--- |
| G1 | Build + axioms | `lake build` (in `lean/`) and `lean-native audit-axioms --json` | Build green. No new axiom; 0 `sorryAx` in `Proofs/H3/**` and `Semantics/Runtime/**`. Every theorem named in the leaf's §3 entry exists. |
| G2 | Source differential | `lean-native eval-lcnf --json --fuel 65536 tests/h3/<leaf>.lean` | `mismatch_count == 0`; `compared_count ≥` the corpus floor in §3; no decl tagged `-- @h3-target` in `skipped_names_by_reason`. `RealLCNFSemantics` + `leanRuntimeTable` agree with Lean's compiled evaluator. |
| G3 | Native differential | `python3 scripts/h3_runtime_diff.py --leaf <id> --json` (H3.2-0) | Per corpus file: Lean reference `lean -c` + `leanc` vs `lean-native build-exe` linked with `lean_native_rt.c` and the pinned `libleanrt`, built with `clang -O1 -fsanitize=address,undefined -fno-omit-frame-pointer`, `ASAN_OPTIONS=detect_leaks=1`. JSON `{leaf, compared_count, mismatch_count, asan_errors, ubsan_errors, lsan_leaks, mutants_total, mutants_killed}` with `mismatch_count = asan_errors = ubsan_errors = lsan_leaks = 0`. Byte-identical stdout and identical exit code. |
| G4 | Model vs native | the same script, `--leg lnir` | For each `@h3-target` decl, `evalCode` (LNIR, with the oracle instantiated by the real runtime) agrees with the native run on every vector. This closes the gap between the proved model and the emitted code that G2 alone does not test. |
| G5 | Mutants | the same script, `--mutants` | `mutants_killed == mutants_total`. Each mutant listed in §3 is killed by G2, G3 or G4 (or by a proof, recorded as a `*_killed` theorem in `Proofs/H3/`, as `Proofs/H1/` does). The one listed *must-agree* mutant (A2 bucket index) must **not** be killed. |
| G6 | Signatures + docs | `python3 scripts/h3_runtime_sig_check.py` (H3.2-0) and `python3 scripts/sync_docs_inventory.py --check` | 0 disagreements between `leanRuntimeTable.sig`, `lean.h` and `Init` `@&`. Docs inventory in sync. |

The CI wiring is one new fragment, `scripts/contract.d/36_h3_runtime_diff.sh`, which runs G3–G6 for
every leaf merged so far. It is added by H3.2-0 and extended one line per leaf.

### 4.1 H3.2-0 Runtime substrate (first leaf, no family)

- **Adds**:
  - `ObjKind` + `HeapObj.kind`, defaulted (§2.1);
  - the `RuntimeTable` / `RtOracle` plumbing through `evalExpr`, `evalCode` and `RealLCNFSemantics`, with
    an **empty** table (§2.2);
  - `lowerRealLCNFDecl_sound_rt`;
  - the shim generator, `lean-native runtime-table --json` / `--emit-shim`;
  - `scripts/h3_runtime_diff.py`, `scripts/h3_runtime_sig_check.py` and `contract.d/36`;
  - the §7 entries merged into `docs/TRUSTED_BASE.md` §7, once `#503`/`#506` have landed.
- **Acceptance**:
  - G1;
  - `lowerRealLCNFDecl_sound` is derivable from `lowerRealLCNFDecl_sound_rt` at the empty table (a
    theorem, so the H1 statement is not weakened);
  - the existing `SpecLocked.lean` hash and `35_h1_mutant_matrix.sh` are unchanged and green;
  - with an empty table, G2 on the existing H1 corpus gives the same `compared_count`/`mismatch_count` as
    on `main`;
  - `h3_runtime_diff.py --self-test` kills a planted mismatch, a planted ASan error and a planted leak.

---

### H3.1 Slice 1 (landed)

The prerequisite named in §1 is in place for the first slice: recursive and mutual heap ADTs on the real
expanded path. Stock Lean v4.36 runs `expandResetReuse`, so the bridge sees `isShared` (passed through a
`UInt8` join-point parameter), `oset`/`sset`/`setTag` and `del`, never raw `reset`/`reuse`. These lower to
`isExclusive`, `lean_native_ctor_set`/`ctor_set_scalar`/`ctor_set_tag` and `lean_native_del_obj`; a `dec` of a
constructor object lowers to `lean_native_dec_obj`, which frees the shell and releases object fields
recursively (HEAPOBJ_CONTRACT C3.2/C5). The default LLVM gate is unchanged; only `--allow-rc-adt-llvm`
admits these helpers, heap parameters/returns, and local calls returning a constructor object.

Gates: `LeanNative.Tests.H31RecursiveCorpusTests` (eval-lcnf parity, ownership balance, mutants
`droppedInc`/`doubleDec`/`wrongCtorTag`), `H3RcAdtLlvmTests` (opt-in admits, default stays strict,
malformed helper calls fail closed), and `scripts/h31_native_differential.py --self-test` in
`99_heapobj_sanitizers.sh`. Slice 2: whole-module shared context, raw `reset`/`reuse`, atomic RC release.

**Phase-3 prerequisite (`dec_obj` on non-constructor objects).** `lean_native_dec_obj`
(`Backend/LLVM.lean`, emitted by `emitRefCountOp`) treats every object as a constructor: it reads
`m_other` as `num_objs` and releases that many fields. On a `LeanScalarArray` (`m_tag` 248, e.g. a
`ByteArray`) `m_other` is `elem_size`, and on any other non-constructor object (`m_tag >
LeanMaxCtorTag` = 243) the field layout differs, so the release is undefined behaviour. Until
`dec_obj` checks `m_tag <= LeanMaxCtorTag` and dispatches the other kinds to the runtime, no
non-constructor object may reach it. Slice 27 (`H3.2-BA-SIG`, §6.1) enforces this for `ByteArray` at
ingestion, by admitting only borrowed parameters that are never `inc`/`dec`/`del`ed, returned or
stored. Adding that tag check is a prerequisite for any Phase-3 slice that admits an owned
`ByteArray`, `FloatArray`, `String`, `Array` or closure parameter into RC-managed Stage 1D code.

### H3.5 Accelerator runner (landed, 0 passes kept)

Untrusted search (`AccelProposer`) proposes a target and a `RewriteCert` per scalar site; `runAccelCode`
applies it only when `checkClaim` accepts, including inside `seqFor` bodies and `customScalar` kernels.
`runAccelCode_sound` (`Proofs/H3/AccelCertSoundness.lean`) proves refinement for every proposer, and
`runAccelCode_rejected_id` proves that an always-rejected proposer leaves code unchanged. Measured after
`runDefaultPipeline`, the two rules that fire (`fma_split`, `deep_local`) produce identical machine code,
because the LLVM backend already lowers `fma` to `mul`+`add`. Timing stays within the A/A band, so no pass
is kept (`benchmarks/h3_5_accelerators.json`). The runner, theorem and mutant matrix remain as the
admission path for future proposers.

## 5. Order and dependencies

```
H3.1 (#508 core calculus → bridge RC for recursive inductives)
  └─► H3.2-0 substrate ─┬─► N1 ─► N2 ─┐
                        ├─► S1 ─► S2  ├─► A2 HashMap ─┐
                        ├─► A1 ───────┘               ├─► H3.2-X Init classes
                        └─► C1 ─► C2                  │
                              └─► IO1 ─► IO2 ◄────────┘ (IO1 needs S1 + C1)
```

N1, S1, A1 and C1 are independent after H3.2-0 and can run in parallel, because each adds one `ObjKind`
or `Val` constructor and one table file. Every merge touches `Value.lean` and the shared `Val` instance
arms (K3). These conflicts are mechanical; resolve them by rebasing, not by merging the leaves.

## 6. H3.2/H3.3 exit

All leaves merged. Then `benchmarks/h3_con_leche_lowering.json` is generated, by lowering `con-leche`
`exe_closure` at the census pin. It reports:
- `computational = 1875`;
- `proved = ` the decls lowered through the proved path with no table entry;
- `proved_modulo_runtime` (§2.3);
- `unsupported_by_reason`.

It is ratcheted (non-decreasing) the same way as `H1_COVERAGE_RATCHET`. No target number is set here.

**H3.4 status (partial foundation, scalar slice only, target open).** `scripts/h3_con_leche_native_diff.py`
(contract gate 8, and the CI job `con-leche-bridge` on its exact-pin package) runs real declarations of
the pinned `con-leche` (pin read from `verification/con-leche-bridge`) through the existing pipeline, with
no surrogate language and no handwritten oracle. The comparison never fetches: the source must be a clean
checkout at exactly the pin (`--con-leche-src`/`$TURBO_CON_LECHE_SRC`, the bridge package, or the user
cache), and a missing, wrong-pin or dirty source fails the gate rather than skips it. The only network step
is the separate opt-in `--ensure-source`, which fetches exactly the pin into the user cache and re-checks it;
the roadmap CI job runs it before the contract.
- G2: `eval-lcnf` on `ConLeche/Kernel/Expr.lean` and `ConLeche/Frontend/Scan/Fast.lean` compares 10 real
  decls (`packData`, `hashOfData`, `bvarOfData`, `fvarOfData`, `lpOfData`, `hash32`, `satPred`, `isWs`,
  `isDigit`, `replacementChar`) against compiled IR and kernel reduction, with 0 mismatches;
- native: `compile-llvm` output for 9 of them, built by clang `-O2` with a C driver, prints the same
  198 lines as stock Lean running the same pinned code (no sanitizer claim: the emitted `.ll` is not
  instrumented by frontend UBSan and carries no `sanitize_address` attribute);
- 10 mutants of the emitted LLVM IR are all killed, and a mutant that does not apply fails the gate.

This is the scalar slice of the census only. It proves nothing about `lowerRealLCNFDecl_sound_rt`, and it
exercises no runtime-table entry. The blockers that remain are those the census already records:
`unsupported_type` (`ByteArray`, `Array`, `List`, user inductives such as `Level`/`Literal`) for 110 decls
of these two modules, and `eval-lcnf` refusing decls that the reference evaluates (`satSucc`,
`Expr.mkBvar`, `levelHash`, `levelHasParam`, `hexVal` on `Option UInt32`, `utf8Of`,
`LinePayload.isAbsent`). `compile-static-lib` on the whole of `Kernel/Expr.lean` stops at
`Array.range`.
The census (§1.1) shows that the four-plus-blocker mass (1,055 decls) moves only once N1, S1, A1, C1 and
H3.1 have all landed, so an earlier target would be arbitrary.

### 6.1 H3.4 measurement (first run, `real-bridge-v1`)

`benchmarks/h3_con_leche_lowering.json` (`scripts/h3_con_leche_lowering.{lean,py}`) passes every
non-auxiliary impure LCNF declaration of the 124 `exe_closure` modules to `ingestLCNFImpureDecl`
(`allowRcAdt := true`, local callees = in-closure con-leche callees, the rule of
`scripts/lcnf_coverage.py`). A watchdog kills a lowering that does not return in 20 s and records it as
`timeout`. The `proved` rule is the H3.1 one: lowered and no call to another con-leche declaration.
`proved_nat` is the same rule for a declaration that also calls an admitted `Nat` operation or
conversion (H3.2-N1, below). It is covered by `lowerRealLCNFDecl_sound_nat`, not by
`lowerRealLCNFDecl_sound`, and is never folded into `proved`. `proved_arr` is the same rule for a
declaration that calls an admitted `Array` operation (H3.2-A1, below), possibly with `Nat` ones. It is
covered by `lowerRealLCNFDecl_sound_nat_arr`, and is never folded into `proved` or `proved_nat`.
`proved_closure` is the same rule for a declaration that applies a closure (H3.2-C1a, below), possibly
with `Nat` and `Array` calls. It is covered by `lowerRealLCNFDecl_sound_nat_arr_closure`, and is never
folded into the other `proved*` statuses.

| view | LCNF decls | proved | proved_nat | proved_arr | proved_closure | proved_str | proved_lib | lowered_unproved | rejected | mutual_cycle | timeout |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| all 124 modules | 41,578 | 3,325 | 100 | 227 | 1,616 | 21 | 118 | 32,692 | 3,383 | 96 | 0 |
| without `ConLeche.Kernel.NatOpPins` | 14,415 | 3,149 | 100 | 227 | 1,616 | 21 | 118 | 5,705 | 3,383 | 96 | 0 |

`NatOpPins` is a generated certificate-pin table (26,603 lowered `_closed_N` ground constants); it is
excluded from the headline view exactly as `CON_LECHE_MODULE_PREFIXES` excludes it. Rejections by
bucket (without pin tables): non-scalar object 2,250, erased argument 451, signed integer 307,
closure/pap 280, other 46, external call 42, string 6, reset/reuse (`isShared`) 1, big `Nat` 0.
There are no timeouts. The first run had two, `ConLeche.Frontend.keyAt` and `lit10` (`Scan.Fast`),
scalar byte-dispatch chains of join points. The bridge inlines every `jmp`, so their lowered size
doubles per level, and the driver lowered each body twice with a quadratic `varTypes` list. The driver
now lowers once (`lowerRealLCNFDeclWithState`, `_fst` theorem) over a `Std.TreeMap`, so `lit10` lowers
and is proved in about 1 s. A linear pre-check (`jpExpandedSize`) rejects any declaration whose
jp-inlined size exceeds `jpExpansionBudget` = 100,000 nodes before lowering it. That rejects `keyAt`
(about 1.2·10¹² nodes) and 17 already-rejected declarations, which now report this reason (bucket
`other`). Native `joinPt`/`jump` lowering would remove the blowup itself.

Attributed to the 1,875 source-level computational declarations of the census: 856 are fully lowered
(every LCNF declaration they generate lowered), 107 of them fully proved (137 counting `proved_nat`,
156 counting `proved_nat` and `proved_arr`, 185 also counting `proved_closure`, 187 also counting
`proved_str`, 198 also counting `proved_lib`), and 657 partly lowered.
The remaining H3.2 families exist as proved, table-backed fragments (`Runtime/*Lowering.lean`) but are
not yet reached from `RealLCNFBridge`, which is why `proved_modulo_runtime` is 0 and not reported.

**H3.2-S1 string literals.** `let x := "s"` now lowers in-IR: one `.i64` constant per byte of
`strLitBytes s` (UTF-8 bytes and the NUL), their `.mkTuple`, and `.allocCtor strLitTag [] [tup]`
(`strLitTag` = 249, `LeanStringObject`), a fresh `rc = 1` object. `evalLetValue` allocates the same
object, which is exactly `Runtime.strLitSem s` (`strLit_alloc_eq_strLitSem`) and what
`ioRuntimeTableFull` returns for `ioStrLitSym s`. No extern call is involved, so the step case
(`lowerLetStrLit_sound`) sits inside `lowerRealLCNFDecl_sound` unchanged; `lowerRealLCNFDecl_sound_str`
(`Proofs/H3/StrLitBridge.lean`) lifts it to `evalCodeRt rt` for every runtime table, in particular
`withStrings o ioRuntimeTableFull` for every `StrOracle o` (`hashStr` arbitrary), via
`evalCodeRt_of_evalCode`; `lowerRealLCNFDecl_sound` is its `RuntimeTable.empty` instance. The string
bucket fell from 2,830 to 38 and `proved` from 107 to 2,795 (the `_closed` string constants). The 38
left are `String`-typed parameters (31) or returns (7) of non-closed declarations — the string *ABI*,
not literals — and no rejection reason names a literal. The new `external_call` rejections (33, +2) and
the `non_scalar_object`/`closure_pap` growth are declarations that now get past their literal and fail
on a later construct (`ByteArray.empty`, payload constructors, paps).

Limits. The payload is a tuple of per-byte `u64` fields, the model `Runtime.String` uses, not the
`lean_string_object` byte layout (`m_size`/`m_capacity`/`m_length` + packed `m_data`); the LLVM leaf
gate `rcAdtLLVMLeafExpr?` admits only `tag ≤ 244` with ≤ 128 scalar words, so a decl containing a
string literal is still refused by the LLVM backend (`allocCtor`, or `rc_adt` without
`--allow-rc-adt-llvm`). Emitting the real layout (`emitStrLiteral`, `Runtime/String.lean`) is the
backend half of S1 and is not done here.

**H3.2-N1 `Nat` literals and `Nat` operation/conversion shims.** Runtime `Nat` values now flow through
`RealLCNFBridge` as `taggedPtr`/`objPtr` words: a small literal (`n ≤ maxSmallNat arch`) lowers to its
tagged word `tagSmallWord n` (`lowerLitValuePure`/`evalLit`); a big literal lowers in-IR to one `.i64`
constant per limb of `natToLimbs n` and `.allocCtor leanMPZTag [] limbs` (`leanMPZTag` = 250, a fresh
`rc = 1` `LeanMPZ` cell matching `encodeNat`, proved by `lowerLetBigNatLit_sound` inside
`lowerRealLCNFDecl_sound`); and admitted `Nat` operations/conversions (`natLCNFTable`,
`natConvLCNFTable`) lower via `buildRealBridgeCtxM` to non-extern local shim calls whose reference
semantics (`natRuntimeCalleeSem?`) are refined by `natBridgeFuncTable` (`funcsRel_nat`,
`lowerRealLCNFDecl_sound_nat`, `lowerRealLCNFDecl_sound_nat_rt` in `Proofs/H3/NatBridge.lean`,
leaving `lowerRealLCNFDecl_sound` unchanged). Declarations that call an admitted `Nat` shim are
reported separately as `proved_nat` (21 in `con-leche`, and `lowered_unproved` in `lcnf_coverage.py`),
never counted as `proved`. Without pin tables, `big_nat` rejections fell from 977 to 827 (-150; the
827 left are non-`Nat` tagged-object / closure parameters sharing that rejection template), `proved`
rose from 2,795 to 2,818 (+23), `proved_nat` reached 21, and source-level `fully_lowered` rose from
43 to 75 (`fully_proved` 40 → 63, `fully_proved_with_nat` 70). As with S1, `leanMPZTag` = 250 exceeds
the LLVM leaf gate (`tag ≤ 244`) and the shim symbols require the runtime shim library, so native
emission for big `Nat` literals and `Nat` shims remains refused fail-closed by the LLVM gate.

**H3.1-C1 Stage-1D single-constructor records & opaque object fields.** `isSupportedStage1DHeapAdtExprAux`
(`TypesAndSigs.lean`) now admits non-recursive, safe `Type`-living single-constructor records with at
least two relevant runtime fields (`relevantCtorFieldTypes?`, excluding erased type-former/`Prop`/`unit`
fields so trivial unboxed wrappers stay rejected), and admits opaque boxed object fields
(`isStage1DOpaqueObjFieldExpr`: safe `Type`-living boxed inductives and unfolded type abbreviations
like `HashMap`/`IO.Ref`, rejecting closures, signed ints, and unboxed scalar wrappers like `Char`).
`buildRealBridgeCtxM` (`RealBridgeCtxAndSlices.lean`) populates heap `ctorLayouts` for a single-ctor
inductive only when Lean genuinely boxes it (`hasTrivialStructure?` and `hasTrivialImpureStructure?`
both `none`). Without pin tables, `non_scalar_object` rejections dropped from 7,420 to 6,943 (-477),
`proved` rose from 2,818 to 2,880 (+62), `proved_nat` rose from 21 to 32 (+11), total rejections fell
from 10,290 to 9,948 (-342), and source-level `fully_lowered` jumped from 75 to 251 (`fully_proved`
63 → 90, `fully_proved_with_nat` 70 → 104, `partly_lowered` 567 → 606). Existing bridge soundness
theorems cover every admitted constructor and projection unchanged.

**H3.1 Slice 5: Stage 1D gate and record polish.** Records may now carry `Bool` fields (an `i8`
scalar slot, as `getCtorLayout` places it) and up to `stage1DMaxCtorFields` = 32 fields, which keeps
`objSlots ≤ 255` and `8 · scalarSlots ≤ 1024`. `Prod`/`MProd`/`PProd` are records only when they lower
to `objPtr` (`stage1DRecordBoxed`), so `Prod UInt64 UInt64` stays a Stage 1B `.tuple`. A parameter of
a non-trivial single-constructor record type is seeded into `knownFVarCtors`
(`collectRecordParamCtorsM`, `recordParamSeedable`), so `.sproj`/`.uproj` on it lowers without an
enclosing `cases`. The Stage 1D gate classifies each signature slot (`stage1DSigSlotClass`): a heap ADT
or an opaque boxed object (`String`, `Array α`, …) makes the declaration Stage 1D; a scalar, tuple or
runtime `Nat` is admissible but heap-free; anything else (closure, signed integer, slice) is not. A
declaration with an admissible heap-free signature also qualifies when its body builds or dispatches on
a payload sum type (`codeHasHeapAdtOp`). A compiler-synthesised declaration (`_redArg`, `_closed_N`,
`_lam_N`, …), which has no kernel constant, is classified the same way from its mono-phase LCNF
signature (`auxDeclStage1DSigClassM`), only under `allowRcAdt` and never when exported. A `ByteArray`
or `FloatArray` parameter always keeps `.sarray` (`recoverParamType`), and such declarations stay
Stage 1B. `checkEnvConstSignatureM` admits opaque-object parameters and returns of a Stage 1D
declaration. Again only the gate changes: `RealLCNFBridge.lean`, `RealLCNFSemantics.lean` and
`RealLCNFBridgeProofs.lean` are byte-identical, and `lowerRealLCNFDecl_sound` is unchanged. Without pin
tables, `proved` rose from 2,880 to 3,149 (+269), `proved_nat` from 32 to 100 (+68) and
`lowered_unproved` from 1,459 to 3,793 (+2,334); 2,671 declarations left `rejected` and none regressed
(whole-row comparison on `(module, name)`). 2,407 of them are compiler-synthesised declarations. Fully
lowered source declarations rose from 251 to 477, fully proved ones from 90 to 107 (104 to 137 with
`proved_nat`). `non_scalar_object` fell by 3,985 and `reset_reuse` by 117 (their `isShared` checks
now lower). Declarations that get past their signature and fail on a later construct moved to
closure/pap (+881), erased argument (+563) and external call (+16).

**H3.2-A1 Slice 6: `Array` runtime shims.** The seven `Array` operations whose `@[extern]` symbol is
an `ArrSym` entry with the same argument convention (`arrLCNFTable`: `Array.size`, `getInternal`,
`getInternalBorrowed`, `get!InternalBorrowed`, `set`, `set!`, `push`) are admitted as local callees
mapped to the non-extern shims `lean_native_rt_array_*` (`arrRuntimeCalleeShim?`, `arrBridgeFuncTable`)
and recorded in `RealBridgeCtx.erasedDropCallees`. For those callees `localCallArgs` keeps only the
runtime (`.fvar`) arguments, in the lowering (`lowerImpureStepPure`) and in the source semantics
(`evalLetValue`) alike, so the shim receives the exact `lean.h` arity of `ArrSym.sem` (`[xs]` for
`get_size`, not `[◾, xs]`). Every other local call is unchanged (`localCallArgs_of_not_drop`), and
`RealLCNFBridgeProofs.lean` is byte-identical: `lowerRealLCNFDecl_sound` is unchanged.
`lowerRealLCNFDecl_sound_arr` / `_arr_rt` (`Proofs/H3/ArrayBridge.lean`) prove refinement under
`arrRuntimeCalleeSem?` given `ArrCalleesWF`, and `lowerRealLCNFDecl_sound_nat_arr` / `_nat_arr_rt`
under the disjoint union with the `Nat` tables. `ptrAddrUnsafe`, the raw-`size_t` operations
(`uget`, `ugetBorrowed`, `uset`, `usize`), `mkEmpty`/`emptyWithCapacity` (a capacity argument the
`mk_empty_array` entry does not take), `replicate` and `get!Internal` stay fail-closed, and the LLVM
backend has no lowering for the shims. Without pin tables, 137 declarations left `rejected`
(7,277 → 7,140): 21 are `proved_arr` and 116 `lowered_unproved` (3,793 → 3,909); none regressed and
`proved`/`proved_nat` are unchanged. Fully lowered source declarations rose from 477 to 507. The
erased-argument bucket fell from 1,153 to 897; the declarations left in it contain the excluded
operations (`ptrAddrUnsafe` in 246, `mkEmpty` 223, `ugetBorrowed` 179, `replicate` 133, `uset` 101)
or erased `jmp` arguments (179). Declarations that get past their `Array` call and fail on a later
construct moved to non-scalar object (+64), external call (+27), closure/pap (+27) and other (+1).

**H3.2-C1a Slice 7: closure parameters, `pap` and closure application.** Under the opt-in
`allowClosures` (default `false`; effective only for a non-exported Stage 1D heap declaration), a
function-typed parameter or let is a closure object (`.objPtr`). `let x := f a₁ … aₙ` on a closure
`f` (1 ≤ n ≤ 16) lowers to a call of the synthetic callee `closureApplyCallee n`, mapped to the
non-extern shim `lean_native_rt_apply_n` (`ClosureRtSym`, `rtApplyK`). `let x := pap g a₁ … aₙ` for a
local target `g` of known impure arity `k` (`ctx.papTargets`, `0 ≤ n < k ≤ 65535` since H3.2-C1b Slice 9, `funId` = index in
the local declaration list) lowers to `lean_alloc_closure(funId, k, n)` followed by one
`lean_closure_set` per argument. Erased arguments are boxed as `lean_box(0)`, not dropped, matching
stock `EmitC` and `evalJpArg`, so `apply_n` counts every argument. External `pap` targets (no known
signature arity), saturated `pap`s and `apply_n` with n > 16 stay fail-closed, and the LLVM
backend has no lowering for the closure shims. `lowerClosureApply_sound` and `lowerPap_sound`
(`Proofs/RealLCNFBridge/ClosureStep.lean`) are new arms of `lowerLetStep_sound`, used only when the
closure condition holds; `RealLCNFBridgeProofs.lean` is byte-identical.
`lowerRealLCNFDecl_sound_closure` / `_closure_rt` and `_nat_arr_closure` / `_nat_arr_closure_rt`
(`Proofs/H3/ClosureBridge.lean`) prove refinement under `closureCalleeSem?` and under its union with
the `Nat` + `Array` tables (closure first, disjoint), given `ClosureCalleesWF`. A declaration that
builds a `pap` of a local declaration has that declaration as a local callee, so it stays
`lowered_unproved`. Without pin tables, 1,159 declarations left `rejected` (7,140 → 5,981): 924 are
`proved_closure` and 235 `lowered_unproved` (3,909 → 4,144). None regressed, and
`proved`/`proved_nat`/`proved_arr` are unchanged. Fully lowered source declarations rose from 507
to 526. The closure/pap bucket fell from 1,943 to 750. What is left is mostly `pap` of an external
target (518), `pap` arity outside `0 < n < k` (128) and `pap` in a Stage 1B (scalar) declaration
(95). Declarations that get past their closure and fail on a later construct moved to non-scalar
object (+43), erased argument (+20), external call (+2) and other (+1). `scripts/lcnf_coverage.py`
runs with `allowClosures := false`; its counts are unchanged, and its `callsClosureRuntime` check
keeps closure-calling declarations out of `proved` should the default change.

**H3.2-A2 Slice 8: raw `size_t` and allocation `Array` shims.** Seven `ArrSym` entries join
`arrLCNFTable`, each checked against the pinned `v4.36.0` `lean.h`/`object.cpp`:
`Array.mkEmpty`/`emptyWithCapacity` → `lean_mk_empty_array_with_capacity` (borrowed tagged capacity; a
non-scalar capacity panics), `Array.usize` → `lean_array_size` (raw `size_t` result, never boxed),
`Array.uget` → `lean_array_uget` (raw index, `lean_inc` of the element), `Array.ugetBorrowed` →
`lean_array_uget_borrowed` (no `lean_inc`), `Array.uset` → `lean_array_uset` (owned array,
`lean_ensure_exclusive_array`, copy when shared), `Array.replicate` → `lean_mk_array(n, v)` (`n` copies,
`lean_inc_n(v, n - 1)`, `lean_dec(v)` at `n = 0`) and `Array.pop` → `lean_array_pop` (owned array,
copy when shared). `Array.size` stays on boxed `lean_array_get_size`. A raw `size_t` is a `.u64`
word. `checkImpureLetTypesM` adds an arity gate (`arrCallArityOk`): after dropping only the erased and
type arguments, the runtime argument count must equal the `lean.h` arity, so a missing capacity or a
kept erased argument is rejected. `ptrAddrUnsafe`, `toList`, `mk`, `propagateMark` and `get!Internal`
stay fail-closed, and the LLVM backend has no lowering for the new shims. `lowerArrA2Call_sound`
(`Proofs/RealLCNFBridge/ArrA2Step.lean`) instantiates `lowerLocalCall_sound` for the A2 calls.
`Proofs/H3/ArrayBridgeA2.lean` proves the `rt_*` reference semantics, the shim/table sync
(`arrA2_shim`, `arrA2_bridgeFuncTable`) and `lowerRealLCNFDecl_sound_nat_arr_a2`, and refutes the seeded
mutants by `decide` on concrete heaps: boxed index (M1), swapped `replicate (n, v)` (M2), and
`ugetBorrowed` with an extra `lean_inc` or `uset` without copy-on-write (M3). `RealLCNFBridgeProofs.lean`
is byte-identical. The `proved_arr` status is reused. Without pin tables, 423 declarations left
`rejected` (5,981 → 5,558): 206 are `proved_arr` (21 → 227) and 217 `lowered_unproved` (4,144 →
4,361). None regressed, and `proved`/`proved_nat`/`proved_closure` are unchanged. Fully lowered
source declarations rose from 526 to 586. The erased-argument bucket fell from 929 to 438.
Declarations that get past their `Array` call and fail on a later construct moved to non-scalar object
(+60), external call (+5) and closure/pap (+3). In `scripts/lcnf_coverage.py`, `batteries` moves 37
declarations out of `rejected` (1,417 → 1,380) into `lowered_unproved` (222 → 259).

**H3.2-C1b Slice 9: empty `pap` and local `pap F._boxed`.** `lowerPapPure` now admits
`0 ≤ n < k`: an empty `pap` (`num_fixed = 0`) lowers to `lean_alloc_closure(funId, k, 0)` with no
`lean_closure_set`. A saturated `pap` (`n = k`) and a zero-arity target stay rejected, as
`allocClosureRaw` rejects them (`lean.h:974`). `pap F._boxed` of a local `F` now resolves through
`papTargetEntry?` (`IR/BoxedWrapper.lean`) to `F`'s own `funId` (its index in the local list) and
arity, so the alias allocates and shifts no `funId`. With `allowClosures`, `ingestModuleDecls` appends
one LNIR wrapper `closureBoxedSym funId` per partially applied local `F`, following the stock v4.36
`F._boxed`. Its arity is `F`'s impure arity, erased parameters included. It unboxes every scalar
parameter, releases the box of a `UInt64`/`USize`/`Float`/`Float32` parameter right after unboxing it,
calls `F`, releases the object parameters `F` borrows, and boxes the result at its own width (heap for
8-byte and float results, tagged otherwise). The pinned `ingestModuleDeclsWith` is unchanged. External
`._boxed` targets (`UInt64.ofNat._boxed`, `Nat.decEq._boxed`) stay fail-closed, and so does the LLVM
backend on closures. `Proofs/RealLCNFBridge/BoxedWrapper.lean` proves the wrapper's shape: each
borrowed object and heap box is released exactly once and owned objects are not released, the result
is heap boxed for wide scalars, `params.length = ps.length`, the entry symbol is
`closureBoxedSym funId`, and the alias has the same `funId` and arity, with `funId < |locals|` and no
entry for external `._boxed`. `Proofs/H3/ClosureBridgeC1b.lean` proves that empty `pap`s lower and
saturated or zero-arity ones are rejected, both in the lowering and in `allocClosureRaw`, plus
`funId` injectivity. Its declaration theorem `lowerRealLCNFDecl_sound_closure_c1b` reuses the C1a
theorem unchanged. The tests in `RealLCNFBridgeTests.lean` kill the seven seeded mutants:
- admitting `n = k` (M1);
- skipping or doubling the borrowed release, observed on refcounts (M2);
- tagging a wide box (M3);
- a wrong alias `funId`, or a wrapper that re-enters its own entry instead of `F` (M4);
- a fresh or shifted alias `funId` (M5);
- dropping the erased parameter (M6);
- admitting an external `._boxed` (M7).

The con-leche driver names `F` as the local callee of `pap F._boxed`, and `mutual_cycle` still uses
only call edges. `RealLCNFBridgeProofs.lean` is byte-identical, and the axiom audit covers 1,136
theorems (+54). Without pin tables, 417 declarations left `rejected` (5,558 → 5,141), all of them
into `lowered_unproved` (4,361 → 4,778): 126 rejected `pap` arity and 291 rejected local
`._boxed` targets. None regressed, and every `proved*` count is unchanged. Fully lowered source
declarations rose from 586 to 619. The closure/pap bucket fell from 753 to 234. Declarations that now
get past their `pap` and fail on a later construct moved to non-scalar object (+93), erased argument
(+5) and external call (+4). The remaining closure/pap rejections are 96 `._boxed` targets outside
the closure and 95 in Stage 1B; the rest are plain unknown targets.

**H3.2-X Slice 10: exact `mixHash`, `String` callee shims, module-private library closure.**

*10b.* `mixHash` (`@[extern "lean_uint64_mix_hash"]`) joins the `Init` runtime table:
`initReasonOf mixHash` is now `runtime_table:lean_uint64_mix_hash`, and
`benchmarks/h3_init_call_classes.json` moves it from `unsupported` to `tableEntry`.
`Runtime/MixHash.lean` models it exactly (`mixHashExact`, transcribed from the pinned `lean.h`, with
test vectors) behind the non-extern shim `lean_native_rt_uint64_mix_hash : (u64, u64) → u64`.
`ByteArray.size`, `Nat.shiftRight` and `ByteArray.empty` stay fail-closed.

*10a′.* Admitted `String` operations get callee shims (`Runtime/StrCallee.lean`), each with the
`lean.h` arity and result type checked in `checkImpureLetTypesM`:
- `utf8ByteSize` and `length` return a tagged `Nat` (`strBoxNat`; a result above the small-`Nat`
  bound is an overflow error, never a wrong value);
- `append` is `(owned, @&) → obj` and `push` is `(owned, UInt32) → obj`;
- `decEq` and `decLt` return `i8`, and `hash` returns `u64`.

`StrSym.sem` and `boxSmallNat` are unchanged.

*10a.* A call to a non-local constant whose `initReasonOf` is `leanBody` is admitted by copying that
constant's stock impure body, and the bodies of its whole transitive `leanBody` callee closure, into
the module. Each copy gets the private symbol `_lean_native_lib_<mangle>` (`libSymbol`), so it never
collides with the stock `l_*` symbol or with a runtime shim (`lean_native_rt_*`). Copies are never
persisted: `isSimpleGround := false` (`libCopyMetadata`), so a copied `_closed` term is recomputed on
use rather than shared as a global. `IR/BridgeHelpers/LibClosureIngest.lean` collects the closure and
admits it only when every member is `leanBody`, lowers, and the closure has at most
`libClosureMaxSize` = 48 members. Otherwise the caller is ingested without library names and is
rejected exactly as before (fail-closed). `implemented_by` constants (`Nat.repr` →
`Nat.reprFast`), `extern` constants, `pap` targets, shim-served names and module declarations are
never copied.

`Proofs/H3/MixHashBridge.lean` (14), `Proofs/H3/StrBridge.lean` (29) and
`Proofs/H3/LibClosure.lean` (27) are audited under `strict-proofs`. They contain:
- `funcsRel_rt`/`lowerRealLCNFDecl_sound_rt_all`: one table over every runtime-shim family (`Nat`,
  `Array`, closures, `String`, `mixHash`), with pairwise symbol disjointness;
- `lowerRealLCNFDecl_sound_lib_rt`: library copies layered over that table at any call depth
  (`libRecEnv`/`libRecTable`), with `rtBridgeFuncTable_lib_none` proving that no shim symbol is a
  copy symbol.

`Tests/H3LibClosureTests.lean` runs the real ingest pipeline. The seven mutants are each killed by a
theorem and a test:
- an open (non-transitive) closure (M1);
- copying an `implemented_by` member (M2);
- `utf8ByteSize` returning raw `i64` (M3);
- `append` borrowing its first argument (M4);
- a wrong `mixHash` rotation or swapped arguments (M5);
- reusing the stock symbol (M6);
- a persisted closed copy (M7).

`RealLCNFBridgeProofs.lean` is byte-identical. The axiom audit covers 1,206 theorems: +70 new, and
the trivial `StMono.refl` was inlined at its two uses. The con-leche driver reports two new statuses:
`proved_str` (no local callee, admitted `String`/`mixHash` calls) and `proved_lib` (library copies).

Without pin tables, 1,015 declarations left `rejected` (5,141 → 4,126): 21 to `proved_str`, 118 to
`proved_lib` and 876 to `lowered_unproved` (4,778 → 5,654). None regressed, and every earlier
`proved*` count is unchanged. Fully lowered source declarations rose from 619 to 722.

By bucket:
- non-scalar object 3,222 → 2,253;
- external call 103 → 42;
- erased argument 443 → 451, closure/pap 234 → 237 and other 42 → 46, from declarations that now get
  past their call and fail later.

In `scripts/lcnf_coverage.py`, `batteries` moves 2 declarations into `lowered_unproved` (259 → 261).

**H3.2-M1 Slice 11: erased `→ Sort` motive parameters, exact `big_nat`/`closure_pap` buckets.**

An explicit parameter whose type is a type former (`isErasedMotiveDomain`: `dom.getForallBody.isSort`,
as for a constructor field in `isErasedFieldExpr`) has no runtime value. The three signature walks of
`IR/BridgeHelpers/TypesAndSigs.lean` now treat it alike:
- `stage1DSignatureClass` skips it;
- `checkEnvConstSignatureM` skips its validation but still counts its position;
- `collectEnvExplicitParamTypes` maps it to `.unit`. It never drops it, so `envParamTys[pIdx]?`
  stays aligned with `decl.params`, where LCNF keeps the motive as an `lcErased` parameter.

A function whose codomain is not a sort is a real closure and is not erased, and `Nat` is not
erased. A `→ Prop` parameter was already erased (`exprCodomainIsProp`). The unresolved external
call in `RealLCNFBridge.lean` stays fail-closed: no call to a stock `l_<c>` is emitted with a guessed
ownership ABI. `RealLCNFBridgeProofs.lean`, `Backend/LLVM.lean` and the axiom audit (1,206) are
unchanged.

`validateSupportedTypeM` now names one cause: `(function/closure type)`, `(runtime Nat)` or
`(runtime Nat or tagged object)`. Before, one shared message matched the `big_nat` pattern first.
The con-leche driver (`CAUSE_BUCKETS`) buckets these reasons by the cause, before the type-text
patterns. A closure parameter `Nat -> Expr -> M Expr` is therefore `closure_pap`, never `big_nat`.

`Tests/H3ErasedMotiveTests.lean` kills mutants M1–M5 on declarations compiled in that file:
- M1: dropping the erased position (`motMid` keeps `[i64, unit, i64]`);
- M2: erasing every `forallE` (a `UInt64 → UInt64` parameter stays rejected as a closure);
- M3: `→ Prop` (stays `.unit`);
- M4: unresolved external calls (stay rejected);
- M5: Stage 1D qualification without the matching signature check (`motHeap` qualifies and lowers).

`h3_con_leche_lowering.py --self-test` (`test_bucket_cause_m6`) kills M6.

Measured (without pin tables), no status changed: all 4,126 rejected rows stay rejected, and no
row moved between `proved*`, `lowered_unproved` and `rejected`. The 778 former `big_nat` rows were
736 `match_N.splitter` motives and 42 real closure parameters; none was a runtime `Nat`.
- **The 736 splitters** now pass the motive and stop at the next explicit parameter. 611 stop at
  the discriminant, a heap value (`ConLeche.Expr`, `Option ConstantInfo`, `List UInt8`, …) that is
  `objPtr` because a splitter's signature also carries its alternatives (`h_1 : (x : α) → motive
  …`), which are not Stage 1D slots, so the splitter never qualifies for Stage 1D. The other 125
  stop at an alternative `h_i`, a real closure.
- **Bucket moves:** `big_nat` 778 → 0, `closure_pap` 237 → 404 (+42 closure parameters, +125
  splitter alternatives), `non_scalar_object` 2,253 → 2,864 (+611 splitter discriminants).

Letting splitters lower needs closure parameters in the Stage 1D signature class (alternatives as
`objPtr` closures) and is left to the next slice. `scripts/lcnf_coverage.py` counts are unchanged.

**H3.2-C2 Slice 12: `match_N.splitter` signatures in the Stage 1D class.**

A splitter has a kernel constant, so `declQualifiesForStage1DHeapM` classifies it by
`stage1DSignatureClass`, not by its mono-phase signature. Its type is
`(motive : α → Sort u) → (x : α) → ((n : β) → motive (C n)) → … → motive x`. Each alternative
`h_i` and the return mention the motive, a loose bound variable, so `stage1DSigSlotClass` returned
`none` for them and the splitter never qualified. With `allowClosures`, the signature walk now
records the de Bruijn level of each erased `α → Sort u` motive binder (a bare `Type` binder is not a
motive). Then:
- `isMotiveAltDomain`: an alternative whose result, under its own binders, is a motive application
  is a heap closure slot (`some true`). In impure LCNF it is a `tobj` closure.
- `isMotiveApp`: a motive-typed return is admissible and adds no heap. It lowers as `tobj`.

The motive itself stays `lcErased` and lowers to `.unit`. With `allowClosures := false`, the walk is
unchanged, as are `scripts/lcnf_coverage.py` counts. Exported declarations stay fail-closed (the
export check precedes the classification). The LLVM backend stays fail-closed on the closure
application (`findUnsupportedLLVMCallInDecl`). `RealLCNFBridgeProofs.lean`, `ClosureBridge.lean`,
`ClosureStep.lean`, `RealLCNFSemantics.lean` and the axiom audit (1,206) are unchanged.

`Tests/H3SplitterTests.lean` kills the quorum mutants on splitters compiled in that file (`sel`, an
`E` discriminant, and `pick`, a scalar enum discriminant):
- M1: deleting the alternative arm (a synthetic alternative-only signature stops qualifying);
- M2: dropping motive tracking, admitting any bound head, or treating a bare `Type` binder as a
  motive (`polyRet : (α : Type) → … → α` stays inadmissible);
- M3: an alternative that adds no heap, or a motive return that rejects or forces heap;
- M4: dropping either `allowClosures` guard (both synthetic signatures stay `none` without it);
- M5: the motive lowering to anything but `.unit` (`lowerImpureType` of `lcErased`);
- M6: the LLVM backend accepting the lowered splitter.

Measured (without pin tables): 743 rows left `rejected` and none entered it. 692 moved to
`proved_closure` (924 → 1,616) and 51 to `lowered_unproved` (5,654 → 5,705). `rejected` fell from
4,126 to 3,383, and fully lowered source declarations rose from 722 to 856. Buckets:
`non_scalar_object` 2,864 → 2,250, `closure_pap` 404 → 280, `string` 11 → 6. 54 splitters stay
rejected: 47 on a non-scalar parameter, 5 on a higher-order call with 20 or more arguments, and 2 on
a closure parameter. The 35 non-splitter closure parameters (`inf`/`wh : Nat → Expr → CheckCM Expr`
in `ConLeche.Cached`, `winLast`/`winRead`) stay rejected. Their other slots (a monad return, a
`Monad m` instance) are not Stage 1D slots, which is left to a later slice.

**H3.2-P1 Slice 13b: fused pointer equality on `ptrAddrUnsafe` (trusted rewrite).**

`ptrAddrUnsafe : @& α → USize` is `@[extern "lean_ptr_addr"]`, and the pinned `lean.h:3291` defines it as
`static inline size_t lean_ptr_addr(b_lean_obj_arg a) { return (size_t)a; }`. The LNIR value model has
no addresses (a heap object is an id), so a bare `ptrAddrUnsafe` stays fail-closed (`unsupported erased
runtime argument in pure core`; `ArrayBridge.ptrAddrUnsafe_not_admitted` is unchanged). Only one use is
admitted: the adjacent triple

```
let p1 := ptrAddrUnsafe ◾ a; let p2 := ptrAddrUnsafe ◾ b; let eq := USize.decEq p1 p2
```

where `p1` and `p2` are consumed by that `decEq` alone (neither occurs in the continuation,
`Code.collectUsed`). The ingest pre-pass `IR/BridgeHelpers/PtrEqFusion.lean` (`fusePtrEqCode`, linear in
the code size) rewrites it to `let eq := _lean_native.ptr_eq a b`. That is a synthetic local callee,
never an LCNF constant, and `buildRealBridgeCtxM` maps it to the shim

```
LEAN_EXPORT uint8_t lean_native_rt_ptr_eq(b_lean_obj_arg a0, b_lean_obj_arg a1)
  { return lean_ptr_addr(a0) == lean_ptr_addr(a1); }
```

The shim is generated in `lean_native_rt.c` as a *derived* shim (`CShim.derivedShimDefs`), after the 28
forwarders; `RtSym` is unchanged. Both arguments are borrowed, nothing is reference-counted, and the
result is the `uint8_t` `0`/`1` (`i8`, the `String.decEq` encoding). Any other shape is left unchanged
and stays rejected:
- the address is returned (`_closed_N` terms), passed to `USize.toUInt64` (`enterCRF._redArg`), or reused
  after the comparison;
- a wrong arity;
- a non-`decEq` consumer (`decLt`);
- swapped or non-adjacent comparisons.

*Trust boundary (Option A).* That `ptrEqSem` is `lean_ptr_addr(a) == lean_ptr_addr(b)` is **argued, not
proved**. It is the same C-shim boundary as `lean_uint64_mix_hash`, `lean_string_dec_eq` and
`lean_is_exclusive_obj` (T1/T2 in §7), plus the pre-pass, which is outside every theorem. A Lean object
word is one machine word, so the comparison is word equality. `ptrEqSem` reads it in the LNIR encoding:
- `.objPtr i` vs `.objPtr j` is `i = j`, since there is one heap cell per id;
- `.u64 x` vs `.u64 y` is `x = y`, since a boxed scalar is its own word (`lean_box`);
- `.objPtr` vs `.u64` is `0`, since a heap pointer is aligned (low bit `0`) and `lean_box` sets the low
  bit;
- anything else fails closed.

`h3_runtime_sig_check.py` checks the `lean.h` prototype of `lean_ptr_addr` (one borrowed argument), and its
ABI probe links the shim against `libleanshared`. The probe checks:
- the same object gives `1` and distinct objects give `0`;
- `lean_box(5)` vs `lean_box(5)` gives `1`, and vs `lean_box(6)` gives `0`;
- an object vs a scalar gives `0`;
- both objects stay exclusive (no RC change).

`--self-test` plants an owned `lean_ptr_addr` argument and requires it to be detected.

*Proved* (`Proofs/H3/PtrEqBridge.lean`, 31 theorems, `strict-proofs`):
- `funcsRel_ptrEq`: the fused callee has the same `FnSem` (`ptrEqSem`) on the source and LNIR sides;
- `lowerRealLCNFDecl_sound_ptrEq`/`_rt_ptrEq`/`_lib_rt_ptrEq`: soundness alone, with every runtime-shim
  family, and with library copies;
- disjointness from the `String`, `mixHash`, `Nat`/`Array`/closure and library-copy symbols
  (`rtBridgeFuncTable_ptrEq_none`, `rtPtrBridgeFuncTable_lib_none`);
- the `ptrEqSem` cases (`ptrEqSem_same`/`_distinct`/`_u64`/`_obj_scalar`, heap unchanged);
- the recogniser: `fuseTriple?_some` (exact pattern), `fuseTriple?_escape_left`/`_right`,
  `fuseTriple?_non_decEq`, `decEqOf?_arity`;
- `ptrAddrUnsafe_not_ptrEqCallee`: `ptrAddrUnsafe` itself is never admitted.

`Tests/H3PtrEqTests.lean` kills M1–M6 on hand-built code and on `unsafe` declarations compiled in that file:
- M1: escape (returned, `toUInt64`) is rejected;
- M2: the same/distinct object gives `1`/`0` with an unchanged heap, and a constant-`1` or RC-touching
  shim is killed;
- M3: equal/unequal scalars;
- M4: an object vs a scalar, in both orders;
- M5: a wrong arity, `decLt`, or swapped operands are not fused;
- M6: the LLVM backend stays fail-closed.

`RealLCNFBridge.lean`, `RealLCNFSemantics.lean`, `RealLCNFBridgeProofs.lean` and `Backend/LLVM.lean` are
byte-identical. The axiom audit covers 1,237 theorems (+31).

Measured (without pin tables): 143 rows left `rejected`, none entered it, and no `proved*` row moved.
1 row moved to `proved_str` (21 → 22) and 142 to `lowered_unproved` (5,705 → 5,847). `rejected` fell
from 3,383 to 3,240. Fully lowered source declarations rose from 856 to 897. Buckets: `erased_arg`
451 → 220, and `non_scalar_object` 2,250 → 2,338 (+88 declarations that get past the comparison and fail
on a later construct). Most of the 268 `ptrAddrUnsafe` declarations also use other unadmitted
operations (`Array.toList`, `Array.mk`, `isExclusiveUnsafe`, …). The 220 `erased_arg` rows left are
those, the escapes, and the non-adjacent comparisons.

**H3.2-S1 Slice 14: boxed-pointer signature slots in the Stage 1D class.**
Before this slice a Stage 1D signature slot whose kernel type mentions an earlier binder (`List α`,
`Option α`) or whose closed type has no readable constructor layout (`IO.Ref Nat`, `ST.Ref σ α`,
`Squash α`, `Quot r`, `Dynamic`) was rejected, although Lean passes it as an ordinary boxed
`lean_object *`. The slice admits such a slot as a heap slot, and nothing else changes:
- `isBoxedSigSlotExpr env e` (`IR/BridgeHelpers/TypesAndSigs.lean`) holds when `e` is not a visible
  closure (`isClosureTypeExpr`), not a hidden closure, not a signed scalar, and `lowerImpureType` gives
  `objPtr`/`taggedPtr`. Tuples and `ByteArray` slices lower to other types and keep their class.
- `isHiddenClosureTypeExpr` (fuel 8) unfolds definitions and looks through single-constructor
  non-recursive wrappers with exactly one relevant field; a head that is a bound/free/meta variable
  (`m α`), an arrow, running out of fuel, or an unreadable type all count as a closure. So `IO α`,
  `StateM σ α`, `MetaM α`, `Thunk α`, `DecidableEq α`, `Lean.Macro` and a one-closure-field record stay
  rejected.
- `stage1DSigSlotClass`, `stage1DSignatureClass` (parameters and return) and `checkEnvConstSignatureM`
  take `(allowBoxed := false)`. Only `ingestImpureDeclViaReal` passes `true`, and only in the
  `allowRcAdt && !isExported` branch (through `declQualifiesForStage1DHeapM` and the non-exported Stage 1D
  branch of `checkEnvConstSignatureM`). Exported declarations and every other caller are unchanged and
  fail closed.
- The bridge and `RealLCNFSemantics.bindParams` both type a top-level parameter by
  `RealBridgeCtx.lowerParamType` (the `paramTypeMap`), so the lowered signature is the impure one. No
  theorem, semantics rule or runtime entry is added, and the trusted base does not change.

`Tests/H3BoxedSigTests.lean` kills M1–M6 on declarations compiled in that file (`polyId`, `polyNil`,
`polyLen`, `polyApp`, `polyPure`, `polyPair`, `polyBytes`, `refId`, `refRet`, `sqRet`, exported `polyExp`):
- M1: a visible closure (`α → α`) and a hidden one (`m α`) are never boxed slots;
- M2: an exported declaration gets no boxed slot, in both the signature check and `declQualifies…`;
- M3: tuples and `ByteArray` keep their class;
- M4: off by default (and off for the closed fallback); on, a slot under a binder is a heap slot; the
  bridge lowers only under Stage 1D;
- M5: the return slot and a parameter slot each need `allowBoxed`, and a closed boxed return
  (`IO.Ref Nat`) is checked by `checkEnvConstSignatureM` too;
- M6: the lowered parameters and return equal `lowerGroundImpureType`, and `lowerParamType` reads
  `paramTypeMap` (an `example`).
Each of the 11 source mutants (closure guard, hidden-closure guard, exported signature,
exported qualification, tuple/sarray, Stage 1D off, closed fallback, non-Stage-1D check, return slot,
return check, parameter type) fails the build of this file.

`RealLCNFBridge.lean`, `RealLCNFSemantics.lean`, `RealLCNFBridgeProofs.lean`, `Backend/LLVM.lean` and
`DeclIngestAndValidation.lean` are byte-identical. The axiom audit still covers 1,237 theorems.

Measured (without pin tables): 58 rows left `rejected`, none entered it, and no `proved*` row moved:
33 → `proved_closure` (1,616 → 1,649), 12 → `proved` (3,149 → 3,161), 1 → `proved_str` (22 → 23),
1 → `proved_lib` (118 → 119), 11 → `lowered_unproved` (5,847 → 5,858). `rejected` fell from 3,240 to
3,182. Fully lowered source declarations rose from 897 to 901. Buckets: `non_scalar_object`
2,338 → 2,282, `closure_pap` 280 → 277, `string` 6 → 5, `other` 46 → 48 (+2 declarations that get past
the signature and fail on a later construct). The gain is small because most of the 714 con-leche
declarations with a newly admitted slot have another blocker this slice does not touch:
- a hidden-closure slot that must stay rejected: `Lean.Macro` returns (102), `CheckerOps`
  closure-record parameters (95), `CheckCM` monad returns;
- `ByteArray` slots (the sarray class);
- in the body, an object argument to a call (`Unsupported non-scalar argument of type
  objPtr`/`taggedPtr`, raised by `lowerRealArg` in the protected bridge: 1,174 and 201 rejected rows).
  This is the next slice.

**H3.2-A3 Slice 13a: remaining `Array` shims and `isExclusiveUnsafe`.**

Five `ArrSym` entries extend `arrLCNFTable` and `erasedDropCallees` (21 `ArrSym` entries, 20
`arrLCNFTable` mappings; every signature matches pinned `v4.36.0` `lean.h`):
- `Array.propagateMark` (`lean_array_propagate_mark`, `lean.h:1153-1156`): `(borrowed src, owned dst) → owned`,
  validates both `src` and `dst` as live arrays and returns `dst` untouched (pointer identity and
  refcount preserved, never consuming `src`), matching unmarked `src` in `lean.h`;
- `Array.markLinear` (`lean_array_mark_linear`, `lean.h:1147`): `(owned a) → owned`, models
  unmarked arrays via exclusive-copy semantics (`lean_ensure_exclusive_array`; the linear-mark
  hint bit is not tracked in `HeapObj`);
- `Array.toList` (`lean_array_to_list`, `lean.h:1065`): `(owned a) → owned`, allocates a fresh
  `List α` spine preserving element order and ownership;
- `Array.mk` (`lean_array_mk`, `lean.h:1064`): `(owned l) → owned`, consumes a `List α` chain
  into a fresh exclusive `Array α` preserving element order and ownership;
- `isExclusiveUnsafe` (`lean_is_exclusive_obj`, `lean.h:784`): `(borrowed o) → uint8_t`, returns
  `1` on exclusive (`rc = 1`), `0` on shared (`rc > 1`), fails closed on freed objects (`rc = 0`).

`RealLCNFBridge.lean`, `RealLCNFSemantics.lean`, `RealLCNFBridgeProofs.lean`, `Scalar.lean`,
`CtorIntrinsic.lean`, `LetValue.lean`, and `Backend/LLVM.lean` (still fail-closed) are unchanged.
19 new theorems in `Proofs/H3/ArrayBridge.lean` (`lowerRealLCNFDecl_sound_nat_arr_a3`, entry
semantics, shared-`dst` preservation, ABI/arity checks, and mutant kills) bring `AxiomAudit` to
1,268 theorems (+19 over Slice 15's 1,249). `Tests/H3ArrayTests.lean` `table_size` now pins 21
`ArrSym` entries (was 16; that file was not in the original Slice 13a patch and failed to build).
`Tests/H3ArrayShims13aTests.lean` kills mutants M1–M6 (`propagateMark` consuming `src`,
`markLinear` plain identity on shared arrays, `toList`/`mk` round-trip and RC parity,
`isExclusiveUnsafe` exclusive vs shared parity, `arrCallArityOk` rejecting un-dropped erased
arguments, and LLVM fail-closed emission).

Measured on pinned `con-leche` (rebased onto Slice 15 `01333d30`; pin tables included and excluded
agree except `lowered_unproved`):
- `rejected`: 1,969 → 1,844 (-125); `erased_arg` bucket: 220 → 85 (-135); `closure_pap` 277 → 286,
  `non_scalar_object` 1,069 → 1,066, `external_call` 42 → 44, `other` 48 → 50 (newly admitted
  callers now stop at a later blocker);
- `proved_arr`: 239 → 244 (+5), `proved_closure`: 1,649 → 1,652 (+3), `proved_str`: 31 → 32 (+1),
  `proved_lib`: 215 → 227 (+12), `lowered_unproved`: 6,948 → 7,052 (+104; 33,935 → 34,039 with
  pin tables); `timeout` 0; 0 rows lost and 0 status changes;
- source `fully_lowered`: 948 → 997 (+49), `partly_lowered`: 614 → 573 (-41);
- `benchmarks/h3_init_call_classes.json`: `tableEntry` 34 → 38 (+4), `unsupported` 231 → 227 (-4).

**H3.2-N3 Slice 17: `Nat` bitwise shims.**

Five `NatRtSym` entries extend `natLCNFTable` (14 `NatRtSym` entries), each
`(borrowed, borrowed) → owned` and forwarding to the pinned `v4.36.0` `lean.h` entry:
`Nat.shiftRight` (`lean_nat_shiftr`, `lean.h:1868-1875`), `Nat.shiftLeft` (`lean_nat_shiftl`,
`lean.h:1859`), `Nat.land`/`lor`/`xor` (`lean_nat_land`/`lor`/`lxor`, `lean.h:1835/1843/1851`).
Semantics share one `rtNatBin`: two valid tagged words take the small fast path (for `shiftr`,
`n2 ≥ wordBits` gives `0`, as in `lean.h`), anything else decodes both arguments and re-encodes the
exact `Nat` result (so `shiftLeft` promotes to a fresh exclusive `LeanMPZ`); invalid tags and wrong
arity are type errors. `Nat.pow`, `log2`, `testBit`, `gcd`, `repr` and unknown externs stay
rejected (`unsupported_nat_ops_rejected`); `RealLCNFBridge.lean` (external call path still
fail-closed), `RealLCNFSemantics.lean`, `RealLCNFBridgeProofs.lean` and `Backend/LLVM.lean` are
unchanged. 17 new audited theorems (`rtNatBin_{sound,preserves,spec}`, `natShiftrFast_eq`, per-op
`_sound`/`_spec`, `rtNat_preserves_existing_rc`, `natLCNF_bitwise_supported`,
`unsupported_nat_ops_rejected`) bring `AxiomAudit` to 1,285 theorems (+17 over Slice 13a's 1,268).
`Tests/H3NatBitwiseTests.lean` kills mutants M1–M7 (`shiftr→shl`, `land`/`lor` swapped, owned
first argument, `Nat.pow` admitted, unknown extern admitted, `shiftr` amount masked mod word size,
`shiftl` truncated to a small word). A linked C probe against `libleanshared` checks the shims at
the 63/64/65 shift boundary and that a borrowed `LeanMPZ` argument keeps `rc = 1`.

Measured on pinned `con-leche` (onto Slice 13a `2513fedb`):
- `rejected`: 1,844 → 1,807 (-37), all from `non_scalar_object` 1,066 → 1,029; other buckets unchanged;
- `proved_nat`: 102 → 106 (+4), `proved_arr`: 244 → 257 (+13), `lowered_unproved`: 7,052 → 7,072
  (+20; 34,039 → 34,059 with pin tables); `timeout` 0; 0 rows lost and 0 status changes;
- source `fully_lowered`: 997 → 1,017 (+20), `partly_lowered`: 573 → 570 (-3);
- `benchmarks/h3_init_call_classes.json`: `tableEntry` 38 → 43 (+5), `unsupported` 227 → 222 (-5);
- `batteries` ratchet: `rejected` 1,377 → 1,371, `max_lowered_unproved` 262 → 268.

**H3.2-BA Slice 18: `ByteArray` read shims.**

`Runtime/ByteArrayRuntime.lean` adds a closed `BaSym` of four read-only entries, each a one-line
forwarder of the pinned `v4.36.0` `lean.h` helper named by the `@[extern]` in
`Init/Data/ByteArray/Basic.lean`: `ByteArray.size` (`lean_byte_array_size`, `(b_obj) → obj`, the
boxed `m_size`), `ByteArray.get` (`lean_byte_array_fget`, `(b_obj, b_obj) → uint8_t`), `ByteArray.uget`
(`lean_byte_array_uget`, `(b_obj, size_t) → uint8_t`) and `ByteArray.usize` (`lean_sarray_size`,
`(b_obj) → size_t`). `get` is the proof-indexed `fget`; `lean_byte_array_get` (`get!`), the writes
and `push` stay rejected (`baLCNF_closed`). Every argument is borrowed and the proof argument is
erased and dropped (`erasedDropCallees`; an undropped one fails `baCallArityOk`).

A `ByteArray` value is `.sarrayId b` of an existing `ArrayBuffer` (no `HeapState` change).
`readBytes` fails closed on a freed buffer (`useAfterFree`), on a non-array value and on a buffer
that is not a byte buffer (`byteBufWF`: a `FloatArray` word is a `typeError`). `size` boxes as a small
`Nat` (`boxSize`), `usize` returns the raw `size_t` (`rawSize`), `get` takes an arch-validated
tagged small index (`idxOf`; a big `Nat` object is rejected) and `uget` a raw `size_t`. Out of
bounds is `outOfBounds` (never `get!`'s `0`).

**I2 (slice precedence).** On a `.sarray .i8` parameter `ByteArray.usize`/`uget` already lower to
the zero-copy `.sarrayLen`/`.sarrayGet` intrinsics, which apply only to non-local callees.
`buildRealBridgeCtxM` therefore registers no `ByteArray` shim when a slice type is in scope
(`paramTypeMap`/`typeOverrides`), so the shims serve only boxed `ByteArray`s (e.g. a field of an
`Option`/structure) and no slice value reaches a forwarder. The Stage 1B external-call throw in
`RealLCNFBridge.lean` is unchanged; `RealLCNFSemantics.lean`, `RealLCNFBridgeProofs.lean` and
`Backend/LLVM.lean` are untouched (the LLVM backend stays fail-closed on the new shims).

`Proofs/H3/ByteArrayBridge.lean` proves `funcsRel_ba` (reflexive: the source and LNIR tables give
each admitted name and its shim the same `BaSym.sem`), and the declaration theorems alone
(`lowerRealLCNFDecl_sound_ba`), with `Nat` + `Array` (`_nat_arr_ba`), with every runtime shim family
and `ptrEq` (`_rt_ba`) and with library copies (`_lib_rt_ba`), on symbol-disjointness lemmas. On the
semantics: `ba_pure` (the heap is unchanged), `readBytes_byte`, `baSize_spec`, `baUsize_spec`,
`baGet_spec`, `baGet_oob`, `baGet_bigNat_rejected`, `baUget_spec`, `baSym_syms` and `baSym_sigs`.
27 new audited theorems bring `AxiomAudit` to 1,312 (+27 over Slice 17's 1,285); the file is in the
`ci_verify.sh` strict-proofs list (27/27 tight). `Tests/H3ByteArrayTests.lean` checks bridge parity
on synthetic declarations, end-to-end lowering of compiled declarations through `buildRealBridgeCtxM`
(boxed `ByteArray` calls the shims; a slice parameter keeps `.sarrayLen`) and the Stage 1B rejection
of `ByteArray.get!`. Mutants killed (source edits, rebuild): `size` raw (M1), out-of-bounds `0` and
`idx + 1` (M2), `get` → `lean_byte_array_get` and an owned argument (M3), `byteBufWF` removed (M4), a
big-`Nat` index accepted (M5), the shim registered with a slice in scope (M6), `uget` with a tagged
index (M7) and a heap-changing read (M8). A linked C probe against `libleanshared` checks the four
forwarders on a 3-byte array and that the borrowed array keeps `rc = 1`.

The `con-leche` driver counts a declaration that lowers to a `ByteArray` shim call as `proved_arr`
(`proved_str` next to a closure application), covered by `lowerRealLCNFDecl_sound_nat_arr_ba`
(`_rt_ba`); a `ByteArray` read that lowered to a slice intrinsic keeps its previous class.

Measured on pinned `con-leche` (onto Slice 17 `a2aa77dd`):
- `rejected`: 1,807 → 1,788 (-19): `non_scalar_object` 1,029 → 986 (-43), `external_call` 44 → 68
  (+24: rejected declarations whose `ByteArray` reads now lower stop at a later external call, mostly
  `UInt8.toNat` and `ByteArray.empty`); other buckets unchanged;
- `proved_arr`: 257 → 262 (+5), `proved_lib`: 227 → 229 (+2), `lowered_unproved`: 7,072 → 7,084
  (+12; 34,059 → 34,071 with pin tables); `proved` unchanged at 3,342; `timeout` 0; 0 rows lost and
  0 status changes;
- source `fully_lowered`: 1,017 → 1,024 (+7), `partly_lowered`: 570 → 577 (+7);
- `benchmarks/h3_init_call_classes.json`: `tableEntry` 43 → 47 (+4), `unsupported` 222 → 218 (-4);
- `batteries` ratchet: `rejected` 1,371 → 1,363, `max_lowered_unproved` 268 → 276.

**H3.2-INT-LOCAL Slice 19: local signed-scalar gate.**

`declUsesSignedScalarLocally` (`IR/BridgeHelpers/TypesAndSigs.lean`) replaces the transitive
`declUsesSignedScalarTransitively` at both call sites (`ingestImpureDeclViaReal` and the
`EvalLCNFCLI` differential). The old gate walked every callee's body, so a declaration with no signed
value of its own was rejected when a callee used `Int` internally. The new gate reads four things:
- the kernel type and value (`cinfo.type`/`cinfo.value?`): a signed type that LCNF erased, for
  example in `Level.leq`/`isEquivLM`, still rejects;
- the declaration's LCNF type and parameters;
- every type position of its own code, through the pure scanner `codeSignedLocal`: `let` types and
  value arguments, `fun`/`jp` parameters and result types, the `cases` type, result type and `alt`
  parameters, `unreach`, `sset` and `box` types, and `.type` arguments;
- the signature of each direct callee (`calleeSigSigned`: `getBaseDecl?` type and parameters,
  otherwise `getOtherDeclBaseType`). An unreadable signature counts as signed (fail-closed); a body is
  never read.

The gate is a pre-filter. Lowering soundness does not depend on it, and a signed value that reaches
the bridge through an admitted call is still an `objPtr` (`builtinImpureType?` maps `Int` to
`tobject`), so it cannot be misread as an unboxed scalar.

`Proofs/H3/SignedGate.lean` (13 theorems, `strict-proofs` 13/13 tight) proves two properties:
- **Position completeness:** `codeSignedLocal_let`, `_let_type`, `_let_callee`, `_cont`, `_cases`,
  `_alt`, `_jp`, `_fun` and `_unreach`.
- **Body independence:** `codeSignedLocal_mono` (the callee predicate is the only way callees are
  read) and `codeSignedLocal_callee_congr` (predicates that agree on `codeCalleesLocal` give the same
  verdict).

`AxiomAudit` goes from 1,312 to 1,325. `Tests/H3SignedGateTests.lean` (no `unsafe def`) kills these
source mutants:
- M1: the gate removed (`Int.ofNat` result admitted);
- M2: the `cases` types ignored;
- M3: the `jp`/`fun` parameters ignored;
- M4: the callee signatures ignored;
- M5: the kernel value dropped (a `have` over `Int`);
- M6: `let` types ignored (`Int32`);
- M7: callee bodies scanned again. This one is caught by the positive test: a caller of a
  clean-signature callee whose body uses `Int` is admitted.

Measured on pinned `con-leche` (onto Slice 18 `c16134df`):
- `rejected`: 1,788 → 1,652 (-136); `signed_int` 307 → 66 (-241). Of the 241, 136 now lower and
  105 stop at a later construct: `non_scalar_object` 986 → 1,066, `closure_pap` 286 → 292,
  `erased_arg` 85 → 92, `external_call` 68 → 72, `other` 50 → 57 and `string` 5 → 6;
- `lowered_unproved`: 34,071 → 34,207 (+136; 7,084 → 7,220 without pin tables). The proved counts
  are unchanged. `timeout` is 0; 0 rows were lost and 0 statuses changed (136 rows added, all
  previously rejected);
- source `fully_lowered`: 1,024 → 1,057 (+33), `partly_lowered`: 577 → 558 (-19);
- `batteries` ratchet: `rejected` 1,363 → 1,362, `max_lowered_unproved` 276 → 277; `c1`
  `max_lowered_unproved` 2,582 → 2,583.

**H3.2-INT Slice 20: arbitrary-precision `Int` shims.**

`Runtime/IntRuntime.lean` adds a closed `IntSym` of six entries, each a one-line forwarder
(`lean_native_rt_<stem>`) of the pinned `v4.36.0` `lean.h` helper: `Int.ofNat` (`lean_nat_to_int`,
owned argument), `Int.add`/`Int.sub` (`lean_int_add`/`_sub`, borrowed, owned result) and
`Int.decEq`/`decLt`/`decLe` (`lean_int_dec_*`, borrowed, `uint8_t`). `Runtime/IntLowering.lean`
holds the closed `intLCNFTable`; `Int.neg`, `Int.mul`, `Int.natAbs`, `Int.toNat`, `Int.ediv`/`emod`
and every fixed-width signed operation stay rejected (`intLCNF_closed`).

Representation (`ValRepresentsInt`): an `Int` lowers to `.taggedPtr`. A small `Int`
(`-intHalf ≤ i < intHalf`, `intHalf = 2^31` on LP64 and `2^30` on ILP32) is
`lean_box((unsigned)i)`: the payload `i mod 2·intHalf` is zero-extended, so `-1` is `0x1_FFFF_FFFF`
on LP64 and `0xFFFF_FFFF` on ILP32. A big `Int` is a `LeanMPZ` cell (tag 250, no object fields)
whose scalar fields are the canonical limbs of `i` when `i ≥ 0`, else `.bool true` followed by the
limbs of `|i|`. `decodeInt` fails closed on a malformed word, a non-canonical cell, or a big cell
whose value is in the small range. `inc`/`dec` on a small `Int` is a no-op.

`lean_nat_to_int` consumes its argument: a small `Nat` up to `LEAN_MAX_SMALL_INT` is returned as the
same word, a larger small `Nat` (`2^31 ≤ n ≤ maxSmallNat` on LP64) allocates a big `Int`, and a big
`Nat` is returned as the same pointer (the `LeanMPZ` limbs are shared). Arithmetic returns the
normalised result (tagged when small); comparisons are signed and leave the heap unchanged.

Wiring: the signed gate admits plain `Int` (`isGateSignedTypeExpr`) and the six callees
(`intCalleeRejected`), and still rejects `cases`, constructors and projections on `Int`
(`Int.ofNat`/`negSucc` cells), every other `Int.*` callee and `Int8`/`16`/`32`/`64`/`ISize`.
`RealBridgeCtxAndSlices` registers each called operation as a local callee (no erased argument;
`intCallArityOk`), `InitCalls.inInitRuntimeTable` and `LibClosureIngest` serve them, and
`scripts/h3_runtime_table.lean` emits the forwarders into `lean_native_rt.c` (drift-checked by
`h3_runtime_sig_check.py`).

`Proofs/H3/IntSoundness.lean` (51 theorems) proves the encoding (`encodeInt_represents`,
`decodeInt_encodeInt`, `valRepresentsInt_unique`), `ofNat_represents`, `ofNat_bigNat_same_ptr`,
`ofNat_small_same_word`, `ofNat_allocates`, the add/sub/dec soundness theorems, `int_cmp_pure`,
`decodeNat_rejects_negInt`, `int_small_rc_noop` and the symbol-table facts.
`Proofs/H3/IntBridge.lean` (17 theorems) proves `funcsRel_int` and `lowerRealLCNFDecl_sound_int`
alone, with `Nat` + `Array` + `ByteArray` (`_nat_arr_ba_int`), with every runtime shim family and
`ptrEq` (`_rt_int`) and with library copies (`_lib_rt_int`). Both files are in the `ci_verify.sh`
strict-proofs list (51/51 and 17/17 tight). The 68 new audited theorems bring `AxiomAudit` from
1,325 to 1,393, all on the standard axioms.

`Tests/H3IntTests.lean` (no `unsafe def`) kills these mutants:
- M1: `Int.ofNat 2147483648` kept as a tagged word (it must allocate a big `Int`);
- M2: `-1` sign-extended (it must be `0x1_FFFF_FFFF`);
- M3: `ofNat` copies a big `Nat` (it must return the same pointer and heap);
- M4: `decodeNat` accepts a negative big `Int`;
- M5: `decLt`/`decLe` unsigned on the tagged words;
- M6: `cases` on `Int` admitted;
- M7: `Int8`/`ISize` admitted, or `inc`/`dec` on a small `Int` touches the heap;
- M8: `ofNat` on a small `Nat` allocates or re-tags.

The `con-leche` driver counts a declaration that lowers to an `Int` shim call as `proved_nat`
(covered by `lowerRealLCNFDecl_sound_nat_arr_ba_int`/`_rt_int`).

Measured on pinned `con-leche` (onto Slice 19 `3a9f1b92`):
- `rejected`: 1,652 → 1,586 (-66); `signed_int` 66 → 0; other buckets unchanged;
- `proved_nat`: 106 → 156 (+50), `proved_lib`: 229 → 230 (+1), `lowered_unproved`: 34,207 → 34,222
  (+15; 7,220 → 7,235 without pin tables). `timeout` is 0; 0 rows were lost and 0 statuses changed
  (66 rows added, all previously rejected);
- source `fully_lowered`: 1,057 → 1,059 (+2), `fully_proved_with_lib`: 216 → 217;
- `benchmarks/h3_init_call_classes.json`: `tableEntry` 47 → 52 (+5), `unsupported` 218 → 213 (-5);
- `batteries` ratchet: `rejected` 1,362 → 1,358, `max_lowered_unproved` 277 → 281.

**Slice 21 (`H3.2-S1b`, multi-field polymorphic record boxed rule).** In
`IR/BridgeHelpers/TypesAndSigs.lean`, `isMultiFieldBoxedStruct` identifies non-recursive,
index-free, single-constructor, non-builtin `Type`-valued structures whose constructor has
`countRelevantCtorFields ≥ 2` (matching Lean's `hasTrivialStructure?` /
`hasTrivialImpureStructure?`: such records are never unboxed and are always boxed `.objPtr`
objects). `isDefinitelyRelevantFieldAux` (fuel = 4) counts a `.const`-headed field as relevant
only when it resolves to an `inductInfo` with `isNonPropTypeFormer ival.type`, or a `defnInfo`
unfolded within fuel and re-checked against `Sort`/`Prop`/erased/unit; `opaqueInfo`, `axiomInfo`,
`quotInfo`, `ctorInfo`, `recInfo`, `thmInfo`, missing declarations, and fuel exhaustion all fail
closed (`false`). In `isHiddenClosureTypeExprAux`, when `relevantCtorFieldTypes?` returns `none`
on an application with loose bound variables (`e.hasLooseBVars && e.getAppNumArgs == ival.numParams`,
e.g. `CheckerOps #1`, `CoreFns #1`, `Pages #1`, `IdTable #1`, `Seg #1`), `isMultiFieldBoxedStruct`
returns `false` (not a hidden closure). All edge cases remain fail-closed (`true`): 0-constructor
inductives (`Empty`), 0-relevant-field structures (`PUnit`, `ZeroPoly`), 1-relevant-field wrappers
(including 2-field structs where one field is `Prop`/erased, an alias to `Type`/`Prop`/a `Prop`
predicate, or an `opaque` type leaving 1 relevant field), single-ctor recursive or indexed
inductives, definitions unfolding to `∀`, closed unreadable fields, bound heads (`m α`), and fuel
exhaustion. Closure-typed field projections (`ops.whnf`) still require `allowClosures`.

`Proofs/H3/BoxedStruct.lean` (20 audited theorems, 21/21 `strict-proofs` tight, 0 warnings, added
to `ci_verify.sh`, `AxiomAudit`, and `CertChecker`) proves `boxed_not_trivial`, `loose_bvar_boxed`,
`one_field_still_closure`, `prop_field_leaves_one_still_closure`, `opaque_field_not_relevant`,
`axiom_field_not_relevant`, `defn_to_sort_not_relevant`, `sort_alias_field_leaves_one_still_closure`,
`recursive_or_indexed_stays_closure`, and supporting fail-closed lemmas. `AxiomAudit` goes from
1,393 to 1,413. `Tests/H3BoxedStructTests.lean` (0 `unsafe def`) kills mutants M1–M7 (including
`abbrev Tag := Type`, `abbrev MyProp := Prop`, `abbrev MyTyFn := Nat → Type`, `abbrev MyPropPred`,
and `opaque OpaqueTag : Type 1 := Type`) and checks agreement with `hasTrivialStructure?` /
`hasTrivialImpureStructure?`.

Measured on pinned `con-leche` (onto Slice 20 `bd117e96`):
- `rejected`: 1,586 → 1,402 (-184); `non_scalar_object` 1,066 → 880 (-186), `closure_pap`
  292 → 294 (+2 reaching body-level closure/PAP), `signed_int` 0 → 0; other buckets unchanged;
- `proved_arr`: 262 → 268 (+6), `proved_closure`: 1,652 → 1,659 (+7), `lowered_unproved`:
  34,222 → 34,393 (+171; 7,235 → 7,406 without pin tables); `timeout` 0, 0 rows lost, 0 statuses
  changed, 184 rows added;
- source `fully_lowered`: 1,059 → 1,174 / 1,875 (+115), `partly_lowered`: 558 → 445 (-113),
  `fully_proved_with_lib`: 217 → 222 (+5).

**Slice 22 (`H3.2-S1D-CLOSURE-SIG`, positive-evidence closure-typed Stage 1D signatures).** In
`IR/BridgeHelpers/TypesAndSigs.lean`, `closureSigClassAux` (fuel 8) classifies a signature slot as
`ClosureSigClass.knownClosure` only on positive evidence: a function type whose codomain is a
runtime value (`isRelevantClosureCodomain`: not a sort, not a `Prop`), a `defnInfo` with matching
universe arity whose unfolding is a known closure (`IO α`, `Lean.Macro`, `CheckCM α`), a safe,
non-recursive, index-free, single-constructor, non-builtin, fully applied `Type`-valued structure
with exactly one field that is itself a known closure (`BEq α`, unboxed by Lean to its field), or an
application `#k X` of a bound type former (`m α`). Fuel exhaustion, `opaqueInfo`/`axiomInfo`/other
or missing constants, and every other head give `unknown`; indexed inductives (`Idx 0`), zero- or
multi-field structures (`Z0`), sorts and erased codomains give `notClosure`. Unlike
`isHiddenClosureTypeExpr`, whose out-of-fuel/unreadable answer is the fail-safe `true`, `unknown`
never admits. `isKnownClosureSigSlotExpr` further requires the slot's impure type to be a boxed
pointer (`.objPtr`/`.taggedPtr`) and not a signed integer, so slices, scalar tuples, scalars and
scalar-unboxed wrappers are never admitted. `stage1DSigSlotClass` admits it, under binders as a
heap slot, only when `allowBoxed && (isBoxedSigSlotExpr env dom || (allowClosures &&
isKnownClosureSigSlotExpr env dom))`; with `allowClosures = false` the class is unchanged, and an
`@[export]` declaration still never qualifies for Stage 1D. The LLVM backend stays fail-closed on
the admitted declarations (C-only).

`Proofs/H3/ClosureSig.lean` (22 audited theorems, 23/23 `strict-proofs` tight, added to
`ci_verify.sh`, `AxiomAudit` and `CertChecker`) proves non-interference against a verbatim Slice 21
copy (`slot_class_eq_s21`, `signature_class_eq_s21` by induction over the signature, plus
`slot_class_closures_off`, `slot_class_boxed_off`, `loose_slot_closures_off`, `loose_slot_boxed_off`,
`exported_never_stage1D`), positive-evidence soundness (`fuel_zero_unknown`, `indexed_not_closure`,
`multi_or_zero_field_not_closure`, `erased_codomain_not_closure`, `sort_not_known`,
`opaque_unknown`, `missing_unknown`, `known_slot_boxed`, `known_slot_unsigned`, `signed_not_known`,
`non_boxed_not_known`) and admission (`forall_known`, `bvar_app_known`, `slot_admits_loose_known`,
`slot_admits_closed_known`). `AxiomAudit` goes from 1,413 to 1,435.
`Tests/H3ClosureSigTests.lean` (0 `unsafe def`) kills mutants M1–M12: closures need
`allowClosures` (M1) and `allowBoxed` (M2), never on `@[export]` (M3); `Int8`–`ISize` (M4),
`ByteArray`/`FloatArray`/scalar pairs (M5) and `Prop`/`Sort`/`Unit`/`lcErased`/type formers (M6) are
never closures; `α → α`, `BEq α`, `m α`, `WrapFn α` qualify with both flags and lower to the impure
types (M7); LLVM rejects the admitted declaration (M8); the 9-deep chains `W9` (M9) and `P9 #0`
(M10) exhaust fuel and are refused although they are closures with fuel 11; `Idx 0` (M11) and `Z0`
(M12) are refused.

Measured on pinned `con-leche` (onto Slice 21 `b023da94`):
- `rejected`: 1,402 → 1,218 (-184); `non_scalar_object` 880 → 669 (-211), `closure_pap`
  294 → 285 (-9), `string` 6 → 5; rows newly reaching body-level checks: `erased_arg` 92 → 121
  (+29), `external_call` 72 → 76 (+4), `other` 57 → 61 (+4); `signed_int` 0 → 0;
- `proved`: 3,342 → 3,343, `proved_arr`: 268 → 269, `proved_closure`: 1,659 → 1,662,
  `proved_lib`: 230 → 244 (+14), `lowered_unproved`: 34,393 → 34,558 (+165; 7,406 → 7,571
  without pin tables); `timeout` 0, 0 rows lost, 0 rows newly rejected, 0 proved rows lost;
- source `fully_lowered`: 1,174 → 1,287 / 1,875 (+113), `partly_lowered`: 445 → 375 (-70),
  `fully_proved_with_lib`: 222 → 225 (+3).
The remaining signature-level rejections are dominated by 106 rows whose rejection moved from the
return slot to a body-level `taggedPtr`/`objPtr` argument (`lowerRealArg`), outside this slice.

**Slice 23 (`H3.2-PAP-CLOSED`, `_closed_N` and closure-returning aux Stage 1D signatures).** In
`IR/BridgeHelpers/RealBridgeCtxAndSlices.lean`, `auxDeclStage1DSigClassM` previously used
`md.type.getForallBody` (stripping all arrows, hiding closure-typed return values on `_closed_N`
and curried compiler-synthesised declarations) and returned `some true` on `ty == .objPtr ||
ty == .taggedPtr` before consulting `allowClosures`. Slice 23 factors the check into pure
`peelForallN`, `isImpureClosureObjType`, `auxDeclSlotClass`, and `auxDeclStage1DSigClass`:
- `peelForallN n e` peels exact `n` leading `forallE` binders (consuming `mdata`) and fails closed
  with `none` when fewer than `n` binders exist (no `getForallBody` fallback), preserving trailing
  arrows in the return type of `_closed_N` and curried aux declarations;
- closure-typed slots (`closureSigClassAux env 8 monoTy.consumeMData == .knownClosure ||
  isClosureTypeExpr monoTy`) are gated BEFORE the `.objPtr`/`.taggedPtr` branch for BOTH parameter
  and return slots, requiring `allowClosures = true`, positive evidence
  (`isKnownClosureSigSlotExpr`), and Lean impure heap-object agreement (`isImpureClosureObjType`:
  `object` or `tobject`, never scalar/`tagged`/`erased`/`void`);
- arity mismatch (`monoParamTys.length != impParamTys.length`), missing mono/impure signature,
  slices, and scalar tuples all fail closed (`none`); `@[export]` declarations remain unchanged.

`Proofs/H3/PapClosed.lean` (21 audited theorems, 24/24 `strict-proofs` tight, 0 warnings, added to
`ci_verify.sh`, `AxiomAudit`, and `CertChecker`) proves `peelForallN` exactness and fail-closed,
impure `object`/`tobject` agreement, pre-`.objPtr` `allowClosures = false` rejection on both
parameter and return slots, arity-mismatch and `peelForallN = none` rejection, 0-param `_closed_N`
admission, and exact Slice 22 agreement on non-closure slots and signatures. `AxiomAudit` goes from
1,435 to 1,456. `Tests/H3PapClosedTests.lean` (0 `unsafe def`) kills mutants M1–M9 (including live
lowering of compiler-generated `useClosedPap._closed_0`, `erasedCloParam._redArg`,
`polyCloParam._redArg`, `makeCarrierAux._redArg`, `@[export]` unchanged, and LLVM fail-closed).

Measured on pinned `con-leche` (onto Slice 22 `17756998`):
- `rejected`: 1,218 → 1,154 (-64); `closure_pap` 285 → 221 (-64), eliminating 93 of 94 Stage-1B PAP rejections (64 lowered, 29 advancing; 1 surviving `ConLeche.Driver.clockMs`);
  all other buckets unchanged;
- `lowered_unproved`: 34,558 → 34,622 (+64; 7,571 → 7,635 without pin tables); all proved counts
  unchanged; `timeout` 0, 0 rows lost, 0 statuses changed, 64 rows added;
- source `fully_lowered`: 1,287 → 1,298 / 1,875 (+11), `partly_lowered`: 375 → 367 (-8),
  `fully_proved_with_lib`: 225 → 225;
- `std_init_data` (`allowClosures = false` corpus): `proved` unchanged (134), `lowered_unproved`
  281 → 276 (-5), `rejected` 1,358 → 1,363 (+5) — closing 5 closure-bearing aux declarations that
  previously bypassed `allowClosures = false` via the pre-`.objPtr` shortcut.

**Slice 24 (`H3.2-REPR-NAME`, five leaf runtime shims).** Five `@[extern]` leaves had no shim
(`initReasonOf` = `externNotInTable`), so every caller and every library-copy closure reaching them
was rejected; `Nat.reprFast` alone accounted for 108 rejections. Slice 24 adds them to the runtime
table (`Runtime/ReprNameRuntime.lean`) with `lean.h` ownership (checked by `h3_runtime_sig_check.py`):

| Lean name | C symbol | signature |
|---|---|---|
| `Nat.pow` | `lean_nat_pow` | `@& tobj, @& tobj → tobj` |
| `String.ofList` | `lean_string_mk` | `tobj → obj` (consumes the list) |
| `USize.repr` | `lean_string_of_usize` | `size_t → obj` |
| `Lean.Name.beq` | `lean_name_eq` | `@& tobj, @& tobj → uint8_t` |
| `System.Platform.getNumBits` | `lean_system_platform_nbits` (not in `lean.h`) | `tagged → tobj` |

`lean_system_platform_nbits` is a derived shim (`lean_box(sizeof(void *) * 8)`); the ABI probe checks
it against the real symbol. `Nat.pow` borrows both arguments per `lean.h` (`lean_nat_pow(b_lean_obj_arg,
b_lean_obj_arg)`); exponents `≥ 2^32` with base `> 1` are `arithmeticOverflow`, as in the runtime.
`Name.beq` is modelled as `Lean.Name.beq` on the decoded names (anonymous = `box(0)`, `str` = tag 1,
`num` = tag 2, cached hash scalar); the C hash fast path is a trusted correspondence (§7 T7).
Admission (`reprNameCalleeAdmit?`) requires `runtimeTable sym` plus the exact borrow vector, and
`libServedByShim` stops the closure builder from copying a shimmed leaf. Library copies stay
all-or-nothing (`libClosureMaxSize = 48`).

`Proofs/H3/ReprNameBridge.lean` (26 audited theorems, 26/26 `strict-proofs`, added to `ci_verify.sh`,
`AxiomAudit` 1,456 → 1,482 and `CertChecker`) composes the five shims onto the Slice 20 runtime table
(`funcsRel_rt_rn`, `lowerRealLCNFDecl_sound_rt_rn`, `lowerRealLCNFDecl_sound_lib_rt_rn`) and proves
exact arity, ownership and symbol mutants rejected, ILP32/LP64 `numBits`, `Nat.pow`/`Name.beq`
specifications and heap purity. `Tests/H3ReprNameTests.lean` (0 `unsafe def`) kills ownership,
shim-removal, unshimmed-neighbour (`String.toUTF8`, `Nat.gcd`), all-or-nothing closure,
`@[export]`, big `Nat.pow` (`≥ 2^64`, ILP32), `numBits` and `Name.beq` (anonymous/`str`/`num`/nested)
mutants, with live lowering of `Nat.repr` (11-member `Nat.reprFast` closure) and `Name.beq` callers.

Measured on pinned `con-leche` (onto Slice 23 `ef10d0a6`):
- `rejected`: 1,154 → 1,044 (-110); `non_scalar_object` 669 → 558 (-111), `external_call`
  76 → 72 (-4); rows reaching later checks: `closure_pap` 221 → 223, `erased_arg` 121 → 122,
  `other` 61 → 63; 0 `Nat.reprFast` rejections remain;
- `proved_lib`: 244 → 278 (+34), `lowered_unproved`: 34,622 → 34,698 (+76; 7,635 → 7,711 without
  pin tables); other proved counts unchanged; `timeout` 0, 0 rows lost, 0 regressions;
- source `fully_lowered`: 1,298 → 1,322 / 1,875 (+24), `partly_lowered`: 367 → 345 (-22),
  `fully_proved_with_lib`: 225 → 231 (+6);
- `std_init_data`: `rejected` 1,363 → 1,362, `lowered_unproved` 276 → 277; proved unchanged.

**Slice 25 (`H3.2-CONV-BA-EMPTY`, `UInt8.toNat` / `UInt32.toNat` / empty `ByteArray`).** After Slice 24
the `external_call` bucket was dominated by three `externNotInTable` leaves and one `leanBody` constant
(census of the Slice 24 rows: `UInt8.toNat` 28, `ByteArray.empty` 25, `UInt32.toNat` 6,
`ByteArray.emptyWithCapacity` 1). Slice 25 adds a sibling family `CbSym`
(`Runtime/ConvBaEmptyRuntime.lean`, `Runtime/ConvBaEmptyLowering.lean`); the `NatConvSym` and `BaSym`
tables and the `ba_pure` theorem are untouched:

| Lean name | C symbol | signature |
|---|---|---|
| `UInt8.toNat` | `lean_uint8_to_nat` | `uint8_t → tagged` |
| `UInt32.toNat` | `lean_uint32_to_nat` | `uint32_t → tobj` |
| `ByteArray.emptyWithCapacity` | `lean_mk_empty_byte_array` | `@& tobj → obj` |
| `ByteArray.empty` | derived `lean_native_rt_byte_array_empty` | `void → obj` |

`ByteArray.empty` is a `leanBody` constant (`emptyWithCapacity 0`), but a library copy of it cannot
lower: a copied declaration may not return a `ByteArray` (`.sarray .i8` is not a Stage-1B return
type). It is therefore served by a derived shim, `lean_mk_empty_byte_array(lean_box(0))`, admitted only
with the `leanBody` reason and a parameterless signature; the test pins the `Init` body. Admission
(`convBaEmptyCalleeAdmit?`) otherwise requires `runtimeTable sym` and the exact borrow vector
(`[false]`, `[false]`, `[true]`); `UInt16.toNat` and every other neighbour stay fail-closed. The model
boxes the zero-extended value (`encodeNat`: big on ILP32 for `uint32 ≥ 2^31`), rejects an out-of-range
word, and allocates a fresh exclusive empty buffer (`.sarrayId`) for a scalar capacity; a non-scalar
capacity, where `lean.h` panics, fails closed. The ABI probe checks `0`, `255`, `2^32-1`, size 0 and
the derived shim.

`Proofs/H3/ConvBaEmptyBridge.lean` (28 audited theorems, 28/28 `strict-proofs`, `AxiomAudit`
1,482 → 1,510, `CertChecker`, `ci_verify.sh`) composes the family onto the Slice 24 table
(`funcsRel_rt_cb`, `lowerRealLCNFDecl_sound_rt_cb`, `lowerRealLCNFDecl_sound_lib_rt_cb`) and proves
the closed table, exact arity, ownership and symbol mutants, the `0`/`255`/`2^32-1` boundaries,
range rejection, heap purity of the conversions, `mkEmpty_spec`, non-scalar rejection and
`ByteArray.empty = emptyWithCapacity (box 0)`. `Tests/H3ConvBaEmptyTests.lean` kills ownership,
symbol, neighbour (`UInt16.toNat`, `ByteArray.push`), boundary, empty-size and `@[export]` mutants
(an exported `Nat` parameter is still "Unsupported exported parameter").

Measured on pinned `con-leche` (onto Slice 24 `146dbfbe`):
- `rejected`: 1,044 → 987 (-57); `external_call` 72 → 12 (-60), `non_scalar_object` 558 → 561
  (+3 rows advancing to the body argument check); 0 `UInt8.toNat`/`UInt32.toNat`/`ByteArray.empty`/
  `emptyWithCapacity` rejections remain;
- `proved_str`: 32 → 41 (+9), `lowered_unproved`: 34,698 → 34,746 (+48; 7,711 → 7,759 without pin
  tables); other proved counts unchanged; `timeout` 0, 0 rows lost, 0 regressions;
- source `fully_lowered`: 1,322 → 1,351 / 1,875 (+29), `partly_lowered`: 345 → 332 (-13),
  `fully_proved_with_lib`: 231 → 234 (+3);
- `std_init_data`: `rejected` 1,362 → 1,358, `lowered_unproved` 277 → 281 (at the ceiling); proved
  unchanged.

**Slice 26 (`H3.2-PANIC`, `panicCore`).** `panic!` lowers to a specialised `panic._at_…` copy, and the
library `panic._redArg` calls `panicCore ◾ inst msg`. `panicCore` is `@[extern "lean_panic_fn_borrowed"]`
with impure signature `(α ◾, @&inst tobj, msg obj) → tobj`, and was rejected as `externNotInTable`.
Slice 26 adds a one-entry sibling family `PanicSym` (`Runtime/PanicRuntime.lean`,
`Runtime/PanicLowering.lean`):

| Lean name | C symbol | signature |
|---|---|---|
| `panicCore` | `lean_panic_fn_borrowed` | `@& tobj, obj → tobj` |

The name gate is `panicCore` only: `panic`, `panicWithPos`, `panicWithPosWithDecl` and `outOfBounds`
stay `leanBody` (copied as library closures when they lower), and `Array.get!Internal` is out of scope.
The erased `α` is dropped through `erasedDropCallees`, the only new member being the runtime shim
(no local callee is added). Admission (`panicCalleeAdmit?`) requires `runtimeTable
"lean_panic_fn_borrowed"` and the runtime borrow vector `[true, false]`; `lean_panic_fn` (owned default)
is not a table member. Only a heap result is admitted (`panicRetTyOk`: `tobj`/`obj`), and a call whose
result is `unbox`ed (a boxed scalar `α`) is rejected. Because `lean_panic_fn_borrowed` `lean_inc`s
its default, the default must also be a guaranteed `tobj` (`checkPanicDefaultsM`): only a binder of
heap type bound by a `Nat` literal (tagged word or fresh `LeanMPZ`) or `String` literal, or an alias
of one, is admitted. Everything else fails closed: a nullary constructor (`Option.none`, `List.nil`,
`Unit.unit`, `Name.anonymous`, `Syntax.missing`), which `RealLCNFBridge` lowers to an untagged `0`
(`NULL` to the C shim); a boxed scalar stored in a constructor (`Option UInt8`, `Option Bool`), since
`box` of a scalar lowers to the identity; and a parameter, projection, join-point parameter, closed
constant or call result, which may carry either. The model
(`object.cpp:198-207`) `inc`s the borrowed default (a no-op on a tagged scalar), consumes the owned
message and returns the default; an untagged default, a scalar message or a third argument fail
closed. The stderr message, `LEAN_ABORT_ON_PANIC`, exit-on-panic and `LEAN_BACKTRACE` are not
modelled (§7 T9). The ABI probe, with messages off, checks the RC round trip for an object default and
a `lean_box(3)` default.

`Proofs/H3/PanicBridge.lean` (28 audited theorems, 28/28 `strict-proofs`, `AxiomAudit` 1,510 → 1,538,
`CertChecker`, `ci_verify.sh`) composes the family onto the Slice 25 table (`funcsRel_rt_panic`,
`lowerRealLCNFDecl_sound_rt_panic`, `lowerRealLCNFDecl_sound_lib_rt_panic`) and proves the closed
table and name gate, exact arity, the erased-argument drop, ownership and symbol mutants rejected,
scalar result types rejected, and `panicFn_obj_spec`/`panicFn_scalar_spec`/`panicFn_returns_default`.
`Tests/H3PanicTests.lean` kills the missing-drop (3 arguments), ownership (`[false, false]`,
`lean_panic_fn`), widened name gate, scalar-`α` (`UInt8`, `UInt64` callers; `Option UInt8` and
`Option Bool` with the boxed result stored in a constructor), non-`tobj` default (`Option Nat`,
`List Nat`, `Unit` nullary defaults, a parameter default, a closed `String` constant) and `@[export]`
mutants, with live lowering of a `Nat` caller (literal `0` default) that passes exactly two runtime
arguments.

Measured on pinned `con-leche` (onto Slice 25 `b41518ff`): every count, bucket and row is unchanged
(41,578 rows; 0 status or reason changes; `rejected` 987, `proved_lib` 278, `lowered_unproved` 34,746;
`fully_lowered` 1,351 / 1,875). The 109 rejected rows that reach `panicCore` either have an earlier
blocker or pass a default that is not a guaranteed `tobj`. A first measurement without the default
gate lowered 89 `macroRules` rows unsoundly: all of them reach the library copies
`panic._at_.Lean.assembleParts.spec_0` (default `ctor_0[Name.anonymous]`, an untagged `NULL`) and
`panic._at_.Lean.extractImported.spec_0` (default the closed constant
`instInhabitedMacroScopesView`). The gate keeps them rejected. `std_init_data` is also
unchanged (`rejected` 1,358, `lowered_unproved` 281; ceiling 281).

**Slice 27 (`H3.2-BA-SIG`, Stage 1D `ByteArray` parameters).** A `ByteArray` parameter was a
`.sarray .i8` slice, which is only legal in Stage 1B. A Stage 1D declaration (heap ADTs under
`--allow-rc-adt-llvm`) that also took a `ByteArray` was rejected as a non-scalar parameter. Slice 27
admits such a parameter as a boxed `.objPtr` at three sites, each gated on
`!arch.isFreestandingEmbedded`:

- the kernel classifier: `stage1DByteArrayParamSlot arch dom allowBoxed isRet` makes
  `stage1DSigSlotClass` return `some false` (boxed and heap-free) for a hosted `ByteArray`
  parameter under `allowBoxed`;
- `auxDeclSlotClass`: the same for compiler-generated declarations, and only when the impure type is
  `obj`/`tobj`;
- `recoverParamType (embedded := false)`: keeps the impure `.objPtr` instead of recovering the
  `.sarray .i8` slice, and only for Stage 1D.

A return is never admitted: `isRet := true` rejects a `: ByteArray` result in both classifiers. A
`FloatArray` keeps its `.sarray .f64` slice, and a Stage 1D `FloatArray` stays rejected. Without
`allowBoxed`, and on `thumbv6m`/`thumbv8mMain`/`riscv32imac`, every classifier is unchanged. Because
a `.objPtr` `ByteArray` is not a slice, `sliceInScope` registers the existing
`lean_native_rt_byte_array_size` shim for its `ByteArray.size` reads.

**Ownership gate.** This is the Phase-3 `dec_obj` prerequisite of §4 (H3.1 Slice 1): an owned
`ByteArray` must never reach `lean_native_dec_obj`. Ingestion therefore checks two things:

- `baParamAdmit`: a boxed `ByteArray` parameter must be borrowed (`@&`), or ingestion fails with
  "requires borrow `@&`". The mask is computed on the aligned mono signature (`baParamMaskM`); a
  misaligned signature fails closed.
- `checkBaBorrowOnlyM`: a total, fuel-bounded walk of the body (`baBorrowOnly`). It tracks the
  parameter and, once a parameter is tracked, every binder that may hold an owned `ByteArray`
  (`baTrackLet`): the result of a call whose result may be or contain one, the result of a closure
  application, and an object projection of a tracked binder. It rejects any of the following on a
  tracked binder: an `inc`, `dec` or `del`; a `return` or `jmp`; an `oset`; or a
  `ctor`/`pap`/`reuse`/`reset`/alias let that escapes it.
- `calleeMayReturnBaM` decides "may be or contain" fail-closed, from the callee's mono type (peeled
  by its arity) or, without one, its kernel type peeled by its impure arity; a missing callee is
  tracked. `exprMayContainBa` answers `false` only on positive evidence: a proposition or a type, a
  ground type (`Bool`, `UInt*`, `USize`, `Float`, `Float32`, `Char`, `Unit`, `PUnit`, `Nat`, `Int`,
  `String`), `Void`, or an inductive whose constructor fields, instantiated with the actual type
  arguments, recursively cannot (`List Nat`, `Option Nat`, `Nat × Nat`). A definition is unfolded
  (`abbrev Bytes := ByteArray`). It answers `true` on `ByteArray`, `lcErased`, `lcAny`, a type
  variable, a function type, an opaque, axiom or missing constant, and fuel exhaustion. A review
  reproduced the bypass this closes: the first version only tracked callees whose return type was
  literally `ByteArray`, so `let b2 := borrowId._redArg b` (`lcAny → lcAny`) stored an owned
  `ByteArray` in `Option.some`, and a caller's `dec` of the resulting `Option ByteArray` reached
  `@lean_native_dec_obj` (SIGSEGV).

`Proofs/H3/BaSigBridge.lean` (42 audited theorems, 42/42 `strict-proofs`, `AxiomAudit` 1,538 →
1,580, `CertChecker`, `ci_verify.sh`) proves:

- the gate: not without `allowBoxed`, never embedded (all three targets), never a return, never a
  `FloatArray`;
- that the only deviation from the Slice 21 slot classifier is the hosted `ByteArray` parameter
  branch (`slot_class_ba_only_deviation`);
- the `recoverParamType` cases;
- that owned parameters are rejected;
- the `baBorrowOnly` rejections of `dec`/`inc`/`return`, escaping `ctor`/`pap`/`fvar` lets and
  fuel 0;
- that `exprMayContainBa` fails closed on fuel 0, `ByteArray`, `lcAny`, `lcErased`, type variables
  and function types, and that a missing callee type is tracked (`calleeRet_none`); the tracking of
  object projections and closure applications.

`ClosureSig`'s and `PapClosed`'s Slice 21/22 agreement theorems now carry the hypothesis that the slot
is not this branch. `Tests/H3BaSigTests.lean` kills these mutants:

- a lost Stage 1B slice;
- an owned (`baDrop`, also with forced `@&`), escaping (`baEsc`) or owned-slot (`baOwnedSlot`)
  `ByteArray`;
- a Stage 1D `FloatArray`;
- a `ByteArray` return;
- `@[export]`;
- an embedded boxed slot;
- an owned `ByteArray` through a polymorphic callee (`baDirectDec`, `borrowId._redArg`), returned
  in an `Option ByteArray` and `dec`ed by the caller (`baCallerDecsIt`), or through an alias
  (`baAlias`, `abbrev Bytes := ByteArray`).

It also lowers `baOptNat` end to end; its only runtime call is `lean_native_rt_byte_array_size`. The
owned and escaping gate rejections count in the `non_scalar_object` bucket.

Measured on pinned `con-leche` (onto Slice 26 `e15e7e76`):

- `rejected`: 987 → 934 (-53); 52 rows moved to `lowered_unproved` (34,746 → 34,798; 7,759 → 7,811
  without pin tables) and 1 to `proved_arr` (269 → 270). Every other proved count is unchanged.
  `timeout` is 0, with 0 rows lost and 0 non-rejected rows moved.
- All 53 admitted rows take only borrowed (`@&`) `ByteArray` parameters; none is owned.
- source `fully_lowered`: 1,351 → 1,403 / 1,875 (+52), `partly_lowered`: 332 → 309,
  `fully_proved_with_lib`: 234 → 235.
- Rejected buckets: `non_scalar_object` 561 → 516, `closure_pap` 223 → 220, `string` 5 → 0,
  `reset_reuse` 1 → 0, `other` 63 → 64.
- Rows that hold an owned `ByteArray` are conservatively rejected, for example
  `ConLeche.Frontend.liftRes` and `ConLeche.windowsOf`. The latter `inc`s the result of
  `ByteArray.empty`.
- The fail-closed callee check rejects 17 rows that the first version admitted (13
  `lowered_unproved`, 4 `proved_arr`), for example `ConLeche.Frontend.TB.get._redArg`. They track
  the result of a polymorphic callee (`Array.getInternalBorrowed : … → lcAny`) once a `ByteArray`
  parameter is present and then `inc` it, so the gate cannot prove it is not a `ByteArray`.
- `std_init_data`: `rejected` 1,358 → 1,357 and `lowered_unproved` 281 → 282 (ceiling 281 → 282).
  The one row is `ByteArray.toList`, whose `@&bs` reaches only `ByteArray.size`/`get!` and the
  borrowed `toList.loop` slot.

**Slice 28 (`H3.2-PROP-SIG`, dependent proposition parameters in Stage 1D signatures).** Lean
erases a proof: a parameter whose type is a proposition has impure type `◾` and lowers to `.unit`
(`lowerImpureType` → `exprCodomainIsProp`). The kernel-signature classifier `stage1DSigSlotClass`,
however, rejected such a slot when it was not a supported runtime type, and always rejected a slot
with loose bound variables unless it was a boxed object or a known closure. A dependent hypothesis
such as `(hcut : ¬ (x ≤ y))` or `(h : (a == b) = true)` therefore made a Stage 1D declaration
inadmissible (`Unsupported non-scalar parameter …`).

`IR/BridgeHelpers/TypesAndSigs.lean` adds

```lean
def stage1DPropParamSlot (env : Lean.Environment) (dom : Lean.Expr) (allowBoxed isRet : Bool) : Bool :=
  allowBoxed && !isRet && exprCodomainIsProp (some env) dom
```

and checks it first in `stage1DSigSlotClass`, before `dom.hasLooseBVars`, returning `some false`: the
slot is admissible but does not by itself make the declaration Stage 1D. Design constraints:

- Only with `allowBoxed`. The `allowBoxed = false` classifier, and so `declQualifiesForStage1DHeap`
  (which never passes it), is unchanged bit for bit.
- Only for a parameter (`isRet`). A function returning a proof stays as before.
- `exprCodomainIsProp` is used as is, without stripping an outer `forallE`, so the classifier agrees
  with `lowerImpureType` and `isClosureTypeExpr`. `Decidable p` (`Prop → Type`), `Bool`, `Sort _`,
  `Subtype`, `Fin` and slots headed by a bound variable are not propositions and are not erased. A
  `[Decidable p]` instance binder is still skipped by `stage1DSignatureClass.go` and stays a runtime
  `u8`; an explicit `Decidable p` parameter stays rejected.

`Proofs/H3/PropSigBridge.lean` (17 audited theorems, 17/17 `strict-proofs`, `AxiomAudit` 1,580 →
1,597, `CertChecker`, `ci_verify.sh`) proves:

- admission: with `allowBoxed` a proposition parameter is `some false` with or without loose bound
  variables (`slot_prop_admit`, `slot_class_loose_prop`), and whenever the branch fires the slot is
  `some false`, never `some true` (`slot_prop_never_heap`);
- the exact deviation: the classifier is the Slice 27 one with this branch first
  (`slot_class_eq_s27_or_prop`, `slot_class_eq_s27_of_not_prop`);
- non-interference: `allowBoxed = false` and a return slot are the Slice 27 classifier
  (`slot_class_boxed_off_s27`, `slot_class_ret_s27`), the `allowBoxed = false` signature class and
  `declQualifiesForStage1DHeap` are the Slice 21 ones (`signature_class_boxed_off_s21`,
  `declQualifies_eq_s21`), an `@[export]` declaration is never Stage 1D (`exported_unchanged`);
- no runtime value is erased: `Sort _` (`propSlot_sort`), a bound-variable head
  (`propSlot_bvar_head`) and a constant whose type ends in `Type u` (`propSlot_type_former`,
  `returnsProp_succ`).

`ClosureSig`'s `slot_class_eq_s21` (and `slot_class_closures_off`, `loose_slot_closures_off`), and
`BaSigBridge`'s `slot_class_ba_only_deviation` and `slot_class_loose_unchanged`, now carry the
hypothesis that the slot is not this branch; `signature_class_eq_s21` is stated for
`allowBoxed = false` (the only case its callers need). `slot_admits_loose_known` requires a
non-proposition slot.

`Tests/H3PropSigTests.lean` kills five mutants, each confirmed by building the bridge with the
mutation and rerunning the file:

- M1, `some true`: `propCut`'s dependent slot and the classifier table expect `some false`.
- M2, dropping `!isRet`: a proposition return fires the branch.
- M3, erasing `Decidable`/`Bool`: the table of runtime slots (`Decidable p`, `Bool`, `Sort 0`,
  `Sort (u+1)`, `Subtype`, `Fin`, `Nat`, bound variables) and `decExplicit`.
- M4, removing the check, and M5, placing it after `dom.hasLooseBVars`: the dependent binders of
  `propCut` (`hcut : ¬ (x ≤ y)`), `propBeq` (`h : (a == b) = true`) and `decInst` are rejected.

End to end, `propCut` and `propBeq` ingest as Stage 1D with parameters
`[taggedPtr, taggedPtr, unit, taggedPtr]`, and `decInst` keeps its `[Decidable (x < y)]` instance as
`i8`. `propExp` (`@[export]`) stays rejected.

Measured on pinned `con-leche` (onto Slice 27 `0cddbf94`):

- `rejected`: 934 → 921 (-13); 11 rows moved to `lowered_unproved` (34,798 → 34,809; 7,811 → 7,822
  without pin tables) and 2 to `proved_closure` (1,662 → 1,664). `timeout` is 0, with 0 rows lost and
  0 non-rejected rows moved.
- The 13 rows are the `ConLeche.Expr.*XP` family (`abstract1XP`, `abstractRangeXP`,
  `allLevelParamsDefinedXP`, `instLevelParamsXP`, `instantiate1LiftXP`, `instantiate1XP`,
  `instantiateListXP`, `instantiateRevXP`, `leavesSubXP`, `wscopedBXP`),
  `ConLeche.Driver.OwnerParse.roundsLoop`, `ConLeche.withExclusiveUnsafe` and an
  `instantiate1LiftXP.match_5.splitter`.
- source `fully_lowered`: 1,403 → 1,404 / 1,875 (+1), `partly_lowered`: 309 → 315,
  `fully_proved_with_lib`: 235 → 236, `fully_proved_with_nat_arr_closure`: 212 → 213,
  `fully_proved_with_runtime_shims`: 217 → 218.
- Rejected buckets: `non_scalar_object` 516 → 503; the others are unchanged.
- `std_init_data`: `rejected` 1,357 → 1,355 and `lowered_unproved` 282 → 284 (ceiling 282 → 284).
  The two rows are `ByteArray.Iterator.curr'` and `ByteArray.Iterator.next'`, whose only
  inadmissible slot was the dependent proof `it.hasNext = true`.

**Slice 29 (`H3.2-EXPRDATA`, `Expr.mkData` / `Level.mkData` / `Expr.mkAppData`).** The cached
`Expr.Data` / `Level.Data` words are built by three `@[extern]` functions with no `lean.h` prototype
(`lean_expr_mk_data`, `lean_level_mk_data`, `lean_expr_mk_app_data`, defined in the toolchain's
`expr.cpp`/`level.cpp`). Every con-leche declaration that constructs an `Expr` or `Level` value
through the smart constructors (the `ConLeche.PinGen` table builders and their `_closed_*` constants)
was rejected on the call (`Unsupported non-scalar argument …`, `Unsupported external … call`).

`Runtime/ExprDataRuntime.lean` adds a closed `ExprDataSym` table of three derived entries:

| Lean | symbol | C signature | domain (else `lean_internal_panic`) |
| --- | --- | --- | --- |
| `Lean.Expr.mkData` | `lean_expr_mk_data` | `(u64, owned Nat, u32, u8 ×4) → u64` | tagged `looseBVarRange < 2^20`, flags `≤ 1` |
| `Lean.Level.mkData` | `lean_level_mk_data` | `(u64, owned Nat, u8, u8) → u64` | tagged `depth < 2^24`, flags `≤ 1` |
| `Lean.Expr.mkAppData` | `lean_expr_mk_app_data` | `(u64, u64) → u64` | total |

The derived bodies (`lean_native_rt_*`, regenerated into `crates/turbo-lean/runtime/lean_native_rt.c`)
implement the pinned bit layout: hash in bits 0–31, approximate depth clamped to 255 in bits 32–39
(`mkAppData` clamps `max + 1` at `254 + 1`), the four `has*` flags in bits 40–43 (or-ed by
`mkAppData`), `looseBVarRange` from bit 44; for a level, the two flags at 32/33 and the depth from
bit 40. `rtExprMkData`/`rtLevelMkData` fail closed on a non-scalar `Nat`, an out-of-range value, a
`d ≥ 2^32` depth word or a flag word above 1; the C body calls `lean_internal_panic` on the same
inputs (T10). `Runtime/ExprDataLowering.lean` maps the three LCNF names to their shims; the hooks are
`InitCalls`, `LibClosureIngest.libServedByShim` and the `RealBridgeCtxAndSlices` admission loop, which
admits a call only with impure borrow flags `[false×n]`, the exact C arity and an `.i64` return.
`Lean.Expr.data` is **not** an entry: `lean.h:3426` declares `lean_expr_data(lean_obj_arg)` (owned)
while the Lean declaration borrows its `@& Expr`, so the ownership disagrees and the call stays
rejected.

`Proofs/H3/ExprDataBridge.lean` (40 audited theorems, 40/40 `strict-proofs`, `AxiomAudit` 1,597 →
1,637, `CertChecker`, `ci_verify.sh`) proves:

- table and bridge: the shims are not builtins and resolve to their entry (`exprDataSym_find_shim`,
  `exprDataBridgeFuncTable_sym`/`_shim`), `funcsRel_exprdata`, `funcsRel_rt_exprdata` and the
  soundness corollaries `lowerRealLCNFDecl_sound_exprdata`, `lowerRealLCNFDecl_sound_rt_exprdata`
  and `lowerRealLCNFDecl_sound_lib_rt_exprdata`, with the tables disjoint from the panic and library
  tables;
- admission: the LCNF table is closed (`exprDataLCNF_closed`, `exprDataLCNF_shims`), the signature
  and call arity are exact (`exprDataSig`, `exprDataCallArity_exact`, `exprData_admit_exact`), and an
  ownership or symbol mutant is rejected;
- semantics: each entry computes its word (`exprMkData_spec`, `levelMkData_spec`,
  `exprMkAppData_spec`) and never changes the heap (`exprData_pure`); the packed fields read back
  bit for bit (`exprMkData_fields`, `levelMkData_fields`) and `mkAppData` clamps the depth
  (`exprMkAppData_depth`);
- fail-closed: an out-of-range or non-scalar `Nat`, a flag word above 1 and a wrong arity are errors
  (`exprMkData_range_rejected`, `…_nonscalar_rejected`, `…_flag_rejected`,
  `levelMkData_range_rejected`, `levelMkData_nonscalar_rejected`, `exprData_arity_rejected`).

`h3_runtime_sig_check.py` compiles the derived bodies with `cc -Werror`/`c++ -Werror` and checks them
against the live `lean_expr_mk_data`/`lean_level_mk_data`/`lean_expr_mk_app_data` exported by the
pinned `libleanshared` (`nm -D`, 3 symbols) on a 200,000-input seeded differential (random flags,
depth words in and beyond 255, `mkAppData` on real data words; first input `2^20 - 1` / `2^24 - 1`)
plus the `mkAppData` depth edges `0/254/255`: 42 entries, 6 derived, 0 disagreements.

`Tests/H3ExprDataTests.lean` kills five mutants: M1 ownership (a borrowed `Nat` or a
non-`runtime_table` reason), M2 name gate (`Expr.data`, `Expr.mkDataForBinder`; `eDat` stays
rejected), M3 arity (±1 argument), M4 layout (field read-back, the 255 and `254 + 1` clamps,
`looseBVarRange` max and or-ed flags, checked by `#guard` against the real `Lean.Expr.mkData`,
`Level.mkData` and `Expr.mkAppData`), and M5 domain (`2^20`, `2^24`, a big `Nat`, a flag word 2).
End to end, `eMk`, `lMk` and `aMk` ingest with one shim call of the exact C arity returning `.i64`.

Measured on pinned `con-leche` (onto Slice 28 `936567d2`):

- `rejected`: 921 → 881 (-40); 35 rows moved to `lowered_unproved` (34,809 → 34,844; 7,822 → 7,857
  without pin tables) and 5 to `proved_lib` (278 → 283). `timeout` is 0, with 0 rows lost and 0
  non-rejected rows moved.
- The 40 rows are all `ConLeche.PinGen`: 16 `PinEntry.value._closed_*` constants, the
  `exprT`/`levelT`/`nameT`/`quoteName`/`refExpr`/`levelListE`/`spliceDump`/`spliceOpDump`
  closed terms, and their specialised `foldrMUnsafe`/`mapMUnsafe`/`Range.forIn'` loops; the
  `proved_lib` rows are `exprT`, `levelT`, `nameT`, `refExpr` and one `assemble` loop constant.
- source `fully_lowered`: 1,404 → 1,408 / 1,875 (+4), `partly_lowered`: 315 → 311.
- Rejected buckets: `non_scalar_object` 503 → 464, `external_call` 12 → 11; the others are unchanged.
- `std_init_data`: unchanged (`rejected` 1,355, `lowered_unproved` 284, ceiling 284); no
  `std_init_data`, c1 or c2 declaration calls these constructors.

**Slice 30 (`H3.2-PAP-LIB`, partial application of copied `leanBody` library targets and zero-erased
admitted runtime shims).** Until Slice 29, `pap` only admitted targets in the current module's
`localDeclNames`; every `pap` to a pure library combinator (`Bool.decEq._boxed`,
`instDecidableEqNat._boxed`, `Id.instMonad._lam_*`, `Except.instMonad._redArg._lam_0`,
`instMonadEIO._aux_*`, `instBEq*._lam_0._boxed`) or an admitted runtime shim (`UInt64.ofNat._boxed`,
`Nat.decEq._boxed`) was rejected as `Unsupported partial application of an unknown target`.

Option A extends `pap` resolution across three disjoint, stable `funId` tiers without touching any
protected bridge or backend file:

1. **Disjoint 3-tier `funId` table (`IR/BoxedWrapper.lean`)**: `papTargetFunIdAt?` /
   `papTargetFunId?` and `papTargetEntryWithExtAt?` / `papTargetEntryWithExt?` order the tiers
   `(local, shim, lib)`: Tier 0 local targets keep `0 .. localNames.length - 1` bit-for-bit, Tier 1
   zero-erased admitted runtime shims occupy `localBase + shimIdx` (fixed canonical 47-entry table,
   completely independent of any root's library closure size), and Tier 2 copied `leanBody` library
   targets occupy `localBase + shimNames.length + libIdx` (where `localNames.length ≤ localBase`).
   Library copies keep `localDeclNames = #[]` (so they cannot call module-local declarations) while
   receiving `papLocalBase = localDeclNames.size` and optional `papLibNames?` from
   `collectLibClosureM` / `ingestImpureDeclWithLibM`: passing `papLibNames? := some moduleLibNames`
   numbers Tier 2 `funId`s uniformly across distinct roots, library copies, and
   `boxedWrapperDeclsM(moduleLocalDeclNames, moduleLibNames, ...)` (while still gating each root's
   admitted `.libCopy` targets to its own verified `st.libDeclNames`). Trailing `._boxed` aliases
   resolve to the exact same `(funId, arity)` as their base, and `papTargetBase?` /
   `papTargetEntry?` remain unchanged.
2. **Closed zero-erased shim gate & `ByteArray` exclusion (`IR/BridgeHelpers/RealBridgeCtxAndSlices.lean`)**:
   `papZeroErasedShimTable` lists the 47 positive-arity zero-erased shims across the 7 non-extern
   forwarder families (`natRuntimeCalleeShim?` excluding `UInt64.ofNatLT`/`USize.ofNatLT`/`USize.ofNat32`,
   `intRuntimeCalleeShim?`, `mixHashCalleeShim?`, `strCalleeAdmit?`, `convBaEmptyCalleeAdmit?`
   excluding 0-arity `ByteArray.empty`, `reprNameCalleeAdmit?` excluding 0-arity
   `System.Platform.getNumBits`, and `exprDataCalleeAdmit?`). It excludes every `erasedDropCallees`
   family (`Array.*`, `ByteArray.*`, `panicCore`), `ptrEq`, `externNotInTable`, and `IO.*`/`IO.FS.*`,
   and requires every lowered parameter type to be non-`.unit` (`papShimParamTysOk`). Separately,
   `papTargetNoBaParamM` rejects any `pap` target (all 3 tiers) whose mono/kernel parameter list
   contains `ByteArray` (unfolding `abbrev` aliases), preventing `BoxedWrapper.wrapBorrowDec` from
   emitting `@lean_native_dec_obj` on a `LeanScalarArray` (`m_tag = 248`).
3. **Fail-closed library closure & boxed wrappers (`LibClosureIngest.lean`, `DeclIngestAndValidation.lean`)**:
   When `allowClosures && allowRcAdt`, `collectLibClosureM` collects `pap` target bases (stripping
   `._boxed`) alongside `fap` callees, recursively traverses copied library decls (running
   `libImpureDeclM` under `withoutModifyingEnv` and threading `papLocalBase := localDeclNames.size`
   and `papLibNames?`), and rejects the whole closure if any `pap` target fails
   `papTargetLibWrapperOkM` (`papTargetNoBaParamM` + `mkBoxedWrapperDecl?`). `boxedWrapperDeclsM`
   emits `closureBoxedSym funId` wrappers for local (`mangleDeclNameInEnv`), zero-erased shim
   (`papTargetShimSymM`), and copied library (`libSymbol`) targets; when `allowClosures = false` or
   no external `pap` appears, `collectLibClosureM` and `boxedWrapperDeclsM` are bit-for-bit unchanged.

`Proofs/H3/PapLibBridge.lean` proves 35 registered theorems (36/36 strict-proofs, `AxiomAudit`:
1,637 → 1,672): `funId` injectivity across all 3 tiers (`papTargetFunIdAt?_injective`,
`papTargetFunId?_injective`), shim `funId` invariance across distinct library closures
(`papTargetFunIdAt?_shim_indep_lib`), library-copy / root `funId` agreement and zero local-tier
collision (`papTargetFunIdAt?_copy_eq_root`, `papTargetEntryWithExtAt?_copy_eq_root`,
`papTargetFunIdAt?_copy_ge_localBase`), bit-for-bit local `funId` stability and `._boxed` aliasing,
zero-erased shim gate completeness and exclusions (`Array.*`, `ByteArray.*`, `panicCore`,
`UInt64.ofNatLT`, `USize.ofNatLT`, `USize.ofNat32`, `ptrEq`, `IO.eprintln`, `IO.FS.realPath`),
`ByteArray` parameter detection and rejection, arity bounds (`0 < arity ≤ 65535`), and
`allowClosures = false` non-interference. `Tests/H3PapLibTests.lean` exercises end-to-end lowering,
3-local root/copy/`boxedWrapperDeclsM` `funId` agreement, 6-local multi-root module lowering with
shared `papLibNames?` (verifying cross-root disjointness between shim and library `pap` targets and
1-for-1 wrapper agreement), and wrapper generation for `Nat.decEq`, `Nat.add`, `UInt64.ofNat`,
`Bool.decEq`, and `List.lengthTR`, and kills mutants M1–M6 (`IO.eprintln`, `IO.FS.realPath`,
`Array.size`, direct and `abbrev` `ByteArray` parameters, saturated/zero-arity `pap`, and
`allowClosures = false`).

Measured on pinned `con-leche` (onto Slice 29 `2e86176a`):

- `rejected`: 881 → 721 (-160 net: +172 newly lowered, minus 12 previously `lowered_unproved`
  callers whose local `pap` target takes a `ByteArray` parameter — `ConLeche.winRead`,
  `ConLeche.Driver.winFin`, and 6 `._lam_*` helpers that were already rejected in Slice 29 — now
  closed by `papTargetNoBaParamM`).
- Newly lowered breakdown: `proved_lib` 283 → 367 (+84), `proved_closure` 1,664 → 1,673 (+9),
  `lowered_unproved` 34,844 → 34,911 (+67 net: +79 gained, -12 `ByteArray`-`pap` soundness closures;
  7,857 → 7,924 without pin tables). `proved`, `proved_nat`, `proved_arr`, `proved_str`,
  `mutual_cycle` (96) and `timeout` (0) are unchanged, with 0 `proved*` rows lost or changed.
- source `fully_lowered`: 1,408 → 1,452 / 1,875 (+44 net: +45 gained, -1 `ConLeche.foldWindows`
  whose `_redArg._lam_0` partially applies `ConLeche.winRead._boxed` taking `@& ByteArray`),
  `fully_proved_with_lib`: 236 → 240 (+4), `partly_lowered`: 311 → 277 (-34).
- Rejected buckets: `closure_pap` 220 → 69 (-151), `erased_arg` 122 → 148 (+26 rows in
  `ConLeche.Cached.ExprOpsC` that moved past `pap Nat.decEq._boxed` to their next blocker),
  `non_scalar_object` 464 → 431 (-33), `external_call` 11 → 9 (-2), `other` 64 (unchanged).
- `std_init_data`: unchanged (`rejected` 1,355, `lowered_unproved` 284, ceiling 284); only the
  bridge source digest moves.

**Slice 31 (`H3.2-PANIC-DEFAULTS`, nullary and `obj` `panicCore` defaults).** Every declaration that
reaches `Lean.addMacroScope` was rejected by the Slice 26 default gate, which admitted only `Nat` and
`String` literal defaults. The closure has two other default shapes:
`panic._at_..extractImported.spec_0` (default `Lean.instInhabitedMacroScopesView`, a full application
of LCNF type `obj`) and `panic._at_..assembleParts.spec_0` (default `ctor_0[Lean.Name.anonymous._impl]`,
result `tobj`). Neither the default gate's guarantee (`lean_inc` on a real heap object or a tagged
scalar) nor the bridge's lowering of a nullary constructor (the untagged word `cidx`) allowed either.

1. **`obj` defaults (`RealBridgeCtxAndSlices.lean`).** `checkPanicDefaultsM` also admits a binder whose
   LCNF type is exactly `obj` (never a tagged scalar, unlike `tobj`) when `panicObjDefaultOk` holds: a
   constructor with arguments and fields (a fresh heap object), a full application, or a `String`
   literal. The call keeps `lean_native_rt_panic_fn_borrowed`, so Slice 26's soundness is unchanged.
   A `tobj` call result, a parameter, a boxed scalar and a nullary constructor stay rejected.
2. **Nullary defaults (`IR/BridgeHelpers/PanicNullaryFusion.lean`, trusted pre-pass).**
   `fusePanicNullaryCode` runs after `PtrEqFusion` and rewrites `panicCore ◾ d msg` to the synthetic
   callee `panicNullaryCallee d msg` (runtime arguments only, so no erased drop) **only** when `d` is
   bound in scope by a `cidx = 0` nullary constructor with no scalar fields (`panicNullaryCtorOk`).
   `cidx > 0` (`TT2.a`, untagged word `1`) is never fused and stays rejected by the default gate.
3. **Derived shim (`Runtime/PanicRuntime.lean`, `PanicLowering.lean`).**
   `lean_native_rt_panic_fn_nullary(b_lean_obj_arg a0, lean_obj_arg msg)` calls
   `lean_panic_fn(lean_box(0), msg)` and returns `a0` unchanged (no `lean_inc`: the bridge word `0`
   is not a heap pointer). `rtPanicFnNullary` accepts only `[.u64 0, .objPtr m]`, `dec`s `m` and
   returns `.u64 0`. The admission loop maps the fused callee to the shim only when `panicCore`
   itself passes `panicCalleeAdmit?` under its pinned impure borrows, and the call-site checks
   require 2 runtime arguments, `panicRetTyOk` and no unboxing (`codeUnboxes`).
   `h3_runtime_sig_check.py` probes the shim (NULL default returned, message consumed) and
   `lean_native_rt.c` is regenerated (+2 lines).

`Proofs/H3/PanicDefaultsBridge.lean` (33 theorems, 33/33 strict-proofs; AxiomAudit 1,672 → 1,705;
CertChecker; `ci_verify.sh`) proves `funcsRel` and `lowerRealLCNFDecl_sound_{panicNullary,
rt_panicNullary, lib_rt_panicNullary}`, the shim spec and its fail-closed rejections (non-zero word,
object default, dead message, arity), symbol/ownership mutants, the constructor gate
(`panicNullaryCtorOk_iff`), the recogniser (`fusePanicLet?`: exact shape, unrecorded default, other
callee, arity) and the `obj` gate (box, nullary and projection rejected). The rewrite itself
(`panicCore ◾ d msg` ≡ `rtPanicFnNullary [d, msg]` for a `cidx = 0` nullary `d`) is argued, not
proved (T9). `Tests/H3PanicDefaultsTests.lean` kills: (a) a boxed `UInt64` default, (b) `cidx > 0`
nullary defaults, (c) a `tobj` call-result default, (d) wrong borrows / symbol; `H3PanicTests` M6
now expects `Option.none` / `List.nil` / `Unit.unit` to use the nullary shim.

Measured on pinned `con-leche` (onto Slice 30 `8a5d2c1b`):

- `rejected`: 721 → 632 (-89; 0 rows lost, 0 regressions). `ConLeche.Frontend.Scan.Equiv*` and
  `ConLeche.PinGen.Dump` rejections: 164 → 81 (`Scan.Equiv.Objects` 47 → 0).
- `proved_lib`: 367 → 455 (+88), `lowered_unproved`: 34,911 → 34,912 (+1; 7,924 → 7,925 without pin
  tables). Other counts unchanged.
- Rejected buckets: `non_scalar_object` 431 → 342 (-89); others unchanged. Source `fully_lowered`
  unchanged (1,452 / 1,875).
- `std_init_data`: `panic._at_.Array.eraseIdx!.spec_0._redArg` (default
  `Array.instInhabited._redArg`, an `obj` application) now lowers: `rejected` 1,355 → 1,354,
  `lowered_unproved` 284 → 285 (ceiling 284 → 285); c1, c2 and the proved floors are unchanged.

**Slice 32 (Protected-File Batch 1 — `@lean_native_dec_obj` `m_tag ≤ 243`, first-class hosted
`ByteArray`, and cross-type `setTag`).** Two quorum-approved edits touch the protected backend and
bridge (`Backend/LLVM.lean`, `IR/RealLCNFBridge.lean`; zero diff on `RealLCNFSemantics.lean`,
`RealLCNFBridgeProofs.lean`, `NatRuntime.lean`, `Value.lean`):

1. **Non-ctor `@lean_native_dec_obj` dispatch (`Backend/LLVM.lean`)**: When `rc == c` reaches 0 at
   `%rel:`, `@lean_native_dec_obj` loads byte 7 (`m_tag`) and branches on `icmp ule i8 %t8, 243`
   (`LeanMaxCtorTag = 243` in `lean.h`):
   - `m_tag ≤ 243` (`%ctor_rel`): runs the existing ctor object-field decrement loop and
     `@lean_native_free_obj`.
   - `m_tag > 243` (`%non_ctor`: `LeanPromise 244`, `Closure 245`, `Array 246`, `StructArray 247`,
     `ScalarArray`/`ByteArray 248`, `String 249`, `LeanMPZ 250`, …): restores
     `store i32 1, ptr %o, align 4` (satisfying `lean_dec_ref_cold`'s `m_rc == 1` precondition even
     for `c > 1` multi-dec) and delegates to `declare extern_weak void @lean_dec_ref_cold(ptr)` when
     linked against `libleanshared` / `libleanrt.a` (or fails closed via `@abort` in standalone
     builds with no Lean runtime, never calling raw `free` on `LEAN_SMALL_ALLOCATOR` slabs).
     Freestanding embedded emission (`emitFreestandingIntrinsics`) emits neither
     `@lean_native_dec_obj` nor `@lean_dec_ref_cold`.
2. **Cross-type `setTag` (`IR/RealLCNFBridge.lean`)**: When `ctx.findSiblingCtor? cur cidx = none`
   (cross-type `reset`/`reuse`), `lowerImpureStepPure` now returns `.ok none` (matching
   `RealLCNFSemantics.evalStep` identically) and clears `activeCtor` and `excluded` for `objVid` to
   `none` (so any subsequent scalar projection stays fail-closed). Matching proof branches updated
   in `Proofs/RealLCNFBridge/{CtorScalarCall,StepMono}.lean`.
3. **First-class hosted `ByteArray` (`TypesAndSigs.lean`, `RealBridgeCtxAndSlices.lean`,
   `LibClosureIngest.lean`, `DeclIngestAndValidation.lean`)**: Hosted `ByteArray` return slots are
   admitted as `some true` (qualifying the declaration as Stage 1D) while `ByteArray` parameters
   stay `some false` (preserving Stage 1B zero-copy `.sarray .i8` on pure borrowed slice functions),
   and owned/escaping hosted `ByteArray` parameters and `ByteArray`-parameter `pap` targets across
   `BoxedWrapper` are admitted (`checkBaBorrowOnlyM` and `papTargetNoBaParamM` lifted on hosted
   targets). Freestanding embedded targets (`.thumbv6m`, `.thumbv8mMain`, `.riscv32imac`),
   `FloatArray`, and `@[export]` stay strictly fail-closed.

`Proofs/H3/DecObjBaSetTagBridge.lean` proves 14 registered theorems (15/15 strict-proofs;
`AxiomAudit`: 1,705 → 1,719; `CertChecker`; `ci_verify.sh`) covering the `@lean_native_dec_obj`
`m_tag ≤ 243` / `store i32 1` / `@lean_dec_ref_cold` IR invariants, freestanding non-emission,
cross-type `setTag` lowering and `activeCtor`/`excluded` clearing, and hosted vs embedded
`ByteArray` slot classification. `Tests/H3DecObjBaSetTagTests.lean` exercises end-to-end hosted
owned/returned/escaping `ByteArray`, hosted `ByteArray`-param `pap` + `boxedWrapperDeclsM`,
cross-type `setTag` + post-clear fail-closed `sproj`, LLVM IR checks, and freestanding/`FloatArray`/
`@[export]` killed mutants. `scripts/h3_runtime_sig_check.py` compiles the actual emitted LLVM IR
of `@lean_native_dec_obj`, links it against `libleanshared.so` (`nm -D` verifies `lean_dec_ref_cold`),
and probes `c = 1` and `c = 2` live across `IO.Promise` (`tag = 244`), small/large `ByteArray`
(`LeanScalarArray`, `tag = 248`), `String` (`tag = 249`), `LeanMPZ` (`tag = 250`), `Closure`
(`tag = 245`), `Array` (`tag = 246`), nested `malloc` ctor holding a `ByteArray`, scalar, `NULL`,
and persistent objects.

Measured on pinned `con-leche` (onto Slice 31 `80f3133c`):

- `rejected`: 632 → 556 (-76; 0 rows lost, 0 regressions, 0 status changes among already-lowered).
- Newly lowered breakdown: `proved_arr` 270 → 274 (+4), `proved_closure` 1,673 → 1,686 (+13),
  `proved_lib` 455 → 457 (+2), `lowered_unproved` 34,912 → 34,969 (+57; 7,925 → 7,982 without pin
  tables). `proved` (3,343), `proved_nat` (156), `proved_str` (41), `mutual_cycle` (96) and
  `timeout` (0) are unchanged.
- source `fully_lowered`: 1,452 → 1,485 / 1,875 (+33), `fully_proved_with_nat_arr`: 179 → 180 (+1),
  `fully_proved_with_nat_arr_closure`: 213 → 214 (+1), `fully_proved_with_runtime_shims`: 218 → 219
  (+1), `fully_proved_with_lib`: 240 → 241 (+1), `partly_lowered`: 277 → 257 (-20).
- Rejected buckets: `closure_pap` 69 → 54 (-15), `non_scalar_object` 342 → 286 (-56), `other`
  64 → 57 (-7), `erased_arg` 148 → 149 (+1), `external_call` 9 → 10 (+1).
- `std_init_data`: 15 declarations now lower (`rejected` 1,354 → 1,339): `proved` 134 → 136 (+2,
  floor ratcheted 134 → 136) and `lowered_unproved` 285 → 298 (+13, ceiling 285 → 298); c1 and c2
  are unchanged.

**Slice 33 (`H3.2-BA-STR-PTR`, 0 protected files).** Admits nine hosted `ByteArray` and `String`
runtime shims in sibling family `Runtime/BaStrRuntime.lean` / `Runtime/BaStrLowering.lean` (keeping
`BaSym`/`StrSym` and all six protected files unchanged; every heap return is a `ByteArray` `tag = 248`
or `String` `tag = 249` strictly above `LeanMaxCtorTag = 243`, released safely via `@lean_dec_ref_cold`):

1. **Five direct exported `libleanshared` forwarders** (all verified `T` in `nm -D libleanshared.so`):
   - `ByteArray.push` → `lean_byte_array_push(lean_obj_arg, uint8_t) → lean_obj_res` (`lean.h:1310`,
     borrows `[false, false]`).
   - `String.toUTF8` → `lean_string_to_utf8(b_lean_obj_arg) → lean_obj_res` (borrows `[true]`; strips
     the trailing NUL terminator, verified live on `""` and multibyte UTF-8).
   - `ByteArray.copySlice` → `lean_byte_array_copy_slice(b_lean_obj_arg, lean_obj_arg ×4, uint8_t) → lean_obj_res`
     (exact borrows `[true, false, false, false, false, false]`; unblocks `lean_body` `ByteArray.extract`).
   - `ByteArray.validateUTF8` → `lean_string_validate_utf8(b_lean_obj_arg) → uint8_t` (borrows `[true]`;
     unblocks `lean_body` `String.validateUTF8`).
   - `String.ofByteArray` → `lean_string_from_utf8_unchecked(lean_obj_arg) → lean_obj_res` (drops
     trailing erased proof `isValidUTF8 : lcErased` via `erasedDropCallees`; unblocks `String.fromUTF8!`).
2. **Three thin C shims for `static inline` `lean.h` helpers** (checked mechanically by `sig_disagreements`):
   - `ByteArray.set!` → `lean_native_rt_byte_array_set` calling `lean_byte_array_set` (`lean.h:1319`;
     borrows `[false, true, false]`, OOB returns `a` unchanged).
   - `String.decodeChar` / `String.Pos.Raw.get'` → `lean_native_rt_string_utf8_get_fast` calling
     `lean_string_utf8_get_fast` (`lean.h:1463`; borrows `[true, true]` + required trailing erased
     proof dropped via `erasedDropCallees`, returns `UInt32`).
   - `String.Pos.next` / `String.Pos.Raw.next'` → `lean_native_rt_string_utf8_next_fast` calling
     `lean_string_utf8_next_fast` (`lean.h:1481`; borrows `[true, true]` + required trailing erased
     proof dropped via `erasedDropCallees`, returns `.taggedPtr` boxed `Nat`, never unboxed `i64`).
3. **Target-split `ByteArray.isEmpty`**:
   - Freestanding embedded targets and Stage 1B `.sarray .i8` slice functions rewrite `ByteArray.isEmpty`
     via `normalizeSliceByteArrayIsEmpty` to zero-copy `ByteArray.usize` + `USize.decEq _ 0` (no heap,
     no runtime call).
   - Hosted Stage 1D (`!sliceInScope && !arch.isFreestandingEmbedded`) calls derived shim
     `lean_native_rt_byte_array_is_empty(b_lean_obj_arg)` (`lean_sarray_size(a0) == 0 ? 1 : 0`,
     comparing raw `size_t` to `0`, never a boxed `Nat` to raw `0`). All `ByteArray`-involving shims
     enforce the `!sliceInScope && !arch.isFreestandingEmbedded` guard.

`ptrAddrUnsafe` stays excluded by standing H3 policy; `String.toList` and `Array.get!Internal`
remain deferred. `Proofs/H3/BaStrBridge.lean` proves 27 registered theorems (27/27 strict-proofs;
`AxiomAudit`: 1,719 → 1,746; `CertChecker`; `ci_verify.sh`). `Tests/H3BaStrTests.lean` covers
end-to-end lowering of all 9 items + `ByteArray.extract`/`String.fromUTF8!` + target-split
`ByteArray.isEmpty` + killed mutants. `scripts/h3_runtime_sig_check.py` checks 46 `entries`,
8 `derived`, and 4 `exported_forwarders` (58 `T` symbols, 8 `nm -D` exported symbols) with live C
ABI probes across all 9 shims and `@lean_native_dec_obj` teardown.

**v4.36.0 basis.** On the pinned `v4.36.0` toolchain this branch targets, eight of the nine shims
above are reachable. The `String.toUTF8` → `lean_string_to_utf8` row is dead on this basis: core
implements `String.toUTF8` in Lean (no `@[extern]`), so its init reason reads `leanBody` where
admission requires `runtimeTable`, and callers fail closed, pinned by
`Tests/H3BaStrTests.lean:170-173` and `:183-184`.

Measured on pinned `con-leche` (onto Slice 32 v2 `d0ca421f`):

- `rejected`: 556 → 509 (-47; 0 rows lost, 0 regressions, `names_sha256` unchanged).
- Newly lowered breakdown: `proved_str` 41 → 48 (+7), `proved_lib` 457 → 458 (+1),
  `lowered_unproved` 34,969 → 35,008 (+39; 7,982 → 8,021 without pin tables). `proved` (3,343),
  `proved_nat` (156), `proved_arr` (274), `proved_closure` (1,686), `mutual_cycle` (96) and
  `timeout` (0) are unchanged.
- source `fully_lowered`: 1,485 → 1,517 / 1,875 (+32), `fully_proved_with_runtime_shims`:
  219 → 223 (+4), `fully_proved_with_lib`: 241 → 246 (+5), `partly_lowered`: 257 → 241 (-16).
- Rejected buckets: `non_scalar_object` 286 → 240 (-46), `external_call` 10 → 9 (-1); others unchanged.
- `std_init_data`: 2 declarations now lower (`rejected` 1,339 → 1,337) and move to
  `lowered_unproved` (298 → 300, ceiling 298 → 300); c1, c2 and proved floors are unchanged.

**Slice 34 (`H3.2-SIG-C12`, 0 protected files).** Closes signature classification gaps under
`dom.hasLooseBVars` and adds layout-aware single-constructor `knownFVarCtors` propagation across
`TypesAndSigs.lean`, `HeapAndConstructors.lean`, and `RealBridgeCtxAndSlices.lean` (zero diff on
all six protected files):

1. **Signature classification under loose bound variables (`TypesAndSigs.lean`)**:
   - Runtime builtin `Array` returns `false` directly in `isHiddenClosureTypeExprAux` (admitting
     polymorphic `Array #k` as a boxed slot while `FloatArray` stays fail-closed).
   - Fuel-bounded 1-relevant-field unwrapping under binders (`singleRelevantCtorFieldUnderBinder?`):
     uses generic-constructor erasedness (`isDefinitelyErasedGenericField`, dropping only
     `Sort`/type-former, `Prop`-valued constant, and `Prop`-parameter fields — never dropping a
     field typed by a polymorphic `β : Sort u` parameter even if instantiated with `True`, and
     never dropping `Unit`), rejects earlier-field dependencies (`exprMentionsBVarInRange`), and
     rejects bare `.bvar _` both after unwrapping and after `defnInfo` unfolding (keeping `Subtype`
     and `Id` fail-closed while unwrapping `Jobs #0` and catching `BEq #0` as a closure).
   - Fully applied `Decidable p` lowers to `.i1` in `lowerImpureType` (matching `Bool`; impure `let`
     types stay `.i8`/`uint8`; `exprCodomainIsProp` untouched), and `stage1DLooseScalarSlot` admits
     `Decidable p` and bare runtime scalars (`isStage1DBareScalarSlotExpr`, excluding `.unit` and
     `.tuple _`, admitting indexed nullary enums like `Sel #k`) as `some false` under `allowBoxed`.
     `allowBoxed = false`, `declQualifiesForStage1DHeap`, and `@[export]` stay unchanged bit-for-bit.
2. **Single-constructor `knownFVarCtors` propagation (`HeapAndConstructors.lean` +
   `RealBridgeCtxAndSlices.lean`)**:
   - `singleCtorBoxedAdmit` / `singleCtorBoxedCtorM` admits only safe, single-constructor,
     non-builtin, non-trivial (`hasTrivialStructure?` and `hasTrivialImpureStructure?` both `none`)
     inductives whose `getRcCtorLayoutSpecM` has at least one real heap slot (object, usize, or
     scalar — never seeding zero-field unit-like `lean_box(0)` or multi-ctor inductives).
   - **Rule A**: seeds parameters from `singleCtorBoxedCtorM` only when mono param `FVarId`s align
     with impure param `FVarId`s, recording `monoTypes`.
   - **Rule B (`propagateSingleCtorCodeM`)**: propagates `monoTypes` and single-ctor seeds across
     `.fvar y #[]`, layout-indexed `.oproj i x` (`layoutOprojFieldIndex?` finds the exact field
     position `j` of `.object i _` in `getCtorLayout ctorName`, never raw index `i`), and strictly
     saturated `.fap` calls (admitted `Array` reads/mutators and concrete mono return types); erases
     variables touched by `setTag` and never lets branch-local `cases` scrutinee ctors escape.
   - **Rule C (`collectFVarCtors code seed`)**: passes seeded params/lets into `collectJmpArgCtors`
     so unanimous-`jmp` join-point parameters inherit seeded ctors (with one refinement pass for
     `.oproj` inside resolved join points), and feeds all discovered ctors into `buildRealBridgeCtxM`.

`Proofs/H3/SigC12Bridge.lean` proves 24 registered theorems (24/24 strict-proofs; `AxiomAudit`:
1,746 → 1,770; `CertChecker`; `ci_verify.sh`). `Tests/H3SigC12Tests.lean` verifies end-to-end
lowering and kills mutants (`FloatArray`, `Subtype`/`Id` bare `.bvar`, `BEq α`, `WrapSortParam`
with `Sort u` instantiated to `True`, multi-ctor `Option`/`List`, zero-field `ZeroUnit`, shifted
`.oproj` with preceding scalar fields, unsaturated `.fap`, `@[export]` with `Decidable`, and
Rule C join-point propagation).

Measured on pinned `con-leche` (onto Slice 33 `d9cf7855`):

- `rejected`: 509 → 380 (-129; 0 rows lost, 0 regressions, `names_sha256` unchanged).
- Newly lowered breakdown: `proved` 3,343 → 3,351 (+8), `proved_nat` 156 → 162 (+6),
  `proved_arr` 274 → 279 (+5), `proved_closure` 1,686 → 1,695 (+9), `proved_str` 48 → 52 (+4),
  `proved_lib` 458 → 460 (+2), `lowered_unproved` 35,008 → 35,103 (+95; 8,021 → 8,116 without
  pin tables). `mutual_cycle` (96) and `timeout` (0) are unchanged.
- source `fully_lowered`: 1,517 → 1,589 / 1,875 (+72), `fully_proved`: 111 → 112 (+1),
  `fully_proved_with_nat`: 147 → 148 (+1), `fully_proved_with_nat_arr`: 180 → 185 (+5),
  `fully_proved_with_nat_arr_closure`: 214 → 219 (+5), `fully_proved_with_runtime_shims`:
  223 → 229 (+6), `fully_proved_with_lib`: 246 → 252 (+6), `partly_lowered`: 241 → 178 (-63).
- Rejected buckets: `closure_pap` 54 → 46 (-8), `erased_arg` 149 → 138 (-11),
  `non_scalar_object` 240 → 139 (-101), `other` 57 → 48 (-9), `external_call` 9 → 9 (0).
  `Unsupported non-scalar parameter` dropped 66 → 0; `Unsupported parameter (function/closure)`
  dropped 4 → 0; C1.2 scalar projection dropped 42 → 21; C1.2 scalar mutation dropped 11 → 2.
- `std_init_data`: 84 declarations now lower (`rejected` 1,337 → 1,253): `proved` 136 → 144 (+8,
  floor ratcheted 136 → 144) and `lowered_unproved` 300 → 376 (+76, ceiling 300 → 376); c1 and c2
  are unchanged.

**Slice 35 (`H3.2-STR-BASEIO-C12`, 0 protected files).** Adds 20 extended `String` / `BaseIO` /
`Nat` / `Array` / `Expr` runtime shims in sibling family `Runtime/StrExtRuntime.lean` /
`Runtime/StrExtLowering.lean` (keeping `StrSym`, `BaSym`, `ArrSym`, `ExprDataSym`, `BaStrSym`,
and all six protected files untouched), bumps `libClosureMaxSize` `48 → 96`, and refines C1.2
`cases`-arm `.oproj` & loose-bvar `.fap` propagation:

1. **Thirteen direct exported `libleanshared` forwarders**:
   - `String.Internal.isEmpty` → `lean_string_isempty(lean_obj_arg) → uint8_t` (owned).
   - `String.Internal.foldl` → `lean_string_foldl(lean_obj_arg × 3) → lean_obj_res` (all 3 owned),
     paired with `libClosureMaxSize` `48 → 96` in `Runtime/LibClosure.lean` (recorded non-ConLeche
     library closure sizes: `Std.Format.pretty` = 36, `Std.Format.defWidth` = 1,
     `ConLeche.instReprExpr.repr` = 17, `ConLeche.instReprLiteral.repr` = 17,
     `ConLeche.instReprLevel.repr` = 1, `ConLeche.Frontend.Olean.instReprOLeanLevel.repr` = 1).
   - `String.extract` (`lean_string_utf8_extract_fast`, `[true, true, true]`),
     `String.Pos.Raw.extract` (`lean_string_utf8_extract`, `[true, true, true]`),
     `String.Pos.Raw.get` (`lean_string_utf8_get`, `[true, true]`),
     `String.Pos.Raw.next` (`lean_string_utf8_next`, `[true, true]`, `.taggedPtr` return),
     `String.Pos.Raw.set` (`lean_string_utf8_set`, `[false, true, false]`, string owned).
   - `String.Slice.Pattern.Internal.memcmpStr` (`lean_string_memcmp`, 5 borrowed + drops 2 trailing
     erased proofs via `erasedDropCallees`, returns `uint8_t`).
   - `String.compare` (`lean_string_compare`, `[true, true]`, returns `uint8_t` `0`/`1`/`2`).
   - `Nat.gcd` (`lean_nat_gcd`, `[true, true]` → owned boxed `Nat`).
   - `IO.monoMsNow` (`lean_io_mono_ms_now`, hosted-only, drops erased `lcVoid` → owned boxed `Nat`),
     `IO.monoNanosNow` (`lean_io_mono_nanos_now`, hosted-only, drops erased `lcVoid` → owned boxed `Nat`).
   - `System.Platform.Internal.getHardwareConcurrency` (`lean_internal_get_hardware_concurrency`,
     hosted-only, `lean_box(0)` unit arg → `uint32_t`).
2. **Seven `static inline` `lean.h` shims (`lean_native_rt_*` in `lean_native_rt.c`)**:
   - `String.Pos.Raw.atEnd` → `lean_native_rt_string_utf8_at_end(b_lean_obj_arg × 2) → uint8_t`.
   - `String.getUTF8Byte` → `lean_native_rt_string_get_byte_fast(b_lean_obj_arg × 2) → uint8_t`
     (drops trailing erased proof; pinned `v4.35.0` omits `@&` on bounded scalar `p`).
   - `Lean.Expr.data` → `lean_native_rt_expr_data(b_lean_obj_arg) → uint64_t` (derived borrowed
     forwarder calling `lean_expr_data`, verified via `derived` + live `malloc`-ctor RC probe).
   - `ByteArray.get!` → `lean_native_rt_byte_array_get(b_lean_obj_arg × 2) → uint8_t` (hosted-only
     `!sliceInScope && !arch.isFreestandingEmbedded`, returns `0` on OOB / big `Nat`).
   - `Array.get!Internal` → `lean_native_rt_array_get(b_lean_obj_arg × 3) → lean_obj_res` (drops
     leading erased `α`; reuses `checkPanicDefaultsM` and `!codeUnboxes` so untagged nullary or
     `.box`-ed scalar defaults stay fail-closed; tracked at arg 2 in `arrayReadArgIndex?`).
   - `Char.ofNatAux` → `lean_native_rt_uint32_of_nat(b_lean_obj_arg) → uint32_t` (borrowed, drops
     trailing erased proof).
   - `UInt32.ofBitVec` → `lean_native_rt_uint32_of_nat_mk(lean_obj_arg) → uint32_t` (owned — drops arg).
3. **Part 3 — C1.2 `cases`-arm `.oproj` & loose-bvar `.fap` returns (`HeapAndConstructors.lean` +
   `RealBridgeCtxAndSlices.lean`)**:
   - `ctorFieldTypeAt?` and `unfoldMonoType` handle Lean's mono-phase erased universe levels
     (`us = []`) and fail closed on loose bvars or mismatched/erased scrutinee types (never falling
     back to the generic ctor type).
   - Inside `cases` arms of multi-ctor inductives, `.oproj` propagates field mono types strictly
     from a known closed mono type of the scrutinee (`sm[x]?`) while keeping scrutinee ctor facts
     branch-local (`skAlt` only) and preserving `setTag` invalidation.
   - Saturated `.fap` calls (and parameters) whose mono type has `hasLooseBVars` seed only the
     single-constructor name when `singleCtorBoxedCtorM` accepts the head inductive, without ever
     inserting loose-bvar types into `sm`.

Batch-2 symbols (`IO.getStdout`, `IO.getStderr`, `Runtime.markPersistent`, `ByteArray.mk`,
`ByteArray.data`, `EIO`/`IO.FS.*`, `ST.Ref`/`Task`/`Promise`, `String.toList`, `ptrAddrUnsafe`)
stay deferred. `Proofs/H3/StrExtBridge.lean` proves 26 registered theorems (26/26 strict-proofs;
`AxiomAudit`: 1,770 → 1,796; `CertChecker`; `ci_verify.sh`). `Tests/H3StrExtTests.lean` covers
end-to-end lowering of all 20 shims, Batch-2 exclusions, hosted-only / panic-default / unbox
mutants, and Part 3 C1.2 cases. `scripts/h3_runtime_sig_check.py` checks 59 `entries`, 9 `derived`,
and 10 `exported_forwarders` (78 `T` symbols, 14 `nm -D` exported symbols) with live C ABI probes
for all 20 new shims (including a `malloc`'d `Lean.Expr`-layout ctor probe verifying `m_rc == 1`).

Measured on pinned `con-leche` (onto Slice 34 `0e048833`):

- `rejected`: 380 → 290 (-90; 0 rows lost, 0 regressions, `names_sha256` unchanged).
- Newly lowered breakdown: `proved` 3,351 → 3,355 (+4), `proved_arr` 279 → 280 (+1), `proved_str`
  52 → 58 (+6), `proved_lib` 460 → 485 (+25), `lowered_unproved` 35,103 → 35,157 (+54; 8,116 →
  8,170 without pin tables). `proved_nat` (162), `proved_closure` (1,695), `mutual_cycle` (96),
  and `timeout` (0) are unchanged.
- source `fully_lowered`: 1,589 → 1,620 / 1,875 (+31), `fully_proved_with_nat_arr`: 185 → 186 (+1),
  `fully_proved_with_nat_arr_closure`: 219 → 220 (+1), `fully_proved_with_runtime_shims`: 229 →
  231 (+2), `fully_proved_with_lib`: 252 → 256 (+4), `partly_lowered`: 178 → 152 (-26).
- Rejected buckets: `closure_pap` 46 → 26 (-20), `erased_arg` 138 → 125 (-13), `non_scalar_object`
  139 → 85 (-54), `external_call` 9 → 6 (-3), `other` 48 → 48 (0). C1.2 unknown-constructor scalar
  projection dropped 21 → 4 (-17).
- `std_init_data`: 1 additional declaration now lowers (`rejected` 1,253 → 1,252) and moves to
  `lowered_unproved` (376 → 377, ceiling 376 → 377); c1, c2 and proved floors are unchanged.

**Slice 36 (Protected-File Batch 2A: Hosted Allocator Unification — `LLVM.lean` only).**
Unifies native LLVM heap allocations and frees with Lean's mimalloc runtime in hosted 64-bit
builds while preserving standalone (`malloc`/`free`), ILP32 (`wasm32`), and freestanding embedded
targets (`decObjFnLines` from Slice 32 stays bit-for-bit untouched so all 5 `DecObjBaSetTagBridge`
IR theorems remain unchanged):

1. **Hosted 64-bit `extern_weak` declarations (`hostedAllocExternDecls`)**:
   `declare extern_weak ptr @lean_native_rt_alloc_ctor(i32, i32, i32)`,
   `declare extern_weak ptr @lean_alloc_object(i64)`, and
   `declare extern_weak void @lean_free_object(ptr)` (emitted only on non-freestanding 64-bit
   targets; never emitted on ILP32 or freestanding targets).
2. **Structural allocate/free symmetry (`allocRawFnLines` & `freeObjFnLines`)**:
   Both `@lean_native_alloc_raw(i64 %sz)` and 64-bit `@lean_native_free_obj(ptr %o)` test **both**
   `@lean_alloc_object != null` and `@lean_free_object != null`: both non-null → hosted
   (`@lean_alloc_object` / `@lean_free_object`), both null → standalone (`@malloc` / `@free`),
   disagreement → fail-closed `@abort()`. This eliminates cross-allocator mismatch between
   `libleanshared`'s mimalloc heap and glibc `malloc`/`free`.
3. **3-tier `@lean_alloc_ctor` dispatch (`allocCtorFnLines`)**:
   - **Priority 1 (Hosted with `lean_native_rt.o + libleanshared.so`)**: when
     `@lean_native_rt_alloc_ctor != null`, asserts `@lean_free_object != null` (aborting otherwise)
     and tail-calls `@lean_native_rt_alloc_ctor(%tag, %nobjs, %ssz)`.
   - **Priority 2 & 3 (Direct `-lleanshared` without `lean_native_rt.o`, or Standalone)**: computes
     `align8(sz) = (sz + 7) & -8`, allocates via `@lean_native_alloc_raw(i64 %sz_al)`, zeroes the
     trailing 8-byte word whenever `align8(sz) > sz` (matching `lean.h:532-557`), and stores
     `m_cs_sz = trunc i64 %sz_al to i16` so `lean_object_byte_size(o)` matches Lean's small-object
     size class exactly.
   - **ILP32 (`wasm32`)**: stays on `@malloc(i32)` and `@free(ptr)`.
4. **Raw allocation audit (`emitTargetMalloc` & `mkEnsureExclFn`)**:
   Audited every `@malloc`/`@free` site in `LLVM.lean` — every caller (`parFor` dot/non-dot and
   `mkEnsureExclFn`) produces a complete `lean_sarray_object` with header (`m_rc = 1`, `m_cs_sz = 0`,
   `m_other = elemBytes`, `m_tag = 248`, `m_capacity = m_size`). All 64-bit `emitTargetMalloc` and
   `mkEnsureExclFn` calls now route through `@lean_native_alloc_raw(i64)`, and `mkEnsureExclFn`
   explicitly stores `m_cs_sz = 0` (`store i16 0, ptr %cs_ptr, align 2`) after `memcpy`.
5. **Full `lean_alloc_ctor` header bounds (`rcAdtLLVMLeafExpr?`)**:
   Tightened `.allocCtor` admission to `tag ≤ 243` (`LeanMaxCtorTag`), `objs.length ≤ 255`
   (`< LEAN_MAX_CTOR_FIELDS`), and `8 * scalars.length < 1024` (`LEAN_MAX_CTOR_SCALARS_SIZE`,
   `lean.h:837`).
6. **Load-time mode binding & multi-threaded RC note**:
   - *Load-time mode binding*: `extern_weak` symbol resolution binds hosted vs. standalone mode at
     dynamic-link / load time; a standalone module must not share live objects across a later
     `dlopen` of `libleanshared`.
   - *Multi-threaded negative-`m_rc` (deferred)*: `@lean_native_dec_obj` (`decObjFnLines`) was kept
     bit-for-bit untouched in Batch 2A and handles single-threaded positive `m_rc > 0` and
     persistent `m_rc == 0` objects; atomic decrements for multi-threaded negative `m_rc < 0`
     objects are deferred to a dedicated MT-RC slice.

`Proofs/H3/HostedAllocBridge.lean` proves 12 registered theorems (12/12 `strict-proofs`;
`AxiomAudit`: 1,796 → 1,808; `CertChecker`; `ci_verify.sh`). `Tests/H3HostedAllocTests.lean` checks
hosted 64-bit (`.x86_64`, `.arm64`), ILP32 (`.wasm32`), freestanding embedded (`.thumbv6m`,
`.thumbv8mMain`, `.riscv32imac`), `mkEnsureExclFn`/`parFor` IR, and `rcAdtLLVMLeafExpr?` boundary
mutants. `scripts/h3_runtime_sig_check.py` verifies `lean_alloc_object`/`lean_free_object`/
`lean_object_byte_size` prototypes in `lean.h` and `nm -D` exports in `libleanshared.so` (17
exported symbols) and runs a **3-mode 10,000-iteration live cross-boundary stress probe** against
the unmodified emitted LLVM IR (Mode 1 hosted `lean_native_rt.o + libleanshared.so`, Mode 2 direct
`-lleanshared` without `lean_native_rt.o`, Mode 3 standalone with zero Lean libraries).

**Slice 37 (`H3.2-HOSTED-IO-FS`, 0 protected files — Wave A Hosted IO/FS/Process/Sync Shims + C6/C7).**
Adds 15 Wave A direct exported `libleanshared.so` forwarders (`Runtime/HostedIoFsRuntime.lean` /
`Runtime/HostedIoFsLowering.lean`, keeping all 6 protected files untouched and deferring
`String.toList`, `ByteArray.mk`, `ByteArray.data` to Batch 2B per C1/C5; `ptrAddrUnsafe`,
`Runtime.markPersistent`, `ST.Prim.*`, `BaseIO.asTask`, `IO.Promise.*`, `IO.wait` remain excluded):

1. **15 Wave A hosted-only shims (C2, C3, C4)**:
   - Entire family gated on `!arch.isFreestandingEmbedded` (`hostedIoFsCalleeAdmitOnArch?`).
     `IO.getStdout`/`IO.getStderr` share the Slice 36 non-blocking N3 note (MT/persistent `m_rc ≤ 0`
     skip handled in `@lean_native_dec_obj`).
   - Exact `v4.35.0` signatures, borrows, `erasedDrop` shapes, and LNIR return types:
     - `IO.getStdout` → `lean_get_stdout(void) → lean_obj_res` (`.objPtr`)
     - `IO.getStderr` → `lean_get_stderr(void) → lean_obj_res` (`.objPtr`)
     - `IO.FS.Handle.mk` → `lean_io_prim_handle_mk(b_lean_obj_arg, uint8_t) → lean_obj_res` (`.objPtr`)
     - `IO.FS.Handle.read` → `lean_io_prim_handle_read(b_lean_obj_arg, size_t) → lean_obj_res` (`.objPtr`)
     - `IO.FS.realPath` → `lean_io_realpath(lean_obj_arg) → lean_obj_res` (**owned `fname`**, `.objPtr`)
     - `System.FilePath.metadata` → `lean_io_metadata(b_lean_obj_arg) → lean_obj_res` (`.objPtr`)
     - `IO.Process.exit` → `lean_io_exit(uint8_t) → lean_obj_res` (drops leading `lcErased` `α` + trailing `lcVoid`, `.objPtr`, noreturn)
     - `Std.BaseMutex.new` → `lean_io_basemutex_new(void) → lean_obj_res` (`.taggedPtr`, `LeanExternal`)
     - `Std.BaseMutex.lock` / `unlock` → `lean_io_basemutex_{lock,unlock}(b_lean_obj_arg) → lean_obj_res` (`.taggedPtr`, returns `lean_box(0)`)
     - `Std.BaseMutex.tryLock` → `lean_io_basemutex_try_lock(b_lean_obj_arg) → uint8_t` (`.i8`)
     - `Std.Condvar.new` → `lean_io_condvar_new(void) → lean_obj_res` (`.taggedPtr`, `LeanExternal`)
     - `Std.Condvar.wait` → `lean_io_condvar_wait(b_lean_obj_arg, b_lean_obj_arg) → lean_obj_res` (`.taggedPtr`)
     - `Std.Condvar.notifyOne` / `notifyAll` → `lean_io_condvar_notify_{one,all}(b_lean_obj_arg) → lean_obj_res` (`.taggedPtr`)
   - Fallible IO operations (`realPath`, `Handle.mk`, `Handle.read`, `metadata`) return `.objPtr`
     (`IO.Result` ctor tag 0 ok / tag 1 error); both branches lower via heap `ctor_tag` and
     `IO.Error` tears down cleanly through `@lean_native_dec_obj` / `@lean_dec_ref_cold`.
2. **Companion Fix (a) — C6 (`ignoreExport := libCopy`)**:
   `declQualifiesForStage1DHeapM` takes `(ignoreExport : Bool := false)` (`stage1DExportForeignAllowed`),
   passed `ignoreExport := libCopy` at the `libCopy` callsite only. Library copies such as
   `IO.userError` and `IO.Error.toString` lower under their private `_lean_native_lib_*` symbols
   while `hasForeignImpl`, `libCalleeAdmit`, and local `@[export]` (`libCopy = false`) stay fail-closed.
3. **Companion Fix (b) — C7 (`BoxedWrapper.dropUnitArgs`)**:
   `boxedWrapperBody` / `mkBoxedWrapperDecl?` take `(dropUnitArgs : Bool := false)` (default `false`
   bit-for-bit unchanged). With `dropUnitArgs = true`, full wrapper arity (`2` for `realPath._boxed`,
   `3` for `Handle.read._boxed`), original `n + i` variable IDs, and `wrapBorrowDec` indices are
   preserved while filtering only `.unit` (`lcVoid`/`lcErased`, `decAfter = false`) arguments from
   the underlying C shim call. Tier-3 `hostedIoFsShim` `funId`s (`papTargetFunIdWithHostedAt?`)
   sit strictly above Tiers 0–2 without shifting any existing `funId`.

`Proofs/H3/HostedIoFsBridge.lean` proves 27 registered theorems (27/27 `strict-proofs`;
`AxiomAudit`: 1,808 → 1,835; `CertChecker`; `ci_verify.sh`). `Tests/H3HostedIoFsTests.lean` checks
end-to-end Wave A lowering, C6 `IO.userError`/`IO.Error.toString` `libCopy` vs local `@[export]`,
C7 `realPath._boxed`/`Handle.read._boxed` wrappers, freestanding rejections, and excluded Batch 2B
mutants. `scripts/h3_runtime_sig_check.py` checks 59 `entries`, 9 `derived`, and 25
`exported_forwarders` (93 `T` symbols, 32 `nm -D` exported symbols) with live C ABI &
`@lean_native_dec_obj` teardown probes for all 15 Wave A shims (including `realPath`/`Handle.mk`/
`metadata` error paths verifying refcounts return to starting values).

Measured on pinned `con-leche` (onto Slice 36 `bd11c8b8`):

- `rejected`: 290 → 239 (-51; 0 rows lost, 0 regressions, `names_sha256` unchanged).
- **`Main.main` (`main`) now lowers** (`Main` module rejected: 20 → 2, -18).
- Breakdown: `proved` 3,355 → 3,362 (+7; 3,179 → 3,186 excl. pins), `proved_closure` 1,695 → 1,700
  (+5), `proved_lib` 485 → 494 (+9), `lowered_unproved` 35,157 → 35,187 (+30; 8,170 → 8,200 excl.
  pins). `proved_nat` (162), `proved_arr` (280), `proved_str` (58), `mutual_cycle` (96), and
  `timeout` (0) are unchanged.
- source `fully_lowered`: 1,620 → 1,632 / 1,875 (+12), `partly_lowered`: 152 → 142 (-10),
  `fully_proved`: 112 → 113 (+1), `fully_proved_with_nat`: 148 → 149 (+1),
  `fully_proved_with_nat_arr`: 186 → 187 (+1), `fully_proved_with_nat_arr_closure`: 220 → 221 (+1),
  `fully_proved_with_runtime_shims`: 231 → 232 (+1), `fully_proved_with_lib`: 256 → 258 (+2).
- Rejected buckets: `closure_pap` 26 → 13 (-13), `erased_arg` 125 → 114 (-11), `non_scalar_object`
  85 → 58 (-27), `external_call` 6 (0), `other` 48 (0).

**Slice 38 (Protected-File Batch 2B: Box-at-Escape Nullary-Ctor Boxing & Real `.box`/`.unbox`).**
Fixes the C ABI mismatch where nullary constructors (`List.nil`, `Option.none`, `Ordering.eq`, ...)
and `.box x` scalars previously escaped into pointer-ABI slots as raw untagged `0`/`cidx`/`u64`
integers instead of Lean tagged immediates (`lean_box(cidx)`) or rc=1 heap boxes (`lean_box_uint64`
/ `lean_box_float` / `lean_box_float32`), while touching **only 3 of the 6 protected files**
(`IR/RealLCNFBridge.lean`, `Proofs/RealLCNFBridgeProofs.lean`, `Backend/LLVM.lean`; `IR/RealLCNFSemantics.lean`,
`Semantics/Value.lean`, `Runtime/NatRuntime.lean`, and `PanicNullaryFusion.lean` stay byte-identical
with 0 diff):

1. **Raw binders + `rawImm` provenance (C1)**:
   Nullary ctors (`constU64 cidx`), `.erased`, `.box x`, and join-point parameter bindings retain
   their raw `.i64`/scalar binder types so `BridgeStateInv.fvar_ty` holds unchanged against
   `RealLCNFSemantics.lean`. `RealBridgeState.rawImm : List (VarId × LNIRType)` tracks unboxed
   immediate/scalar provenance (propagated across `.fvar` aliases and `jp` jumps, cleared on
   non-alias bindings and `cases` scope restoration).
2. **Escape-only `.boxScalar` insertion (C2, C3, C4)**:
   - `.boxScalar v bty` is inserted **only** at pointer-ABI escape sites when `v ∈ rawImm`:
     `allocCtor` object fields, `oset` object values, `ptr`-ABI `.fap` arguments (driven by
     `ctx.calleeParamAbi`), `retIsHeapPtr` `.return`, and closure `pap`/apply arguments (including
     `.erased` via `.boxScalar z .i8`). `tagSmallWord` `Nat` literals and external `.fap` results
     are never added to `rawImm` and never double-boxed.
   - Width/target rules (C3): nullary ctors (bounded by `cidx < 2^62` on 64-bit, `< 2^30` on ILP32)
     and `.erased` use tagged `.i8`; heap-width boxes (`.i64`, `.usize`, `.f64`, `.f32`) are
     hosted 64-bit only; ILP32 rejects heap-width boxes and `.i32` `.box` in both the bridge and
     LLVM gate.
   - Ownership & borrowed cleanup (C4): each escape allocates a fresh rc=1 box owned by its
     consumer; borrowed (`@&`) `ptr`-ABI parameters on heap-width boxes emit `.decRef b 1`
     immediately after the call (`wrapBorrowedBoxDecs`).
3. **Slot-gated `.unboxScalar` & narrowed LLVM gate (C5, C6, C7)**:
   - `.unbox v` emits `.unboxScalar v rawDeclTy` **only** when `isPtrSlotType (st.getVarType v)`
     (`slotLLVMType == "ptr"`); raw scalar `.box` binders lower `.unbox` to an identity copy.
   - `Backend/LLVM.lean` adds a NULL guard (`icmp eq ptr %o, null → ret i64 0`) to
     `@lean_native_ctor_tag` (C6; `lowerTagBranchPure` untouched) and narrows `rcAdtLLVMLeafExpr?`
     for `.boxScalar`/`.unboxScalar` (`rcAdtBoxClassOk`, matching `boxScalarClassOk`), while
     keeping direct `lean_native_box_u64`/`lean_native_unbox_u64` calls rejected (C7).
4. **`PtrEqFusion` heap-width `.box` exclusion (C8, C10)**:
   `PtrEqFusion.lean` collects direct, `.fvar`-aliased, and `jp`-param-aliased heap-width `.box`
   binders (`UInt64`, `USize`, `Float`, `Float32`) and refuses to fuse `ptrAddrUnsafe` equality
   on them (preventing false inequality across distinct temporary boxes); `PanicNullaryFusion.lean`
   and `checkPanicDefaultsM` stay untouched (C10).
5. **Proofs, tests, and live C ABI verification (C9, C11, C12)**:
   - `Proofs/RealLCNFBridge/{StateInv,JpTag,LocalCall,CtorScalarCall,StepMono,StepCases,ClosureStep,CallTable}.lean`
     and `Proofs/RealLCNFBridgeProofs.lean` prove `wrapEscapeBox_sound`, `wrapBorrowedBoxDecs_sound`,
     and `lowerLocalCall_sound` unconditionally (via builtin `lean_native_dec_box`, which leaves
     `Eval`'s abstract heap unchanged just like `.boxScalar` while lowering to
     `call void @lean_native_dec_obj(ptr %b, i64 1)` in LLVM IR), keeping `lowerRealLCNFDecl_sound_with`,
     `lowerRealLCNFDecl_sound_rt`, and all H1/H3 `*CalleesWF` / `ModuleCallees` theorems completely
     unchanged and non-vacuous on real borrowed contexts.
   - `Proofs/H3/BoxAtEscapeBridge.lean` proves 24 registered theorems (26/26 `strict-proofs`, 0
     packing warnings; `AxiomAudit`: 1,835 → 1,859; `CertChecker`; `ci_verify.sh`), including
     `lowerRealLCNFDecl_sound_rt_ptrEq_nonvacuous_borrowed` instantiating
     `lowerRealLCNFDecl_sound_rt_ptrEq` on a concrete borrowed `Nat.add` + `ptrEqCallee` context.
   - `Tests/H3BoxAtEscapeTests.lean` covers all 6 C12 mutants + the C6 NULL-guard mutant.
   - `scripts/h3_runtime_sig_check.py` compiles real `RealLCNFBridge` → `LLVM.emitLLVMOptimized`
     IR and executes live C ABI round-trip probes against stock `libleanshared.so` (`List.cons x []`,
     `Option.some Ordering.eq` `cidx=1`, `Option.none`, `UInt8`, `UInt64`, `Float32` incl. `-0.0f`
     through stock `Array`, 10k borrowed `@&` heap-width box iterations, `@lean_native_ctor_tag(NULL) == 0`)
     plus a live SIGSEGV mutant proving an unguarded `@lean_native_ctor_tag` crashes on `NULL`.
   - Measured on pinned `con-leche`: 0 regressions (`rejected`: 239, `source.fully_lowered`: 1,632/1,875,
     `timeout`: 0).

**Slice 39 (`H3.2-WAVE-B-CONTAINERS`, 0 protected files).** Adds strictly 4 `ST`-pure hosted
container shims in sibling family `Runtime/WaveBContainersRuntime.lean` /
`Runtime/WaveBContainersLowering.lean` (keeping all 6 protected files bit-for-bit untouched;
`ST.Prim.*`, `Task.*`, `BaseIO.asTask`, `IO.Promise.*`, `IO.wait`, `ByteArray.decEq`,
`String.data`, `ptrAddrUnsafe`, and `Runtime.markPersistent` stay excluded) plus the Condition 6
`hasHostedBaShimCall` companion in `IR/BridgeHelpers/RealBridgeCtxAndSlices.lean`:

1. **Four `ST`-pure hosted shims (Conditions 1–5)**:
   - `String.toList` → `lean_native_rt_string_data` forwarding exported `lean_string_data(lean_obj_arg) → lean_obj_res` (`[false]`, `.taggedPtr` return; `""` returns `lean_box(0) = 1`, non-empty strings return boxed-`Char` `List.cons` chains torn down cleanly via `@lean_native_dec_obj` under Slice 38).
   - `ByteArray.mk` → `lean_native_rt_byte_array_mk` forwarding exported `lean_byte_array_mk(lean_obj_arg) → lean_obj_res` (`[false]`, `.objPtr` return, `!sliceInScope`).
   - `ByteArray.data` → `lean_native_rt_byte_array_data` forwarding exported `lean_byte_array_data(lean_obj_arg) → lean_obj_res` (`[false]`, `.objPtr` return, `!sliceInScope`).
   - `ByteArray.beq` → `lean_native_rt_sarray_dec_eq` (derived shim wrapping `static inline lean_sarray_dec_eq(b_lean_obj_arg, b_lean_obj_arg) → uint8_t`, `[true, true]`, `.i8` return, `!sliceInScope`).
   - Entire family is gated on hosted 64-bit targets (`!arch.isFreestandingEmbedded`) and Stage 1D heap mode (`allowStage1DHeap = true`, guaranteeing Slice 38 box-at-escape is active for `List Char` and `Array UInt8` elements).
2. **`hasHostedBaShimCall` companion & call-site compatibility (Condition 6, 0 protected files)**:
   - In `RealBridgeCtxAndSlices.lean`, `stage1DHostedBaTrigger` promotes a non-exported, non-foreign hosted declaration whose body calls a hosted boxed-`ByteArray` shim (`isHostedBoxedBaShimName` — explicitly excluding `ByteArray.usize`/`uget`/`uset` and `ByteArray.isEmpty`) and contains no Stage 1B slice intrinsic (`!codeHasSliceBaIntrinsic`) to Stage 1D heap (`.objPtr`), with linear `NameSet`-memoized transitive lookup for `leanBody` `ByteArray`-taking callees (e.g., `marked → marksAt → rdU8`).
   - `checkLocalCalleeBaClassificationM` enforces `baCallSiteClassMatch` at every local/library `leanBody` call site: every `slice caller → heap callee` and `heap caller → non-borrowed slice` call is rejected fail-closed (never implicitly converted), while hosted `heap caller → borrowed pure-slice leaf` reads (`scanBool → matchLit`, `scanLineFwd → skipWs`) remain sound via the shared `lean_sarray_object *` (`ptr` / `Val.sarrayId`) representation, and every pure `usize`/`uget` slice row keeps its exact `.sarray .i8` classification and `proved` tier.
3. **Proofs, tests, live C ABI probes, and measurements (Condition 7)**:
   - `Proofs/H3/WaveBContainersBridge.lean` proves 25 registered theorems (25/25 `strict-proofs`, 0 packing warnings; `AxiomAudit`: 1,859 → 1,884; `CertChecker`; `ci_verify.sh`).
   - `Tests/H3WaveBContainersTests.lean` verifies end-to-end lowering of all 4 shims (`""` & UTF-8 `"αβ🚀"`, `ByteArray.mk`/`data` round-trip, `ByteArray.beq`), `hasHostedBaShimCall`, pure slice retention, and killed mutants (freestanding arches, Stage 1B, exported decl, slice→heap cross-calls, borrow flips, and excluded `ByteArray.decEq`/`String.data`/`ST.Prim.*`/`Task`/`Promise`/`ptrAddrUnsafe`/`Runtime.markPersistent`).
   - `scripts/h3_runtime_sig_check.py --self-test` checks 62 `entries`, 10 `derived`, and 25 `exported_forwarders` (97 `T` symbols, 32 `nm -D` exported) with live C ABI probes for `lean_native_rt_sarray_dec_eq` (equal/unequal/diff-len/empty + RC untouched), `lean_native_rt_string_data` (`"" == (lean_object*)1` + `"αβ🚀"` UTF-8 teardown via `@lean_native_dec_obj`), and `lean_native_rt_byte_array_mk`/`data` round-trip + input RC consumption.
   - Measured on pinned `con-leche` (onto Slice 38 v2 `487ee739`):
     - `rejected`: 239 → 220 (-19; 0 rows lost, 0 regressions, `names_sha256` unchanged; `non_scalar_object`: 58 → 39).
     - All 7 target rows moved: `Olean.marksAt`, `Olean.rdU8`, `Olean.rdU32`, `Olean.rdU64`, `Olean.limbsFold`, `Frontend.byteN` (`rejected → proved_arr`), and `Olean.hdrAdv` (`rejected → lowered_unproved`), plus 12 additional Wave B rows (`Display.idShaped`, `OwnerParse.gather._redArg`, `Driver.flagValue`, `CTab.full._redArg`, `Olean.Part.ofBytes`, `Olean.parseConstName`, `Olean.parseModName`, `Frontend.bytes`, `Frontend.lit`, `Frontend.naiveStr`, `Frontend.zeroBytes`, `ConLeche.strLitToConstructor`). Every pure `usize`/`uget` slice row (`byteAt`, `hasEscape`, `keyEnd`, `matchLit`, `newlineFrom`, `readNat64`, `skipDigits`, `skipWs`, `strClose`) kept its exact `.sarray .i8` classification and `proved` tier.
     - `source.fully_lowered`: 1,632 → 1,651 / 1,875 (+19); `fully_proved_with_nat_arr`: 187 → 192 (+5); `fully_proved_with_runtime_shims`: 232 → 240 (+8); `fully_proved_with_lib`: 258 → 267 (+9); `partly_lowered`: 142 → 134 (-8); `mutual_cycle` (96) and `timeout` (0) unchanged.
     - `std_init_data`: 4 additional declarations now lower (`rejected`: 1,252 → 1,248; `lowered_unproved`: 377 → 381, ceiling 377 → 381; c1, c2, and proved floors unchanged).
   - **Phase 2 Slice 40A (Protected Batch 2C — MT Refcount `m_rc < 0` + Dead-Default `sharedDefaultCtor?` + `chunkArgs16` `>16-arg` HO `fvar`)**:
     - Authorized protected-file scope: `Backend/LLVM.lean`, `IR/RealLCNFBridge.lean`, `IR/RealLCNFSemantics.lean` (0 diff on `Proofs/RealLCNFBridgeProofs.lean`, `Runtime/NatRuntime.lean`, and `Semantics/Value.lean`).
     - **Part 1 (`Backend/LLVM.lean`)**: updates all three hosted 64-bit (`!isFreestandingEmbedded && !isILP32`) refcount emission sites (`incFnLines`, `decFnLines`, `decObjFnLines`, and `-O3` inline `emitRefCountOp` across both `.singleThreaded` and `.atomic` `rcMode`s) to match pinned `v4.35.0` `lean.h`: pre-loop `c == 0` guard, `LEAN_RC_STICKY` (`-1879048192`) + `atomicrmw sub ... monotonic` + `extern_weak @lean_inc_ref_huge_n` (`> 65536`) on inc, `LEAN_RC_STICKY_DROP` (`-1610612736`) + `atomicrmw add ... 1 acq_rel` + `store i32 1` + `@lean_dec_ref_cold` on the `-1 → 0` transition on dec/dec_obj, while preserving all Slice 32 `DecObjBaSetTagBridge` lines and keeping freestanding/ILP32 unchanged. Live 4-thread MT stress probe in `scripts/h3_runtime_sig_check.py` (500k+ concurrent ops against `libleanshared.so`).
     - **Part 2 (`IR/RealLCNFBridge.lean`)**: narrows `RealBridgeCtx.sharedDefaultCtor?` to refine `known? = some k` strictly when `excl.contains k` (dead default or nested `cases` after an outer shared-default representative), clearing all 6 `[2,0]` `non_scalar_object` rejections (`39 → 33`) with 0 semantics or proof churn.
     - **Part 3 (`IR/RealLCNFBridge.lean`, `IR/RealLCNFSemantics.lean`, `Proofs/RealLCNFBridge/ClosureStep.lean`, `StateInv.lean`)**: adds `chunkArgs16` / `lowerClosureApplyChunksPure` / `evalClosureApplyChunks` to chain `lean_apply_16` intermediates ending in `lean_apply_k` (`1 ≤ k ≤ 16`, never `lean_apply_0`), clearing all 10 `>16-arg` `closure_pap` rejections (`13 → 3`) with full simulation proof (`lowerClosureApply_sound`).
     - Proofs & tests: `Proofs/H3/MtRcChunk16Bridge.lean` (23/23 tight under `audit-spec --policy strict-proofs`, `AxiomAudit`: 1,907 theorems, `0 sorryAx`) and `Tests/H3MtRcChunk16Tests.lean`.
     - `con-leche` lowering delta (`0` regressions): `rejected`: 220 → 204 (-16); `proved_closure`: 1,695 → 1,705 (+10); `lowered_unproved`: 35,196 → 35,202 (+6); `source.fully_lowered`: 1,651 → 1,654 / 1,875 (+3); `partly_lowered`: 134 → 132 (-2); `mutual_cycle` (96) and `timeout` (0) unchanged.
   - **Phase 2 Slice 40B (`H3.2-MT-ST-TASKS`, 0 protected files)**:
     - **Opus 5.5 C3 finding**: `lowerPapPure` currently emits a numeric `funId : i64` rather than a C function pointer (`&closureBoxedSym`) in `m_fun`, and `Backend/LLVM.lean` stays fail-closed on closure shims; therefore `BaseIO.asTask` and `IO.wait` fail closed cleanly in Slice 40B, and strictly **8** hosted 64-bit `ST.Ref` & `IO.Promise` shims are admitted: `ST.Prim.mkRef` (`lean_st_mk_ref`), `ST.Prim.Ref.get` (`lean_st_ref_get`), `ST.Prim.Ref.put` (`lean_st_ref_put`), `ST.Prim.Ref.take` (`lean_st_ref_take`), `ST.Prim.Ref.swap` (`lean_st_ref_swap`), `IO.Promise.new` (`lean_io_promise_new`), `IO.Promise.resolve` (`lean_io_promise_resolve`), and `IO.Promise.result?` (`lean_io_promise_result_opt`, C8 verified: 1 leading `lcErased`, 1 borrowed runtime arg, NO trailing `lcVoid`).
     - Sibling modules: `Runtime/MtStTasksRuntime.lean` / `Runtime/MtStTasksLowering.lean` wired into `InitCalls.lean`, `RealBridgeCtxAndSlices.lean`, `LibClosureIngest.lean`, `scripts/h3_runtime_table.lean`, and `crates/turbo-lean/runtime/lean_native_rt.c` (keeping all 6 protected files 0-diff and `WaveBContainersLowering.lean:150-154` untouched).
     - Gates (C1/T6): `!arch.isFreestandingEmbedded && !arch.isILP32 && allowStage1DHeap`; exact `(isErased, borrow, isVoid)` signature + call-site `(totalArgs, runtimeArgs, erasedPositions)`; `.taggedPtr` for all 5 `ST.Prim.*`, `IO.Promise.new`, `IO.Promise.resolve`, and `.objPtr` for `IO.Promise.result?`; standing exclusions (`ptrAddrUnsafe`, `Runtime.markPersistent`, `ST.Prim.Ref.ptrEq`, `Task.*`, `BaseIO.{asTask,mapTask,bindTask}`, `IO.wait`, `IO.getNumHeartbeats`) fail closed.
     - Proofs & tests: `Proofs/H3/MtStTasksBridge.lean` (23/23 tight, 0 warnings under `audit-spec --policy strict-proofs`, including concrete C2 non-vacuity WF & `ST.Prim.Ref.put` simulation witnesses; `AxiomAudit`: 1,930 theorems, `0 sorryAx`), `Tests/H3MtStTasksTests.lean`, and live multi-thread C ABI probe in `scripts/h3_runtime_sig_check.py` (4-thread `ST.Ref` swap/get/put stress + resolved & dropped `IO.Promise` with Slice 40A's `@lean_native_dec_obj`).
     - `con-leche` lowering delta (`0` regressions): `rejected`: 204 → 179 (-25); `proved`: 3,355 → 3,357 (+2); `proved_arr`: 286 → 290 (+4); `proved_str`: 73 → 75 (+2); `proved_lib`: 495 → 498 (+3); `lowered_unproved`: 35,202 → 35,216 (+14); `source.fully_lowered`: 1,654 → 1,670 / 1,875 (+16); `fully_proved_with_nat_arr`: 192 → 194 (+2); `fully_proved_with_nat_arr_closure`: 226 → 228 (+2); `fully_proved_with_runtime_shims`: 240 → 244 (+4); `fully_proved_with_lib`: 267 → 273 (+6); `partly_lowered`: 132 → 124 (-8); `mutual_cycle` (96) and `timeout` (0) unchanged.
   - **Phase 2 Slice 40C-1 (`H3.4-MUTUAL-SCC`, 0 protected files)**:
     - Adds non-protected `IR/BridgeHelpers/MutualScc.lean` (`sccMemberAdmissible`, `sccAtomicPrecheck`, `sccAtomicFinalize`, `mutualSccOutcomeStatus`, `buildSccMemberCallees`, `ingestMutualSccAtomicM`, `collectMutualSccEntries`) and wires SCC-atomic mutual lowering into `scripts/h3_con_leche_lowering.lean` (keeping all 6 protected files and all 14 `TRACKED_BRIDGE_FILES` 0-diff).
     - **Pre-flight & atomic rollback (C1 & C4)**: before lowering any member of a mutual SCC, every member must pass the `leanBody` gate (`initReason = .leanBody`, `.code` body, neither canonical pure intrinsic nor `gfSimd`). All SCC siblings are pre-declared in `localDeclNames` (exact borrow ABI in `calleeParamAbi`), and results commit atomically via `sccAtomicFinalize` — if ANY single member fails pre-flight or lowering (or times out), the entire SCC fails closed as `rejected` with 0 partial emissions and 0 dangling sibling references.
     - **Honest bucket accounting & scope deferral (C2)**: every atomically lowered mutual SCC lands strictly in `lowered_unproved` (never `proved`, since cross-sibling edges keep `calleeMap` non-empty). `scripts/lcnf_coverage.py`'s existing 213 `rejected_not_lowered` (`mutual_cycle`) entries across its separate `batteries`/`c1`/`external_batteries` corpora are intentionally deferred (out of scope for Slice 40C-1) so `lcnf_coverage.py --check` stays unchanged and honest.
     - Proofs & tests (C3): `Proofs/H3/MutualSccBridge.lean` (25/25 tight, 0 warnings under `audit-spec --policy strict-proofs`, registered in `AxiomAudit.lean` (`1,953` theorems, `0 sorryAx`), `CertChecker.lean`, and `scripts/ci_verify.sh`) and `Tests/H3MutualSccTests.lean` (real 2-node scalar, 2-node heap/ADT, and 3-node mutual SCC lowering with 0 dangling symbols, plus killed C1/C4 single-member-failure and non-`leanBody` pre-flight mutants).
     - `con-leche` lowering delta (`0` regressions across all modules; all 46 SCCs — 43 size-2, 2 size-3, 1 size-4 — lowered atomically): `mutual_cycle`: 96 → 0 (-96); `non_rejected_blockers`: 96 → 0 (-96); `lowered_unproved`: 35,216 → 35,312 (+96; excluding pin tables 8,229 → 8,325); `source.fully_lowered`: 1,670 → 1,720 / 1,875 (+50); `partly_lowered`: 124 → 77 (-47); `rejected` (179), `timeout` (0), and all `proved*` buckets unchanged.
   - **Phase 2 Slice 40C-2 (`H3.4-JP-OUTLINE`, 0 protected files — Pre-Bridge LCNF JP Outlining Option A)**:
     - Adds non-protected `IR/BridgeHelpers/JpOutline.lean` wired into `IR/BridgeHelpers/LibClosureIngest.lean` (`ingestImpureDeclWithLibM`) and `scripts/h3_con_leche_lowering.lean` (keeping all 6 protected files and all 14 `TRACKED_BRIDGE_FILES` 0-diff).
     - **Trigger guard & C1–C5**: runs strictly when `jpExpandedSizePure [] c > jpExpansionBudget` (`100000`), leaving every below-budget declaration bit-for-bit untouched. Enforces C2 pre-flight SCC/reachability cycle detection (killing direct self-loops AND mutual JP cycles), rejects `.fun`/`.jp` interaction, and rejects jumps to un-outlined outer join points; outlines top-down into deterministic private helpers `D.__jp_<idx>` (C5) with params `fvs ++ runtimeParams` (dropping erased/void params, materializing `.erased` at `obj`/`tobj` slots, rejecting non-object erased args), rewriting `.jmp` strictly to tail `let _r := .fap D.__jp_<idx> ...; return _r` (C4). Registers helpers in `ctx.localCallees`, `ctx.erasedDropCallees`, and `ctx.calleeParamAbi` (C1), inherits exact Stage 1D/hosted/closure flags and helper-parameter `knownFVarCtors` from the unique lexical `.jp` site (C3), returns helpers via `(LNIRDecl × List LNIRDecl)`, and classifies outlined decls strictly as `lowered_unproved`.
     - Proofs & tests (C6): `Proofs/H3/JpOutlineBridge.lean` (23/23 tight, 0 warnings under `audit-spec --policy strict-proofs`, registered in `AxiomAudit.lean` (`1,974` theorems, `0 sorryAx`), `CertChecker.lean`, and `scripts/ci_verify.sh` — proving below-budget bit-for-bit identity, C2 cycle/scope-escape/erased-arg rejection, C1/C5 registration & naming, concrete `jpChainDecl` budget reduction & `evalDeclProduces` parity, and universal `∀ x : UInt64` evaluation parity on `jpChainDecl 2`) and `Tests/H3JpOutlineTests.lean` (`jpChainDecl 40` with `6,597,069,766,688` expanded nodes outlined to 40 linear helpers + live `clang -O3` native execution parity on 6/6 inputs + killed mutants).
     - `con-leche` lowering delta (`0` regressions across all modules; **45/45 JP-budget rejections cleared → 0**): `other` bucket `49 → 4` (-45 JP-budget); `rejected`: `179 → 147` (-32 net: 32 lowered to `lowered_unproved`, 11 unmasked as pre-existing `erased_arg` [`86 → 97`], 2 unmasked as pre-existing HO-closure `sproj` `non_scalar_object` [`34 → 36`]); `lowered_unproved`: `35,312 → 35,344` (+32; excluding pin tables `8,325 → 8,357`); `source.fully_lowered`: `1,720 → 1,742 / 1,875` (+22, `92.9%`); `partly_lowered`: `77 → 63` (-14); `mutual_cycle` (0), `timeout` (0), and all `proved*` buckets unchanged.

    - **Phase 2 Slice 42 (`H3.4-HYBRID-FALLBACK-AND-RECEIPT`, 0 protected files — `con-leche-native -O3` Built & 159-Module `--jobs=8` Differential Parity Verified)**:
      - Adds non-protected `Driver/HybridFallback.lean`, updates `Driver/BuildExe.lean` (replacing `-Wl,--allow-multiple-definition` with `objcopy --weaken-symbols` clean ELF linking), and adds multi-module hybrid builder `scripts/h3_con_leche_native_build.lean` + `scripts/h3_con_leche_native_build.py` (keeping all 6 protected files — `LLVM.lean`, `RealLCNFBridge.lean`, `RealLCNFSemantics.lean`, `RealLCNFBridgeProofs.lean`, `NatRuntime.lean`, `Semantics/Value.lean` — 0-diff).
      - **C6 & C7 (Exact `v4.35.0` Mangling, ABI Guards & Disjoint Classification)**: lowers across all 124 `con-leche` modules using exact `lp_con_x2dleche_<mangled>` / `_lean_main` C symbols (0 C-vs-LLVM ABI signature mismatches across all 11,194 stock C signatures), excluding ctor scalar-slot layouts (`codeHasCtorScalarLayout`), raw untagged scalar-to-pointer coercions (`declHasScalarToPtrCoercion`), `>4096`-node LNIR bodies (`lnirCodeSizeCapped`), nullary/closed/init symbols (`initialize_*`, `runtime_initialize_*`, `meta_initialize_*`, `_init_*`, `*_closed_*`), `unsafe`, and policy exclusions into a strictly disjoint 3-way partition (`590 native_proved + 589 native_lowered + 43,876 stock_linked = 45,055` total declarations; `1,179` LNIR native symbols + `291` private helpers = `1,470` defined LNIR `T` text symbols; `0` native init/closed symbols).
      - **C8 (Clean Linking & `nm` Symbol-Resolution Receipt)**: compiles LNIR `.ll` + `crates/turbo-lean/runtime/lean_native_rt.c` at `clang 23.1.0 -O3`, weakens only the 1,179 overridden stock `T` symbols via `objcopy --weaken-symbols`, and links `/tmp/s42-build/con-leche-native` (`26,133,088` bytes, `sha256: ffc5826cee57d4adbe59f5b19ef5a1108a1f35bf92fd2784122c81eaf204163d`) cleanly with **0 `-Wl,--allow-multiple-definition`** (`nm` verifies `1,179/1,179` claimed native symbols in both LNIR `.o` and final binary, `0` native `initialize_*`/`_init_*`/`*_closed_*`).
      - **C10 & C11 (159-Module `--jobs=8` Differential Parity & Strengthened Receipt)**: both `con-leche-native` (`96.558s` wall, `5.7s` parse, `90.7s` check, `2.486 GiB` peak RSS) and `con-leche-stock` (`95.589s` wall, `5.8s` parse, `89.6s` check, `2.583 GiB` peak RSS) exit `0` and accept **`253,133` declarations** across all **159** `LeanNative/Proofs/**` `.olean` modules (`0` mismatches, `0.99×` wall parity, `~100 MiB` lower peak RSS), and kill the truncated-`.olean` mutant identically (`exit 3`). Strengthened `scripts/h3_con_leche_lowering.py` (`check_receipt` + 28/28 `SelfTest`s killing stock-only, `--allow-multiple-definition`, native-init, parity-mismatch, and disjoint-sum mutants) and flipped `benchmarks/h3_con_leche_native_receipt.json` to `status: "built"`.
      - Proofs & tests: `Proofs/H3/HybridFallbackBridge.lean` (`23/23` tight, `0` warnings under `audit-spec --policy strict-proofs`, registered in `AxiomAudit.lean` (`2,025` theorems, `0 sorryAx`), `CertChecker.lean`, and `scripts/ci_verify.sh`) and `Tests/H3HybridFallbackTests.lean`.

**Native build.** `scripts/h3_con_leche_native_build.py` builds the hybrid `-O3` native `con-leche-native`
binary across all 124 `con-leche` modules (`1,179` LNIR native symbols: `590 native_proved`,
`589 native_lowered`, `43,876 stock_linked` across `45,055` total declarations, `0`
`-Wl,--allow-multiple-definition`, `0` native `initialize_*`/`_init_*`/`*_closed_*`, `nm`-verified).
Across all 159 `LeanNative/Proofs/**` `.olean` modules (`--olean --verified --jobs=8`),
`con-leche-native` and `con-leche-stock` agree with `0` mismatches (`253,133` declarations accepted,
`96.558s` vs `95.589s` wall, `2.486 GiB` vs `2.583 GiB` peak RSS) and kill the truncated-`.olean`
mutant identically (`exit 3`). Status: `built` (`benchmarks/h3_con_leche_native_receipt.json`).

**Second kernel.** The stock `con-leche --verified` binary at the pin accepts all 117
`LeanNative/Proofs/**` `.olean`s (244,764 declarations, 45.5 s, 2.24 GiB). `leanchecker` on the same
set does not finish in 1,800 s; on `LeanNative.Proofs.AxiomAudit` both accept 238,140 declarations.
Mutants: a truncated `.olean` (con-leche exit 3) and a false theorem added under
`debug.skipKernelTC` (con-leche exit 1, `leanchecker` rejects) are killed. A seeded 24-flip byte
differential gives 24/24 verdict agreement (23 both-accept, 1 both-non-accept). A flipped-verdict row
is rejected by the receipt check. Receipt: `benchmarks/h3_con_leche_native_receipt.json`.

## 7. Trusted-base entries this design adds (for `docs/TRUSTED_BASE.md` §7)

- **T1 Runtime entries.** For each `e ∈ leanRuntimeTable` with a Lean definition: the pinned `libleanrt`
  / `lean.h` implementation of `e.sym` computes `e.sem` on the stated domain. This is tested by G2–G4.
  It is not proved.
- **T2 Shim.** `lean_native_rt.c` forwards each call unchanged. It is generated, one line per entry, and
  compiled against the pinned `lean.h`.
- **T3 Signatures.** None. R4 checks them mechanically, which is why they are not trusted.
- **T4 GMP.** `lean_nat_big_*` and `LeanMPZ` arithmetic, through the GMP that the toolchain is built with.
- **T5 Opaque oracles.** `lean_string_hash`, `Array.get!InternalBorrowed` and the stdout stream. Only
  determinism is relied on. No algebraic law about an oracle appears in any theorem.
- **T6 Pointer equality (H3.2-P1).** `lean_native_rt_ptr_eq` (`lean_ptr_addr(a0) == lean_ptr_addr(a1)`)
  computes `ptrEqSem`, and the `PtrEqFusion` pre-pass only replaces a `ptrAddrUnsafe`/`USize.decEq` triple
  whose addresses do not escape. This is argued in §6.1 Slice 13b and probed by `h3_runtime_sig_check.py`.
  It is not proved, because the model has no addresses.
- **T7 `Name.beq` (H3.2-REPR-NAME).** `lean_name_eq` computes `Lean.Name.beq` on well-formed names. The
  hash fast path relies on the cached hash matching `Name.hash`. `lean_system_platform_nbits` is the
  derived `lean_box(sizeof(void *) * 8)`. Both are probed by `h3_runtime_sig_check.py`.
- **T8 Empty `ByteArray` (H3.2-CONV-BA-EMPTY).** `lean_native_rt_byte_array_empty` is the derived
  `lean_mk_empty_byte_array(lean_box(0))`, matching the pinned `ByteArray.empty` body (pinned by
  `Tests/H3ConvBaEmptyTests.lean`). It is probed by `h3_runtime_sig_check.py`.
- **T9 Panic side effects (H3.2-PANIC).** `lean_panic_fn_borrowed` (`object.cpp:204`) is modelled only
  by its heap effect: `inc` the borrowed default, consume the owned message, return the default. Its
  other effects are not modelled: the message printed to stderr (unless `lean_set_panic_messages(false)`),
  `LEAN_ABORT_ON_PANIC` (`abort()`), the exit-on-panic mode (`lean_set_exit_on_panic`, `exit(1)`) and the
  `LEAN_BACKTRACE` backtrace. A theorem about a lowered caller therefore holds only for a run that
  returns from the panic. The ownership round trip is probed by `h3_runtime_sig_check.py`.
  H3.2-PANIC-DEFAULTS adds the derived `lean_native_rt_panic_fn_nullary` (`lean_panic_fn(lean_box(0),
  msg); return a0`) with the same unmodelled effects, and the trusted `PanicNullaryFusion` pre-pass:
  rewriting `panicCore ◾ d msg` to it when `d` is a `cidx = 0` nullary constructor is argued (the
  bridge lowers that constructor to the word `0`, which the shim returns unchanged), not proved. The
  recogniser and the lowering of the rewritten call are proved (`Proofs/H3/PanicDefaultsBridge.lean`).
- **T10 `Expr`/`Level` data words (H3.2-EXPRDATA).** The derived `lean_native_rt_expr_mk_data`,
  `lean_native_rt_level_mk_data` and `lean_native_rt_expr_mk_app_data` compute the pinned
  `lean_expr_mk_data`/`lean_level_mk_data`/`lean_expr_mk_app_data` layout on the model's domain, with
  `lean_uint64_mix_hash` as the hash oracle (T5). Outside the domain the model returns an error, while
  the real functions call `lean_internal_panic` (`INTERNAL PANIC: too many bound variables`,
  `INTERNAL PANIC: universe level depth is too big`), which prints and exits; the derived shims panic
  on the same inputs. A theorem about a lowered caller therefore covers only in-range runs. Probed by
  `h3_runtime_sig_check.py` (200,000-input differential against the exported symbols).
- **T11 Closure `m_fun` function pointers, arity `> 16` wrapper ABI, literals, `RuntimeTable` gate & hermetic `-O3` (H3.4-CLOSURE-MFUN-LITERALS-O3, Slice 41).**
  - **C1**: `LLVM.lean` resolves `lean_native_rt_alloc_closure` statically to real C function pointers
    `ptr @lean_closure_fn_<funId>___boxed` (never raw numeric `funId` / `inttoptr`) and fails closed
    (`closure_mfun_not_fnptr`) if the wrapper declaration is missing or `funId` is non-constant;
    world-argument arity is preserved in `mkBoxedWrapperDecl` (`dropUnitArgs = true`).
  - **C2**: `closureBoxedSym` wrappers with `arity > 16` emit stock `libleanshared`'s single
    `lean_object**` (`ptr noundef %arg_arr`) parameter signature matching `lean_apply_m`, reject
    non-object parameter/return types fail-closed (`closure_wrapper_gt16_nonptr`), and omit
    direct-parameter `lean_native_abi_*` thunks.
  - **C3**: `escapeBoxCallArgsPure` and `resolveCalleeParamAbiPure` fail closed on missing (Stage-1D
    or `rawImm`) and wrong-length `calleeParamAbi` metadata (closing Slice 38 N1/N2).
  - **C4**: `LLVM.lean` lowers `allocCtor 249` string literals to private UTF-8 globals +
    `@lean_mk_string_unchecked` and `allocCtor 250` big-Nat literals to `@lean_big_usize_to_nat` /
    `@lean_cstr_to_nat` (never `@lean_alloc_ctor(249/250, ...)`), rejecting non-constant or non-hosted
    tag-249/250 ctors fail-closed, and emits `.taggedPtr` uniformly as `ptr` with exact typed local-call
    arguments.
  - **C5**: `Backend/RuntimeAbiTable.lean` & `LLVM.lean` admit `lean_native_rt_*` shims strictly by
    the verified closed `RuntimeTable` symbol, hosted 64-bit target, arity, and return-slot compatibility.
  - **C9**: `Driver/BuildExe.lean` & `Driver/BuildExeHelpers.lean` resolve
    `crates/turbo-lean/runtime/lean_native_rt.c` hermetically (zero hardcoded job paths) and fail
    closed when `-O3` optimization fails (no silent unoptimized fallback).
  - Proved in `Proofs/H3/ClosureMfunLiteralsBridge.lean` (`audit-spec --policy strict-proofs`), tested in
    `Tests/H3ClosureMfunLiteralsTests.lean`, and probed live at `clang -O3` against `libleanshared.so`
    across 4 threads (`lean_apply_1`, `lean_apply_n`, `lean_apply_m` arity 18, 4-thread
    `lean_io_as_task` + `lean_io_wait`, UTF-8 string, 1-limb & 2-limb big-Nat, `taggedPtr`) in
    `scripts/h3_runtime_sig_check.py`.
- **T12 Hybrid native/stock clean linking (`H3.4-HYBRID-FALLBACK-AND-RECEIPT`, Slice 42).**
  - Hosted-only hybrid linking (`Driver/HybridFallback.lean`, `Driver/BuildExe.lean`,
    `scripts/h3_con_leche_native_build.{lean,py}`) replaces eligible non-nullary stock Lean C
    symbols (`lp_con_x2dleche_*`) with LNIR `-O3` `.o` definitions by weakening overridden stock
    `T` symbols via `objcopy --weaken-symbols` (zero `-Wl,--allow-multiple-definition`).
  - `stock_linked` declarations (including all `initialize_*`/`_init_*`/`*_closed_*` and policy
    exclusions) remain hosted-only stock Lean C objects and are never counted as lowered or proved.
  - C6–C8 classification, ABI/coercion filters, clean-link planning, and `nm` receipt invariants
    are proved in `Proofs/H3/HybridFallbackBridge.lean` (`23/23` tight) and verified live via the
    159-module `--jobs=8` differential parity receipt (`benchmarks/h3_con_leche_native_receipt.json`).
- **T13 Certified Code-Level `CodeRewriteCert` (`H3.5-P1a`, Phase 3 Slice 1).**
  - Introduces steps-only code-level rewrite certificates (`Transform/CodeRewriteCert.lean`,
    `CodeRewriteCert := List (CodePath × Nat)` — never carrying a target program) with fail-closed
    replay (`replayCodeCert`) over verified rules (`VerifiedCodeRule`):
    1. `incMerge` (`ruleId = 0`): coalesces adjacent `incRef v c1 (incRef v c2 k)` → `incRef v (c1 + c2) k`.
    2. `immElide` (`ruleId = 1`): elides unshadowed `incRef v`/`decRef v` inside statically immediate
       bindings (`isStaticImmBinding`: fieldless `allocCtor tag [] []` or narrow immediate scalar
       `i1`/`i8`/`i16`/`i32`/`unit` with pure immediate RHS; strictly excludes `boxScalar _ .i64`/`.f64`,
       `objPtr` params, and `.call` results).
    3. `ctorProjFwd` (`ruleId = 2`): forwards unshadowed `ctorGetObj`/`ctorGetScalar` from a dominating
       `allocCtor` before any mutating call (`oset`/`sset`/`setTag`/`del_obj`/unknown `.call`), `decRef c`,
       or rebind of `c`/field var.
  - Soundness proved end-to-end in `Proofs/H3/CodeRewriteCertSoundness.lean` (`53/53` tight specs under
    `audit-spec --policy strict-proofs`, `0` warnings, `17` registered theorems in `AxiomAudit` / `CertChecker`,
    `0 sorryAx`) and tested with all 5 adversarial mutant kills (M1–M5) in `Tests/H3CodeRewriteCertTests.lean`.
  - **Real `con-leche` Measurement & Keep/Delete Decision**: Measured across all 124 `con-leche` closure
    modules (`1,470` emitted LNIR declarations = `1,179` native symbols + `291` private helpers, containing
    `2,961` `inc`, `6,924` `dec`, and `396` `alloc_ctor` sites): `incMerge = 0`, `immElide = 0`,
    `ctorProjFwd = 0` (`changed_decls = 0`, `cert_fail = 0`); `-O3` `objdump -d` confirms
    `machine_code_identical = True` (`0` changed / `1,552` identical ELF symbols) because Lean 4's LCNF
    impure passes already coalesce adjacent `inc`s, omit `inc`/`dec` on static immediates, and fold direct
    `ctorGet (allocCtor ...)`. Per the strict Keep/Delete gate, `defaultPasses` (`LoopVectorizeOpt.lean`)
    remains unmodified until `H3.5-P1b` adds `rc_pair_cancel` targeting the `2,961` `inc` / `6,924` `dec`
    sites that survive LCNF lowering.
- **T14 Certified `rc_pair_cancel` via `HeapState.RcEquiv` & Real `con-leche-native` Benchmark (`H3.5-P1b`, Phase 3 Slice 3).**
  - Introduces finite-map reference-count equivalence `HeapState.RcEquiv` (`HeapRcEquiv`) and asymmetric
    buffer-key simulation `HeapRcSim` (`Proofs/H3/HeapRcEquiv.lean`, `68/68` tight specs under
    `audit-spec --policy strict-proofs`, `0` warnings, `57` registered theorems) with full congruence
    `evalCode_rcEquiv_congr` / `evalCode_rcSim_congr` and `CodeRefinesRc` — without weakening `CodeRefines`.
  - Extends `Transform/CodeRewriteCert.lean` with Rule 3 (`CodeRule.pairCancel`, `defaultCodeRuleCatalogRc`):
    cancels balanced (`c1 == c2`) or partial (`0 < c2 < c1`) `incRef v c1 (W (decRef v c2 k))` across a
    strictly RC-oblivious window `W` permitting only pure read-only / non-exclusivity-observing lets
    (`isSafeRcPairWindowExpr`, plus `allocCtor` whose fresh `nextId + 1` is disjoint by `HeapIdsWF`) and
    `incRef w c'` (`w ≠ v`). Explicitly rejects `isExclusive`, `sarrayEnsureExclusive`, `sarrayDataPtr`,
    `sarraySet`, `storageStore`, ALL `.call`s, ANY other `decRef y` (aliasing hazard), control flow
    (`ite`/`seqFor`/`parFor`), `rawStore`, `c2 > c1`, `c2 == 0`, and rebinds of `v`.
  - Proved end-to-end under `CodeRefinesRc` in `Proofs/H3/RcPairCancelSoundness.lean` (`40/40` tight specs
    under `audit-spec --policy strict-proofs`, `0` warnings, `14` registered theorems, concrete 3-object
    non-vacuous witness + 7 mutant kills), tested in `Tests/H3CodeRewriteCertTests.lean`, and probed live
    at `clang -O3` against `libleanshared.so` across 4 threads (MT linearizability + live `isExclusive`
    mutant kill) in `scripts/h3_runtime_sig_check.py`.
  - **Real `con-leche-native` Measurement & Keep/Delete Decision (`benchmarks/h3_5_code_rewrite.json`)**:
    - Across all 124 `con-leche` modules (`1,470` emitted LNIR decls / `1,179` native symbols):
      `incMerge = 0`, `immElide = 0`, `ctorProjFwd = 0`, **`pairCancel = 8`** across **7** hot kernel
      functions (`defEqList...`, `prepareMajorI`, `mentionsFvarGo`, `nestOccGo`, `Level.byCases`,
      `Level.isEquiv` ×2, `Level.isEquivList`).
    - `-O3` `objdump -d` across `1,552` compiled ELF symbols: **`machine_code_identical = false`**,
      **7/7** firing symbols shrank by **-197 x86_64 instructions** (`-32.5%` on `Level.isEquiv`: `200 → 135`)
      and **-776 bytes** on the clean-linked binary (`26,133,080 → 26,132,304` bytes), `0` unintended diffs.
    - Full 162-module `LeanNative/Proofs/**/*.lean` `--verified --jobs=8` differential parity: **`0` mismatches**
      across `254,607` declarations (`accept`).
    - Paired interleaved benchmark: `--jobs=1` (`3,122` decls, 4 interleaved A/B pairs vs 3 A/A noise pairs)
      median `7.3712s → 7.3502s` (**`+0.285%`**, A/A band `3.072%`); `--jobs=8` (162 modules, `254,607` decls)
      `98.3767s` (RSS `2.5723 GiB`) → `98.5515s` (RSS `2.5415 GiB`, **`-0.178%`**).
    - **Keep/Delete verdict**: speedups are inside the A/A noise band (`< max(3.072%, 1.0%)`), so
      `defaultPasses` (`LoopVectorizeOpt.lean`) remains untouched; the certified 4-rule `CodeRewriteCert` +
      `HeapRcEquiv` + `RcPairCancelSoundness` pass stays opt-in as the formal foundation for future
      alias-aware RC optimizations.
- **Unchanged.** Lean's kernel, the LLVM printer and LLVM (`docs/TRUSTED_BASE.md` §1, §5, §6). H3.2 adds
  no dependence on Lean's code generator, because `stock_init_link` (§3.4) is excluded.
