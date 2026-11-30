# HeapObj Contract (D1 step 5a)

Status: **normative** for every Stage 1D heap-object change (the 5b unification of #277 and #280 and
anything after it). Source decision: `mission/specs:specs/D1-heapobj-decision.md` (quorum round 2,
option 5); evidence: `mission/specs:specs/P-cert-summary.md` (P-cert v3, findings C1–C5).

This contract describes the semantics that LNIR heap objects **must** have. It does not change the model.
Clauses are checked by named regressions in
[`lean/LeanNative/Tests/HeapObjContract.lean`](../lean/LeanNative/Tests/HeapObjContract.lean) (§8). Not every
clause is covered: sub-clauses that no behaviour on `main` can exercise are listed explicitly as **UNCOVERED**
(§8, "UNCOVERED clauses") with the reason, and are not counted as checked. That module
is built by `lake build` (it is part of the `LeanNative` library glob), and `scripts/ci_verify.sh` checks
that it stays in sync with the table in §8.

Status on `main` (2a8939e, which includes #280's Stage 1D heap ADTs / Perceus RC): `allocCtor` with fields
allocates a live `HeapObj` with `rc = 1`, but with #280's single flat `fields = objFields ++ scalarFields` list;
`decRefObj` releases every owning edge recursively (incl. `.sarrayId` edges), `isExclusive` is `rc == 1` and
`useAfterFree` on a freed object, and `lean_native_ctor_set` exists with the C4 exclusivity check. There is no
`del`/`setTag` operation, no `UBError.fuelExhausted`, and the LLVM emitter still boxes every scalar in-pointer and
emits unguarded `isExclusive` / unloaded projections. `allocCtor` with **empty** field lists still calls
`allocHeapCtor` and returns an `.objPtr` (a heap allocation with `rc = 1`), violating the fieldless-ctor exception of
§C1.1. §8 column "today" records which clauses hold on `main` (**pass**: 12 of them flipped when #280 landed) and
which are explicit **expected failures** (**XFAIL**). The 5b PR (#300) flips 19 of the 20 remaining XFAILs to
**pass**. Track **C6** flips the last one, `codegen_projection_guarded_field_load`, and discharges every
**UNCOVERED** clause, so the table is **54/54 PASS**, **0 XFAIL**, **0 UNCOVERED**.

## Terminology

| Term | Meaning |
|---|---|
| `HeapObj` | `{ id, tag, objFields : List Val, scalarFields : List Val }`. This is #277's split model, which 5b adopts. #280's flat `fields` is replaced. |
| owning edge | One entry of `objFields` that holds an `.objPtr c`. A parent holds one reference to `c` per entry. |
| `rc o` | `HeapState.getObjRefCount o`. `0` means freed or unknown. |
| exclusive | `rc o == 1` on a live heap object (Lean's `lean_is_exclusive`). See "Model vs. runtime" below. |
| tagged immediate | A `tobject` whose physical representation is an in-pointer `lean_box(n)` (low bit set), not a heap pointer. Which abstract values are tagged immediates depends on their type (§C2.1). |
| abstract scalar | A semantic `Val` (`.u64`, `.bool`, `.unit`). It carries no representation. `boxScalar`/`unboxScalar` are the identity on it, for every width and value, including `v ≥ 2^63`. |

### Model vs. runtime

The model's `rc` and exclusivity are abstractions of the Lean 4.35.0 runtime (`lean.h`), not copies of it:

* **`rc == 0`.** In the model, `rc o == 0` means freed (or never allocated), and every access is `useAfterFree`.
  In the runtime, `m_rc == 0` is a **live persistent** object (compacted region / `lean_mark_persistent`), and
  `m_rc < 0` is multi-threaded. Model objects are always single-threaded and never persistent. 5b must not lower
  "`rc o == 0` ⇒ error" into a runtime `m_rc == 0` check.
* **`lean_is_exclusive` is heap-only.** It is `lean_is_st(o) && o->m_rc == 1` and dereferences `o`. Its callers
  (LCNF `LetValue.isShared` → `!lean_is_exclusive`, and `LetValue.reset` in `EmitC`) only apply it to heap pointers. A persistent object (`m_rc == 0`) reports *not*
  exclusive, so it is copied, never mutated in place.
* **`isExclusive` of an immediate = `true` is an LNIR extension.** Lean never calls `lean_is_exclusive` on a
  `lean_box(n)` (it would crash). LNIR defines it as `true` (§C2.2) so that `isExclusive` is total on `tobject`.
  The emitter must realise this as the immediate branch of the C2.3 guard, never as a load.

## C1. Layout indexing

1. `allocCtor tag objFields scalarFields` allocates one `HeapObj` with `rc = 1`. **Exception (fieldless
   ctor):** when `objFields = scalarFields = []` (more generally, `getCtorLayout` reports
   `size = usize = ssize = 0`), nothing is allocated. The result is the immediate `.tuple [.u64 tag]`
   (`lean_box(tag)`, §C2.1), which has no `rc` entry and is not a `HeapObj`: the heap state is unchanged (no
   `heapObjs` entry, no `rc` entry, same `nextId`). On `main` this is XFAIL (`nullary_ctor_is_immediate`): the
   evaluator heap-allocates the nullary ctor and returns `.objPtr`; #300 makes it immediate. The two field lists are
   **separate index spaces**:
   * `ctorGetObj o i` reads `objFields[i]`. If `i ≥ |objFields|` the result is `.error (.outOfBounds i |objFields|)`.
     It never reads a scalar slot.
   * `ctorGetScalar o i ty` reads `scalarFields[i]`. If `i ≥ |scalarFields|` the result is `.error (.outOfBounds …)`.
     Index `i` never counts object slots.
   * Reading through a freed object (`rc o == 0`) is `.error (.useAfterFree o)`.
2. Mapping to the Lean runtime (`lean.h`, `getCtorLayout`, v4.35.0). A ctor with `n` object slots,
   `u` `usize` slots and scalar area `ssize` is laid out as `[n × lean_object*][u × size_t][scalars]`.
   Each non-`usize` scalar field `i` sits at byte offset `off_i` relative to the end of the `usize` area
   (Lean assigns wider scalars lower offsets).
   * `ctorGetObj o i` ⇔ `lean_ctor_get(o, i)` (LCNF `LetValue.oproj i`), for `0 ≤ i < n`.
   * `scalarFields` order is the `usize` slots first, then the scalar fields **sorted by ascending byte offset
     `off_i`**. This is not `getCtorLayout`'s list order: `getCtorLayout` returns fields in declaration order,
     each tagged with its `off_i`. The lowering sorts by `off_i`.
     * For `i < u`: `ctorGetScalar o i .usize` ⇔ `lean_ctor_get_usize(o, n + i)` (LCNF `LetValue.uproj (n+i)`).
     * Otherwise, `ctorGetScalar o i ty` ⇔ `lean_ctor_get_uint{8,16,32,64}` / `_float` / `_float32` at byte offset
       `sizeof(void*) * (n + u) + off_i` (LCNF `LetValue.sproj (n+u) off_i`). `ty` must equal the slot's IR type.
   * The lowering must take `n`, `u` and `off_i` from `Lean.Compiler.LCNF.getCtorLayout`. It must not guess
     them from `numFields`. (#277's `getRcCtorLayoutSpecM` does this; 5b keeps it.)
3. `LNIR` never addresses a ctor field through a flat `objFields ++ scalarFields` index.

## C2. Tagged immediates

1. Representation. The abstract value and its physical representation are separate. The semantics
   (`boxScalar`, `unboxScalar`, `lean_native_box_u64`) treats boxing as the identity on the abstract scalar.
   The emitter must pick the physical box from the **type**, exactly as Lean 4.35.0 does
   (`ImpureType.Lean.Expr.boxOpName` in `LCNF/EmitC.lean`; `lean.h`):

   | Lean type | LNIR type | box op | physical representation (64-bit) |
   |---|---|---|---|
   | `Bool`, `UInt8`, `UInt16` (and any enum-like ctor) | `i1`, `i8`, `i16` | `lean_box` | in-pointer tagged immediate |
   | `UInt32` | `i32` | `lean_box_uint32` | in-pointer tagged immediate (heap ctor on 32-bit targets) |
   | `UInt64` | `i64` | `lean_box_uint64` | heap scalar object: `lean_alloc_ctor(0, 0, 8)`, `rc = 1` |
   | `USize` | `usize` | `lean_box_usize` | heap scalar object: `lean_alloc_ctor(0, 0, sizeof(size_t))` |
   | `Float` | `f64` | `lean_box_float` | heap scalar object: `lean_alloc_ctor(0, 0, 8)` |
   | `Float32` | `f32` | `lean_box_float32` | heap scalar object: `lean_alloc_ctor(0, 0, 4)` |

   * In-pointer payload range: `lean_box(n) = (n << 1) | 1` is only defined for
     `0 ≤ n ≤ LEAN_MAX_SMALL_NAT = SIZE_MAX >> 1` (`2^63 − 1` on 64-bit). Every type in the `lean_box` rows has
     values `< 2^32`, so they always fit. A `UInt64`/`USize` value `≥ 2^63` does **not** fit. Boxing it in-pointer
     drops bit 63 (`lean_unbox(lean_box(2^63)) = 0`). This is why those types use a heap cell.
   * A heap scalar object is an ordinary ctor with `objFields = []` and one scalar slot. It has an `rc`, takes part in
     RC, and is never a tagged immediate.
   * A nullary ctor with tag `t` (more generally, any ctor whose `getCtorLayout` has `size = usize = ssize = 0`)
     is `lean_box(t)`. It is never `null` and never a heap allocation. In the semantics it is an immediate
     (`.tuple [.u64 t]`). It has no `rc` entry (see §C1.1 for the fieldless-ctor exception). XFAIL on `main` in the
     semantics (`nullary_ctor_is_immediate`, awaiting #300) and in codegen (`codegen_nullary_ctor_boxed`).
   * `UInt64`/`USize`/`Float` **fields** of a ctor are never boxed. They live unboxed in `scalarFields`.
   * `main`'s LLVM backend lowers every `boxScalar`/`lean_native_box_u64` to the in-pointer `shl 1 | 1`, whatever the
   type. That is correct for `i1/i8/i16/i32` and wrong for `i64`/`usize` values `≥ 2^63` and for `f64`/`f32`
   (xfails `codegen_box_u64_high_bit`, `codegen_box_usize_heap`, `codegen_box_float_heap`,
   `codegen_box_float32_heap`).
2. Semantics: `incRef`/`decRef` on an immediate is a no-op `ok` that leaves the state unchanged.
   `isExclusive` on an immediate is `true`.
3. Codegen obligations. Before any access to `m_rc`, `m_tag` or a field of a `tobject`, emitted code must test
   `ptr == null` and `(ptrtoint ptr) & 1`, and take the immediate path when either holds. This covers:
   * RC inc/dec. This is already done inline (`rc_tagged`) and in the `lean_native_inc`/`lean_native_dec` helpers.
   * `isExclusive`. On `main` this is a direct `load i32` (P-cert C5, xfail).
   * tag reads (`lean_native_ctor_tag`) and field projections on `taggedPtr`.

   A backend that cannot emit the check must reject the declaration (`findUnsupportedLLVMCallInCode` returns `some`
   for any `objPtr`/`taggedPtr` decl it cannot lower, C5 in 5b). It must not emit untagged loads.

   The codegen regressions check this **structurally**, not by substring. `IRCheck.guardedDerefs` splits the
   emitted function into basic blocks. For every `load`/`store`/`atomicrmw`/`getelementptr` whose address is the
   object pointer (or a reload of its slot), it requires that every CFG path from `entry` to that block crosses
   the non-null edge of `icmp eq ptr P, null` **and** the untagged edge of `(ptrtoint P) & 1`. The check is
   non-vacuous: at least one dereference must exist. It also self-tests on a guarded and an unguarded snippet.

   The boxing and projection regressions are **positive** dataflow checks, not "absence of the wrong pattern".
   They follow every returned value back through slot reloads, `phi` operands and value-preserving casts to its
   origins, and require every origin to be of the right kind:
   * `IRCheck.heapBoxCarries`: each origin is `call @lean_box_{uint64,usize,float,float32}(…)` on an argument
     carrying the boxed parameter, or a `lean_alloc_ctor(tag, objFields, ssz)` call into which the parameter is
     stored **at the scalar payload** `8 + 8·objFields` (a `store` through a `getelementptr` at that byte offset,
     or `lean_ctor_set_*(o, 8·objFields, x)`). A store to the allocation pointer itself (the header) is rejected.
     A value *carries* the parameter only if it has **at least one** origin and **every** origin (through slot
     reloads, `phi`, value-preserving casts) is the parameter, so `phi [x, …], [0, …]` is rejected. Slot reloads
     are resolved by a conservative, order-aware, block-local rule (`IRCheck.Fn.reachingStore`; this is a test
     predicate over our own emitter output, not a general analysis): the origin of `%v = load T, ptr %slot` is the
     value of the **last** `store … , ptr %slot` preceding the load **in the same basic block**. If there is none
     (the store is in another block, or only follows the load), or that last store is the initialising one right
     after the `alloca`, the reload yields the rejecting origin `IRCheck.uninitOrigin`, never an empty origin
     list. `IRCheck.inPtrBoxCarries`: each origin is
     `inttoptr ((x << 1) | 1)` of the parameter.
   * `IRCheck.projectionLoadsField`: each origin is a `load` from a `getelementptr` on the object pointer at the
     byte offset of the field (`8 + 8·i` for `lean_ctor_get(o, i)`), in a block behind the null/tag guard.

   Both have negative self-tests on hand-written wrong IR, which they must reject: `ret ptr null`, the in-pointer
   form, a box of a constant, an allocation without a store of the value, a `phi` that may yield `null`, no `ret`,
   a box of `phi [x, …], [0, …]`, a store of the value to the allocation pointer / at offset 0 / at the wrong
   payload offset for the declared `objFields`, a box of a reload of an initialisation-only slot, a box of
   `phi [x, …], [reload of such a slot, …]`, a box of a reload that precedes the store of the parameter
   (flow-sensitivity), and a box of a reload whose only store of the parameter is in another block;
   for projections, a pointer copy, a guarded GEP with no load, wrong offsets (`0`, `16`), an unreturned load,
   an unguarded load, `ret ptr null`, and a `phi` joining the field with the raw pointer.

## C3. Owning-edge multiplicity

1. Each occurrence of `.objPtr c` in `objFields` is one owned reference. `allocCtor` consumes the caller's references.
   A ctor holding `c` `k` times accounts for exactly `k` units of `rc c`.
2. When a parent's `rc` reaches `0`, its object is freed and **every** owning edge is released. That means exactly `k`
   decrements of `c` for `k` edges, recursively. Each decrement that reaches `0` frees that child in turn.
   Scalars and immediates in fields are skipped. `.sarrayId` edges use `decRefBuf`.
3. `decRef o k` with `k > rc o`, or with `rc o == 0`, is `.error (.useAfterFree o)`. `incRef` on a freed object is the same.
4. The P-cert C3 reproducer is normative. Take a parent with 100 owning edges to one child, where the child has
   `rc = 100` from those edges alone. `decRef parent 1` must either free the child (`rc child = 0`) or return `.error`.
   It must never return `ok` with the child still live. #277 returned `ok` with child `rc = 65`.

## C4. Exclusivity

1. `isExclusive o` on a live heap object is `rc o == 1`. On a freed object it is `.error (.useAfterFree o)`.
2. In-place mutation is allowed **only** when `rc o == 1`:
   * `lean_native_ctor_set o i v`: field update / Perceus reuse (#280). In LCNF this is `Code.oset` (and
     `Code.uset`/`Code.sset` for scalar slots). `ExpandResetReuse` produces these on the fast path of the
     `LetValue.reset`/`LetValue.reuse` pair, behind a `LetValue.isShared` test;
   * `lean_native_del_obj o`: free the shell without releasing its fields (#277 `delObjShell`). In LCNF this is
     `Code.del` (`EmitC`: `lean_del_object`). Contrast `Code.dec`, which is `lean_dec`/`lean_dec_ref` and releases
     fields recursively (C3.2);
   * any future `Code.setTag` (`lean_ctor_set_tag`).

   If `rc o ≥ 2`, the operation is `.error (.nonExclusiveWrite o)`. If `rc o == 0`, it is `.error (.useAfterFree o)`.
   An index outside `objFields` (respectively `scalarFields`) is `.error (.outOfBounds …)`.
   Shared mutation is UB in the semantics and is never a silent copy.
3. `main` has `lean_native_ctor_set` (#280: shared ⇒ `nonExclusiveWrite`, exclusive ⇒ in-place update, freed ⇒
   `useAfterFree`; regressions `ctor_set_shared_is_ub` / `ctor_set_exclusive_ok` pass), but bounds its index by the
   flat field list rather than `objFields` and accepts a nested owning tuple. `lean_native_del_obj` evaluates to
   `unsupportedCall`. The xfails in §8 name these gaps, and 5b closes them.

## C5. `decRef` is total-or-error

1. Recursive release is fuel-bounded, because a `HeapState` heap is acyclic but has unbounded depth. The result is
   either the **complete** release or an explicit `.error`. If fuel runs out, the result is `.error`. 5b must add
   `UBError.fuelExhausted` (or an equivalent distinguished constructor) and return it.
   Returning `.ok` with a partially released graph is forbidden. Both #277's `decRefValsFuel 0 _ (_ :: _) = .ok st`
   and #280's `decRefObjFuel 0 st _ _ = .ok st` violate this.
2. Well-formedness: **no nested tuple ownership.** Every entry of a heap object's `objFields` is either an owning
   edge (`.objPtr c`, `.sarrayId b`) or a non-owning immediate (a scalar, or a fieldless ctor `.tuple [.u64 t]`).
   A `.tuple` that contains an owning edge at any depth is ill-formed as a field. `allocCtor` (and `ctor_set`) must
   reject it with `.error (.typeError …)`. A ctor that owns another ctor holds it as `.objPtr`, never inline.
   This rule is what makes the bound below exact, because the release never recurses into tuples.
   (`main` violates it: its `allocCtor` accepts a variable bound to the malformed `.tuple [.u64 0, .objPtr c]`
   and stores it as a field of a fresh heap object. Xfail `wf_objFields_no_nested_tuple_ownership`. Valid ctor-to-ctor nesting stays accepted:
   `wf_objFields_ctor_nesting_accepted`.)
3. Fuel bound. One fuel unit is charged per `objFields` entry popped from the release worklist (owning or not,
   including the root edge of the `decRef`), plus one unit per object freed. Tuples are not traversed (by 2).
   Each object is freed at most once, so a complete release of any acyclic well-formed heap needs at most
   `B(heap) = 1 + Σ_{o ∈ heap} (1 + |o.objFields|)` units, with equality when every object is freed.
   `decRefObj` must supply at least `B(heap)`. With that bound, `.error .fuelExhausted` is unreachable on
   well-formed heaps and only signals a malformed heap (e.g. a cycle).
   The P-cert C3 shape needs `1 + (1 + 100) + (1 + 0) = 103` units.
   #277's `12 · |objects| + 12` (= 36) and #280's `|heapObjs| + 1` (= 3) are both below this bound.
   The executable reference `release` in the test module implements this counting. Regression
   `fuel_bound_boundary` checks that `B` units suffice and `B − 1` units give `fuelExhausted` on the C3, chain,
   diamond and mixed-field shapes.
4. Exposed helpers (`decRefObjFuel`, `decRefValsFuel`) carry the same total-or-error contract for **any** fuel
   argument, including underfueled calls.

## C6. SymbolicTV obligations

`validateTranslationDecl src tgt` must report `passed = false` whenever its analysis was incomplete for either side:

1. symbolic-execution fuel exhaustion (`symExecCode` at fuel `0`). On `main` this silently yields `.unit`;
2. RC/heap tracking exhaustion, such as #280's `updateRefCountFuel 0 … = markUnsupported` or heap-expansion depth.
   The same applies to any RC effect the symbolic model does not track. For example, a dropped `decRef` must not
   validate as equivalent;
3. any concrete sample whose `evalCode` returns a fuel or RC-exhaustion error on the source. That sample counts as
   non-vacuous failure, not as "source UB". The validator evaluates samples at `Nat.max fuel 256`
   (`checkDeclConcreteRefinement`), so the regression's fixture (`x0 * 64` iterations) is calibrated to exhaust fuel
   256 on some samples; on `main` the exhaustion surfaces as `.outOfBounds 320 256` and the decl still passes
   (xfail). 5b reports `.fuelExhausted` and fails closed.

Exhaustion is never a vacuous pass.

## Out of scope for 5a

No change to `Semantics/Value.lean`, `Semantics/Eval.lean`, the bridge, the emitters or `SymbolicTV`.
5b owns all model and emitter work: the switch to `HeapObj { objFields, scalarFields }`, the `--allow-rc-adt`
fail-closed gates (C4/C5 of P-cert), the `getCtorLayout` scalar-slot lowering, and `del`/`setTag`/`ctor_set`.

## H3.1 native release (opt-in LLVM, single-threaded)

Under `--allow-rc-adt-llvm`, a `decRef` of a constructor object emits `lean_native_dec_obj(o, k)`: an
immediate (`o & 1`) or null is a no-op, as is a sticky/persistent header (`rc <= 0`); otherwise the
comparison is unsigned and fail-closed, exactly as `HeapState.decRefObjFuel`: `k < rc` stores `rc - k`;
`k == rc` releases every object field (`m_other` slots at `8 + 8·i`) through the same function before the
shell is freed (C3.2, C5); `k > rc` (an over-release, including a `k` wider than 32 bits) calls `abort()`.
`lean_native_del_obj` frees a shell whose fields were already transferred (`del` after `expandResetReuse`).
`lean_native_ctor_tag` reads byte 7 or `o >> 1` for a boxed immediate (C2). The release is non-atomic:
the atomic RC mode keeps the pre-H3.1 `lean_native_dec` and does not release children (Slice 2).
`scripts/h31_native_differential.py` checks all of it against stock Lean under ASan/UBSan/LSan,
with a dropped increment, a doubled release and a wrong constructor tag as seeded mutants that must fail.

## 8. Clause → regression table

All names refer to `-- REGRESSION(<name>)` markers in `lean/LeanNative/Tests/HeapObjContract.lean`.
**pass** means the regression is a positive `#guard` that holds (on `main` 2a8939e, or with #300 where noted). **XFAIL** means it carries
`-- XFAIL(heapobj-contract): flips in 5b` and asserts `main`'s wrong behaviour: first `#guard !<pred>` (named in the
last column) on a contract predicate over the evaluator/emitter/validator, then optionally `#guard_msgs` pinning
`main`'s output. When 5b (#300) fixes the defect, the xfail breaks the build until someone flips it.

Flipped by #280 (now **pass** on `main`, 12): `layout_alloc_live_rc_one`, `layout_freed_read_is_error`,
`rc_repeated_owning_edges_released`, `rc_recursive_release_grandchild`, `rc_sarray_edge_released`,
`c3_100_owning_edges`, `decref_chain_total_or_error`, `isExclusive_shared_obj_false`, `isExclusive_freed_is_error`,
`ctor_set_shared_is_ub`, `ctor_set_exclusive_ok`, `symtv_rc_effects_fail_closed`. Each of their predicates inspects
the result and heap directly, not only an end-state `rc` equality: the allocation result is the fresh `.objPtr` with
one new `heapObjs` entry; release regressions require `.ok` with **no** live `HeapObj`, buffer or nonzero `rc`
(parents included, not just the child); error regressions require the exact error **and** object id;
`isExclusive` must be `false` at `rc = 2` and `true` at `rc = 1`; the exclusive `ctor_set` must update in place (no
new allocation); and the RC-effect validator check also requires the decl with the `decRef` kept to validate.
`nullary_ctor_is_immediate` was previously mislabelled **pass** (it only compared the end-state `rc` list, which
holds even though `main` heap-allocates the nullary ctor); it now inspects the allocation result and heap and is
XFAIL on `main`. Flipped by #300 (now **pass**, 19 of the 20 remaining XFAILs): `layout_scalar_slot_indexing`,
`layout_ctorGetObj_out_of_objFields_is_error`, `layout_scalar_oob_is_error`, `nullary_ctor_is_immediate`,
`codegen_box_u64_high_bit`, `codegen_box_usize_heap`, `codegen_box_float_heap`, `codegen_box_float32_heap`,
`codegen_isExclusive_checks_tag_bit`, `codegen_unguarded_decl_rejected`, `codegen_nullary_ctor_boxed`,
`wf_objFields_no_nested_tuple_ownership`, `del_shared_is_ub`, `del_exclusive_preserves_fields`,
`ctor_set_out_of_bounds_is_error`, `ctor_set_nested_tuple_ownership_rejected`, `mutation_freed_is_error`,
`symtv_fuel_exhaustion_fails_closed`, `symtv_source_fuel_exhaustion_fails_closed`. Their pinned `#guard_msgs` now
show the contract output. Track **C6** flips the last XFAIL, `codegen_projection_guarded_field_load`: the emitter
still stores the guarded field load into the destination slot, but the continuation reuses the dominating SSA
value instead of reloading that slot across basic blocks, so `IRCheck.Fn.reachingStore` no longer has to resolve a
cross-block reload. C6 also replaces every **UNCOVERED** marker with a passing regression, so the table below is
**54/54 PASS**.

| Clause | Regression | today | XFAIL expectation |
|---|---|---|---|
| C1.1 obj index space | `layout_ctorGetObj_indexes_objFields` | pass | — |
| C1.1 scalar index space | `layout_scalar_only_ctor_indexes_scalarFields` | pass | — |
| C1.1 scalar-slot indexing (mixed ctor) | `layout_scalar_slot_indexing` | pass | — |
| C1.1 obj index bounded by `objFields` | `layout_ctorGetObj_out_of_objFields_is_error` | pass | — |
| C1.1 ctor with fields allocates a live `HeapObj`, `rc = 1` | `layout_alloc_live_rc_one` | pass | — |
| C1.1 scalar index bounded by `scalarFields` | `layout_scalar_oob_is_error` | pass | — |
| C1.1 reads of a freed object are `useAfterFree` | `layout_freed_read_is_error` | pass | — |
| C1.2 Lean runtime offsets | `layout_lean_runtime_offsets` | pass | — |
| C1.2 `getCtorLayout`-driven scalar-slot lowering | `layout_scalar_lowering_follows_getCtorLayout` | pass | — |
| C2.1 abstract boxing is identity incl. `2^63`; in-pointer range `[0, 2^63)` | `box_abstract_high_bit_roundtrip` | pass | — |
| C2.1 `i1/i8/i16/i32` boxed in-pointer (returns `lean_box(x)`) | `codegen_box_small_scalar_in_pointer` | pass | — |
| C2.1 `UInt64` boxed as heap scalar carrying the value (`2^63` regression) | `codegen_box_u64_high_bit` | pass | — |
| C2.1 `USize` boxed as heap scalar carrying the value | `codegen_box_usize_heap` | pass | — |
| C2.1 `Float` boxed as heap scalar carrying the value | `codegen_box_float_heap` | pass | — |
| C2.1 `Float32` boxed as heap scalar carrying the value | `codegen_box_float32_heap` | pass | — |
| C2.2 RC on immediates is a no-op | `tagged_immediate_rc_noop` | pass | — |
| C2.2 `isExclusive` immediate | `tagged_immediate_isExclusive_true` | pass | — |
| C1.1/C2.1 nullary ctor is immediate `.tuple [.u64 t]`, heap unchanged | `nullary_ctor_is_immediate` | pass | — |
| C2.3 RC codegen checks tag bit | `codegen_rc_checks_tag_bit` | pass | — |
| C2.3 `isExclusive` codegen checks tag bit (P-cert C5) | `codegen_isExclusive_checks_tag_bit` | pass | — |
| C2.3 projection returns a guarded load from `P + 8 + 8·i` (structural) | `codegen_projection_guarded_field_load` | pass | — |
| C2.3 fallback: tag reads with no lowering are rejected | `codegen_tag_read_rejected` | pass | — |
| C2.3 fallback: a decl with an unguarded dereference is rejected | `codegen_unguarded_decl_rejected` | pass | — |
| C2.1 nullary ctor emitted as `lean_box(t)` | `codegen_nullary_ctor_boxed` | pass | — |
| C3.3 RC arithmetic over repeated decrements | `rc_repeated_edges_arith` | pass | — |
| C3.3 freed / underflow is error | `decref_freed_or_underflow_is_error` | pass | — |
| C3.2 repeated owning edges released | `rc_repeated_owning_edges_released` | pass | — |
| C3.2 release recurses beyond parent/leaf (grandchild) | `rc_recursive_release_grandchild` | pass | — |
| C3.2 `.sarrayId` owning edge released via `decRefBuf` | `rc_sarray_edge_released` | pass | — |
| C3.3 `incRef` on a freed object is `useAfterFree` | `incref_freed_is_error` | pass | — |
| C3.4 / C5.1 P-cert C3 reproducer (100 edges) | `c3_100_owning_edges` | pass | — |
| C5.3 fuel bound `B` exact (`B` ok, `B − 1` exhausts) on C3/chain/diamond/mixed | `fuel_bound_boundary` | pass | — |
| C5.1 distinguished `UBError.fuelExhausted` on release exhaustion + cyclic heap error | `decref_fuelExhausted_ctor_distinguished` | pass | — |
| C5.4 underfueled `decRefObjFuel` / `decRefValsFuel` is `.fuelExhausted` | `decref_underfueled_helpers_total_or_error` | pass | — |
| C5.2 nested tuple ownership is ill-formed (`allocCtor` of a malformed `.tuple [.u64 0, .objPtr c]` field is `typeError`) | `wf_objFields_no_nested_tuple_ownership` | pass | — |
| C5.2 ctor-to-ctor nesting is well-formed and accepted | `wf_objFields_ctor_nesting_accepted` | pass | — |
| C5.1 release path total-or-error (chain, every evaluator fuel 0..64) | `decref_chain_total_or_error` | pass | — |
| C4.2 shared write is UB (sarray precedent) | `exclusive_write_sarray_shared_is_ub` | pass | — |
| C4.1 `isExclusive` of shared object is false | `isExclusive_shared_obj_false` | pass | — |
| C4.1 `isExclusive` of a freed object is `useAfterFree` | `isExclusive_freed_is_error` | pass | — |
| C4.2 shared `ctor_set` is UB | `ctor_set_shared_is_ub` | pass | — |
| C4.2 exclusive `ctor_set` succeeds | `ctor_set_exclusive_ok` | pass | — |
| C4.2 scalar-slot `ctor_set` (`uset`/`sset`) exclusivity and bounds | `ctor_set_scalar_slot_exclusive_shared_freed` | pass | — |
| C4.2 `setTag` exclusivity (exclusive / shared / freed) | `set_tag_exclusive_shared_freed` | pass | — |
| C4.2 shared `del` is UB | `del_shared_is_ub` | pass | — |
| C4.2 `ctor_set` / `del` on a freed object is `useAfterFree` | `mutation_freed_is_error` | pass | — |
| C4.2 exclusive `del` frees the shell and preserves references owned by its fields | `del_exclusive_preserves_fields` | pass | — |
| C4.2 out-of-bounds `ctor_set` is `outOfBounds i (length objFields)` | `ctor_set_out_of_bounds_is_error` | pass | — |
| C5.2 via C4.2 `ctor_set` of a nested owning tuple is `typeError` | `ctor_set_nested_tuple_ownership_rejected` | pass | — |
| C6 rejects wrong result | `symtv_rejects_wrong_result` | pass | — |
| C6.1 fuel exhaustion ⇒ `passed = false` | `symtv_fuel_exhaustion_fails_closed` | pass | — |
| C6.2 untracked RC effects ⇒ `passed = false` | `symtv_rc_effects_fail_closed` | pass | — |
| C6.3 source evaluator-fuel exhaustion counts as failure, not source UB | `symtv_source_fuel_exhaustion_fails_closed` | pass | — |
| C6.3 concrete RC/heap-exhaustion sample is `.fuelExhausted` | `symtv_rc_exhaustion_sample_fails_closed` | pass | — |

To flip an xfail in 5b:
1. Replace `#guard !p` with `#guard p`.
2. Replace each pinned `#guard_msgs` output with the contract output, or delete it.
3. Remove the `XFAIL` marker.
4. Change "today" to **pass** and the expectation column to `—` in this table.

`ci_verify.sh` validates each XFAIL as a structured executable expectation, in two parts.

**Structural (text, step 2b).** It fails if:
* the table and the module disagree on the set of names, on which names are XFAIL, or on the
  "XFAIL expectation" column;
* an XFAIL's first command is not `#guard !<pred>` for a single identifier `<pred>`;
* any line of the module is a trivial guard (`#guard true`, `#guard !false`, …);
* a regression has no `#guard`/`#guard_msgs` at all.

**Semantic (Lean meta check, step 3b, over the elaborated definitions).** After `lake build`, a
`lake env lean --stdin` script imports the module and, for every XFAIL `<pred>`, fails if:
* `<pred>` is not a definition of type `Bool`, or has no `/-- Contract … -/` docstring;
* its value, with mvars instantiated and `zetaReduce`d (dead `let`/`have` dropped, used ones substituted) and
  beta-reduced, `whnf`-reduces to a `Bool` literal while the roots (`evalCode`, `evalExpr`, the `HeapState`
  RC/write operations, `emitDeclLLVM`, `emitRuntimeAndCAbiHelpers`, `findUnsupportedLLVMCallInCode`,
  `validateTranslationDecl`, `getCtorLayout`) are kept opaque, i.e. its value does not depend on them;
* no root occurs in that `whnf` residual, directly or through the zeta-reduced bodies of the module's own
  definitions it mentions.

Comments never reach the elaborated term, so text tricks cannot satisfy it. Before checking the module, the meta
check runs a self-test on predicates it must accept (direct evaluator use, through module defs, through a local
helper) and on 12 it must reject: `false -- evalCode` (comment), `let _ := allocMalformedField; false` (dead
`let`), a dead `have`, `true` (the `#guard true` case), no evaluator, an alias of a helper with a dead `let`, a
beta-dead argument, dead `match` / `cond` branches, a `match` on a constant helper, no `Contract` docstring, and
a non-`Bool` type. The structural part self-tests `#guard true`, `#guard !false`, a positive `#guard pred`, a
compound `#guard !(… && false)` and a regression without a guard.

### UNCOVERED clauses

None. Track C6 replaced every previously uncovered clause with a named regression in the table above
(`layout_scalar_lowering_follows_getCtorLayout`, `decref_fuelExhausted_ctor_distinguished`,
`decref_underfueled_helpers_total_or_error`, `ctor_set_scalar_slot_exclusive_shared_freed`,
`set_tag_exclusive_shared_freed`, `symtv_rc_exhaustion_sample_fails_closed`). `ci_verify.sh` still fails if a
`-- UNCOVERED(<id>)` marker reappears in the module without a matching row here.

## 9. Formal `lean.h` ABI & RC Proofs (`LeanNative.Proofs.HeapObjAbiProofs`)

Kernel-checked theorems (`0 sorryAx`, standard kernel axioms only, enforced at compile time via
`#verify_heapobj_abi_axioms` and audited under `turbo-lean audit-spec --policy strict-proofs`) in
`lean/LeanNative/Proofs/HeapObjAbiProofs.lean` (`namespace LeanNative.Proofs.HeapObjAbi`):

1. **63-bit Tagged Immediate Boxing (`lean_box` / `lean_unbox` / `lean_is_scalar`)**:
   `unbox_box_id`, `unbox_box_ne_of_ge`, `unbox_box_eq_iff`, `is_scalar_box_true`,
   `is_scalar_aligned_ptr_false`, `box_ne_aligned_ptr`.
2. **8-Byte `lean_object` Header Packing & `lean_ctor_object` Offset Disjointness**:
   `packHeader_rc_eq`, `packHeader_csSz_eq`, `packHeader_other_eq`, `packHeader_tag_eq`,
   `unpack_pack_header_id`, `pack_unpack_header_id`, `update_rc_preserves_metadata_bits`,
   `update_tag_preserves_prefix_bits`, `header_fields_eq_of_overlap`, `header_byte_lt_ctor_payload`,
   `ctor_obj_slots_byte_disjoint`, `ctor_obj_lt_scalar_payload`, `ctor_usize_slot_eq_payload_offset`.
3. **`m_rc` Reference Counting Preservation (Persistent, Unique Reset/Reuse/Set, Shared COW)**:
   `persistent_inc_ref_preserves_header`, `persistent_dec_ref_never_frees`, `nonpos_dec_ref_never_frees`,
   `unique_dec_ref_triggers_free`, `shared_dec_ref_stays_live`, `inc_then_dec_header_roundtrip`,
   `shared_inplace_write_rejected`, `cowWriteField_matches_pureClone_payload`,
   `cowWriteField_result_exclusive`, `cowWriteField_preserves_live_alias`.
