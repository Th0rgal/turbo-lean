import LeanNative.Runtime.IOLowering
import LeanNative.Proofs.H3.NatSoundness
import LeanNative.Proofs.H3.StringSoundness
import LeanNative.Proofs.H3.ClosureSoundness

/-!
# H3.3 Step 2: `IO` / `EStateM` World-Token Erasure & Runtime Lowering Soundness (`IOSoundness.lean`)

Mechanized soundness proofs for Lean 4's `IO` / `EStateM` runtime lowering (`lean.h` v4.35.0,
`Init/System/IO.lean:701,742-754,862-869`, `docs/H3_RUNTIME_OBJECTS.md` §2.4 CC2, §3.6):
1. **Boxed scalar payloads & closed `IORtSym` (21 entries) ABI table**:
   - `EST.Out.ok` (`tag = 0`) vs `EST.Out.error` (`tag = 1`) vs `IO.Error.userError` (`tag = 18`)
     vs `LeanExternal` (`tag = 254`) disjointness;
   - `lean_box_uint64` / `lean_box` scalar boxing in `IO.Result` field 0, fail-closed rejection
     of raw unboxed scalars, and runtime distinctness `pure () ≠ pure (1 : UInt64)`;
   - `IORtSym` closure (21 entries), distinctness, ABI agreement with all 6 overridden H3.2-0
     `RtSym` stubs (`box`, `unbox`, `boxUInt64`, `unboxUInt64`, `ioMkWorld`, `ioResultMkOk`),
     preservation of all other `RtSym` entries, and 100% disjointness from `NatRtSym`, `StrSym`,
     and `ClosureRtSym`;
   - exact `lean.h` v4.35.0 operand-count conformance for every `IORtSym.sem` and every call
     emitted by `lowerIOAction`.
2. **Linear `RealWorld` token erasure & `___boxed` wrapper (CC2)**:
   - `eraseWorldParams` erases `IO.RealWorld` from native signatures;
   - `lean_io_mk_world` returns `lean_box(0)` (non-owning immediate);
   - `mkIOBoxedWrapper` accepts and discards the trailing erased world token, refining the native
     `IO` function for closure application.
3. **Side-condition-free `IOWorld` codec & `ioStrLitSym` round-trip**:
   - `decodeIOWorldWords (encodeIOWorldWords w) = some w` for every `w : IOWorld`;
   - `readIOWorld (writeIOWorld st w) = .ok w`, with `writeIOWorld` preserving `HeapIdsBounded`,
     `HeapAcyclic`, `HeapClosed`, `HeapExtends`, and live string objects.
4. **`IO.FS.Stream` vs `IO.FS.Handle` separation & RC-framed runtime soundness**:
   - `lean_get_{stdout,stderr,stdin}` return `IO.FS.Stream` closure structures (`tag = 0`), NOT
     `LeanExternal` handles (`tag = 254`); passing an `FS.Stream` to `lean_io_prim_handle_put_str`
     or `lean_io_prim_handle_get_line` fails closed with `.typeError`;
   - `lean_io_result_take_value`, `tryCatch` (`get_error` + `incRef` + `decRef`), and scoped
     `.decRef` obey `OwnedWithFrame` RC framing and `HeapLiveExtends`;
   - End-to-end forward simulation `lowerIOAction_sound : IOLoweringSoundSpec ioRuntimeTableFull lowerIOAction`
     with boxed payloads, exclusive `rc = 1` `EST.Out` ownership, `OwnedWithFrame` RC framing,
     `HeapLiveExtends`, and exact `IOWorld` / trace refinement.
5. **Positive non-vacuity witness & 7 kernel-refuted mutants**:
   - `ioLowering_posWitness`;
   - `mutantSwapOkErrorTag_killed`, `mutantDropPutStrEffect_killed`,
     `mutantSwapBindEffectOrder_killed`, `mutantUnerasedWorldToken_abi_killed`,
     `mutantUnerasedWorldToken_killed`, `mutantCatchDropsError_killed`,
     `mutantBindNoShortCircuit_killed`, `mutantBindBorrowedUAF_killed`.
6. **H3.3-IO2 process exit** (`main : IO Unit` / `IO UInt32`, `EST.Out.error` → exit 1 + stderr):
   - `ioMainExit_ok_code`, `ioMainExit_error_code`, `ioMainExit_error_stderr`,
     `ioMainOkCode_unit`, `ioMainOkCode_u32`, `evalIOMain_rejects_u64_payload`;
   - `rtBox_uint32_sound`, `rtUnbox_uint32_sound` (`lean_box_uint32` / `lean_unbox_uint32`);
   - `lowerIOMain_ok`, `lowerIOMain_error`, `lowerIOMain_sound : IOMainExitSound ioRuntimeTableFull`
     (the lowered `main` returns exactly `exit.code` and leaves exactly the `IOWorld`);
   - `mainExit3_witness` (`main : IO UInt32 := pure 3` exits `3`), `mainError_exit1_witness`
     (exit `1`, `"uncaught exception: " ++ msg` on stderr), `mainCatchSwallows_exit0_witness`;
   - `main`-boundary mutants refuted against `IOMainExitSound'`:
     `mutantLowerIOMainExitZero_killed` (`Unit`-only exit model),
     `mutantLowerIOMainNoShowError_killed` (no stderr line),
     `mutantLowerIOMainCatchDropsError_killed` (§3.6: `catch` drops the error payload).

Zero `inductive`, `structure`, or spec `def` declarations live in this file so
`audit-spec --policy strict-proofs` passes with `0 forbidden_scope_decls`.
-/

namespace LeanNative.Proofs.H3.IO

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Nat
open LeanNative.Proofs.H3.StringSoundness
open LeanNative.Proofs.H3.Closure

/-! ## 1. `IO.Result` layout, B1 scalar boxing, tag disjointness, & closed `IORtSym` ABI table -/

theorem ioResultOkTag_ne_errorTag : ioResultOkTag ≠ ioResultErrorTag := by decide

theorem ioResultTags_le_maxCtor :
    ioResultOkTag ≤ leanMaxCtorTag ∧
    ioResultErrorTag ≤ leanMaxCtorTag ∧
    ioErrorUserTag ≤ leanMaxCtorTag ∧
    ioStreamCtorTag ≤ leanMaxCtorTag := by
  decide

theorem leanExternalTag_disjoint_all :
    leanMaxCtorTag < leanExternalTag ∧
    leanExternalTag ≠ leanClosureTag ∧
    leanExternalTag ≠ strTag ∧
    leanExternalTag ≠ leanMPZTag ∧
    leanExternalTag ≠ ioStreamCtorTag := by
  decide

theorem ioWorldTokenVal_is_lean_box_zero :
    ioWorldTokenVal = .u64 (tagSmallWord 0) ∧
    untagSmallWord (tagSmallWord 0) = 0 ∧
    ioWorldTokenVal.owns = false ∧
    ioWorldTokenVal.wfField = true ∧
    isLeanObjVal ioWorldTokenVal = true :=
  ⟨rfl, by decide, by simp [ioWorldTokenVal, Val.owns], by simp [ioWorldTokenVal, Val.wfField],
   by decide⟩

theorem ioBoxedBoolVal_sound (b : Bool) :
    isLeanObjVal (ioBoxedBoolVal b) = true ∧
    (ioBoxedBoolVal b).owns = false ∧
    (ioBoxedBoolVal b).wfField = true ∧
    rtUnbox [ioBoxedBoolVal b] HeapState.empty =
      .ok (.u64 (if b then 1 else 0), HeapState.empty) := by
  cases b <;> exact ⟨by decide, by simp [ioBoxedBoolVal, Val.owns],
    by simp [ioBoxedBoolVal, Val.wfField], rfl⟩

theorem ioBoxedUInt32Val_isLeanObjVal (c : UInt32) :
    isLeanObjVal (ioBoxedUInt32Val c) = true :=
  isTaggedScalarWord_tagSmallWord c.toNat

theorem ioBoxedUInt32Val_sound (c : UInt32) :
    isLeanObjVal (ioBoxedUInt32Val c) = true ∧
    (ioBoxedUInt32Val c).owns = false ∧
    (ioBoxedUInt32Val c).wfField = true :=
  ⟨ioBoxedUInt32Val_isLeanObjVal c, by simp [ioBoxedUInt32Val, Val.owns],
    by simp [ioBoxedUInt32Val, Val.wfField]⟩

/-- `lean_box_uint32(c)` on 64-bit is `lean_box(c)`: `UInt32` always fits the 63-bit immediate. -/
theorem rtBox_uint32_sound (st : HeapState) (c : UInt32) :
    rtBox [.u64 c.toUInt64] st = .ok (ioBoxedUInt32Val c, st) := by
  have hlt := c.toNat_lt
  simp [rtBox, ioBoxedUInt32Val] <;> omega

/-- `lean_unbox_uint32(lean_box_uint32(c)) = c` (64-bit). -/
theorem rtUnbox_uint32_sound (st : HeapState) (c : UInt32) :
    rtUnbox [ioBoxedUInt32Val c] st = .ok (.u64 c.toUInt64, st) := by
  have htag : (tagSmallWord c.toNat &&& 1) == 1 := isTaggedScalarWord_tagSmallWord c.toNat
  have hle : c.toNat ≤ maxSmallNat .x86_64 := by
    have := c.toNat_lt
    have h : maxSmallNat .x86_64 = 2 ^ 63 - 1 := by decide
    omega
  have huntag := untagSmallWord_tagSmallWord hle
  have hconv : UInt64.ofNat c.toNat = c.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have := c.toNat_lt
    simp <;> omega
  simp only [rtUnbox, ioBoxedUInt32Val, htag, ite_true, huntag, hconv]

/-- B1 runtime distinctness: `pure ()` (`lean_box(0) = .u64 1`) and `pure (n : UInt64)`
    (`lean_box_uint64(n) = .objPtr boxId`) are strictly distinct for every `n : UInt64`
    (in particular `pure () ≠ pure (1 : UInt64)`). -/
theorem pureUnit_ne_pureU64_val {st : HeapState} {n : UInt64} {vUnit vU64 : Val}
    (hu : ValRefinesIOSrc st .unit vUnit)
    (hn : ValRefinesIOSrc st (.u64 n) vU64) :
    vUnit ≠ vU64 := by
  have huEq : vUnit = ioWorldTokenVal := hu
  obtain ⟨objId, _, hvEq, _⟩ := hn
  rw [huEq, hvEq]
  intro h
  cases h

/-- B1 fail-closed rejection: `lean_io_result_mk_ok` rejects raw unboxed `.bool` and even `.u64`
    scalars rather than storing unboxed scalars into `IO.Result` object field 0. -/
theorem rtIOResultMkOk_rejects_raw_scalars (st : HeapState) (b : Bool) :
    (∃ msg, rtIOResultMkOk [.bool b] st = .error (.typeError msg)) ∧
    (∃ msg, rtIOResultMkOk [.u64 0] st = .error (.typeError msg)) ∧
    (∃ msg, rtIOResultMkOk [.u64 42] st = .error (.typeError msg)) := by
  cases b <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem ioRtSym_count : IORtSym.all.length = 21 := by decide

theorem ioRtSym_mem_all (r : IORtSym) : r ∈ IORtSym.all := by
  cases r <;> decide

theorem ioRtSym_all_sym_nodup : (IORtSym.all.map IORtSym.sym).Nodup := by
  decide

theorem ioRtSym_ofSym?_sym (r : IORtSym) : IORtSym.ofSym? r.sym = some r := by
  cases r <;> decide

theorem ioRtSym_ofSym?_eq_some {s : String} {r : IORtSym}
    (h : IORtSym.ofSym? s = some r) : r.sym = s := by
  simpa [IORtSym.ofSym?] using List.find?_some h

theorem ioRtSym_sym_injective {r s : IORtSym} (h : r.sym = s.sym) : r = s :=
  Option.some.inj ((ioRtSym_ofSym?_sym r).symm.trans (h ▸ ioRtSym_ofSym?_sym s))

theorem ioRuntimeTable_sym (r : IORtSym) :
    ioRuntimeTable r.sym = some r.entry := by
  simp [ioRuntimeTable, ioRtSym_ofSym?_sym]

theorem ioRuntimeTableFull_sym (r : IORtSym) :
    ioRuntimeTableFull r.sym = some r.entry := by
  simp [ioRuntimeTableFull, ioRuntimeTable_sym]

theorem ioRuntimeTable_closed {s : String} {e : RuntimeEntry}
    (h : ioRuntimeTable s = some e) :
    ∃ r : IORtSym, r.entry = e ∧ r.sym = s := by
  simp only [ioRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, ioRtSym_ofSym?_eq_some hr⟩

theorem ioRuntimeTable_key {s : String} {e : RuntimeEntry}
    (h : ioRuntimeTable s = some e) : e.sym = s := by
  obtain ⟨r, rfl, hs⟩ := ioRuntimeTable_closed h
  exact hs

theorem ioRuntimeTable_shim {s : String} {e : RuntimeEntry}
    (h : ioRuntimeTable s = some e) :
    ∃ t, s = "lean_" ++ t ∧ e.shim = "lean_native_rt_" ++ t := by
  obtain ⟨r, rfl, rfl⟩ := ioRuntimeTable_closed h
  exact ⟨r.stem, rfl, rfl⟩

/-- Exact ABI signature agreement between H3.3 Step 2 `IORtSym` and all 6 overridden H3.2-0
    `RuntimeTable.lean` stubs (`box`, `unbox`, `box_uint64`, `unbox_uint64`, `io_mk_world`,
    `io_result_mk_ok`). -/
theorem ioRtSym_h320_sig_agreement :
    IORtSym.box.sig = RtSym.box.sig ∧
    IORtSym.unbox.sig = RtSym.unbox.sig ∧
    IORtSym.boxUInt64.sig = RtSym.boxUInt64.sig ∧
    IORtSym.unboxUInt64.sig = RtSym.unboxUInt64.sig ∧
    IORtSym.ioMkWorld.sig = RtSym.ioMkWorld.sig ∧
    IORtSym.ioResultMkOk.sig = RtSym.ioResultMkOk.sig :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `IORtSym` symbol is disjoint from the H3.2-0 base `RtSym` table except for the 6
    intentionally overridden stubs (`box`, `unbox`, `boxUInt64`, `unboxUInt64`, `ioMkWorld`,
    `ioResultMkOk`). -/
theorem ioRtSym_disjoint_base (r : IORtSym) (b : RtSym) (h : r.sym = b.sym) :
    r = .box ∨ r = .unbox ∨ r = .boxUInt64 ∨ r = .unboxUInt64 ∨
    r = .ioMkWorld ∨ r = .ioResultMkOk := by
  have hall : ∀ r ∈ IORtSym.all, ∀ b ∈ RtSym.all,
      r.sym = b.sym →
      r = .box ∨ r = .unbox ∨ r = .boxUInt64 ∨ r = .unboxUInt64 ∨
      r = .ioMkWorld ∨ r = .ioResultMkOk := by decide
  exact hall r (ioRtSym_mem_all r) b (RtSym.mem_all b) h

/-- Every `IORtSym` symbol is 100% disjoint from every H3.2-N1 `NatRtSym` symbol. -/
theorem ioRtSym_disjoint_nat (r : IORtSym) (n : NatRtSym) : r.sym ≠ n.sym := by
  have hmemN : n ∈ NatRtSym.all := by cases n <;> decide
  have hall : ∀ r ∈ IORtSym.all, ∀ n ∈ NatRtSym.all, r.sym ≠ n.sym := by decide
  exact hall r (ioRtSym_mem_all r) n hmemN

/-- Every `IORtSym` symbol is 100% disjoint from every H3.2-S1 `StrSym` symbol. -/
theorem ioRtSym_disjoint_str (r : IORtSym) (s : StrSym) : r.sym ≠ s.sym := by
  have hall : ∀ r ∈ IORtSym.all, ∀ s ∈ StrSym.all, r.sym ≠ s.sym := by decide
  exact hall r (ioRtSym_mem_all r) s (StrSym.mem_all s)

/-- Every `IORtSym` symbol is 100% disjoint from every H3.3 Step 1 `ClosureRtSym` symbol. -/
theorem ioRtSym_disjoint_closure (r : IORtSym) (c : ClosureRtSym) : r.sym ≠ c.sym := by
  have hmemC : c ∈ ClosureRtSym.all := by cases c <;> decide
  have hall : ∀ r ∈ IORtSym.all, ∀ c ∈ ClosureRtSym.all, r.sym ≠ c.sym := by decide
  exact hall r (ioRtSym_mem_all r) c hmemC

private theorem ioStrLitEntry?_base_none (b : RtSym) : ioStrLitEntry? b.sym = none := by
  cases b <;> decide

private theorem ioStrLitEntry?_closure_none (c : ClosureRtSym) : ioStrLitEntry? c.sym = none := by
  cases c <;> decide

private theorem ioRuntimeTable_closure_none (c : ClosureRtSym) : ioRuntimeTable c.sym = none := by
  cases h : ioRuntimeTable c.sym with
  | none => rfl
  | some e =>
    obtain ⟨r, -, hrsym⟩ := ioRuntimeTable_closed h
    exact absurd hrsym (ioRtSym_disjoint_closure r c)

/-- Every `ClosureRtSym` entry (`lean_apply_1`, `lean_apply_2`, etc.) is served by
    `ioRuntimeTableFull` backed by `ioStreamFnTable`. -/
theorem ioRuntimeTableFull_closureSym (c : ClosureRtSym) :
    ioRuntimeTableFull c.sym = some (c.entry 2 ioStreamFnTable) := by
  unfold ioRuntimeTableFull
  rw [ioRuntimeTable_closure_none c, ioStrLitEntry?_closure_none c]
  simp [Option.orElse_eq_orElse, closureRuntimeTable_sym]

/-- Every non-overridden H3.2-0 base entry `b : RtSym` is preserved without shadowing in
    `ioRuntimeTableFull`. -/
theorem ioRuntimeTableFull_preserves_base (b : RtSym)
    (hnotBox : b ≠ .box) (hnotUnbox : b ≠ .unbox)
    (hnotBoxU64 : b ≠ .boxUInt64) (hnotUnboxU64 : b ≠ .unboxUInt64)
    (hnotWorld : b ≠ .ioMkWorld) (hnotOk : b ≠ .ioResultMkOk)
    (hnotAllocCl : b ≠ .allocClosure) (hnotSetCl : b ≠ .closureSet) :
    ioRuntimeTableFull b.sym = some b.entry := by
  unfold ioRuntimeTableFull
  cases hio : ioRuntimeTable b.sym with
  | some e =>
    obtain ⟨r, -, hrsym⟩ := ioRuntimeTable_closed hio
    rcases ioRtSym_disjoint_base r b hrsym with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotBox
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotUnbox
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotBoxU64
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotUnboxU64
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotWorld
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotOk
  | none =>
    rw [ioStrLitEntry?_base_none b]
    cases hcl : closureRuntimeTable 2 ioStreamFnTable b.sym with
    | none =>
      simp [Option.orElse_eq_orElse, leanRuntimeTable_sym]
    | some e =>
      obtain ⟨c, -, hcsym⟩ := closureRuntimeTable_closed hcl
      rcases closureRtSym_disjoint_base c b hcsym with rfl | rfl
      · exact absurd (RtSym.sym_injective hcsym.symm) hnotAllocCl
      · exact absurd (RtSym.sym_injective hcsym.symm) hnotSetCl

/-- No `IORtSym` entry requires a `u_lean_obj_arg` (`.unique`) argument. -/
theorem ioRtSym_no_unique_args (r : IORtSym) : .unique ∉ r.sig.args := by
  cases r <;> decide

/-- Runtime operand-count ABI conformance: every `IORtSym` semantics only succeeds when
    the runtime argument list length equals its declared `lean.h` v4.35.0 `AbiSig.args.length`. -/
theorem ioRtSym_sem_ok_args_length (r : IORtSym) {args : List Val} {st st' : HeapState} {v : Val}
    (hok : r.sem args st = .ok (v, st')) :
    args.length = r.sig.args.length := by
  cases r
  all_goals rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
  all_goals first | rfl | (simp [IORtSym.sem, rtBox, rtUnbox, rtBoxUInt64, rtUnboxUInt64,
    rtIOMkWorld, rtVoidMk, rtIOResultMkOk, rtIOResultMkError, rtIOResultIsOk, rtIOResultIsError,
    rtIOResultGetValue, rtIOResultGetError, rtIOResultTakeValue, rtIOResultShowError,
    rtIOMarkEndInit, rtMkIOUserError, rtGetStdout, rtGetStderr, rtGetStdin,
    rtIOPrimHandlePutStr, rtIOPrimHandleGetLine] at hok)

/-! ## 2. Linear `RealWorld` token erasure & `___boxed` wrapper (CC2) -/

theorem eraseWorldParams_ioFnSig (valTys : List LNIRType) :
    eraseWorldParams (ioFnSig valTys) = valTys := by
  unfold ioFnSig eraseWorldParams
  induction valTys with
  | nil => rfl
  | cons ty rest ih => simp [ih]

theorem ioNativeArity_ioFnSig (valTys : List LNIRType) :
    ioNativeArity (ioFnSig valTys) = valTys.length := by
  simp [ioNativeArity, eraseWorldParams_ioFnSig]

theorem ioLogicalArity_ioFnSig (valTys : List LNIRType) :
    ioLogicalArity (ioFnSig valTys) = valTys.length + 1 := by
  simp [ioLogicalArity, ioFnSig]

theorem ioNativeArity_add_worldCount (ps : List IOParamKind) :
    ioNativeArity ps + ioWorldParamCount ps = ioLogicalArity ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | value ty =>
      simp only [ioNativeArity, ioWorldParamCount, ioLogicalArity, eraseWorldParams] at ih ⊢
      simp only [List.filterMap_cons, List.filter_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte]
      omega
    | realWorld =>
      simp only [ioNativeArity, ioWorldParamCount, ioLogicalArity, eraseWorldParams] at ih ⊢
      simp only [List.filterMap_cons, List.filter_cons, List.length_cons, ↓reduceIte]
      omega

theorem rtIOMkWorld_sound (st : HeapState) :
    rtIOMkWorld [] st = .ok (ioWorldTokenVal, st) := rfl

theorem rtVoidMk_u64_sound (st : HeapState) (w : UInt64) :
    rtVoidMk [.u64 w] st = .ok (ioWorldTokenVal, st) := rfl

theorem rtVoidMk_objPtr_sound {st st' : HeapState} {objId : Nat}
    (hdec : st.decRefObj objId 1 = .ok st') :
    rtVoidMk [.objPtr objId] st = .ok (ioWorldTokenVal, st') := by
  simp [rtVoidMk, decRefVal, hdec]

/-- CC2 `___boxed` wrapper refinement: passing the trailing erased `RealWorld` token
    `ioWorldTokenVal` (`lean_box(0)`) to `mkIOBoxedWrapper nativeSem` executes `nativeSem`
    identically on the value arguments. -/
theorem mkIOBoxedWrapper_refines_native (nativeSem : FnSem) (valArgs : List Val) (st : HeapState) :
    mkIOBoxedWrapper nativeSem (valArgs ++ [ioWorldTokenVal]) st = nativeSem valArgs st := by
  simp [mkIOBoxedWrapper, List.reverse_append]

/-- CC2 `___boxed` wrapper refinement with `.unit` world token. -/
theorem mkIOBoxedWrapper_refines_native_unit (nativeSem : FnSem) (valArgs : List Val) (st : HeapState) :
    mkIOBoxedWrapper nativeSem (valArgs ++ [.unit]) st = nativeSem valArgs st := by
  simp [mkIOBoxedWrapper, List.reverse_append]

/-- `mkIOBoxedWrapper` fails closed when called without its trailing erased world token. -/
theorem mkIOBoxedWrapper_rejects_empty (nativeSem : FnSem) (st : HeapState) :
    ∃ msg, mkIOBoxedWrapper nativeSem [] st = .error (.typeError msg) :=
  ⟨_, rfl⟩

/-! ## 3. Side-condition-free `IOWorld` codec & `ioStrLitSym` round-trip -/

private theorem ioDecodeBytesWords_encode (bs : List UInt8) :
    ioDecodeBytesWords (ioEncodeBytesWords bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hlt : b.toUInt64 < 256 := by
      rw [UInt64.lt_iff_toNat_lt]
      simpa using b.toNat_lt
    simp only [ioEncodeBytesWords, List.map_cons, ioDecodeBytesWords, hlt, ↓reduceIte]
    unfold ioEncodeBytesWords at ih
    rw [ih]
    simp

private theorem ioDecodeStrWords_encode (s : String) :
    ioDecodeStrWords (ioEncodeStrWords s) = some s := by
  simp only [ioDecodeStrWords, ioEncodeStrWords, ioDecodeBytesWords_encode, Option.bind_some]
  have hba : ByteArray.mk s.toByteArray.data.toList.toArray = s.toByteArray := by
    cases h : s.toByteArray with
    | mk arr => simp
  rw [hba]
  simp [String.fromUTF8?, s.isValidUTF8]
  rfl

private theorem ioDecodeEventWords_encode (ev : IOEvent) :
    ioDecodeEventWords (ioEncodeEventWords ev) = some ev := by
  cases ev with
  | putStr ch s =>
    cases ch <;> simp [ioEncodeEventWords, ioDecodeEventWords, ioDecodeStrWords_encode,
      ioTagEvPutStdout, ioTagEvPutStderr]
  | getLine s =>
    simp [ioEncodeEventWords, ioDecodeEventWords, ioDecodeStrWords_encode,
      ioTagEvPutStdout, ioTagEvPutStderr, ioTagEvGetLine]
  | showError msg =>
    simp [ioEncodeEventWords, ioDecodeEventWords, ioDecodeStrWords_encode,
      ioTagEvPutStdout, ioTagEvPutStderr, ioTagEvGetLine, ioTagEvShowError]
  | endInit =>
    simp [ioEncodeEventWords, ioDecodeEventWords,
      ioTagEvPutStdout, ioTagEvPutStderr, ioTagEvGetLine, ioTagEvShowError, ioTagEvEndInit]

private theorem ioSplitByDelimAux_chunk (delim : UInt64) :
    ∀ (xs cur tail : List UInt64),
      (∀ w ∈ xs, w ≠ delim) →
      ioSplitByDelimAux delim cur (xs ++ delim :: tail) =
        (ioSplitByDelimAux delim [] tail).map ((cur.reverse ++ xs) :: ·)
  | [], cur, tail, _ => by
    simp [ioSplitByDelimAux]
  | w :: xs, cur, tail, hne => by
    have hw : (w == delim) = false := beq_false_of_ne (hne w (List.mem_cons_self ..))
    have hxs : ∀ u ∈ xs, u ≠ delim := fun u hu => hne u (List.mem_cons_of_mem _ hu)
    simp only [List.cons_append, ioSplitByDelimAux, hw, Bool.false_eq_true, ↓reduceIte]
    rw [ioSplitByDelimAux_chunk delim xs (w :: cur) tail hxs]
    simp [List.reverse_cons, List.append_assoc]

private theorem ioSplitByDelim_joinWithDelim (delim : UInt64) :
    ∀ (xss : List (List UInt64)),
      (∀ xs ∈ xss, ∀ w ∈ xs, w ≠ delim) →
      ioSplitByDelim delim (ioJoinWithDelim delim xss) = some xss
  | [], _ => rfl
  | xs :: rest, hne => by
    have hxs : ∀ w ∈ xs, w ≠ delim := hne xs (List.mem_cons_self ..)
    have hrest : ∀ ys ∈ rest, ∀ w ∈ ys, w ≠ delim := fun ys hy => hne ys (List.mem_cons_of_mem _ hy)
    unfold ioSplitByDelim ioJoinWithDelim
    rw [ioSplitByDelimAux_chunk delim xs [] (ioJoinWithDelim delim rest) hxs]
    have ih := ioSplitByDelim_joinWithDelim delim rest hrest
    unfold ioSplitByDelim at ih
    simp [ih]

private theorem ioEncodeStrWords_lt256 (s : String) :
    ∀ w ∈ ioEncodeStrWords s, w.toNat < 256 := by
  intro w hw
  simp only [ioEncodeStrWords, ioEncodeBytesWords, List.mem_map] at hw
  obtain ⟨b, _, rfl⟩ := hw
  simpa using b.toNat_lt

private theorem ioEncodeStrWords_ne_strDelim (s : String) :
    ∀ w ∈ ioEncodeStrWords s, w ≠ ioDelimStrEnd := by
  intro w hw heq
  have hlt := ioEncodeStrWords_lt256 s w hw
  subst heq
  simp [ioDelimStrEnd] at hlt

private theorem ioEncodeStrWords_ne_listDelim (s : String) :
    ∀ w ∈ ioEncodeStrWords s, w ≠ ioDelimListEnd := by
  intro w hw heq
  have hlt := ioEncodeStrWords_lt256 s w hw
  subst heq
  simp [ioDelimListEnd] at hlt

private theorem ioEncodeEventWords_ne_strDelim (ev : IOEvent) :
    ∀ w ∈ ioEncodeEventWords ev, w ≠ ioDelimStrEnd := by
  intro w hw
  cases ev with
  | putStr ch s =>
    cases ch <;> simp only [ioEncodeEventWords, List.mem_cons] at hw
    · rcases hw with rfl | hs
      · decide
      · exact ioEncodeStrWords_ne_strDelim s w hs
    · rcases hw with rfl | hs
      · decide
      · exact ioEncodeStrWords_ne_strDelim s w hs
  | getLine s =>
    simp only [ioEncodeEventWords, List.mem_cons] at hw
    rcases hw with rfl | hs
    · decide
    · exact ioEncodeStrWords_ne_strDelim s w hs
  | showError msg =>
    simp only [ioEncodeEventWords, List.mem_cons] at hw
    rcases hw with rfl | hs
    · decide
    · exact ioEncodeStrWords_ne_strDelim msg w hs
  | endInit =>
    simp only [ioEncodeEventWords, List.mem_singleton] at hw
    subst hw
    decide

private theorem ioEncodeEventWords_ne_listDelim (ev : IOEvent) :
    ∀ w ∈ ioEncodeEventWords ev, w ≠ ioDelimListEnd := by
  intro w hw
  cases ev with
  | putStr ch s =>
    cases ch <;> simp only [ioEncodeEventWords, List.mem_cons] at hw
    · rcases hw with rfl | hs
      · decide
      · exact ioEncodeStrWords_ne_listDelim s w hs
    · rcases hw with rfl | hs
      · decide
      · exact ioEncodeStrWords_ne_listDelim s w hs
  | getLine s =>
    simp only [ioEncodeEventWords, List.mem_cons] at hw
    rcases hw with rfl | hs
    · decide
    · exact ioEncodeStrWords_ne_listDelim s w hs
  | showError msg =>
    simp only [ioEncodeEventWords, List.mem_cons] at hw
    rcases hw with rfl | hs
    · decide
    · exact ioEncodeStrWords_ne_listDelim msg w hs
  | endInit =>
    simp only [ioEncodeEventWords, List.mem_singleton] at hw
    subst hw
    decide

private theorem ioJoinWithDelim_ne_other (d1 d2 : UInt64) (hd : d1 ≠ d2) :
    ∀ (xss : List (List UInt64)),
      (∀ xs ∈ xss, ∀ w ∈ xs, w ≠ d2) →
      ∀ w ∈ ioJoinWithDelim d1 xss, w ≠ d2
  | [], _, _, hw => by cases hw
  | xs :: rest, hne, w, hw => by
    simp only [ioJoinWithDelim, List.mem_append, List.mem_cons] at hw
    rcases hw with hxs | rfl | hrest
    · exact hne xs (List.mem_cons_self ..) w hxs
    · exact hd
    · exact ioJoinWithDelim_ne_other d1 d2 hd rest
        (fun ys hy => hne ys (List.mem_cons_of_mem _ hy)) w hrest

private theorem mapM_some_io {α : Type} : ∀ (l : List α), l.mapM (fun x => some x) = some l
  | [] => rfl
  | a :: rest => by simp [List.mapM_cons, mapM_some_io rest]

/-- Unconditional round-trip of the `IOWorld` serializer for every `IOWorld` (arbitrary Unicode
    strings, empty strings, arbitrary event traces). -/
theorem decodeIOWorldWords_encodeIOWorldWords (w : IOWorld) :
    decodeIOWorldWords (encodeIOWorldWords w) = some w := by
  have hd : ioDelimStrEnd ≠ ioDelimListEnd := by decide
  have hOut : ∀ u ∈ ioJoinWithDelim ioDelimStrEnd (w.stdout.map ioEncodeStrWords), u ≠ ioDelimListEnd :=
    ioJoinWithDelim_ne_other ioDelimStrEnd ioDelimListEnd hd _ (by
      intro xs hxs u hu
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hxs
      exact ioEncodeStrWords_ne_listDelim s u hu)
  have hErr : ∀ u ∈ ioJoinWithDelim ioDelimStrEnd (w.stderr.map ioEncodeStrWords), u ≠ ioDelimListEnd :=
    ioJoinWithDelim_ne_other ioDelimStrEnd ioDelimListEnd hd _ (by
      intro xs hxs u hu
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hxs
      exact ioEncodeStrWords_ne_listDelim s u hu)
  have hIn : ∀ u ∈ ioJoinWithDelim ioDelimStrEnd (w.stdin.map ioEncodeStrWords), u ≠ ioDelimListEnd :=
    ioJoinWithDelim_ne_other ioDelimStrEnd ioDelimListEnd hd _ (by
      intro xs hxs u hu
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hxs
      exact ioEncodeStrWords_ne_listDelim s u hu)
  have hTr : ∀ u ∈ ioJoinWithDelim ioDelimStrEnd (w.trace.map ioEncodeEventWords), u ≠ ioDelimListEnd :=
    ioJoinWithDelim_ne_other ioDelimStrEnd ioDelimListEnd hd _ (by
      intro xs hxs u hu
      obtain ⟨ev, _, rfl⟩ := List.mem_map.mp hxs
      exact ioEncodeEventWords_ne_listDelim ev u hu)
  have hInit : ∀ u ∈ [if w.initialized then (1 : UInt64) else 0], u ≠ ioDelimListEnd := by
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    cases w.initialized <;> decide
  have hOuter : ioSplitByDelim ioDelimListEnd (encodeIOWorldWords w) =
      some [ ioJoinWithDelim ioDelimStrEnd (w.stdout.map ioEncodeStrWords)
           , ioJoinWithDelim ioDelimStrEnd (w.stderr.map ioEncodeStrWords)
           , ioJoinWithDelim ioDelimStrEnd (w.stdin.map ioEncodeStrWords)
           , ioJoinWithDelim ioDelimStrEnd (w.trace.map ioEncodeEventWords)
           , [if w.initialized then 1 else 0] ] := by
    apply ioSplitByDelim_joinWithDelim
    intro xs hxs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
    rcases hxs with rfl | rfl | rfl | rfl | rfl
    · exact hOut
    · exact hErr
    · exact hIn
    · exact hTr
    · exact hInit
  have hSplitOut : ioSplitByDelim ioDelimStrEnd (ioJoinWithDelim ioDelimStrEnd (w.stdout.map ioEncodeStrWords)) =
      some (w.stdout.map ioEncodeStrWords) :=
    ioSplitByDelim_joinWithDelim _ _ (fun xs hxs => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hxs; exact ioEncodeStrWords_ne_strDelim s)
  have hSplitErr : ioSplitByDelim ioDelimStrEnd (ioJoinWithDelim ioDelimStrEnd (w.stderr.map ioEncodeStrWords)) =
      some (w.stderr.map ioEncodeStrWords) :=
    ioSplitByDelim_joinWithDelim _ _ (fun xs hxs => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hxs; exact ioEncodeStrWords_ne_strDelim s)
  have hSplitIn : ioSplitByDelim ioDelimStrEnd (ioJoinWithDelim ioDelimStrEnd (w.stdin.map ioEncodeStrWords)) =
      some (w.stdin.map ioEncodeStrWords) :=
    ioSplitByDelim_joinWithDelim _ _ (fun xs hxs => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hxs; exact ioEncodeStrWords_ne_strDelim s)
  have hSplitTr : ioSplitByDelim ioDelimStrEnd (ioJoinWithDelim ioDelimStrEnd (w.trace.map ioEncodeEventWords)) =
      some (w.trace.map ioEncodeEventWords) :=
    ioSplitByDelim_joinWithDelim _ _ (fun xs hxs => by
      obtain ⟨ev, _, rfl⟩ := List.mem_map.mp hxs; exact ioEncodeEventWords_ne_strDelim ev)
  unfold decodeIOWorldWords
  rw [hOuter]
  simp only [hSplitOut, hSplitErr, hSplitIn, hSplitTr, Option.bind_eq_bind, Option.bind_some,
    List.mapM_map, Function.comp_def, ioDecodeStrWords_encode, ioDecodeEventWords_encode,
    mapM_some_io]
  cases w with
  | mk out err inp tr init =>
    cases init <;> rfl

theorem readIOWorld_empty : readIOWorld HeapState.empty = .ok IOWorld.empty := rfl

theorem readIOWorld_writeIOWorld (st : HeapState) (w : IOWorld) :
    readIOWorld (writeIOWorld st w) = .ok w := by
  simp [readIOWorld, writeIOWorld, HeapState.findBuffer,
    decodeIOWorldWords_encodeIOWorldWords]

theorem readIOWorld_heapWithIOWorld (w : IOWorld) :
    readIOWorld (heapWithIOWorld w) = .ok w :=
  readIOWorld_writeIOWorld HeapState.empty w

theorem writeIOWorld_preserves_bounded {st : HeapState} (hb : HeapIdsBounded st) (w : IOWorld) :
    HeapIdsBounded (writeIOWorld st w) := hb

theorem writeIOWorld_preserves_acyclic {st : HeapState} (ha : HeapAcyclic st) (w : IOWorld) :
    HeapAcyclic (writeIOWorld st w) := ha

theorem writeIOWorld_preserves_closed {st : HeapState} (hc : HeapClosed st) (w : IOWorld) :
    HeapClosed (writeIOWorld st w) := hc

theorem writeIOWorld_preserves_heapExtends (st : HeapState) (w : IOWorld) :
    HeapExtends st (writeIOWorld st w) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h⟩

theorem writeIOWorld_preserves_readStr (st : HeapState) (w : IOWorld) (id : Nat) :
    (writeIOWorld st w).readStr id = st.readStr id := rfl

theorem allocHeapCtor_preserves_readIOWorld (st : HeapState) (tag : Nat) (os ss : List Val) :
    readIOWorld (st.allocHeapCtor tag os ss).2 = readIOWorld st := rfl

theorem allocStr_preserves_readIOWorld (st : HeapState) (s : String) :
    readIOWorld (st.allocStr s).2 = readIOWorld st := rfl

theorem allocIOHandle_preserves_readIOWorld (st : HeapState) (hid : Nat) :
    readIOWorld (allocIOHandle st hid).2 = readIOWorld st := rfl

theorem allocIOStream_preserves_readIOWorld (st : HeapState) (g p : Nat) :
    readIOWorld (allocIOStream st g p).2 = readIOWorld st := rfl

private theorem setObjRc_preserves_readIOWorld (st : HeapState) (objId rc : Nat) :
    readIOWorld (st.setObjRc objId rc) = readIOWorld st := by
  unfold HeapState.setObjRc
  split <;> rfl

private theorem incRefObj_preserves_readIOWorld {st st' : HeapState} {objId count : Nat}
    (h : st.incRefObj objId count = .ok st') :
    readIOWorld st' = readIOWorld st := by
  unfold HeapState.incRefObj at h
  dsimp only at h
  by_cases h0 : (st.getObjRefCount objId == 0) = true
  · simp [h0] at h
  · simp only [h0] at h
    by_cases hc0 : (count == 0) = true
    · simp only [hc0, ↓reduceIte] at h; cases h; rfl
    · simp only [hc0] at h; cases h; rfl

private theorem delObjShell_preserves_readIOWorld {st st' : HeapState} {objId : Nat}
    (h : st.delObjShell objId = .ok st') :
    readIOWorld st' = readIOWorld st := by
  unfold HeapState.delObjShell HeapState.mutateHeapObjExclusive at h
  simp only [Except.bind, bind, pure, Except.pure] at h
  cases hl : st.liveHeapObj objId with
  | error e => rw [hl] at h; cases h
  | ok o =>
    rw [hl] at h
    split at h
    · cases h
    · cases h; rfl

private theorem ioParseHexNibble?_encode (n : Nat) (hn : n < 16) :
    ioParseHexNibble? (ioHexNibbleChar n) = some n := by
  match n with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7
  | 8  | 9  | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

private theorem ioDecodeHexBytes?_encode (bs : List UInt8) :
    ioDecodeHexBytes? (ioEncodeHexBytes bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hhi : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
    have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hrec : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
      have hdiv : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
      rw [hdiv]
      exact UInt8.ofNat_toNat
    simp [ioEncodeHexBytes, ioDecodeHexBytes?, ioParseHexNibble?_encode _ hhi,
      ioParseHexNibble?_encode _ hlo, ih, hrec]

private theorem stripPrefixChars_append_io (pre rest : List Char) :
    stripPrefixChars pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons c cs ih => simp [stripPrefixChars, ih]

/-- Unconditional round-trip of `ioStrLitSym` for every UTF-8 `String`. -/
theorem decodeIOStrLitSym?_encode (s : String) :
    decodeIOStrLitSym? (ioStrLitSym s) = some s := by
  unfold decodeIOStrLitSym? ioStrLitSym
  rw [String.toList_append, stripPrefixChars_append_io]
  dsimp only
  rw [String.toList_ofList, ioDecodeHexBytes?_encode]
  simp only [Option.bind_some]
  have hba : ByteArray.mk s.toByteArray.data.toList.toArray = s.toByteArray := by
    cases h : s.toByteArray with
    | mk arr => simp
  rw [hba]
  simp [String.fromUTF8?, s.isValidUTF8]
  rfl

private theorem ioRuntimeTable_strLitSym_none (s : String) :
    ioRuntimeTable (ioStrLitSym s) = none := by
  cases h : ioRuntimeTable (ioStrLitSym s) with
  | none => rfl
  | some e =>
    obtain ⟨r, -, hrsym⟩ := ioRuntimeTable_closed h
    have hdec := decodeIOStrLitSym?_encode s
    rw [← hrsym] at hdec
    have hnone : ∀ r ∈ IORtSym.all, decodeIOStrLitSym? r.sym = none := by decide
    rw [hnone r (ioRtSym_mem_all r)] at hdec
    cases hdec

theorem ioRuntimeTableFull_strLitSym (s : String) :
    ∃ entry,
      ioRuntimeTableFull (ioStrLitSym s) = some entry ∧
      entry.sem [] = fun st => .ok (strLitSem s st) := by
  unfold ioRuntimeTableFull
  rw [ioRuntimeTable_strLitSym_none s]
  refine ⟨{ sym := ioStrLitSym s
            shim := ioStrLitSym s
            sig := ⟨[], .owned⟩
            sem := fun args st =>
              match args with
              | [] => .ok (strLitSem s st)
              | _ => .error (.typeError s!"{ioStrLitSym s} expects 0 arguments") }, ?_, rfl⟩
  simp only [Option.orElse_eq_orElse, ioStrLitEntry?, decodeIOStrLitSym?_encode]
  rfl

/-! ## 4. Monotonicity & RC-framing infrastructure (`HeapLiveExtends`, `OwnedWithFrame`, `decRefObj`) -/

theorem readStr_mono_live {st st' : HeapState} (hext : HeapLiveExtends st st') {id : Nat} {s : String}
    (h : st.readStr id = .ok s) : st'.readStr id = .ok s := by
  unfold HeapState.readStr at h ⊢
  split at h
  · cases h
  · next hrc =>
    have hrcLe : st.getObjRefCount id ≤ st'.getObjRefCount id := hext.2.1 id
    have hrcNe : st'.getObjRefCount id ≠ 0 := by omega
    cases hfind : st.findHeapObj id with
    | none => rw [hfind] at h; cases h
    | some o =>
      rw [hfind] at h
      have hlive : st.liveHeapObj id = .ok o := by
        unfold HeapState.liveHeapObj
        have hbeq : (st.getObjRefCount id == 0) = false := beq_false_of_ne hrc
        simp [hbeq, hfind]
      have hlive' : st'.liveHeapObj id = .ok o := hext.2.2 id o hlive
      unfold HeapState.liveHeapObj at hlive'
      have hbeq' : (st'.getObjRefCount id == 0) = false := beq_false_of_ne hrcNe
      simp only [hbeq', Bool.false_eq_true, ↓reduceIte] at hlive'
      cases hfind' : st'.findHeapObj id with
      | none => rw [hfind'] at hlive'; cases hlive'
      | some o' =>
        rw [hfind'] at hlive'
        cases hlive'
        simp [hrcNe, h]

theorem readStr_mono {st st' : HeapState} (hext : HeapExtends st st') {id : Nat} {s : String}
    (h : st.readStr id = .ok s) : st'.readStr id = .ok s :=
  readStr_mono_live (heapExtends_imp_heapLiveExtends hext) h

theorem valRepresentsBoxedUInt64_mono {st st' : HeapState} (hext : HeapLiveExtends st st')
    {v : Val} {w : UInt64} (h : ValRepresentsBoxedUInt64 st v w) :
    ValRepresentsBoxedUInt64 st' v w := by
  obtain ⟨objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  exact ⟨objId, o, rfl, hext.2.2 objId o hlive, htag, hof, hsf⟩

theorem valRepresentsIOResultOk_mono {st st' : HeapState} (hext : HeapLiveExtends st st')
    {v val : Val} (h : ValRepresentsIOResultOk st v val) :
    ValRepresentsIOResultOk st' v val := by
  obtain ⟨hwf, objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  exact ⟨hwf, objId, o, rfl, hext.2.2 objId o hlive, htag, hof, hsf⟩

theorem valRepresentsIOResultError_mono {st st' : HeapState} (hext : HeapLiveExtends st st')
    {v err : Val} (h : ValRepresentsIOResultError st v err) :
    ValRepresentsIOResultError st' v err := by
  obtain ⟨hwf, objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  exact ⟨hwf, objId, o, rfl, hext.2.2 objId o hlive, htag, hof, hsf⟩

theorem valRepresentsIOUserError_mono {st st' : HeapState} (hext : HeapLiveExtends st st')
    {v : Val} {msg : String} (h : ValRepresentsIOUserError st v msg) :
    ValRepresentsIOUserError st' v msg := by
  obtain ⟨objId, o, strId, rfl, hlive, htag, hof, hsf, hstr⟩ := h
  exact ⟨objId, o, strId, rfl, hext.2.2 objId o hlive, htag, hof, hsf, readStr_mono_live hext hstr⟩

theorem decodeBoxedUInt64_of_represents {st : HeapState} {v : Val} {w : UInt64}
    (h : ValRepresentsBoxedUInt64 st v w) :
    decodeBoxedUInt64 st v = .ok w := by
  obtain ⟨objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  simp [decodeBoxedUInt64, hlive, htag, hof, hsf]

theorem decodeIOResult_of_ok {st : HeapState} {v val : Val}
    (h : ValRepresentsIOResultOk st v val) :
    ∃ objId, v = .objPtr objId ∧ decodeIOResult st v = .ok (.ok objId val) := by
  obtain ⟨hwf, objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  refine ⟨objId, rfl, ?_⟩
  simp [decodeIOResult, hlive, hsf, hof, hwf, htag]

theorem decodeIOResult_of_error {st : HeapState} {v err : Val}
    (h : ValRepresentsIOResultError st v err) :
    ∃ objId, v = .objPtr objId ∧ decodeIOResult st v = .ok (.error objId err) := by
  obtain ⟨hwf, objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  refine ⟨objId, rfl, ?_⟩
  simp [decodeIOResult, hlive, hsf, hof, hwf, htag, ioResultErrorTag, ioResultOkTag]

theorem decodeIOUserError_of_represents {st : HeapState} {v : Val} {msg : String}
    (h : ValRepresentsIOUserError st v msg) :
    decodeIOUserError st v = .ok msg := by
  obtain ⟨objId, o, strId, rfl, hlive, htag, hof, hsf, hstr⟩ := h
  simp [decodeIOUserError, hlive, htag, hsf, hof, hstr]

theorem decodeIOHandle_of_represents {st : HeapState} {v : Val} {hid : Nat}
    (h : ValRepresentsIOHandle st v hid) :
    decodeIOHandle st v = .ok hid := by
  obtain ⟨hlt, objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  have hmod : hid.toUInt64.toNat = hid := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hlt]
  simp [decodeIOHandle, hlive, htag, hof, hsf, hmod]

/-! ### Private `setObjRc` / `freshInternalRefs` / `decRefObj` RC-framing lemmas -/

private theorem find?_filter_ne_ref_io {refs : List (Bool × Nat × Nat)} {targetId id : Nat}
    (hne : id ≠ targetId) :
    (refs.filter (fun (isObj, x, _) => !isObj || x != targetId)).find?
      (fun (isObj, x, _) => isObj && x == id) =
    refs.find? (fun (isObj, x, _) => isObj && x == id) := by
  induction refs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨isObj, x, rc⟩
    by_cases hp : (!isObj || x != targetId) = true
    · simp only [List.filter, hp, List.find?]
      cases isObj && x == id
      · exact ih
      · rfl
    · have his : isObj = true := by cases isObj <;> simp at hp ⊢
      subst his
      have hx : x = targetId := by simp at hp; exact hp
      have hne' : (x == id) = false := beq_false_of_ne (by omega)
      simp only [List.filter, hp, List.find?, Bool.true_and, hne']
      exact ih

private theorem find?_filter_ne_obj_io {objs : List HeapObj} {targetId id : Nat}
    (hne : id ≠ targetId) :
    (objs.filter (fun o => o.id != targetId)).find? (fun o => o.id == id) =
    objs.find? (fun o => o.id == id) := by
  induction objs with
  | nil => rfl
  | cons o tl ih =>
    by_cases hp : (o.id != targetId) = true
    · simp only [List.filter, hp, List.find?]
      cases o.id == id
      · exact ih
      · rfl
    · have hoid : o.id = targetId := by simp at hp; exact hp
      have hne' : (o.id == id) = false := beq_false_of_ne (by omega)
      simp only [List.filter, hp, List.find?, hne']
      exact ih

private theorem findHeapObj_of_live_io {st : HeapState} {id : Nat} {o : HeapObj}
    (hlive : st.liveHeapObj id = .ok o) : st.findHeapObj id = some o := by
  unfold HeapState.liveHeapObj at hlive
  split at hlive
  · cases hlive
  · cases hf : st.findHeapObj id with
    | none => rw [hf] at hlive; cases hlive
    | some o' => rw [hf] at hlive; cases hlive; rfl

private theorem list_map_sum_eq_io {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons,
      h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_map_sum_add_io {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_map_sum_update_one_io {α : Type} {xs : List α} {a : α} {f g : α → Nat}
    (hnodup : xs.Nodup) (hmem : a ∈ xs) (hother : ∀ x ∈ xs, x ≠ a → f x = g x) :
    (xs.map f).sum + g a = (xs.map g).sum + f a := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    have hnd := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · have htlEq : (tl.map f).sum = (tl.map g).sum :=
        list_map_sum_eq_io fun x hx =>
          hother x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx))
      simp only [List.map_cons, List.sum_cons, htlEq]
      omega
    · have hne : hd ≠ a := fun h => hnd.1 (h ▸ htl)
      have hhd := hother hd (List.mem_cons_self ..) hne
      have hrec := ih hnd.2 htl (fun x hx => hother x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, hhd]
      omega

private theorem list_map_sum_le_of_mem_io {α : Type} {xs : List α} {f : α → Nat} {a : α}
    (hmem : a ∈ xs) : f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.map_cons, List.sum_cons]; omega
    · have := ih htl; simp only [List.map_cons, List.sum_cons]; omega

private theorem nodup_length_le_of_subset_io {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_of_subset_io hnd'.2 hsub'
    have her : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem mem_refCounts_of_rc_ne_zero_io {st : HeapState} {id : Nat}
    (hne : st.getObjRefCount id ≠ 0) :
    id ∈ st.refCounts.map (fun (_, x, _) => x) := by
  unfold HeapState.getObjRefCount at hne
  cases hf : st.refCounts.find? (fun (isObj, x, _) => isObj && x == id) with
  | none => rw [hf] at hne; exact absurd rfl hne
  | some entry =>
    rcases entry with ⟨isObj, x, rc⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨rfl, rfl⟩
    exact List.mem_map.mpr ⟨(true, x, rc), hmem, rfl⟩

private theorem mem_heapObjs_of_live_io {st : HeapState} {id : Nat} {o : HeapObj}
    (hlive : st.liveHeapObj id = .ok o) :
    id ∈ st.heapObjs.map (·.id) := by
  have hmem := liveHeapObj_mem_heapObjs hlive
  exact List.mem_map.mpr ⟨o, hmem.1, hmem.2⟩

private theorem releaseFuelBound_ge_of_live_ids_io {st : HeapState} {ids : List Nat}
    (hnd : ids.Nodup) (hlive : ∀ id ∈ ids, ∃ o, st.liveHeapObj id = .ok o) :
    1 + 2 * ids.length ≤ st.releaseFuelBound := by
  have hsubR : ∀ id ∈ ids, id ∈ st.refCounts.map (fun (_, x, _) => x) := by
    intro id hid
    obtain ⟨o, ho⟩ := hlive id hid
    exact mem_refCounts_of_rc_ne_zero_io (liveHeapObj_rc_ne_zero_cl ho)
  have hsubO : ∀ id ∈ ids, id ∈ st.heapObjs.map (·.id) := by
    intro id hid
    obtain ⟨o, ho⟩ := hlive id hid
    exact mem_heapObjs_of_live_io ho
  have hlenR : ids.length ≤ st.refCounts.length := by
    have := nodup_length_le_of_subset_io hnd hsubR
    simpa using this
  have hlenO : ids.length ≤ st.heapObjs.length := by
    have := nodup_length_le_of_subset_io hnd hsubO
    simpa using this
  unfold HeapState.releaseFuelBound
  omega

private theorem getObjRefCount_le_nextId_io {st : HeapState} (hb : HeapIdsBounded st) {id : Nat}
    (hne : st.getObjRefCount id ≠ 0) : id ≤ st.nextId := by
  unfold HeapState.getObjRefCount at hne
  cases hf : st.refCounts.find? (fun (isObj, x, _) => isObj && x == id) with
  | none => rw [hf] at hne; exact absurd rfl hne
  | some entry =>
    rcases entry with ⟨isObj, x, rc⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨rfl, rfl⟩
    exact hb.1 true x rc hmem rfl

private theorem getObjRefCount_zero_of_gt_nextId_io {st : HeapState} (hb : HeapIdsBounded st)
    {id : Nat} (hgt : st.nextId < id) : st.getObjRefCount id = 0 := by
  cases h : st.getObjRefCount id with
  | zero => rfl
  | succ k =>
    have := getObjRefCount_le_nextId_io hb (id := id) (by omega)
    omega

private theorem setObjRc_self_io (st : HeapState) (objId rc : Nat) :
    (st.setObjRc objId rc).getObjRefCount objId = rc := by
  unfold HeapState.setObjRc HeapState.getObjRefCount
  by_cases h0 : rc == 0
  · have hrc0 : rc = 0 := of_decide_eq_true h0
    subst hrc0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hnone : (st.refCounts.filter (fun (isObj, id, _) => !isObj || id != objId)).find?
        (fun (isObj, id, _) => isObj && id == objId) = none := by
      rw [List.find?_eq_none]
      intro ⟨isObj, id, r⟩ hmem
      have hp := (List.mem_filter.mp hmem).2
      cases isObj with
      | false => simp
      | true => simp only [Bool.not_true, Bool.false_or, bne_iff_ne] at hp; simp [hp]
    rw [hnone]
  · simp [h0]

private theorem setObjRc_other_io (st : HeapState) (objId rc id : Nat) (hne : id ≠ objId) :
    (st.setObjRc objId rc).getObjRefCount id = st.getObjRefCount id := by
  unfold HeapState.setObjRc HeapState.getObjRefCount
  by_cases h0 : rc == 0
  · simp only [h0, ↓reduceIte]
    rw [find?_filter_ne_ref_io hne]
  · have hbeq : (objId == id) = false := beq_false_of_ne (Ne.symm hne)
    simp only [h0, Bool.false_eq_true, ↓reduceIte, List.find?, Bool.true_and, hbeq]
    rw [find?_filter_ne_ref_io hne]

private theorem setObjRc_findHeapObj_other_io (st : HeapState) (objId rc id : Nat) (hne : id ≠ objId) :
    (st.setObjRc objId rc).findHeapObj id = st.findHeapObj id := by
  unfold HeapState.setObjRc HeapState.findHeapObj
  by_cases h0 : rc == 0
  · simp only [h0, ↓reduceIte]
    exact find?_filter_ne_obj_io hne
  · simp [h0]

private theorem setObjRc_findHeapObj_pos_io (st : HeapState) (objId rc id : Nat) (hpos : rc ≠ 0) :
    (st.setObjRc objId rc).findHeapObj id = st.findHeapObj id := by
  unfold HeapState.setObjRc
  have h0 : (rc == 0) = false := beq_false_of_ne hpos
  simp [h0, HeapState.findHeapObj]

private theorem setObjRc_nextId_io (st : HeapState) (objId rc : Nat) :
    (st.setObjRc objId rc).nextId = st.nextId := by
  unfold HeapState.setObjRc
  split <;> rfl

private theorem setObjRc_preserves_bounded_io {st : HeapState} (hb : HeapIdsBounded st)
    {objId rc : Nat} (hle : objId ≤ st.nextId) :
    HeapIdsBounded (st.setObjRc objId rc) := by
  unfold HeapState.setObjRc
  by_cases h0 : rc == 0
  · simp only [h0, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro isObj id r hmem his
      exact hb.1 isObj id r (List.mem_filter.mp hmem).1 his
    · intro o hmem
      exact hb.2 o (List.mem_filter.mp hmem).1
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hb.2⟩
    intro isObj id r hmem his
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd; exact hle
    · exact hb.1 isObj id r (List.mem_filter.mp htl).1 his

private theorem setObjRc_preserves_acyclic_io {st : HeapState} (ha : HeapAcyclic st)
    (objId rc : Nat) :
    HeapAcyclic (st.setObjRc objId rc) := by
  unfold HeapState.setObjRc
  by_cases h0 : rc == 0
  · simp only [h0, ↓reduceIte]
    intro o hmem id hid
    exact ha o (List.mem_filter.mp hmem).1 id hid
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact ha

private theorem setObjRc_liveHeapObj_other_io {st : HeapState} {objId rc id : Nat} {o : HeapObj}
    (hne : id ≠ objId) (hlive : st.liveHeapObj id = .ok o) :
    (st.setObjRc objId rc).liveHeapObj id = .ok o := by
  unfold HeapState.liveHeapObj at hlive ⊢
  rw [setObjRc_other_io st objId rc id hne, setObjRc_findHeapObj_other_io st objId rc id hne]
  exact hlive

private theorem setObjRc_liveHeapObj_pos_io {st : HeapState} {objId rc id : Nat} {o : HeapObj}
    (hpos : rc ≠ 0) (hlive : st.liveHeapObj id = .ok o) :
    (st.setObjRc objId rc).liveHeapObj id = .ok o := by
  by_cases heq : id = objId
  · subst heq
    have hf := findHeapObj_of_live_io hlive
    unfold HeapState.liveHeapObj
    rw [setObjRc_self_io, setObjRc_findHeapObj_pos_io st id rc id hpos, hf]
    simp [beq_false_of_ne hpos]
  · exact setObjRc_liveHeapObj_other_io heq hlive

private theorem setObjRc_zero_freshInternalRefs_io {st0 st : HeapState} {objId : Nat} {o : HeapObj}
    (hb : HeapIdsBounded st) (hlive : st.liveHeapObj objId = .ok o)
    (hrc0 : st0.getObjRefCount objId = 0) (hrcPos : st.getObjRefCount objId ≠ 0) (childId : Nat) :
    freshInternalRefs st0 st childId =
      freshInternalRefs st0 (st.setObjRc objId 0) childId + objPtrCount childId o.objFields := by
  have hfind := findHeapObj_of_live_io hlive
  have hle : objId ≤ st.nextId := liveHeapObj_id_le_nextId hb hlive
  have hmem : objId ∈ List.range (st.nextId + 1) := List.mem_range.mpr (by omega)
  have hother : ∀ p, p ∈ List.range (st.nextId + 1) → p ≠ objId →
      freshEdgeCount st0 st p childId = freshEdgeCount st0 (st.setObjRc objId 0) p childId := by
    intro p _ hne
    unfold freshEdgeCount
    rw [setObjRc_other_io st objId 0 p hne, setObjRc_findHeapObj_other_io st objId 0 p hne]
  have hupd := list_map_sum_update_one_io (List.nodup_range (n := st.nextId + 1)) hmem hother
  have hfe1 : freshEdgeCount st0 st objId childId = objPtrCount childId o.objFields := by
    simp [freshEdgeCount, hrc0, hrcPos, hfind]
  have hfe2 : freshEdgeCount st0 (st.setObjRc objId 0) objId childId = 0 := by
    simp [freshEdgeCount, setObjRc_self_io]
  unfold freshInternalRefs
  rw [setObjRc_nextId_io]
  omega

private theorem setObjRc_pos_freshInternalRefs_io {st0 st : HeapState} {objId rc : Nat}
    (hrcPos : st.getObjRefCount objId ≠ 0) (hpos : rc ≠ 0) (childId : Nat) :
    freshInternalRefs st0 (st.setObjRc objId rc) childId = freshInternalRefs st0 st childId := by
  unfold freshInternalRefs
  rw [setObjRc_nextId_io]
  apply list_map_sum_eq_io
  intro p _
  unfold freshEdgeCount
  by_cases heq : p = objId
  · subst heq
    rw [setObjRc_self_io, setObjRc_findHeapObj_pos_io st p rc p hpos]
    simp [hrcPos, hpos]
  · rw [setObjRc_other_io st objId rc p heq, setObjRc_findHeapObj_other_io st objId rc p heq]

private theorem setObjRc_zero_preserves_closed_io {st0 st : HeapState} {objId : Nat}
    (hb : HeapIdsBounded st) (hc0 : HeapClosed st0) (hc : HeapClosed st)
    (hext0 : HeapLiveExtends st0 st)
    (hrc0 : st0.getObjRefCount objId = 0)
    (hnoFresh : freshInternalRefs st0 st objId = 0) :
    HeapClosed (st.setObjRc objId 0) := by
  intro id hne
  have hneObj : id ≠ objId := by
    intro h; subst h; rw [setObjRc_self_io] at hne; exact hne rfl
  rw [setObjRc_other_io st objId 0 id hneObj] at hne
  obtain ⟨o, ho, hchildren⟩ := hc id hne
  refine ⟨o, setObjRc_liveHeapObj_other_io hneObj ho, ?_⟩
  intro cid hcid
  have hneCid : cid ≠ objId := by
    intro heq; subst heq
    by_cases hid0 : st0.getObjRefCount id = 0
    · have hle : id ≤ st.nextId := liveHeapObj_id_le_nextId hb ho
      have hmem : id ∈ List.range (st.nextId + 1) := List.mem_range.mpr (by omega)
      have hfe : freshEdgeCount st0 st id cid = objPtrCount cid o.objFields := by
        simp [freshEdgeCount, hid0, hne, findHeapObj_of_live_io ho]
      have hpos : 0 < objPtrCount cid o.objFields := by
        clear hnoFresh hfe
        generalize o.objFields = fs at hcid ⊢
        induction fs with
        | nil => cases hcid
        | cons v vs ih =>
          rcases List.mem_cons.mp hcid with rfl | htl
          · simp [objPtrCount]; omega
          · have := ih htl
            cases v <;> simp [objPtrCount] <;> omega
      have hleSum := list_map_sum_le_of_mem_io (f := fun p => freshEdgeCount st0 st p cid) hmem
      unfold freshInternalRefs at hnoFresh
      omega
    · obtain ⟨o0, ho0, hch0⟩ := hc0 id hid0
      have ho0Eq : st.liveHeapObj id = .ok o0 := hext0.2.2 id o0 ho0
      rw [ho] at ho0Eq; cases ho0Eq
      exact hch0 cid hcid hrc0
  rw [setObjRc_other_io st objId 0 cid hneCid]
  exact hchildren cid hcid

private theorem setObjRc_pos_preserves_closed_io {st : HeapState} (hc : HeapClosed st)
    {objId rc : Nat} (hpos : rc ≠ 0) (hwas : st.getObjRefCount objId ≠ 0) :
    HeapClosed (st.setObjRc objId rc) := by
  intro id hne
  have hneSt : st.getObjRefCount id ≠ 0 := by
    by_cases heq : id = objId
    · subst heq; exact hwas
    · rw [setObjRc_other_io st objId rc id heq] at hne; exact hne
  obtain ⟨o, ho, hch⟩ := hc id hneSt
  refine ⟨o, setObjRc_liveHeapObj_pos_io hpos ho, ?_⟩
  intro cid hcid
  by_cases heq : cid = objId
  · subst heq; rw [setObjRc_self_io]; exact hpos
  · rw [setObjRc_other_io st objId rc cid heq]; exact hch cid hcid

private theorem freshInternalRefs_eq_of_same_io {st0 st1 st2 : HeapState}
    (hnid : st1.nextId = st2.nextId)
    (hrc : ∀ id, st1.getObjRefCount id = st2.getObjRefCount id)
    (hfind : ∀ id, st1.findHeapObj id = st2.findHeapObj id)
    (childId : Nat) :
    freshInternalRefs st0 st1 childId = freshInternalRefs st0 st2 childId := by
  unfold freshInternalRefs
  rw [hnid]
  apply list_map_sum_eq_io
  intro p _
  unfold freshEdgeCount
  rw [hrc p, hfind p]

private theorem freshInternalRefs_self_io (st : HeapState) (childId : Nat) :
    freshInternalRefs st st childId = 0 := by
  unfold freshInternalRefs
  have hzero : ∀ p ∈ List.range (st.nextId + 1), freshEdgeCount st st p childId = 0 := by
    intro p _
    unfold freshEdgeCount
    cases h : st.getObjRefCount p with
    | zero => simp
    | succ k => simp
  have hsum := list_map_sum_eq_io hzero
  rw [hsum]
  induction (List.range (st.nextId + 1)) with
  | nil => rfl
  | cons _ tl ih => simp [ih]

private theorem freshInternalRefs_allocHeapCtor_io {st0 st : HeapState}
    (hb0 : HeapIdsBounded st0) (hb : HeapIdsBounded st) (hext0 : HeapLiveExtends st0 st)
    (tag : Nat) (os ss : List Val) (childId : Nat) :
    freshInternalRefs st0 (st.allocHeapCtor tag os ss).2 childId =
      freshInternalRefs st0 st childId + objPtrCount childId os := by
  let st' := (st.allocHeapCtor tag os ss).2
  change freshInternalRefs st0 st' childId = _
  unfold freshInternalRefs
  have hnid : st'.nextId = st.nextId + 1 := rfl
  rw [hnid, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hpref :
      ((List.range (st.nextId + 1)).map (fun p => freshEdgeCount st0 st' p childId)).sum =
      ((List.range (st.nextId + 1)).map (fun p => freshEdgeCount st0 st p childId)).sum := by
    apply list_map_sum_eq_io
    intro p hp
    have hlt := List.mem_range.mp hp
    have hne : p ≠ st.nextId + 1 := by omega
    unfold freshEdgeCount
    have hrcP : st'.getObjRefCount p = st.getObjRefCount p := by
      unfold st' HeapState.allocHeapCtor HeapState.getObjRefCount
      dsimp only
      have hbeq : (st.nextId + 1 == p) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.find?, Bool.true_and, hbeq]
      exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0)
        (find?_filter_ne_ref_io hne)
    have hfindP : st'.findHeapObj p = st.findHeapObj p := by
      unfold st' HeapState.allocHeapCtor HeapState.findHeapObj
      dsimp only
      have hbeq : (st.nextId + 1 == p) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.find?, hbeq]
      exact find?_filter_ne_obj_io hne
    rw [hrcP, hfindP]
  have hrc0 : st0.getObjRefCount (st.nextId + 1) = 0 :=
    getObjRefCount_zero_of_gt_nextId_io hb0 (by have := hext0.1; omega)
  have hrc' : st'.getObjRefCount (st.nextId + 1) = 1 :=
    (allocHeapCtor_live_cl hb tag os ss).2
  have hfind' : st'.findHeapObj (st.nextId + 1) =
      some { id := st.nextId + 1, tag, objFields := os, scalarFields := ss } :=
    findHeapObj_of_live_io (allocHeapCtor_live_cl hb tag os ss).1
  have hlast : freshEdgeCount st0 st' (st.nextId + 1) childId = objPtrCount childId os := by
    simp [freshEdgeCount, hrc0, hrc', hfind']
  rw [hpref, hlast]

private theorem freshInternalRefs_trans_io {st0 st1 st2 : HeapState}
    (hb0 : HeapIdsBounded st0) (hb1 : HeapIdsBounded st1) (hc1 : HeapClosed st1)
    (hext01 : HeapLiveExtends st0 st1) (hext12 : HeapLiveExtends st1 st2) (childId : Nat) :
    freshInternalRefs st0 st2 childId =
      freshInternalRefs st0 st1 childId + freshInternalRefs st1 st2 childId := by
  have hsplit : List.range (st2.nextId + 1) =
      List.range (st1.nextId + 1) ++
      (List.range (st2.nextId - st1.nextId)).map (· + (st1.nextId + 1)) := by
    have hle : st1.nextId + 1 ≤ st2.nextId + 1 := by have := hext12.1; omega
    have hlen : st2.nextId + 1 = (st1.nextId + 1) + (st2.nextId - st1.nextId) := by omega
    have hadd : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
      intro a b
      induction b with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
            List.append_assoc, Nat.add_comm k a]
    rw [hlen, hadd]
  have hpoint : ∀ p,
      freshEdgeCount st0 st2 p childId =
        freshEdgeCount st0 st1 p childId + freshEdgeCount st1 st2 p childId := by
    intro p
    unfold freshEdgeCount
    by_cases h0 : st0.getObjRefCount p = 0
    · by_cases h1 : st1.getObjRefCount p = 0
      · simp [h0, h1]
      · have h2pos : st2.getObjRefCount p ≠ 0 := by have := hext12.2.1 p; omega
        obtain ⟨o, hlive1, _⟩ := hc1 p h1
        have hlive2 := hext12.2.2 p o hlive1
        simp [h0, h1, h2pos, findHeapObj_of_live_io hlive1, findHeapObj_of_live_io hlive2]
    · have h1pos : st1.getObjRefCount p ≠ 0 := by have := hext01.2.1 p; omega
      have h2pos : st2.getObjRefCount p ≠ 0 := by have := hext12.2.1 p; omega
      simp [h0, h1pos, h2pos]
  have htail : ∀ p ∈ (List.range (st2.nextId - st1.nextId)).map (· + (st1.nextId + 1)),
      freshEdgeCount st0 st2 p childId = freshEdgeCount st1 st2 p childId := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    have hgt1 : st1.nextId < k + (st1.nextId + 1) := by omega
    have hgt0 : st0.nextId < k + (st1.nextId + 1) := by have := hext01.1; omega
    have h0 := getObjRefCount_zero_of_gt_nextId_io hb0 hgt0
    have h1 := getObjRefCount_zero_of_gt_nextId_io hb1 hgt1
    simp [freshEdgeCount, h0, h1]
  unfold freshInternalRefs
  rw [hsplit, List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hleft :
      ((List.range (st1.nextId + 1)).map (fun p => freshEdgeCount st0 st2 p childId)).sum =
      ((List.range (st1.nextId + 1)).map (fun p => freshEdgeCount st0 st1 p childId)).sum +
      ((List.range (st1.nextId + 1)).map (fun p => freshEdgeCount st1 st2 p childId)).sum := by
    rw [← list_map_sum_add_io]
    exact list_map_sum_eq_io fun p _ => hpoint p
  have hright :
      (((List.range (st2.nextId - st1.nextId)).map (· + (st1.nextId + 1))).map
          (fun p => freshEdgeCount st0 st2 p childId)).sum =
      (((List.range (st2.nextId - st1.nextId)).map (· + (st1.nextId + 1))).map
          (fun p => freshEdgeCount st1 st2 p childId)).sum :=
    list_map_sum_eq_io htail
  omega

private theorem ownedWithFrame_compose_io {st0 st1 st2 : HeapState} {v1 v2 : Val}
    (hb0 : HeapIdsBounded st0) (hb1 : HeapIdsBounded st1) (hc1 : HeapClosed st1)
    (hext01 : HeapLiveExtends st0 st1) (hext12 : HeapLiveExtends st1 st2)
    (hown01 : OwnedWithFrame st0 st1 (fun _ => 0) [v1])
    (hown12 : OwnedWithFrame st1 st2 (fun _ => 0) [v2]) :
    OwnedWithFrame st0 st2 (fun _ => 0) [v1, v2] := by
  intro id
  have h1 := hown01 id
  have h2 := hown12 id
  have htr := freshInternalRefs_trans_io hb0 hb1 hc1 hext01 hext12 id
  have hcnt : objPtrCount id [v1, v2] = objPtrCount id [v1] + objPtrCount id [v2] := by
    cases v1 <;> cases v2 <;> simp [objPtrCount] <;> omega
  omega

private theorem ownedWithFrame_allocHeapCtor_fresh_io {st : HeapState} (hb : HeapIdsBounded st)
    (tag : Nat) (os ss : List Val) (hnoPtr : ∀ id, objPtrCount id os = 0) :
    OwnedWithFrame st (st.allocHeapCtor tag os ss).2 (fun _ => 0)
      [.objPtr (st.allocHeapCtor tag os ss).1] := by
  intro id
  have hfir := freshInternalRefs_allocHeapCtor_io hb hb (heapLiveExtends_refl st) tag os ss id
  rw [freshInternalRefs_self_io, hnoPtr id] at hfir
  by_cases heq : id = st.nextId + 1
  · subst heq
    have h0 : st.getObjRefCount (st.nextId + 1) = 0 :=
      getObjRefCount_zero_of_gt_nextId_io hb (by omega)
    have h1 : (st.allocHeapCtor tag os ss).2.getObjRefCount (st.nextId + 1) = 1 :=
      (allocHeapCtor_live_cl hb tag os ss).2
    have hid : (st.allocHeapCtor tag os ss).1 = st.nextId + 1 := rfl
    simp [hfir, h0, h1, hid, objPtrCount]
  · have hid : (st.allocHeapCtor tag os ss).1 = st.nextId + 1 := rfl
    have hrc : (st.allocHeapCtor tag os ss).2.getObjRefCount id = st.getObjRefCount id := by
      unfold HeapState.allocHeapCtor HeapState.getObjRefCount
      dsimp only
      have hbeq : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm heq)
      simp only [List.find?, Bool.true_and, hbeq]
      exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0)
        (find?_filter_ne_ref_io heq)
    have hbeq : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm heq)
    simp [hfir, hid, hrc, objPtrCount, hbeq]

private theorem ownedWithFrame_allocHeapCtor_child_io {st0 st : HeapState}
    (hb0 : HeapIdsBounded st0) (hb : HeapIdsBounded st)
    (hext0 : HeapLiveExtends st0 st)
    (tag : Nat) (child : Val) (ss : List Val)
    (hown : OwnedWithFrame st0 st (fun _ => 0) [child]) :
    OwnedWithFrame st0 (st.allocHeapCtor tag [child] ss).2 (fun _ => 0)
      [.objPtr (st.allocHeapCtor tag [child] ss).1] := by
  intro id
  have hfir := freshInternalRefs_allocHeapCtor_io hb0 hb hext0 tag [child] ss id
  have hid : (st.allocHeapCtor tag [child] ss).1 = st.nextId + 1 := rfl
  by_cases heq : id = st.nextId + 1
  · subst heq
    have h0 : st0.getObjRefCount (st.nextId + 1) = 0 :=
      getObjRefCount_zero_of_gt_nextId_io hb0 (by have := hext0.1; omega)
    have hst0 : st.getObjRefCount (st.nextId + 1) = 0 :=
      getObjRefCount_zero_of_gt_nextId_io hb (by omega)
    have h1 : (st.allocHeapCtor tag [child] ss).2.getObjRefCount (st.nextId + 1) = 1 :=
      (allocHeapCtor_live_cl hb tag [child] ss).2
    have hprev := hown (st.nextId + 1)
    have hcnt0 : freshInternalRefs st0 st (st.nextId + 1) + objPtrCount (st.nextId + 1) [child] = 0 := by
      omega
    simp [hfir, hid, h0, h1, objPtrCount]
    omega
  · have hrc : (st.allocHeapCtor tag [child] ss).2.getObjRefCount id = st.getObjRefCount id := by
      unfold HeapState.allocHeapCtor HeapState.getObjRefCount
      dsimp only
      have hbeq : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm heq)
      simp only [List.find?, Bool.true_and, hbeq]
      exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0)
        (find?_filter_ne_ref_io heq)
    have hbeq : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm heq)
    have hprev := hown id
    change st0.getObjRefCount id + 0 + freshInternalRefs st0 (st.allocHeapCtor tag [child] ss).2 id +
      objPtrCount id [.objPtr (st.allocHeapCtor tag [child] ss).1] ≤
      (st.allocHeapCtor tag [child] ss).2.getObjRefCount id
    simp only [hid, objPtrCount, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [hfir, hrc]
    change st0.getObjRefCount id + 0 + freshInternalRefs st0 st id + objPtrCount id [child] ≤
      st.getObjRefCount id at hprev
    omega

private theorem ownedWithFrame_incRefVal_self_io {st : HeapState} {v : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hv : match v with | .objPtr id => st.getObjRefCount id ≠ 0 | .u64 _ => True | _ => False) :
    ∃ st', incRefVal st v = .ok st' ∧
      readIOWorld st' = readIOWorld st ∧
      HeapLiveExtends st st' ∧
      OwnedWithFrame st st' (fun _ => 0) [v] ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      (HeapClosed st → HeapClosed st') := by
  cases v with
  | objPtr oid =>
    obtain ⟨st', hinc, hnid, hobjs, _, hself, hother⟩ := incRefObj_ok_of_rc_ne_zero hv
    have hprops := incRefObj_properties hb ha hinc
    refine ⟨st', by simp [incRefVal, hinc], incRefObj_preserves_readIOWorld hinc,
      hprops.1, ?_, hprops.2.1, hprops.2.2.1, fun hc => incRefObj_preserves_closed hb ha hc hinc⟩
    intro id
    have hfir : freshInternalRefs st st' id = 0 := by
      unfold freshInternalRefs
      rw [hnid]
      have hz : ∀ p ∈ List.range (st.nextId + 1), freshEdgeCount st st' p id = 0 := by
        intro p _
        unfold freshEdgeCount
        by_cases hp : p = oid
        · subst hp; simp [hv]
        · rw [hother p hp]; cases st.getObjRefCount p <;> simp
      rw [list_map_sum_eq_io hz]
      induction (List.range (st.nextId + 1)) with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    by_cases heq : id = oid
    · subst heq; simp [hfir, objPtrCount, hself]
    · have hbeq : (oid == id) = false := beq_false_of_ne (Ne.symm heq)
      simp [hfir, objPtrCount, hbeq, hother id heq]
  | u64 w =>
    refine ⟨st, rfl, rfl, heapLiveExtends_refl st, ?_, hb, ha, id⟩
    intro id
    simp [freshInternalRefs_self_io, objPtrCount]
  | _ => cases hv

private theorem decRefObj_exclusive_leaf_io {st : HeapState} {objId : Nat} {o : HeapObj}
    (hlive : st.liveHeapObj objId = .ok o) (hrc1 : st.getObjRefCount objId = 1)
    (hof : o.objFields = []) :
    st.decRefObj objId 1 = .ok (st.setObjRc objId 0) := by
  have hfuel : 3 ≤ st.releaseFuelBound := by
    have h := releaseFuelBound_ge_of_live_ids_io (ids := [objId]) (by simp)
      (fun id hid => by simp at hid; subst hid; exact ⟨o, hlive⟩)
    simpa using h
  obtain ⟨f, hf⟩ : ∃ f, st.releaseFuelBound = f + 2 := ⟨st.releaseFuelBound - 2, by omega⟩
  have hfind1 : (st.setObjRc objId 1).findHeapObj objId = some o := by
    rw [setObjRc_findHeapObj_pos_io st objId 1 objId (by decide)]
    exact findHeapObj_of_live_io hlive
  have hset0 : (st.setObjRc objId 1).setObjRc objId 0 = st.setObjRc objId 0 := by
    simp [HeapState.setObjRc, List.filter_filter]
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  rw [hf, hrc1]
  simp [HeapState.decRefValsFuel, setObjRc_self_io, hfind1, hof, hset0]

private theorem decRefObj_exclusive_single_imm_io {st : HeapState} {objId : Nat} {o : HeapObj}
    {w : UInt64}
    (hlive : st.liveHeapObj objId = .ok o) (hrc1 : st.getObjRefCount objId = 1)
    (hof : o.objFields = [.u64 w]) :
    st.decRefObj objId 1 = .ok (st.setObjRc objId 0) := by
  have hfuel : 3 ≤ st.releaseFuelBound := by
    have h := releaseFuelBound_ge_of_live_ids_io (ids := [objId]) (by simp)
      (fun id hid => by simp at hid; subst hid; exact ⟨o, hlive⟩)
    simpa using h
  obtain ⟨f, hf⟩ : ∃ f, st.releaseFuelBound = f + 3 := ⟨st.releaseFuelBound - 3, by omega⟩
  have hfind1 : (st.setObjRc objId 1).findHeapObj objId = some o := by
    rw [setObjRc_findHeapObj_pos_io st objId 1 objId (by decide)]
    exact findHeapObj_of_live_io hlive
  have hset0 : (st.setObjRc objId 1).setObjRc objId 0 = st.setObjRc objId 0 := by
    simp [HeapState.setObjRc, List.filter_filter]
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  rw [hf, hrc1]
  simp [HeapState.decRefValsFuel, setObjRc_self_io, hfind1, hof, hset0]

private theorem decRefObj_exclusive_single_shared_io {st : HeapState} {objId cid : Nat}
    {o : HeapObj}
    (hlive : st.liveHeapObj objId = .ok o) (hrc1 : st.getObjRefCount objId = 1)
    (hof : o.objFields = [.objPtr cid]) (hne : cid ≠ objId)
    (hgt : 1 < st.getObjRefCount cid) :
    st.decRefObj objId 1 = .ok ((st.setObjRc objId 0).setObjRc cid (st.getObjRefCount cid - 1)) := by
  have hfuel : 3 ≤ st.releaseFuelBound := by
    have h := releaseFuelBound_ge_of_live_ids_io (ids := [objId]) (by simp)
      (fun id hid => by simp at hid; subst hid; exact ⟨o, hlive⟩)
    simpa using h
  obtain ⟨f, hf⟩ : ∃ f, st.releaseFuelBound = f + 3 := ⟨st.releaseFuelBound - 3, by omega⟩
  have hfind1 : (st.setObjRc objId 1).findHeapObj objId = some o := by
    rw [setObjRc_findHeapObj_pos_io st objId 1 objId (by decide)]
    exact findHeapObj_of_live_io hlive
  have hset0 : (st.setObjRc objId 1).setObjRc objId 0 = st.setObjRc objId 0 := by
    simp [HeapState.setObjRc, List.filter_filter]
  have hrcC0 : (st.setObjRc objId 0).getObjRefCount cid = st.getObjRefCount cid :=
    setObjRc_other_io st objId 0 cid hne
  have hne0 : (st.getObjRefCount cid == 0) = false := beq_false_of_ne (by omega)
  have hne1 : (st.getObjRefCount cid == 1) = false := beq_false_of_ne (by omega)
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  rw [hf, hrc1]
  simp only [show (1 == 0) = false by decide, show (1 < 1) = false by decide,
    show (false || decide False) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [HeapState.decRefValsFuel]
  simp only [setObjRc_self_io, beq_self_eq_true, ↓reduceIte, hfind1,
    Option.map_some, Option.getD_some, hof, List.append_nil, hset0]
  cases f with
  | zero => simp [HeapState.decRefValsFuel, hrcC0, hne0, hne1]
  | succ f' => simp [HeapState.decRefValsFuel, hrcC0, hne0, hne1]

private theorem decRefObj_exclusive_single_leaf_io {st : HeapState} {objId cid : Nat}
    {o oc : HeapObj}
    (hlive : st.liveHeapObj objId = .ok o) (hrc1 : st.getObjRefCount objId = 1)
    (hof : o.objFields = [.objPtr cid]) (hne : cid ≠ objId)
    (hliveC : st.liveHeapObj cid = .ok oc) (hrcC1 : st.getObjRefCount cid = 1)
    (hofC : oc.objFields = []) :
    st.decRefObj objId 1 = .ok ((st.setObjRc objId 0).setObjRc cid 0) := by
  have hnd : ([objId, cid] : List Nat).Nodup := by
    simp [Ne.symm hne]
  have hfuel : 5 ≤ st.releaseFuelBound := by
    have h := releaseFuelBound_ge_of_live_ids_io hnd (fun id hid => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with rfl | rfl
      · exact ⟨o, hlive⟩
      · exact ⟨oc, hliveC⟩)
    simpa using h
  obtain ⟨f, hf⟩ : ∃ f, st.releaseFuelBound = f + 4 := ⟨st.releaseFuelBound - 4, by omega⟩
  have hfind1 : (st.setObjRc objId 1).findHeapObj objId = some o := by
    rw [setObjRc_findHeapObj_pos_io st objId 1 objId (by decide)]
    exact findHeapObj_of_live_io hlive
  have hset0 : (st.setObjRc objId 1).setObjRc objId 0 = st.setObjRc objId 0 := by
    simp [HeapState.setObjRc, List.filter_filter]
  have hrcC0 : (st.setObjRc objId 0).getObjRefCount cid = 1 := by
    rw [setObjRc_other_io st objId 0 cid hne]; exact hrcC1
  have hfindC0 : (st.setObjRc objId 0).findHeapObj cid = some oc := by
    rw [setObjRc_findHeapObj_other_io st objId 0 cid hne]
    exact findHeapObj_of_live_io hliveC
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  rw [hf, hrc1]
  simp [HeapState.decRefValsFuel, setObjRc_self_io, hfind1, hof, hset0, hrcC0, hfindC0, hofC]

/-! ## 5. Runtime entry soundness (`lean_box*`, `IO.Result`, `IO.FS.Stream`, `IO.FS.Handle`) -/

theorem rtBox_bool_sound (st : HeapState) (b : Bool) :
    rtBox [.u64 (if b then 1 else 0)] st = .ok (ioBoxedBoolVal b, st) := by
  cases b <;> rfl

theorem rtUnbox_bool_sound (st : HeapState) (b : Bool) :
    rtUnbox [ioBoxedBoolVal b] st = .ok (.u64 (if b then 1 else 0), st) := by
  cases b <;> rfl

theorem rtBoxUInt64_sound {st : HeapState} (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hc : HeapClosed st) (w : UInt64) :
    ∃ objId st',
      rtBoxUInt64 [.u64 w] st = .ok (.objPtr objId, st') ∧
      ValRepresentsBoxedUInt64 st' (.objPtr objId) w ∧
      st'.getObjRefCount objId = 1 ∧
      readIOWorld st' = readIOWorld st ∧
      HeapLiveExtends st st' ∧
      OwnedWithFrame st st' (fun _ => 0) [.objPtr objId] ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      HeapClosed st' := by
  let p := st.allocHeapCtor 0 [] [.u64 w]
  have hlive := allocHeapCtor_live_cl hb 0 [] [.u64 w]
  have hext := heapExtends_imp_heapLiveExtends (allocHeapCtor_extends_cl hb 0 [] [.u64 w])
  have hb' := allocHeapCtor_preserves_bounded_cl hb 0 [] [.u64 w]
  have ha' := allocHeapCtor_preserves_acyclic hb ha 0 [] [.u64 w] (fun _ h => by cases h)
  have hc' := allocHeapCtor_preserves_closed hb hc 0 [] [.u64 w] (fun _ h => by cases h)
  have hown := ownedWithFrame_allocHeapCtor_fresh_io hb 0 [] [.u64 w] (fun _ => rfl)
  exact ⟨p.1, p.2, rfl, ⟨p.1, ⟨p.1, 0, [], [.u64 w]⟩, rfl, hlive.1, rfl, rfl, rfl⟩,
    hlive.2, rfl, hext, hown, hb', ha', hc'⟩

theorem rtUnboxUInt64_sound {st : HeapState} {v : Val} {w : UInt64}
    (h : ValRepresentsBoxedUInt64 st v w) :
    rtUnboxUInt64 [v] st = .ok (.u64 w, st) := by
  simp [rtUnboxUInt64, decodeBoxedUInt64_of_represents h]

theorem rtIOResultMkOk_sound {st : HeapState} (hb : HeapIdsBounded st) {a : Val}
    (hwf : isLeanObjVal a = true) :
    ∃ objId st',
      rtIOResultMkOk [a] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOResultOk st' (.objPtr objId) a ∧
      st'.getObjRefCount objId = 1 ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let p := st.allocHeapCtor ioResultOkTag [a] []
  have hlive := allocHeapCtor_live hb ioResultOkTag [a] []
  have hext := allocHeapCtor_extends hb ioResultOkTag [a] []
  have hb' := allocHeapCtor_preserves_bounded hb ioResultOkTag [a] []
  refine ⟨p.1, p.2, ?_, ?_, hlive.2, rfl, hext, hb'⟩
  · simp [rtIOResultMkOk, allocIOResultOk, hwf, p]
  · exact ⟨hwf, p.1, ⟨p.1, ioResultOkTag, [a], []⟩, rfl, hlive.1, rfl, rfl, rfl⟩

theorem rtIOResultMkError_sound {st : HeapState} (hb : HeapIdsBounded st) {e : Val}
    (hwf : isLeanObjVal e = true) :
    ∃ objId st',
      rtIOResultMkError [e] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOResultError st' (.objPtr objId) e ∧
      st'.getObjRefCount objId = 1 ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let p := st.allocHeapCtor ioResultErrorTag [e] []
  have hlive := allocHeapCtor_live hb ioResultErrorTag [e] []
  have hext := allocHeapCtor_extends hb ioResultErrorTag [e] []
  have hb' := allocHeapCtor_preserves_bounded hb ioResultErrorTag [e] []
  refine ⟨p.1, p.2, ?_, ?_, hlive.2, rfl, hext, hb'⟩
  · simp [rtIOResultMkError, allocIOResultError, hwf, p]
  · exact ⟨hwf, p.1, ⟨p.1, ioResultErrorTag, [e], []⟩, rfl, hlive.1, rfl, rfl, rfl⟩

theorem rtIOResultIsOk_of_ok {st : HeapState} {v val : Val}
    (h : ValRepresentsIOResultOk st v val) :
    rtIOResultIsOk [v] st = .ok (.bool true, st) := by
  obtain ⟨_, _, hdec⟩ := decodeIOResult_of_ok h
  simp [rtIOResultIsOk, hdec]

theorem rtIOResultIsOk_of_error {st : HeapState} {v err : Val}
    (h : ValRepresentsIOResultError st v err) :
    rtIOResultIsOk [v] st = .ok (.bool false, st) := by
  obtain ⟨_, _, hdec⟩ := decodeIOResult_of_error h
  simp [rtIOResultIsOk, hdec]

theorem rtIOResultIsError_of_ok {st : HeapState} {v val : Val}
    (h : ValRepresentsIOResultOk st v val) :
    rtIOResultIsError [v] st = .ok (.bool false, st) := by
  obtain ⟨_, _, hdec⟩ := decodeIOResult_of_ok h
  simp [rtIOResultIsError, hdec]

theorem rtIOResultIsError_of_error {st : HeapState} {v err : Val}
    (h : ValRepresentsIOResultError st v err) :
    rtIOResultIsError [v] st = .ok (.bool true, st) := by
  obtain ⟨_, _, hdec⟩ := decodeIOResult_of_error h
  simp [rtIOResultIsError, hdec]

theorem rtIOResultGetValue_of_ok {st : HeapState} {v val : Val}
    (h : ValRepresentsIOResultOk st v val) :
    rtIOResultGetValue [v] st = .ok (val, st) := by
  obtain ⟨_, _, hdec⟩ := decodeIOResult_of_ok h
  simp [rtIOResultGetValue, hdec]

theorem rtIOResultGetError_of_error {st : HeapState} {v err : Val}
    (h : ValRepresentsIOResultError st v err) :
    rtIOResultGetError [v] st = .ok (err, st) := by
  obtain ⟨_, _, hdec⟩ := decodeIOResult_of_error h
  simp [rtIOResultGetError, hdec]

/-- Unified RC-framed extraction theorem for releasing an exclusive (`rc = 1`) 1-field wrapper
    (`IO.Result.ok` via `lean_io_result_take_value`, or `IO.Result.error` via `get_error` +
    `incRef` + `decRef`): frees `objId`, preserves exact RC of `val` and all other objects,
    and transfers `OwnedWithFrame` credit directly from `[.objPtr objId]` to `[val]`. -/
private theorem owned_extract_wrapper_io {st0 st : HeapState} {objId : Nat} {o : HeapObj} {val : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc0 : HeapClosed st0) (hc : HeapClosed st)
    (hext0 : HeapLiveExtends st0 st)
    (hown : OwnedWithFrame st0 st (fun _ => 0) [.objPtr objId])
    (hlive : st.liveHeapObj objId = .ok o)
    (hrc1 : st.getObjRefCount objId = 1)
    (hof : o.objFields = [val])
    (hobjVal : isLeanObjVal val = true) :
    ∃ st1 st2,
      incRefVal st val = .ok st1 ∧
      st1.decRefObj objId 1 = .ok st2 ∧
      st2.getObjRefCount objId = 0 ∧
      (∀ id, id ≠ objId → st2.getObjRefCount id = st.getObjRefCount id) ∧
      (∀ id, id ≠ objId → st2.findHeapObj id = st.findHeapObj id) ∧
      (∀ id o', id ≠ objId → st.liveHeapObj id = .ok o' → st2.liveHeapObj id = .ok o') ∧
      readIOWorld st2 = readIOWorld st ∧
      HeapLiveExtends st0 st2 ∧
      OwnedWithFrame st0 st2 (fun _ => 0) [val] ∧
      HeapIdsBounded st2 ∧
      HeapAcyclic st2 ∧
      HeapClosed st2 := by
  have hownSelf := hown objId
  have hrc0Obj : st0.getObjRefCount objId = 0 := by
    simp only [objPtrCount, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hownSelf
    omega
  have hnoFreshObj : freshInternalRefs st0 st objId = 0 := by
    simp only [objPtrCount, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hownSelf
    omega
  have hleObj : objId ≤ st.nextId := liveHeapObj_id_le_nextId hb hlive
  cases val with
  | objPtr vid =>
    have hmemObj := liveHeapObj_mem_heapObjs hlive
    have hvidLt : vid < o.id := ha o hmemObj.1 vid (by simp [hof])
    have hoid : o.id = objId := hmemObj.2
    have hvidNe : vid ≠ objId := by omega
    have hvidRcPos : st.getObjRefCount vid ≠ 0 := by
      obtain ⟨o', ho', hch⟩ := hc objId (by omega)
      rw [hlive] at ho'; cases ho'
      exact hch vid (by simp [hof])
    obtain ⟨st1, hinc, hnid1, hobjs1, _, hself1, hother1⟩ := incRefObj_ok_of_rc_ne_zero hvidRcPos
    have hprops1 := incRefObj_properties hb ha hinc
    have hlive1 : st1.liveHeapObj objId = .ok o := hprops1.1.2.2 objId o hlive
    have hrc1_1 : st1.getObjRefCount objId = 1 := by rw [hother1 objId (Ne.symm hvidNe)]; exact hrc1
    have hgt1 : 1 < st1.getObjRefCount vid := by omega
    have hdec1 := decRefObj_exclusive_single_shared_io hlive1 hrc1_1 hof hvidNe hgt1
    let st2 := (st1.setObjRc objId 0).setObjRc vid (st1.getObjRefCount vid - 1)
    have hrcEq : ∀ id, id ≠ objId → st2.getObjRefCount id = st.getObjRefCount id := by
      intro id hneId
      by_cases hv : id = vid
      · subst hv; simp only [st2, setObjRc_self_io]; omega
      · simp only [st2, setObjRc_other_io _ vid _ id hv, setObjRc_other_io _ objId _ id hneId,
          hother1 id hv]
    have hrcObj2 : st2.getObjRefCount objId = 0 := by
      simp only [st2, setObjRc_other_io _ vid _ objId (Ne.symm hvidNe), setObjRc_self_io]
    have hfindEq : ∀ id, id ≠ objId → st2.findHeapObj id = st.findHeapObj id := by
      intro id hneId
      have hposV : st1.getObjRefCount vid - 1 ≠ 0 := by omega
      simp only [st2, setObjRc_findHeapObj_pos_io _ vid _ id hposV,
        setObjRc_findHeapObj_other_io _ objId _ id hneId]
      simp [HeapState.findHeapObj, hobjs1]
    have hliveOther : ∀ id o', id ≠ objId → st.liveHeapObj id = .ok o' → st2.liveHeapObj id = .ok o' := by
      intro id o' hneId ho'
      unfold HeapState.liveHeapObj at ho' ⊢
      rw [hrcEq id hneId, hfindEq id hneId]
      exact ho'
    have hnid2 : st2.nextId = st.nextId := by
      simp only [st2, setObjRc_nextId_io, hnid1]
    have hfirEq : ∀ cid, freshInternalRefs st0 st cid =
        freshInternalRefs st0 st2 cid + objPtrCount cid [.objPtr vid] := by
      intro cid
      have hfir1 : freshInternalRefs st0 st1 cid = freshInternalRefs st0 st cid := by
        unfold freshInternalRefs; rw [hnid1]
        apply list_map_sum_eq_io; intro p _
        unfold freshEdgeCount
        have hfindP : st1.findHeapObj p = st.findHeapObj p := by simp [HeapState.findHeapObj, hobjs1]
        rw [hfindP]
        by_cases hp : p = vid
        · subst hp; simp [hvidRcPos, show st1.getObjRefCount p ≠ 0 by omega]
        · rw [hother1 p hp]
      have hfir0 := setObjRc_zero_freshInternalRefs_io hprops1.2.1 hlive1 hrc0Obj (by omega) cid
      have hrcV0 : (st1.setObjRc objId 0).getObjRefCount vid ≠ 0 := by
        rw [setObjRc_other_io _ objId 0 vid hvidNe]; omega
      have hfir2 : freshInternalRefs st0 st2 cid = freshInternalRefs st0 (st1.setObjRc objId 0) cid :=
        setObjRc_pos_freshInternalRefs_io (st0 := st0) hrcV0 (by omega) cid
      rw [← hfir1, hfir0, hof, ← hfir2]
    have hext02 : HeapLiveExtends st0 st2 := by
      refine ⟨by rw [hnid2]; exact hext0.1, ?_, ?_⟩
      · intro id
        by_cases hneId : id = objId
        · subst hneId; omega
        · rw [hrcEq id hneId]; exact hext0.2.1 id
      · intro id o' ho'
        have hneId : id ≠ objId := by
          intro heq; subst heq; exact liveHeapObj_rc_ne_zero_cl ho' hrc0Obj
        exact hliveOther id o' hneId (hext0.2.2 id o' ho')
    have hown2 : OwnedWithFrame st0 st2 (fun _ => 0) [.objPtr vid] := by
      intro id
      have hp := hown id
      have hf := hfirEq id
      by_cases hneId : id = objId
      · subst hneId
        have hbeq : (vid == id) = false := beq_false_of_ne hvidNe
        simp [objPtrCount, hbeq, hrcObj2, hrc0Obj]
        omega
      · rw [hrcEq id hneId]
        have hbeq : (objId == id) = false := beq_false_of_ne (Ne.symm hneId)
        change st0.getObjRefCount id + 0 + freshInternalRefs st0 st id +
          objPtrCount id [.objPtr objId] ≤ st.getObjRefCount id at hp
        simp only [objPtrCount, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp
        change st0.getObjRefCount id + 0 + freshInternalRefs st0 st2 id +
          objPtrCount id [.objPtr vid] ≤ st.getObjRefCount id
        omega
    have hleVid1 : vid ≤ st1.nextId := getObjRefCount_le_nextId_io hprops1.2.1 (by omega)
    have hb2 : HeapIdsBounded st2 :=
      setObjRc_preserves_bounded_io (setObjRc_preserves_bounded_io hprops1.2.1 (by rw [hnid1]; exact hleObj))
        (by rw [setObjRc_nextId_io]; exact hleVid1)
    have ha2 : HeapAcyclic st2 :=
      setObjRc_preserves_acyclic_io (setObjRc_preserves_acyclic_io hprops1.2.2.1 objId 0) vid _
    have hc1 := incRefObj_preserves_closed hb ha hc hinc
    have hnoFresh1 : freshInternalRefs st0 st1 objId = 0 := by
      have : freshInternalRefs st0 st1 objId = freshInternalRefs st0 st objId := by
        unfold freshInternalRefs; rw [hnid1]
        apply list_map_sum_eq_io; intro p _
        unfold freshEdgeCount
        have hfindP : st1.findHeapObj p = st.findHeapObj p := by simp [HeapState.findHeapObj, hobjs1]
        rw [hfindP]
        by_cases hp : p = vid
        · subst hp; simp [hvidRcPos, show st1.getObjRefCount p ≠ 0 by omega]
        · rw [hother1 p hp]
      omega
    have hc_mid : HeapClosed (st1.setObjRc objId 0) :=
      setObjRc_zero_preserves_closed_io hprops1.2.1 hc0 hc1
        (heapLiveExtends_trans hext0 hprops1.1) hrc0Obj hnoFresh1
    have hc2 : HeapClosed st2 :=
      setObjRc_pos_preserves_closed_io hc_mid (by omega)
        (by rw [setObjRc_other_io _ objId 0 vid hvidNe]; omega)
    have hrw2 : readIOWorld st2 = readIOWorld st := by
      simp only [st2, setObjRc_preserves_readIOWorld, incRefObj_preserves_readIOWorld hinc]
    exact ⟨st1, st2, by simp [incRefVal, hinc], hdec1, hrcObj2, hrcEq, hfindEq, hliveOther,
      hrw2, hext02, hown2, hb2, ha2, hc2⟩
  | u64 w =>
    have hdec := decRefObj_exclusive_single_imm_io hlive hrc1 hof
    let st2 := st.setObjRc objId 0
    have hrcObj2 : st2.getObjRefCount objId = 0 := setObjRc_self_io st objId 0
    have hrcEq : ∀ id, id ≠ objId → st2.getObjRefCount id = st.getObjRefCount id :=
      fun id hne => setObjRc_other_io st objId 0 id hne
    have hfindEq : ∀ id, id ≠ objId → st2.findHeapObj id = st.findHeapObj id :=
      fun id hne => setObjRc_findHeapObj_other_io st objId 0 id hne
    have hliveOther : ∀ id o', id ≠ objId → st.liveHeapObj id = .ok o' → st2.liveHeapObj id = .ok o' :=
      fun id o' hne ho' => setObjRc_liveHeapObj_other_io hne ho'
    have hfirEq : ∀ cid, freshInternalRefs st0 st2 cid = freshInternalRefs st0 st cid := by
      intro cid
      have h := setObjRc_zero_freshInternalRefs_io hb hlive hrc0Obj (by omega) cid
      simp [hof, objPtrCount] at h
      exact h.symm
    have hext02 : HeapLiveExtends st0 st2 := by
      refine ⟨by simp [st2, setObjRc_nextId_io, hext0.1], ?_, ?_⟩
      · intro id
        by_cases hne : id = objId
        · subst hne; omega
        · rw [hrcEq id hne]; exact hext0.2.1 id
      · intro id o' ho'
        have hne : id ≠ objId := fun heq => liveHeapObj_rc_ne_zero_cl ho' (heq ▸ hrc0Obj)
        exact hliveOther id o' hne (hext0.2.2 id o' ho')
    have hown2 : OwnedWithFrame st0 st2 (fun _ => 0) [.u64 w] := by
      intro id
      have hp := hown id
      rw [hfirEq id]
      by_cases hne : id = objId
      · subst hne; simp [objPtrCount, hrcObj2, hrc0Obj, hnoFreshObj]
      · rw [hrcEq id hne]
        have hbeq : (objId == id) = false := beq_false_of_ne (Ne.symm hne)
        simp only [objPtrCount, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp ⊢
        exact hp
    have hb2 : HeapIdsBounded st2 := setObjRc_preserves_bounded_io hb hleObj
    have ha2 : HeapAcyclic st2 := setObjRc_preserves_acyclic_io ha objId 0
    have hc2 : HeapClosed st2 := setObjRc_zero_preserves_closed_io hb hc0 hc hext0 hrc0Obj hnoFreshObj
    exact ⟨st, st2, rfl, hdec, hrcObj2, hrcEq, hfindEq, hliveOther,
      setObjRc_preserves_readIOWorld st objId 0, hext02, hown2, hb2, ha2, hc2⟩
  | _ => cases hobjVal

/-- `lean_io_result_take_value` on an exclusive `EST.Out.ok` holding a tagged scalar returns the
    scalar and releases the wrapper object. -/
theorem rtIOResultTakeValue_u64_sound {st st' : HeapState} {v : Val} {objId : Nat} {w : UInt64}
    (hok : ValRepresentsIOResultOk st v (.u64 w))
    (hv : v = .objPtr objId)
    (hdec : st.decRefObj objId 1 = .ok st') :
    rtIOResultTakeValue [v] st = .ok (.u64 w, st') := by
  obtain ⟨oid, hv', hdecode⟩ := decodeIOResult_of_ok hok
  rw [hv] at hv'
  cases hv'
  simp [rtIOResultTakeValue, hdecode, incRefVal, hdec]

/-- Full RC-framed soundness of `lean_io_result_take_value` (B3): on any exclusively owned
    `EST.Out.ok`, extracts the payload with preserved RC, frees the `IO.Result` wrapper,
    and transfers `OwnedWithFrame` credit from the wrapper to the payload. -/
theorem rtIOResultTakeValue_owned_sound {st0 st : HeapState} {objId : Nat} {val : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc0 : HeapClosed st0) (hc : HeapClosed st)
    (hext0 : HeapLiveExtends st0 st)
    (hown : OwnedWithFrame st0 st (fun _ => 0) [.objPtr objId])
    (hok : ValRepresentsIOResultOk st (.objPtr objId) val)
    (hrc1 : st.getObjRefCount objId = 1) :
    ∃ st',
      rtIOResultTakeValue [.objPtr objId] st = .ok (val, st') ∧
      st'.getObjRefCount objId = 0 ∧
      (∀ id, id ≠ objId → st'.getObjRefCount id = st.getObjRefCount id) ∧
      (∀ id o', id ≠ objId → st.liveHeapObj id = .ok o' → st'.liveHeapObj id = .ok o') ∧
      readIOWorld st' = readIOWorld st ∧
      HeapLiveExtends st0 st' ∧
      OwnedWithFrame st0 st' (fun _ => 0) [val] ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      HeapClosed st' := by
  obtain ⟨hobjVal, oid, o, hEq, hlive, htag, hof, hsf⟩ := hok
  cases hEq
  obtain ⟨oid', hvEq, hdecode⟩ := decodeIOResult_of_ok ⟨hobjVal, objId, o, rfl, hlive, htag, hof, hsf⟩
  cases hvEq
  obtain ⟨st1, st2, hinc, hdec, hrcObj, hrcEq, _, hliveOther, hrw, hext02, hown2, hb2, ha2, hc2⟩ :=
    owned_extract_wrapper_io hb ha hc0 hc hext0 hown hlive hrc1 hof hobjVal
  exact ⟨st2, by simp [rtIOResultTakeValue, hdecode, hinc, hdec], hrcObj, hrcEq, hliveOther,
    hrw, hext02, hown2, hb2, ha2, hc2⟩

theorem rtIOResultShowError_sound {st : HeapState} {v errVal : Val} {msg : String} {w : IOWorld}
    (herr : ValRepresentsIOResultError st v errVal)
    (hmsg : ValRepresentsIOUserError st errVal msg)
    (hw : readIOWorld st = .ok w) :
    rtIOResultShowError [v] st = .ok (.unit, writeIOWorld st (w.recordShowError msg)) := by
  obtain ⟨_, _, hdec⟩ := decodeIOResult_of_error herr
  simp [rtIOResultShowError, hdec, decodeIOUserError_of_represents hmsg, hw]

theorem rtIOMarkEndInit_sound {st : HeapState} {w : IOWorld} (hw : readIOWorld st = .ok w) :
    rtIOMarkEndInit [] st = .ok (.unit, writeIOWorld st w.markEndInit) := by
  simp [rtIOMarkEndInit, hw]

theorem rtMkIOUserError_sound {st : HeapState} (hb : HeapIdsBounded st) {strId : Nat} {msg : String}
    (hstr : st.readStr strId = .ok msg) :
    ∃ errId st',
      rtMkIOUserError [.objPtr strId] st = .ok (.objPtr errId, st') ∧
      ValRepresentsIOUserError st' (.objPtr errId) msg ∧
      st'.getObjRefCount errId = 1 ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let p := st.allocHeapCtor ioErrorUserTag [.objPtr strId] []
  have hlive := allocHeapCtor_live hb ioErrorUserTag [.objPtr strId] []
  have hext := allocHeapCtor_extends hb ioErrorUserTag [.objPtr strId] []
  have hb' := allocHeapCtor_preserves_bounded hb ioErrorUserTag [.objPtr strId] []
  refine ⟨p.1, p.2, ?_, ?_, hlive.2, rfl, hext, hb'⟩
  · simp [rtMkIOUserError, hstr, p]
  · exact ⟨p.1, ⟨p.1, ioErrorUserTag, [.objPtr strId], []⟩, strId, rfl, hlive.1, rfl, rfl, rfl,
      readStr_mono hext hstr⟩

/-! ### B2: `IO.FS.Stream` vs `IO.FS.Handle` soundness & strict separation -/

private theorem allocIOStream_sound_core {st : HeapState} (hb : HeapIdsBounded st)
    (getLineFnId putStrFnId : Nat)
    (hgl : getLineFnId < 2 ^ 64) (hps : putStrFnId < 2 ^ 64) :
    let res := allocIOStream st getLineFnId putStrFnId
    res.1 = st.nextId + 7 ∧
    res.2.nextId = st.nextId + 7 ∧
    ValRepresentsIOStream res.2 (.objPtr res.1) getLineFnId putStrFnId ∧
    res.2.getObjRefCount res.1 = 1 ∧
    readIOWorld res.2 = readIOWorld st ∧
    HeapExtends st res.2 ∧
    HeapIdsBounded res.2 := by
  unfold allocIOStream
  dsimp only
  let p0 := st.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  have hb0 := allocHeapCtor_preserves_bounded hb leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  have hext0 := allocHeapCtor_extends hb leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  let p1 := p0.2.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  have hb1 := allocHeapCtor_preserves_bounded hb0 leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  have hext1 := allocHeapCtor_extends hb0 leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  let p2 := p1.2.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  have hb2 := allocHeapCtor_preserves_bounded hb1 leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  have hext2 := allocHeapCtor_extends hb1 leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  let p3 := p2.2.allocHeapCtor leanClosureTag [] (encodeClosureScalars getLineFnId 1 0)
  have hlive3 := allocHeapCtor_live hb2 leanClosureTag [] (encodeClosureScalars getLineFnId 1 0)
  have hb3 := allocHeapCtor_preserves_bounded hb2 leanClosureTag [] (encodeClosureScalars getLineFnId 1 0)
  have hext3 := allocHeapCtor_extends hb2 leanClosureTag [] (encodeClosureScalars getLineFnId 1 0)
  let p4 := p3.2.allocHeapCtor leanClosureTag [] (encodeClosureScalars putStrFnId 2 0)
  have hlive4 := allocHeapCtor_live hb3 leanClosureTag [] (encodeClosureScalars putStrFnId 2 0)
  have hb4 := allocHeapCtor_preserves_bounded hb3 leanClosureTag [] (encodeClosureScalars putStrFnId 2 0)
  have hext4 := allocHeapCtor_extends hb3 leanClosureTag [] (encodeClosureScalars putStrFnId 2 0)
  let p5 := p4.2.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  have hb5 := allocHeapCtor_preserves_bounded hb4 leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  have hext5 := allocHeapCtor_extends hb4 leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  let p6 := p5.2.allocHeapCtor ioStreamCtorTag
    [.objPtr p0.1, .objPtr p1.1, .objPtr p2.1, .objPtr p3.1, .objPtr p4.1, .objPtr p5.1] []
  have hlive6 := allocHeapCtor_live hb5 ioStreamCtorTag
    [.objPtr p0.1, .objPtr p1.1, .objPtr p2.1, .objPtr p3.1, .objPtr p4.1, .objPtr p5.1] []
  have hb6 := allocHeapCtor_preserves_bounded hb5 ioStreamCtorTag
    [.objPtr p0.1, .objPtr p1.1, .objPtr p2.1, .objPtr p3.1, .objPtr p4.1, .objPtr p5.1] []
  have hext6 := allocHeapCtor_extends hb5 ioStreamCtorTag
    [.objPtr p0.1, .objPtr p1.1, .objPtr p2.1, .objPtr p3.1, .objPtr p4.1, .objPtr p5.1] []
  have hextAll := heapExtends_trans (heapExtends_trans (heapExtends_trans (heapExtends_trans
    (heapExtends_trans (heapExtends_trans hext0 hext1) hext2) hext3) hext4) hext5) hext6
  have hext36 := heapExtends_trans (heapExtends_trans hext4 hext5) hext6
  have hext46 := heapExtends_trans hext5 hext6
  refine ⟨rfl, rfl, ?_, hlive6.2, rfl, hextAll, hb6⟩
  refine ⟨p6.1, _, p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, rfl, hlive6.1, rfl, rfl, rfl, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, hgl, rfl, p3.1, _, rfl,
      hext36.2.2 p3.1 _ hlive3.1, rfl, rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide, hps, rfl, p4.1, _, rfl,
      hext46.2.2 p4.1 _ hlive4.1, rfl, rfl, rfl⟩

/-- B2: `lean_get_stdout()` returns an owned `IO.FS.Stream` closure structure (`tag = 0`,
    field 4 = `stdout.putStr` closure), NOT a `LeanExternal` handle. -/
theorem rtGetStdout_sound {st : HeapState} (hb : HeapIdsBounded st) :
    ∃ objId st',
      rtGetStdout [] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOStream st' (.objPtr objId) ioStreamUnsupported1FnId ioStdoutPutStrFnId ∧
      st'.getObjRefCount objId = 1 ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have h := allocIOStream_sound_core hb ioStreamUnsupported1FnId ioStdoutPutStrFnId
    (by decide) (by decide)
  exact ⟨(allocIOStream st ioStreamUnsupported1FnId ioStdoutPutStrFnId).1,
    (allocIOStream st ioStreamUnsupported1FnId ioStdoutPutStrFnId).2,
    rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- B2: `lean_get_stderr()` returns an owned `IO.FS.Stream` closure structure (`tag = 0`,
    field 4 = `stderr.putStr` closure). -/
theorem rtGetStderr_sound {st : HeapState} (hb : HeapIdsBounded st) :
    ∃ objId st',
      rtGetStderr [] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOStream st' (.objPtr objId) ioStreamUnsupported1FnId ioStderrPutStrFnId ∧
      st'.getObjRefCount objId = 1 ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have h := allocIOStream_sound_core hb ioStreamUnsupported1FnId ioStderrPutStrFnId
    (by decide) (by decide)
  exact ⟨(allocIOStream st ioStreamUnsupported1FnId ioStderrPutStrFnId).1,
    (allocIOStream st ioStreamUnsupported1FnId ioStderrPutStrFnId).2,
    rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- B2: `lean_get_stdin()` returns an owned `IO.FS.Stream` closure structure (`tag = 0`,
    field 3 = `stdin.getLine` closure). -/
theorem rtGetStdin_sound {st : HeapState} (hb : HeapIdsBounded st) :
    ∃ objId st',
      rtGetStdin [] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOStream st' (.objPtr objId) ioStdinGetLineFnId ioStreamUnsupported2FnId ∧
      st'.getObjRefCount objId = 1 ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have h := allocIOStream_sound_core hb ioStdinGetLineFnId ioStreamUnsupported2FnId
    (by decide) (by decide)
  exact ⟨(allocIOStream st ioStdinGetLineFnId ioStreamUnsupported2FnId).1,
    (allocIOStream st ioStdinGetLineFnId ioStreamUnsupported2FnId).2,
    rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- B2 structural safety theorem: passing an `IO.FS.Stream` (`tag = 0`) returned by
    `lean_get_stdout` / `lean_get_stderr` / `lean_get_stdin` into `lean_io_prim_handle_put_str`
    or `lean_io_prim_handle_get_line` fails closed with `.typeError` (never confuses `FS.Stream`
    with a `LeanExternal` `FILE*` handle). -/
theorem ioPrimHandle_rejects_ioStream {st : HeapState} {v sVal : Val} {g p : Nat}
    (hstream : ValRepresentsIOStream st v g p) :
    rtIOPrimHandlePutStr [v, sVal] st =
      .error (.typeError "decodeIOHandle: expected LeanExternal (tag 254)") ∧
    rtIOPrimHandleGetLine [v] st =
      .error (.typeError "decodeIOHandle: expected LeanExternal (tag 254)") := by
  obtain ⟨objId, o, _, _, _, _, _, _, rfl, hlive, htag, _, _, _, _⟩ := hstream
  have hdec : decodeIOHandle st (.objPtr objId) =
      .error (.typeError "decodeIOHandle: expected LeanExternal (tag 254)") := by
    simp [decodeIOHandle, hlive, htag, ioStreamCtorTag, leanExternalTag]
  exact ⟨by simp [rtIOPrimHandlePutStr, hdec], by simp [rtIOPrimHandleGetLine, hdec]⟩

private theorem allocHeapCtor_rc_ne_io {st : HeapState} (tag : Nat) (os ss : List Val) {id : Nat}
    (hne : id ≠ st.nextId + 1) :
    (st.allocHeapCtor tag os ss).2.getObjRefCount id = st.getObjRefCount id := by
  unfold HeapState.allocHeapCtor HeapState.getObjRefCount
  dsimp only
  have hbeq : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm hne)
  simp only [List.find?, Bool.true_and, hbeq]
  exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0)
    (find?_filter_ne_ref_io hne)

private theorem allocHeapCtor_find_ne_io {st : HeapState} (tag : Nat) (os ss : List Val) {id : Nat}
    (hne : id ≠ st.nextId + 1) :
    (st.allocHeapCtor tag os ss).2.findHeapObj id = st.findHeapObj id := by
  unfold HeapState.allocHeapCtor HeapState.findHeapObj
  dsimp only
  have hbeq : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm hne)
  simp only [List.find?, hbeq]
  exact find?_filter_ne_obj_io hne

private theorem decRefValsFuel_cons_exclusive_io {f : Nat} {st : HeapState} {id : Nat} {o : HeapObj}
    {rest : List Val}
    (hrc1 : st.getObjRefCount id = 1) (hfind : st.findHeapObj id = some o) :
    HeapState.decRefValsFuel (f + 2) st (.objPtr id :: rest) =
      HeapState.decRefValsFuel f (st.setObjRc id 0) (o.objFields ++ rest) := by
  simp [HeapState.decRefValsFuel, hrc1, hfind]

private theorem decRefValsFuel_cons_leaf_io {f : Nat} {st : HeapState} {id : Nat} {o : HeapObj}
    {rest : List Val}
    (hrc1 : st.getObjRefCount id = 1) (hfind : st.findHeapObj id = some o) (hof : o.objFields = []) :
    HeapState.decRefValsFuel (f + 2) st (.objPtr id :: rest) =
      HeapState.decRefValsFuel f (st.setObjRc id 0) rest := by
  simp [HeapState.decRefValsFuel, hrc1, hfind, hof]

private theorem decRefValsFuel_cons_shared_io {f : Nat} {st : HeapState} {id : Nat}
    {rest : List Val}
    (hrc2 : st.getObjRefCount id = 2) :
    HeapState.decRefValsFuel (f + 1) st (.objPtr id :: rest) =
      HeapState.decRefValsFuel f (st.setObjRc id 1) rest := by
  cases f with
  | zero => simp [HeapState.decRefValsFuel, hrc2]
  | succ f' => simp [HeapState.decRefValsFuel, hrc2]

private theorem setObjRc_zero_find_self_io (st : HeapState) (id : Nat) :
    (st.setObjRc id 0).findHeapObj id = none := by
  unfold HeapState.setObjRc HeapState.findHeapObj
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [List.find?_eq_none]
  intro o ho
  have := (List.mem_filter.mp ho).2
  simp at this
  simp [this]

private theorem findHeapObj_none_of_gt_nextId_io {st : HeapState} (hb : HeapIdsBounded st)
    {id : Nat} (hgt : st.nextId < id) :
    st.findHeapObj id = none := by
  unfold HeapState.findHeapObj
  rw [List.find?_eq_none]
  intro o ho
  have := hb.2 o ho
  simp
  omega

private theorem allocLeafCtor_step_io {st : HeapState}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st)
    (tag : Nat) (scals : List Val) :
    ∃ st',
      st.allocHeapCtor tag [] scals = (st.nextId + 1, st') ∧
      st'.nextId = st.nextId + 1 ∧
      st'.liveHeapObj (st.nextId + 1) = .ok ⟨st.nextId + 1, tag, [], scals⟩ ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧
      (∀ id, id ≠ st.nextId + 1 → st'.getObjRefCount id = st.getObjRefCount id) ∧
      (∀ id, id ≠ st.nextId + 1 → st'.findHeapObj id = st.findHeapObj id) ∧
      (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      readIOWorld st' = readIOWorld st ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      HeapClosed st' := by
  let p := st.allocHeapCtor tag [] scals
  have hlive := allocHeapCtor_live_cl hb tag [] scals
  have hext := allocHeapCtor_extends_cl hb tag [] scals
  refine ⟨p.2, rfl, rfl, hlive.1, hlive.2,
    fun _ hne => allocHeapCtor_rc_ne_io tag [] scals hne,
    fun _ hne => allocHeapCtor_find_ne_io tag [] scals hne,
    hext.2.2, allocHeapCtor_preserves_readIOWorld st tag [] scals,
    allocHeapCtor_preserves_bounded_cl hb tag [] scals,
    allocHeapCtor_preserves_acyclic hb ha tag [] scals (fun _ h => by cases h),
    allocHeapCtor_preserves_closed hb hc tag [] scals (fun _ h => by cases h)⟩

private theorem setObjRc_step_io {st : HeapState} (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (target rc : Nat) (hle : target ≤ st.nextId) :
    ∃ st',
      st.setObjRc target rc = st' ∧
      st'.nextId = st.nextId ∧
      st'.getObjRefCount target = rc ∧
      (∀ id, id ≠ target → st'.getObjRefCount id = st.getObjRefCount id) ∧
      (rc = 0 → st'.findHeapObj target = none) ∧
      (rc ≠ 0 → ∀ id, st'.findHeapObj id = st.findHeapObj id) ∧
      (∀ id, id ≠ target → st'.findHeapObj id = st.findHeapObj id) ∧
      (∀ id o, id ≠ target → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      (rc ≠ 0 → ∀ o, st.liveHeapObj target = .ok o → st'.liveHeapObj target = .ok o) ∧
      readIOWorld st' = readIOWorld st ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  refine ⟨st.setObjRc target rc, rfl, setObjRc_nextId_io st target rc, setObjRc_self_io st target rc,
    fun id hne => setObjRc_other_io st target rc id hne,
    fun h0 => by subst h0; exact setObjRc_zero_find_self_io st target,
    fun hne id => setObjRc_findHeapObj_pos_io st target rc id hne,
    fun id hne => setObjRc_findHeapObj_other_io st target rc id hne,
    fun id o hne ho => setObjRc_liveHeapObj_other_io hne ho,
    fun hne o ho => setObjRc_liveHeapObj_pos_io hne ho,
    setObjRc_preserves_readIOWorld st target rc,
    setObjRc_preserves_bounded_io hb hle,
    setObjRc_preserves_acyclic_io ha target rc⟩

/-- Opaque setup lemma for `allocIOStream`: packages all 7 allocated objects behind an opaque
    `st6 : HeapState` so downstream RC proofs stay O(1) in term size. -/
private theorem allocIOStream_setup_io {st : HeapState}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st) (g p : Nat) :
    ∃ st6,
      allocIOStream st g p = (st.nextId + 7, st6) ∧
      st6.nextId = st.nextId + 7 ∧
      st6.liveHeapObj (st.nextId + 1) = .ok ⟨st.nextId + 1, leanClosureTag, [], encodeClosureScalars ioStreamUnsupported1FnId 1 0⟩ ∧
      st6.liveHeapObj (st.nextId + 2) = .ok ⟨st.nextId + 2, leanClosureTag, [], encodeClosureScalars ioStreamUnsupported2FnId 2 0⟩ ∧
      st6.liveHeapObj (st.nextId + 3) = .ok ⟨st.nextId + 3, leanClosureTag, [], encodeClosureScalars ioStreamUnsupported2FnId 2 0⟩ ∧
      st6.liveHeapObj (st.nextId + 4) = .ok ⟨st.nextId + 4, leanClosureTag, [], encodeClosureScalars g 1 0⟩ ∧
      st6.liveHeapObj (st.nextId + 5) = .ok ⟨st.nextId + 5, leanClosureTag, [], encodeClosureScalars p 2 0⟩ ∧
      st6.liveHeapObj (st.nextId + 6) = .ok ⟨st.nextId + 6, leanClosureTag, [], encodeClosureScalars ioStreamUnsupported1FnId 1 0⟩ ∧
      st6.liveHeapObj (st.nextId + 7) = .ok ⟨st.nextId + 7, ioStreamCtorTag,
        [.objPtr (st.nextId + 1), .objPtr (st.nextId + 2), .objPtr (st.nextId + 3),
         .objPtr (st.nextId + 4), .objPtr (st.nextId + 5), .objPtr (st.nextId + 6)], []⟩ ∧
      (st6.getObjRefCount (st.nextId + 1) = 1 ∧ st6.getObjRefCount (st.nextId + 2) = 1 ∧
       st6.getObjRefCount (st.nextId + 3) = 1 ∧ st6.getObjRefCount (st.nextId + 4) = 1 ∧
       st6.getObjRefCount (st.nextId + 5) = 1 ∧ st6.getObjRefCount (st.nextId + 6) = 1 ∧
       st6.getObjRefCount (st.nextId + 7) = 1) ∧
      (∀ id, id ≠ st.nextId + 1 → id ≠ st.nextId + 2 → id ≠ st.nextId + 3 →
             id ≠ st.nextId + 4 → id ≠ st.nextId + 5 → id ≠ st.nextId + 6 →
             id ≠ st.nextId + 7 →
             st6.getObjRefCount id = st.getObjRefCount id ∧ st6.findHeapObj id = st.findHeapObj id) ∧
      readIOWorld st6 = readIOWorld st ∧
      HeapIdsBounded st6 ∧
      HeapAcyclic st6 := by
  obtain ⟨st0, h0, hn0, hl0, hr0, hrc0, hf0, hlp0, hw0, hb0, ha0, hc0⟩ :=
    allocLeafCtor_step_io hb ha hc leanClosureTag (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  obtain ⟨st1, h1, hn1, hl1, hr1, hrc1, hf1, hlp1, hw1, hb1, ha1, hc1⟩ :=
    allocLeafCtor_step_io hb0 ha0 hc0 leanClosureTag (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  obtain ⟨st2, h2, hn2, hl2, hr2, hrc2, hf2, hlp2, hw2, hb2, ha2, hc2⟩ :=
    allocLeafCtor_step_io hb1 ha1 hc1 leanClosureTag (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  obtain ⟨st3, h3, hn3, hl3, hr3, hrc3, hf3, hlp3, hw3, hb3, ha3, hc3⟩ :=
    allocLeafCtor_step_io hb2 ha2 hc2 leanClosureTag (encodeClosureScalars g 1 0)
  obtain ⟨st4, h4, hn4, hl4, hr4, hrc4, hf4, hlp4, hw4, hb4, ha4, hc4⟩ :=
    allocLeafCtor_step_io hb3 ha3 hc3 leanClosureTag (encodeClosureScalars p 2 0)
  obtain ⟨st5, h5, hn5, hl5, hr5, hrc5, hf5, hlp5, hw5, hb5, ha5, _⟩ :=
    allocLeafCtor_step_io hb4 ha4 hc4 leanClosureTag (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  have h1n : st0.nextId + 1 = st.nextId + 2 := by omega
  have h2n : st1.nextId + 1 = st.nextId + 3 := by omega
  have h3n : st2.nextId + 1 = st.nextId + 4 := by omega
  have h4n : st3.nextId + 1 = st.nextId + 5 := by omega
  have h5n : st4.nextId + 1 = st.nextId + 6 := by omega
  have h6n : st5.nextId + 1 = st.nextId + 7 := by omega
  let fs : List Val := [.objPtr (st.nextId + 1), .objPtr (st.nextId + 2), .objPtr (st.nextId + 3),
                        .objPtr (st.nextId + 4), .objPtr (st.nextId + 5), .objPtr (st.nextId + 6)]
  obtain ⟨st6, h6⟩ : ∃ st6, st5.allocHeapCtor ioStreamCtorTag fs [] = (st5.nextId + 1, st6) :=
    ⟨(st5.allocHeapCtor ioStreamCtorTag fs []).2, rfl⟩
  have hlive6' := allocHeapCtor_live_cl hb5 ioStreamCtorTag fs []
  have hext6' := allocHeapCtor_extends_cl hb5 ioStreamCtorTag fs []
  have hb6 : HeapIdsBounded st6 := by
    have := allocHeapCtor_preserves_bounded_cl hb5 ioStreamCtorTag fs []; rw [h6] at this; exact this
  have ha6 : HeapAcyclic st6 := by
    have := allocHeapCtor_preserves_acyclic hb5 ha5 ioStreamCtorTag fs [] (fun id hid => by
      simp only [fs, List.mem_cons, List.not_mem_nil, or_false, Val.objPtr.injEq] at hid
      rcases hid with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    rw [h6] at this; exact this
  have hn6 : st6.nextId = st.nextId + 7 := by
    have : (st5.allocHeapCtor ioStreamCtorTag fs []).2.nextId = st5.nextId + 1 := rfl
    rw [h6] at this; dsimp only at this; omega
  have hl6 : st6.liveHeapObj (st.nextId + 7) = .ok ⟨st.nextId + 7, ioStreamCtorTag, fs, []⟩ := by
    rw [h6] at hlive6'; simpa only [h6n] using hlive6'.1
  have hr6 : st6.getObjRefCount (st.nextId + 7) = 1 := by
    rw [h6] at hlive6'; simpa only [h6n] using hlive6'.2
  have hlp6 : ∀ id o, st5.liveHeapObj id = .ok o → st6.liveHeapObj id = .ok o := by
    rw [h6] at hext6'; exact hext6'.2.2
  have hrc6 : ∀ id, id ≠ st.nextId + 7 → st6.getObjRefCount id = st5.getObjRefCount id := by
    intro id hne; have := allocHeapCtor_rc_ne_io (st := st5) (id := id) ioStreamCtorTag fs [] (by omega); rw [h6] at this; exact this
  have hf6 : ∀ id, id ≠ st.nextId + 7 → st6.findHeapObj id = st5.findHeapObj id := by
    intro id hne; have := allocHeapCtor_find_ne_io (st := st5) (id := id) ioStreamCtorTag fs [] (by omega); rw [h6] at this; exact this
  have hw6 : readIOWorld st6 = readIOWorld st5 := by
    have := allocHeapCtor_preserves_readIOWorld st5 ioStreamCtorTag fs []; rw [h6] at this; exact this
  have halloc : allocIOStream st g p = (st.nextId + 7, st6) := by
    unfold allocIOStream
    rw [h0]; dsimp only
    rw [h1]; dsimp only
    rw [h2]; dsimp only
    rw [h3]; dsimp only
    rw [h4]; dsimp only
    rw [h5]; dsimp only
    rw [h1n, h2n, h3n, h4n, h5n]
    change st5.allocHeapCtor ioStreamCtorTag fs [] = (st.nextId + 7, st6)
    rw [h6, h6n]
  refine ⟨st6, halloc, hn6,
    hlp6 _ _ (hlp5 _ _ (hlp4 _ _ (hlp3 _ _ (hlp2 _ _ (hlp1 _ _ hl0))))),
    hlp6 _ _ (hlp5 _ _ (hlp4 _ _ (hlp3 _ _ (hlp2 _ _ (by simpa only [h1n] using hl1))))),
    hlp6 _ _ (hlp5 _ _ (hlp4 _ _ (hlp3 _ _ (by simpa only [h2n] using hl2)))),
    hlp6 _ _ (hlp5 _ _ (hlp4 _ _ (by simpa only [h3n] using hl3))),
    hlp6 _ _ (hlp5 _ _ (by simpa only [h4n] using hl4)),
    hlp6 _ _ (by simpa only [h5n] using hl5),
    hl6,
    ⟨by rw [hrc6 _ (by omega), hrc5 _ (by omega), hrc4 _ (by omega), hrc3 _ (by omega),
            hrc2 _ (by omega), hrc1 _ (by omega), hr0],
     by rw [hrc6 _ (by omega), hrc5 _ (by omega), hrc4 _ (by omega), hrc3 _ (by omega),
            hrc2 _ (by omega), ← h1n, hr1],
     by rw [hrc6 _ (by omega), hrc5 _ (by omega), hrc4 _ (by omega), hrc3 _ (by omega),
            ← h2n, hr2],
     by rw [hrc6 _ (by omega), hrc5 _ (by omega), hrc4 _ (by omega), ← h3n, hr3],
     by rw [hrc6 _ (by omega), hrc5 _ (by omega), ← h4n, hr4],
     by rw [hrc6 _ (by omega), ← h5n, hr5],
     hr6⟩,
    fun id d1 d2 d3 d4 d5 d6 d7 =>
      ⟨by rw [hrc6 id d7, hrc5 id (by omega), hrc4 id (by omega), hrc3 id (by omega),
              hrc2 id (by omega), hrc1 id (by omega), hrc0 id d1],
       by rw [hf6 id d7, hf5 id (by omega), hf4 id (by omega), hf3 id (by omega),
              hf2 id (by omega), hf1 id (by omega), hf0 id d1]⟩,
    by rw [hw6, hw5, hw4, hw3, hw2, hw1, hw0],
    hb6, ha6⟩

/-- Helper lemma: allocating `allocIOStream st g p`, projecting field 4 (`putStr`), incrementing
    the closure, and releasing the `FS.Stream` leaves ONLY the exclusive (`rc = 1`) `putStr`
    closure allocated, with every pre-existing object in `st` 100% untouched. -/
private theorem allocIOStream_extract_putStr_io {st : HeapState}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st)
    (g p : Nat) (hp : p < 2 ^ 64) :
    let res := allocIOStream st g p
    let c4 := st.nextId + 5
    ∃ stInc stRel,
      res.1 = st.nextId + 7 ∧
      res.2.liveHeapObj res.1 = .ok
        { id := st.nextId + 7, tag := ioStreamCtorTag
          objFields := [.objPtr (st.nextId + 1), .objPtr (st.nextId + 2), .objPtr (st.nextId + 3),
                        .objPtr (st.nextId + 4), .objPtr c4, .objPtr (st.nextId + 6)]
          scalarFields := [] } ∧
      res.2.incRefObj c4 1 = .ok stInc ∧
      stInc.decRefObj res.1 1 = .ok stRel ∧
      ValRepresentsClosure stRel (.objPtr c4) p 2 [] ∧
      stRel.getObjRefCount c4 = 1 ∧
      stRel.nextId = st.nextId + 7 ∧
      (∀ id, id ≠ c4 → stRel.getObjRefCount id = st.getObjRefCount id) ∧
      (∀ id, id ≠ c4 → stRel.findHeapObj id = st.findHeapObj id) ∧
      (∀ id o, st.liveHeapObj id = .ok o → stRel.liveHeapObj id = .ok o) ∧
      readIOWorld stRel = readIOWorld st ∧
      HeapIdsBounded stRel ∧
      HeapAcyclic stRel ∧
      HeapClosed stRel := by
  dsimp only
  obtain ⟨st6, halloc, hn6, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
    ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩, hother6, hw6, hb6, ha6⟩ :=
    allocIOStream_setup_io hb ha hc g p
  have hres1 : (allocIOStream st g p).1 = st.nextId + 7 := by rw [halloc]
  have hres2 : (allocIOStream st g p).2 = st6 := by rw [halloc]
  rw [hres1, hres2]
  obtain ⟨stInc, hinc, hnidI, hobjsI, _, hselfI, hotherI⟩ :=
    incRefObj_ok_of_rc_ne_zero (st := st6) (objId := st.nextId + 5) (by omega)
  have hpropsI := incRefObj_properties hb6 ha6 hinc
  have hnidI7 : stInc.nextId = st.nextId + 7 := by omega
  have hl0I := hpropsI.1.2.2 _ _ hl0
  have hl1I := hpropsI.1.2.2 _ _ hl1
  have hl2I := hpropsI.1.2.2 _ _ hl2
  have hl3I := hpropsI.1.2.2 _ _ hl3
  have hl4I := hpropsI.1.2.2 _ _ hl4
  have hl5I := hpropsI.1.2.2 _ _ hl5
  have hl6I := hpropsI.1.2.2 _ _ hl6
  have hr0I : stInc.getObjRefCount (st.nextId + 1) = 1 := by rw [hotherI _ (by omega), hr0]
  have hr1I : stInc.getObjRefCount (st.nextId + 2) = 1 := by rw [hotherI _ (by omega), hr1]
  have hr2I : stInc.getObjRefCount (st.nextId + 3) = 1 := by rw [hotherI _ (by omega), hr2]
  have hr3I : stInc.getObjRefCount (st.nextId + 4) = 1 := by rw [hotherI _ (by omega), hr3]
  have hr4I : stInc.getObjRefCount (st.nextId + 5) = 2 := by rw [hselfI, hr4]
  have hr5I : stInc.getObjRefCount (st.nextId + 6) = 1 := by rw [hotherI _ (by omega), hr5]
  have hr6I : stInc.getObjRefCount (st.nextId + 7) = 1 := by rw [hotherI _ (by omega), hr6]
  have hnd7 : ([st.nextId + 1, st.nextId + 2, st.nextId + 3, st.nextId + 4,
                st.nextId + 5, st.nextId + 6, st.nextId + 7] : List Nat).Nodup := by
    simp [Nat.succ.injEq]
  have hfuelI : 15 ≤ stInc.releaseFuelBound := by
    have h := releaseFuelBound_ge_of_live_ids_io hnd7 (fun id hid => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hl0I⟩
      · exact ⟨_, hl1I⟩
      · exact ⟨_, hl2I⟩
      · exact ⟨_, hl3I⟩
      · exact ⟨_, hl4I⟩
      · exact ⟨_, hl5I⟩
      · exact ⟨_, hl6I⟩)
    simpa using h
  obtain ⟨f, hf⟩ : ∃ f, stInc.releaseFuelBound = f + 13 := ⟨stInc.releaseFuelBound - 13, by omega⟩
  obtain ⟨s1, hs1, hns1, hrs1, hro1, hfs1, _, hfo1, hlo1, _, hws1, hbs1, has1⟩ :=
    setObjRc_step_io hpropsI.2.1 hpropsI.2.2.1 (st.nextId + 7) 0 (by omega)
  obtain ⟨s2, hs2, hns2, hrs2, hro2, hfs2, _, hfo2, hlo2, _, hws2, hbs2, has2⟩ :=
    setObjRc_step_io hbs1 has1 (st.nextId + 1) 0 (by omega)
  obtain ⟨s3, hs3, hns3, hrs3, hro3, hfs3, _, hfo3, hlo3, _, hws3, hbs3, has3⟩ :=
    setObjRc_step_io hbs2 has2 (st.nextId + 2) 0 (by omega)
  obtain ⟨s4, hs4, hns4, hrs4, hro4, hfs4, _, hfo4, hlo4, _, hws4, hbs4, has4⟩ :=
    setObjRc_step_io hbs3 has3 (st.nextId + 3) 0 (by omega)
  obtain ⟨s5, hs5, hns5, hrs5, hro5, hfs5, _, hfo5, hlo5, _, hws5, hbs5, has5⟩ :=
    setObjRc_step_io hbs4 has4 (st.nextId + 4) 0 (by omega)
  obtain ⟨s6, hs6, hns6, hrs6, hro6, _, hfp6, hfo6, hlo6, hlp6, hws6, hbs6, has6⟩ :=
    setObjRc_step_io hbs5 has5 (st.nextId + 5) 1 (by omega)
  obtain ⟨s7, hs7, hns7, hrs7, hro7, hfs7, _, hfo7, hlo7, _, hws7, hbs7, has7⟩ :=
    setObjRc_step_io hbs6 has6 (st.nextId + 6) 0 (by omega)
  have hset6 : (stInc.setObjRc (st.nextId + 7) 1).setObjRc (st.nextId + 7) 0 = s1 := by
    rw [← hs1]; simp [HeapState.setObjRc, List.filter_filter]
  have hdecRel : stInc.decRefObj (st.nextId + 7) 1 = .ok s7 := by
    unfold HeapState.decRefObj HeapState.decRefObjFuel
    rw [hf, hr6I]
    simp only [show (1 == 0) = false by decide, show (1 < 1) = false by decide,
      show (false || decide False) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hfind6 : (stInc.setObjRc (st.nextId + 7) 1).findHeapObj (st.nextId + 7) =
        some ⟨st.nextId + 7, ioStreamCtorTag,
          [.objPtr (st.nextId + 1), .objPtr (st.nextId + 2), .objPtr (st.nextId + 3),
           .objPtr (st.nextId + 4), .objPtr (st.nextId + 5), .objPtr (st.nextId + 6)], []⟩ := by
      rw [setObjRc_findHeapObj_pos_io _ _ 1 _ (by decide)]; exact findHeapObj_of_live_io hl6I
    rw [show f + 13 = (f + 11) + 2 by omega,
        decRefValsFuel_cons_exclusive_io (setObjRc_self_io _ _ _) hfind6,
        hset6, List.append_nil]
    rw [show f + 11 = (f + 9) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro1 _ (by omega)]; exact hr0I)
          (by rw [hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl0I) rfl, hs2]
    rw [show f + 9 = (f + 7) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro2 _ (by omega), hro1 _ (by omega)]; exact hr1I)
          (by rw [hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl1I) rfl, hs3]
    rw [show f + 7 = (f + 5) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr2I)
          (by rw [hfo3 _ (by omega), hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl2I) rfl, hs4]
    rw [show f + 5 = (f + 3) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro4 _ (by omega), hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr3I)
          (by rw [hfo4 _ (by omega), hfo3 _ (by omega), hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl3I) rfl, hs5]
    rw [show f + 3 = (f + 2) + 1 by omega,
        decRefValsFuel_cons_shared_io
          (by rw [hro5 _ (by omega), hro4 _ (by omega), hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr4I), hs6]
    rw [decRefValsFuel_cons_leaf_io
          (by rw [hro6 _ (by omega), hro5 _ (by omega), hro4 _ (by omega), hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr5I)
          (by rw [hfo6 _ (by omega), hfo5 _ (by omega), hfo4 _ (by omega), hfo3 _ (by omega), hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl5I) rfl, hs7]
    cases f <;> rfl
  have hrcC4 : s7.getObjRefCount (st.nextId + 5) = 1 := by
    rw [hro7 _ (by omega), hrs6]
  have hliveC4 : s7.liveHeapObj (st.nextId + 5) =
      .ok ⟨st.nextId + 5, leanClosureTag, [], encodeClosureScalars p 2 0⟩ :=
    hlo7 _ _ (by omega) (hlp6 (by decide) _
      (hlo5 _ _ (by omega) (hlo4 _ _ (by omega) (hlo3 _ _ (by omega)
        (hlo2 _ _ (by omega) (hlo1 _ _ (by omega) hl4I))))))
  have hrcOther : ∀ id, id ≠ st.nextId + 5 → s7.getObjRefCount id = st.getObjRefCount id := by
    intro id hne4
    by_cases d6 : id = st.nextId + 6
    · rw [d6, hrs7]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
    · rw [hro7 id d6, hro6 id hne4]
      by_cases d4 : id = st.nextId + 4
      · rw [d4, hrs5]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
      · rw [hro5 id d4]
        by_cases d3 : id = st.nextId + 3
        · rw [d3, hrs4]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
        · rw [hro4 id d3]
          by_cases d2 : id = st.nextId + 2
          · rw [d2, hrs3]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
          · rw [hro3 id d2]
            by_cases d1 : id = st.nextId + 1
            · rw [d1, hrs2]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
            · rw [hro2 id d1]
              by_cases d7 : id = st.nextId + 7
              · rw [d7, hrs1]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
              · rw [hro1 id d7, hotherI id hne4]
                exact (hother6 id d1 d2 d3 d4 hne4 d6 d7).1
  have hfindOther : ∀ id, id ≠ st.nextId + 5 → s7.findHeapObj id = st.findHeapObj id := by
    intro id hne4
    by_cases d6 : id = st.nextId + 6
    · rw [d6, hfs7 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
    · rw [hfo7 id d6, hfp6 (by decide) id]
      by_cases d4 : id = st.nextId + 4
      · rw [d4, hfs5 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
      · rw [hfo5 id d4]
        by_cases d3 : id = st.nextId + 3
        · rw [d3, hfs4 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
        · rw [hfo4 id d3]
          by_cases d2 : id = st.nextId + 2
          · rw [d2, hfs3 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
          · rw [hfo3 id d2]
            by_cases d1 : id = st.nextId + 1
            · rw [d1, hfs2 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
            · rw [hfo2 id d1]
              by_cases d7 : id = st.nextId + 7
              · rw [d7, hfs1 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
              · rw [hfo1 id d7]
                have hfI : stInc.findHeapObj id = st6.findHeapObj id := by
                  simp [HeapState.findHeapObj, hobjsI]
                rw [hfI]
                exact (hother6 id d1 d2 d3 d4 hne4 d6 d7).2
  have hlivePres : ∀ id o, st.liveHeapObj id = .ok o → s7.liveHeapObj id = .ok o := by
    intro id o ho
    have hle : id ≤ st.nextId := liveHeapObj_id_le_nextId hb ho
    have hne4 : id ≠ st.nextId + 5 := by omega
    unfold HeapState.liveHeapObj at ho ⊢
    rw [hrcOther id hne4, hfindOther id hne4]
    exact ho
  have hcRel : HeapClosed s7 := by
    intro id hne
    by_cases h4 : id = st.nextId + 5
    · subst h4; exact ⟨_, hliveC4, fun _ hc' => by cases hc'⟩
    · rw [hrcOther id h4] at hne
      obtain ⟨o, ho, hch⟩ := hc id hne
      refine ⟨o, hlivePres id o ho, fun cid hcid => ?_⟩
      have hneC : cid ≠ st.nextId + 5 := by
        have := getObjRefCount_le_nextId_io hb (hch cid hcid); omega
      rw [hrcOther cid hneC]
      exact hch cid hcid
  have hrwRel : readIOWorld s7 = readIOWorld st := by
    rw [hws7, hws6, hws5, hws4, hws3, hws2, hws1, incRefObj_preserves_readIOWorld hinc, hw6]
  exact ⟨stInc, s7, rfl, hl6, hinc, hdecRel,
    ⟨by decide, by decide, by decide, hp, rfl, st.nextId + 5, _, rfl, hliveC4, rfl, rfl, rfl⟩,
    hrcC4, by omega, hrcOther, hfindOther, hlivePres, hrwRel, hbs7, has7, hcRel⟩

/-- Mirror helper for field 3 (`getLine`): allocating `allocIOStream st g p`, projecting field 3,
    incrementing the closure, and releasing the `FS.Stream` leaves ONLY the exclusive (`rc = 1`)
    `getLine` closure allocated, with every pre-existing object in `st` 100% untouched. -/
private theorem allocIOStream_extract_getLine_io {st : HeapState}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st)
    (g p : Nat) (hg : g < 2 ^ 64) :
    let res := allocIOStream st g p
    let c3 := st.nextId + 4
    ∃ stInc stRel,
      res.1 = st.nextId + 7 ∧
      res.2.liveHeapObj res.1 = .ok
        { id := st.nextId + 7, tag := ioStreamCtorTag
          objFields := [.objPtr (st.nextId + 1), .objPtr (st.nextId + 2), .objPtr (st.nextId + 3),
                        .objPtr c3, .objPtr (st.nextId + 5), .objPtr (st.nextId + 6)]
          scalarFields := [] } ∧
      res.2.incRefObj c3 1 = .ok stInc ∧
      stInc.decRefObj res.1 1 = .ok stRel ∧
      ValRepresentsClosure stRel (.objPtr c3) g 1 [] ∧
      stRel.getObjRefCount c3 = 1 ∧
      stRel.nextId = st.nextId + 7 ∧
      (∀ id, id ≠ c3 → stRel.getObjRefCount id = st.getObjRefCount id) ∧
      (∀ id, id ≠ c3 → stRel.findHeapObj id = st.findHeapObj id) ∧
      (∀ id o, st.liveHeapObj id = .ok o → stRel.liveHeapObj id = .ok o) ∧
      readIOWorld stRel = readIOWorld st ∧
      HeapIdsBounded stRel ∧
      HeapAcyclic stRel ∧
      HeapClosed stRel := by
  dsimp only
  obtain ⟨st6, halloc, hn6, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
    ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩, hother6, hw6, hb6, ha6⟩ :=
    allocIOStream_setup_io hb ha hc g p
  have hres1 : (allocIOStream st g p).1 = st.nextId + 7 := by rw [halloc]
  have hres2 : (allocIOStream st g p).2 = st6 := by rw [halloc]
  rw [hres1, hres2]
  obtain ⟨stInc, hinc, hnidI, hobjsI, _, hselfI, hotherI⟩ :=
    incRefObj_ok_of_rc_ne_zero (st := st6) (objId := st.nextId + 4) (by omega)
  have hpropsI := incRefObj_properties hb6 ha6 hinc
  have hnidI7 : stInc.nextId = st.nextId + 7 := by omega
  have hl0I := hpropsI.1.2.2 _ _ hl0
  have hl1I := hpropsI.1.2.2 _ _ hl1
  have hl2I := hpropsI.1.2.2 _ _ hl2
  have hl3I := hpropsI.1.2.2 _ _ hl3
  have hl4I := hpropsI.1.2.2 _ _ hl4
  have hl5I := hpropsI.1.2.2 _ _ hl5
  have hl6I := hpropsI.1.2.2 _ _ hl6
  have hr0I : stInc.getObjRefCount (st.nextId + 1) = 1 := by rw [hotherI _ (by omega), hr0]
  have hr1I : stInc.getObjRefCount (st.nextId + 2) = 1 := by rw [hotherI _ (by omega), hr1]
  have hr2I : stInc.getObjRefCount (st.nextId + 3) = 1 := by rw [hotherI _ (by omega), hr2]
  have hr3I : stInc.getObjRefCount (st.nextId + 4) = 2 := by rw [hselfI, hr3]
  have hr4I : stInc.getObjRefCount (st.nextId + 5) = 1 := by rw [hotherI _ (by omega), hr4]
  have hr5I : stInc.getObjRefCount (st.nextId + 6) = 1 := by rw [hotherI _ (by omega), hr5]
  have hr6I : stInc.getObjRefCount (st.nextId + 7) = 1 := by rw [hotherI _ (by omega), hr6]
  have hnd7 : ([st.nextId + 1, st.nextId + 2, st.nextId + 3, st.nextId + 4,
                st.nextId + 5, st.nextId + 6, st.nextId + 7] : List Nat).Nodup := by
    simp [Nat.succ.injEq]
  have hfuelI : 15 ≤ stInc.releaseFuelBound := by
    have h := releaseFuelBound_ge_of_live_ids_io hnd7 (fun id hid => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hl0I⟩
      · exact ⟨_, hl1I⟩
      · exact ⟨_, hl2I⟩
      · exact ⟨_, hl3I⟩
      · exact ⟨_, hl4I⟩
      · exact ⟨_, hl5I⟩
      · exact ⟨_, hl6I⟩)
    simpa using h
  obtain ⟨f, hf⟩ : ∃ f, stInc.releaseFuelBound = f + 13 := ⟨stInc.releaseFuelBound - 13, by omega⟩
  obtain ⟨s1, hs1, hns1, hrs1, hro1, hfs1, _, hfo1, hlo1, _, hws1, hbs1, has1⟩ :=
    setObjRc_step_io hpropsI.2.1 hpropsI.2.2.1 (st.nextId + 7) 0 (by omega)
  obtain ⟨s2, hs2, hns2, hrs2, hro2, hfs2, _, hfo2, hlo2, _, hws2, hbs2, has2⟩ :=
    setObjRc_step_io hbs1 has1 (st.nextId + 1) 0 (by omega)
  obtain ⟨s3, hs3, hns3, hrs3, hro3, hfs3, _, hfo3, hlo3, _, hws3, hbs3, has3⟩ :=
    setObjRc_step_io hbs2 has2 (st.nextId + 2) 0 (by omega)
  obtain ⟨s4, hs4, hns4, hrs4, hro4, hfs4, _, hfo4, hlo4, _, hws4, hbs4, has4⟩ :=
    setObjRc_step_io hbs3 has3 (st.nextId + 3) 0 (by omega)
  obtain ⟨s5, hs5, hns5, hrs5, hro5, _, hfp5, hfo5, hlo5, hlp5, hws5, hbs5, has5⟩ :=
    setObjRc_step_io hbs4 has4 (st.nextId + 4) 1 (by omega)
  obtain ⟨s6, hs6, hns6, hrs6, hro6, hfs6, _, hfo6, hlo6, _, hws6, hbs6, has6⟩ :=
    setObjRc_step_io hbs5 has5 (st.nextId + 5) 0 (by omega)
  obtain ⟨s7, hs7, hns7, hrs7, hro7, hfs7, _, hfo7, hlo7, _, hws7, hbs7, has7⟩ :=
    setObjRc_step_io hbs6 has6 (st.nextId + 6) 0 (by omega)
  have hset6 : (stInc.setObjRc (st.nextId + 7) 1).setObjRc (st.nextId + 7) 0 = s1 := by
    rw [← hs1]; simp [HeapState.setObjRc, List.filter_filter]
  have hdecRel : stInc.decRefObj (st.nextId + 7) 1 = .ok s7 := by
    unfold HeapState.decRefObj HeapState.decRefObjFuel
    rw [hf, hr6I]
    simp only [show (1 == 0) = false by decide, show (1 < 1) = false by decide,
      show (false || decide False) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hfind6 : (stInc.setObjRc (st.nextId + 7) 1).findHeapObj (st.nextId + 7) =
        some ⟨st.nextId + 7, ioStreamCtorTag,
          [.objPtr (st.nextId + 1), .objPtr (st.nextId + 2), .objPtr (st.nextId + 3),
           .objPtr (st.nextId + 4), .objPtr (st.nextId + 5), .objPtr (st.nextId + 6)], []⟩ := by
      rw [setObjRc_findHeapObj_pos_io _ _ 1 _ (by decide)]; exact findHeapObj_of_live_io hl6I
    rw [show f + 13 = (f + 11) + 2 by omega,
        decRefValsFuel_cons_exclusive_io (setObjRc_self_io _ _ _) hfind6,
        hset6, List.append_nil]
    rw [show f + 11 = (f + 9) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro1 _ (by omega)]; exact hr0I)
          (by rw [hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl0I) rfl, hs2]
    rw [show f + 9 = (f + 7) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro2 _ (by omega), hro1 _ (by omega)]; exact hr1I)
          (by rw [hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl1I) rfl, hs3]
    rw [show f + 7 = (f + 5) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr2I)
          (by rw [hfo3 _ (by omega), hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl2I) rfl, hs4]
    rw [show f + 5 = (f + 4) + 1 by omega,
        decRefValsFuel_cons_shared_io
          (by rw [hro4 _ (by omega), hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr3I), hs5]
    rw [show f + 4 = (f + 2) + 2 by omega,
        decRefValsFuel_cons_leaf_io
          (by rw [hro5 _ (by omega), hro4 _ (by omega), hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr4I)
          (by rw [hfo5 _ (by omega), hfo4 _ (by omega), hfo3 _ (by omega), hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl4I) rfl, hs6]
    rw [decRefValsFuel_cons_leaf_io
          (by rw [hro6 _ (by omega), hro5 _ (by omega), hro4 _ (by omega), hro3 _ (by omega), hro2 _ (by omega), hro1 _ (by omega)]; exact hr5I)
          (by rw [hfo6 _ (by omega), hfo5 _ (by omega), hfo4 _ (by omega), hfo3 _ (by omega), hfo2 _ (by omega), hfo1 _ (by omega)]; exact findHeapObj_of_live_io hl5I) rfl, hs7]
    cases f <;> rfl
  have hrcC3 : s7.getObjRefCount (st.nextId + 4) = 1 := by
    rw [hro7 _ (by omega), hro6 _ (by omega), hrs5]
  have hliveC3 : s7.liveHeapObj (st.nextId + 4) =
      .ok ⟨st.nextId + 4, leanClosureTag, [], encodeClosureScalars g 1 0⟩ :=
    hlo7 _ _ (by omega) (hlo6 _ _ (by omega) (hlp5 (by decide) _
      (hlo4 _ _ (by omega) (hlo3 _ _ (by omega)
        (hlo2 _ _ (by omega) (hlo1 _ _ (by omega) hl3I))))))
  have hrcOther : ∀ id, id ≠ st.nextId + 4 → s7.getObjRefCount id = st.getObjRefCount id := by
    intro id hne3
    by_cases d6 : id = st.nextId + 6
    · rw [d6, hrs7]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
    · rw [hro7 id d6]
      by_cases d5 : id = st.nextId + 5
      · rw [d5, hrs6]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
      · rw [hro6 id d5, hro5 id hne3]
        by_cases d3 : id = st.nextId + 3
        · rw [d3, hrs4]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
        · rw [hro4 id d3]
          by_cases d2 : id = st.nextId + 2
          · rw [d2, hrs3]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
          · rw [hro3 id d2]
            by_cases d1 : id = st.nextId + 1
            · rw [d1, hrs2]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
            · rw [hro2 id d1]
              by_cases d7 : id = st.nextId + 7
              · rw [d7, hrs1]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
              · rw [hro1 id d7, hotherI id hne3]
                exact (hother6 id d1 d2 d3 hne3 d5 d6 d7).1
  have hfindOther : ∀ id, id ≠ st.nextId + 4 → s7.findHeapObj id = st.findHeapObj id := by
    intro id hne3
    by_cases d6 : id = st.nextId + 6
    · rw [d6, hfs7 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
    · rw [hfo7 id d6]
      by_cases d5 : id = st.nextId + 5
      · rw [d5, hfs6 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
      · rw [hfo6 id d5, hfp5 (by decide) id]
        by_cases d3 : id = st.nextId + 3
        · rw [d3, hfs4 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
        · rw [hfo4 id d3]
          by_cases d2 : id = st.nextId + 2
          · rw [d2, hfs3 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
          · rw [hfo3 id d2]
            by_cases d1 : id = st.nextId + 1
            · rw [d1, hfs2 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
            · rw [hfo2 id d1]
              by_cases d7 : id = st.nextId + 7
              · rw [d7, hfs1 rfl, findHeapObj_none_of_gt_nextId_io hb (by omega)]
              · rw [hfo1 id d7]
                have hfI : stInc.findHeapObj id = st6.findHeapObj id := by
                  simp [HeapState.findHeapObj, hobjsI]
                rw [hfI]
                exact (hother6 id d1 d2 d3 hne3 d5 d6 d7).2
  have hlivePres : ∀ id o, st.liveHeapObj id = .ok o → s7.liveHeapObj id = .ok o := by
    intro id o ho
    have hle : id ≤ st.nextId := liveHeapObj_id_le_nextId hb ho
    have hne3 : id ≠ st.nextId + 4 := by omega
    unfold HeapState.liveHeapObj at ho ⊢
    rw [hrcOther id hne3, hfindOther id hne3]
    exact ho
  have hcRel : HeapClosed s7 := by
    intro id hne
    by_cases h3 : id = st.nextId + 4
    · subst h3; exact ⟨_, hliveC3, fun _ hc' => by cases hc'⟩
    · rw [hrcOther id h3] at hne
      obtain ⟨o, ho, hch⟩ := hc id hne
      refine ⟨o, hlivePres id o ho, fun cid hcid => ?_⟩
      have hneC : cid ≠ st.nextId + 4 := by
        have := getObjRefCount_le_nextId_io hb (hch cid hcid); omega
      rw [hrcOther cid hneC]
      exact hch cid hcid
  have hrwRel : readIOWorld s7 = readIOWorld st := by
    rw [hws7, hws6, hws5, hws4, hws3, hws2, hws1, incRefObj_preserves_readIOWorld hinc, hw6]
  exact ⟨stInc, s7, rfl, hl6, hinc, hdecRel,
    ⟨by decide, by decide, by decide, hg, rfl, st.nextId + 4, _, rfl, hliveC3, rfl, rfl, rfl⟩,
    hrcC3, by omega, hrcOther, hfindOther, hlivePres, hrwRel, hbs7, has7, hcRel⟩

theorem rtIOPrimHandlePutStr_stdout_sound {st : HeapState} (hb : HeapIdsBounded st)
    {hVal : Val} {strId : Nat} {s : String} {w : IOWorld}
    (hh : ValRepresentsIOHandle st hVal ioStdoutHandleId)
    (hs : st.readStr strId = .ok s)
    (hw : readIOWorld st = .ok w) :
    ∃ resId st',
      rtIOPrimHandlePutStr [hVal, .objPtr strId] st = .ok (.objPtr resId, st') ∧
      ValRepresentsIOResultOk st' (.objPtr resId) ioWorldTokenVal ∧
      readIOWorld st' = .ok (w.appendOut .stdout s) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let st1 := writeIOWorld st (w.appendOut .stdout s)
  have hb1 : HeapIdsBounded st1 := writeIOWorld_preserves_bounded hb _
  have hext1 : HeapExtends st st1 := writeIOWorld_preserves_heapExtends st _
  let p := st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
  have hlive := allocHeapCtor_live hb1 ioResultOkTag [ioWorldTokenVal] []
  have hext2 := allocHeapCtor_extends hb1 ioResultOkTag [ioWorldTokenVal] []
  have hb2 := allocHeapCtor_preserves_bounded hb1 ioResultOkTag [ioWorldTokenVal] []
  refine ⟨p.1, p.2, ?_, ?_, ?_, heapExtends_trans hext1 hext2, hb2⟩
  · simp [rtIOPrimHandlePutStr, decodeIOHandle_of_represents hh, strArg, hs, hw, st1, p]
  · exact ⟨by decide, p.1, ⟨p.1, ioResultOkTag, [ioWorldTokenVal], []⟩, rfl, hlive.1, rfl, rfl, rfl⟩
  · rw [allocHeapCtor_preserves_readIOWorld, readIOWorld_writeIOWorld]

theorem rtIOPrimHandlePutStr_stderr_sound {st : HeapState} (hb : HeapIdsBounded st)
    {hVal : Val} {strId : Nat} {s : String} {w : IOWorld}
    (hh : ValRepresentsIOHandle st hVal ioStderrHandleId)
    (hs : st.readStr strId = .ok s)
    (hw : readIOWorld st = .ok w) :
    ∃ resId st',
      rtIOPrimHandlePutStr [hVal, .objPtr strId] st = .ok (.objPtr resId, st') ∧
      ValRepresentsIOResultOk st' (.objPtr resId) ioWorldTokenVal ∧
      readIOWorld st' = .ok (w.appendOut .stderr s) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let st1 := writeIOWorld st (w.appendOut .stderr s)
  have hb1 : HeapIdsBounded st1 := writeIOWorld_preserves_bounded hb _
  have hext1 : HeapExtends st st1 := writeIOWorld_preserves_heapExtends st _
  let p := st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
  have hlive := allocHeapCtor_live hb1 ioResultOkTag [ioWorldTokenVal] []
  have hext2 := allocHeapCtor_extends hb1 ioResultOkTag [ioWorldTokenVal] []
  have hb2 := allocHeapCtor_preserves_bounded hb1 ioResultOkTag [ioWorldTokenVal] []
  refine ⟨p.1, p.2, ?_, ?_, ?_, heapExtends_trans hext1 hext2, hb2⟩
  · simp [rtIOPrimHandlePutStr, decodeIOHandle_of_represents hh, strArg, hs, hw,
      ioStderrHandleId, ioStdoutHandleId, st1, p]
  · exact ⟨by decide, p.1, ⟨p.1, ioResultOkTag, [ioWorldTokenVal], []⟩, rfl, hlive.1, rfl, rfl, rfl⟩
  · rw [allocHeapCtor_preserves_readIOWorld, readIOWorld_writeIOWorld]

/-- Fail-closed rejection of non-stdout/stderr handles in `lean_io_prim_handle_put_str`
    (`docs/H3_RUNTIME_OBJECTS.md` §3.6). -/
theorem rtIOPrimHandlePutStr_unsupported_handle {st : HeapState}
    {hVal : Val} {hid strId : Nat} {s : String} {w : IOWorld}
    (hh : ValRepresentsIOHandle st hVal hid)
    (hneOut : hid ≠ ioStdoutHandleId) (hneErr : hid ≠ ioStderrHandleId)
    (hs : st.readStr strId = .ok s) (hw : readIOWorld st = .ok w) :
    rtIOPrimHandlePutStr [hVal, .objPtr strId] st =
      .error (.unsupportedCall "lean_io_prim_handle_put_str") := by
  have h1 : (hid == ioStdoutHandleId) = false := beq_false_of_ne hneOut
  have h2 : (hid == ioStderrHandleId) = false := beq_false_of_ne hneErr
  simp [rtIOPrimHandlePutStr, decodeIOHandle_of_represents hh, strArg, hs, hw, h1, h2]

theorem rtIOPrimHandleGetLine_stdin_sound {st : HeapState} (hb : HeapIdsBounded st)
    {hVal : Val} {w : IOWorld}
    (hh : ValRepresentsIOHandle st hVal ioStdinHandleId)
    (hw : readIOWorld st = .ok w) :
    ∃ resId strId st',
      rtIOPrimHandleGetLine [hVal] st = .ok (.objPtr resId, st') ∧
      ValRepresentsIOResultOk st' (.objPtr resId) (.objPtr strId) ∧
      st'.readStr strId = .ok w.popIn.1 ∧
      readIOWorld st' = .ok w.popIn.2 ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let line := w.popIn.1
  let w' := w.popIn.2
  let st1 := writeIOWorld st w'
  have hb1 : HeapIdsBounded st1 := writeIOWorld_preserves_bounded hb w'
  have hext1 : HeapExtends st st1 := writeIOWorld_preserves_heapExtends st w'
  let ps := st1.allocStr line
  have hstrLive : ps.2.readStr ps.1 = .ok line := (readStr_allocStr st1 line).1
  have hext2 : HeapExtends st1 ps.2 :=
    allocHeapCtor_extends hb1 strTag [] [bytesVal (utf8Layout line).data]
  have hb2 : HeapIdsBounded ps.2 :=
    allocHeapCtor_preserves_bounded hb1 strTag [] [bytesVal (utf8Layout line).data]
  let pr := ps.2.allocHeapCtor ioResultOkTag [.objPtr ps.1] []
  have hlive := allocHeapCtor_live hb2 ioResultOkTag [.objPtr ps.1] []
  have hext3 := allocHeapCtor_extends hb2 ioResultOkTag [.objPtr ps.1] []
  have hb3 := allocHeapCtor_preserves_bounded hb2 ioResultOkTag [.objPtr ps.1] []
  refine ⟨pr.1, ps.1, pr.2, ?_, ?_, readStr_mono hext3 hstrLive, ?_,
    heapExtends_trans (heapExtends_trans hext1 hext2) hext3, hb3⟩
  · simp [rtIOPrimHandleGetLine, decodeIOHandle_of_represents hh, hw, line, w', st1, ps, pr]
  · exact ⟨rfl, pr.1, ⟨pr.1, ioResultOkTag, [.objPtr ps.1], []⟩, rfl, hlive.1, rfl, rfl, rfl⟩
  · rw [allocHeapCtor_preserves_readIOWorld, allocStr_preserves_readIOWorld,
      readIOWorld_writeIOWorld]

/-- Fail-closed rejection of non-stdin handles in `lean_io_prim_handle_get_line`. -/
theorem rtIOPrimHandleGetLine_unsupported_handle {st : HeapState}
    {hVal : Val} {hid : Nat} {w : IOWorld}
    (hh : ValRepresentsIOHandle st hVal hid)
    (hneIn : hid ≠ ioStdinHandleId) (hw : readIOWorld st = .ok w) :
    rtIOPrimHandleGetLine [hVal] st =
      .error (.unsupportedCall "lean_io_prim_handle_get_line") := by
  have h1 : (hid == ioStdinHandleId) = false := beq_false_of_ne hneIn
  simp [rtIOPrimHandleGetLine, decodeIOHandle_of_represents hh, hw, h1]

/-! ## 6. ABI conformance, scope-exit RC release, `lowerIOAction_sound`, & corollaries -/

theorem lowerIOActionInto_externCallsIOAbiConformant (resVar tmp : VarId) (ren : IOVarRename)
    (act : IOAction) (k : LNIRCode) (hk : externCallsIOAbiConformant k) :
    externCallsIOAbiConformant (lowerIOActionInto resVar tmp ren act k) := by
  induction act generalizing resVar tmp ren k with
  | pureUnit =>
    exact ⟨Or.inl ⟨.ioMkWorld, rfl, rfl⟩, Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureU64 _ =>
    exact ⟨Or.inl ⟨.boxUInt64, rfl, rfl⟩, Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureU32 _ =>
    exact ⟨Or.inl ⟨.box, rfl, rfl⟩, Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureBool _ =>
    exact ⟨Or.inl ⟨.box, rfl, rfl⟩, Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureStr s =>
    exact ⟨Or.inr (Or.inr ⟨s, rfl, rfl⟩), Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureVar _ =>
    exact ⟨Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | throwUser _ =>
    exact ⟨Or.inl ⟨.mkIoUserError, rfl, rfl⟩, Or.inl ⟨.ioResultMkError, rfl, rfl⟩, hk⟩
  | throwErr _ =>
    exact ⟨Or.inl ⟨.ioResultMkError, rfl, rfl⟩, hk⟩
  | errMessage _ =>
    exact ⟨Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | showError _ =>
    exact ⟨Or.inl ⟨.ioResultMkError, rfl, rfl⟩, Or.inl ⟨.ioResultShowError, rfl, rfl⟩,
      Or.inl ⟨.ioMkWorld, rfl, rfl⟩, Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | markEndInit =>
    exact ⟨Or.inl ⟨.ioMarkEndInit, rfl, rfl⟩, Or.inl ⟨.ioMkWorld, rfl, rfl⟩,
      Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | putStr ch _ =>
    cases ch
    · exact ⟨Or.inl ⟨.getStdout, rfl, rfl⟩, Or.inl ⟨.ioMkWorld, rfl, rfl⟩,
        Or.inr (Or.inl ⟨.apply2, rfl, rfl⟩), hk⟩
    · exact ⟨Or.inl ⟨.getStderr, rfl, rfl⟩, Or.inl ⟨.ioMkWorld, rfl, rfl⟩,
        Or.inr (Or.inl ⟨.apply2, rfl, rfl⟩), hk⟩
  | getLine =>
    exact ⟨Or.inl ⟨.getStdin, rfl, rfl⟩, Or.inl ⟨.ioMkWorld, rfl, rfl⟩,
      Or.inr (Or.inl ⟨.apply1, rfl, rfl⟩), hk⟩
  | bind dst act1 act2 ih1 ih2 =>
    apply ih1
    exact ⟨Or.inl ⟨.ioResultIsOk, rfl, rfl⟩,
      ⟨Or.inl ⟨.ioResultTakeValue, rfl, rfl⟩, ih2 _ _ _ _ hk⟩, hk⟩
  | tryCatch errVar act1 handler ih1 ih2 =>
    apply ih1
    exact ⟨Or.inl ⟨.ioResultIsError, rfl, rfl⟩,
      ⟨Or.inl ⟨.ioResultGetError, rfl, rfl⟩, ih2 _ _ _ _ hk⟩, hk⟩
  | ite _ t e iht ihe =>
    exact ⟨Or.inl ⟨.unbox, rfl, rfl⟩, iht _ _ _ _ hk, ihe _ _ _ _ hk⟩

/-- Every extern call emitted by `lowerIOAction` conforms to its exact `lean.h` v4.35.0 ABI
    operand count (guaranteeing complete `IO.RealWorld` erasure). -/
theorem lowerIOAction_externCallsIOAbiConformant (bound : VarId) (act : IOAction) :
    externCallsIOAbiConformant (lowerIOAction bound act) :=
  lowerIOActionInto_externCallsIOAbiConformant bound (bound + 1) id act (.ret bound) trivial

theorem valRefinesIOSrc_mono {st st' : HeapState} (hext : HeapLiveExtends st st')
    {sv : IOSrcVal} {v : Val} (h : ValRefinesIOSrc st sv v) :
    ValRefinesIOSrc st' sv v := by
  cases sv with
  | unit => exact h
  | u64 _ => exact valRepresentsBoxedUInt64_mono hext h
  | u32 _ => exact h
  | bool _ => exact h
  | str s =>
    obtain ⟨strId, rfl, hstr⟩ := h
    exact ⟨strId, rfl, readStr_mono_live hext hstr⟩
  | ioErr msg => exact valRepresentsIOUserError_mono hext h

theorem valRefinesIOSrc_isLeanObjVal {st : HeapState} {sv : IOSrcVal} {v : Val}
    (h : ValRefinesIOSrc st sv v) : isLeanObjVal v = true := by
  cases sv with
  | unit => subst h; decide
  | u64 _ => obtain ⟨_, _, rfl, _⟩ := h; rfl
  | u32 c => subst h; exact (ioBoxedUInt32Val_sound c).1
  | bool b => subst h; exact (ioBoxedBoolVal_sound b).1
  | str _ => obtain ⟨_, rfl, _⟩ := h; rfl
  | ioErr _ => obtain ⟨_, _, _, rfl, _⟩ := h; rfl

theorem valRefinesIOSrc_wfField {st : HeapState} {sv : IOSrcVal} {v : Val}
    (h : ValRefinesIOSrc st sv v) : v.wfField = true := by
  cases sv with
  | unit => subst h; decide
  | u64 _ => obtain ⟨_, _, rfl, _⟩ := h; rfl
  | u32 c => subst h; exact (ioBoxedUInt32Val_sound c).2.2
  | bool b => subst h; exact (ioBoxedBoolVal_sound b).2.2.1
  | str _ => obtain ⟨_, rfl, _⟩ := h; rfl
  | ioErr _ => obtain ⟨_, _, _, rfl, _⟩ := h; rfl

theorem envRefinesIOSrc_empty (bound : VarId) (st : HeapState) :
    EnvRefinesIOSrc bound st IOSrcEnv.empty VarEnv.empty := by
  intro x sv h; cases h

private theorem readStr_liveHeapObj_io {st : HeapState} {strId : Nat} {s : String}
    (h : st.readStr strId = .ok s) :
    ∃ o, st.liveHeapObj strId = .ok o ∧ o.tag = strTag ∧ o.objFields = [] := by
  unfold HeapState.readStr at h
  split at h
  · cases h
  · next hrc =>
    cases hf : st.findHeapObj strId with
    | none => rw [hf] at h; cases h
    | some o =>
      rw [hf] at h
      dsimp only at h
      have hlive : st.liveHeapObj strId = .ok o := by
        unfold HeapState.liveHeapObj; simp [beq_false_of_ne hrc, hf]
      cases hs : o.str? with
      | none => rw [hs] at h; cases h
      | some s' =>
        unfold HeapObj.str? at hs
        split at hs
        · next hcond => exact ⟨o, hlive, hcond.1, hcond.2⟩
        · cases hs

private theorem valRefinesIOResult_after_setObjRc_pos {st : HeapState} {res : IOSrcResult}
    {v : Val} {objId rc : Nat}
    (hres : ValRefinesIOResult st res v) (hpos : rc ≠ 0)
    (hneKeep : ∀ keepId, v = .objPtr keepId → objId ≠ keepId) :
    ValRefinesIOResult (st.setObjRc objId rc) res v := by
  cases res with
  | ok sv w =>
    obtain ⟨hw, keepId, payload, rfl, hrc1, ⟨hobj, oid, o, hEq, hlive, htag, hof, hsf⟩, href⟩ := hres
    cases hEq
    have hne := hneKeep keepId rfl
    refine ⟨by rw [setObjRc_preserves_readIOWorld, hw], keepId, payload, rfl,
      by rw [setObjRc_other_io st objId rc keepId (Ne.symm hne)]; exact hrc1,
      ⟨hobj, keepId, o, rfl, setObjRc_liveHeapObj_pos_io hpos hlive, htag, hof, hsf⟩, ?_⟩
    cases sv with
    | unit => exact href
    | u32 _ => exact href
    | bool _ => exact href
    | u64 u =>
      obtain ⟨bid, ob, rfl, hlb, htb, hofb, hsfb⟩ := href
      exact ⟨bid, ob, rfl, setObjRc_liveHeapObj_pos_io hpos hlb, htb, hofb, hsfb⟩
    | str s =>
      obtain ⟨sid, rfl, hstr⟩ := href
      refine ⟨sid, rfl, ?_⟩
      unfold HeapState.readStr at hstr ⊢
      by_cases hs : sid = objId
      · subst hs
        rw [setObjRc_self_io, setObjRc_findHeapObj_pos_io st sid rc sid hpos]
        split at hstr
        · cases hstr
        · simp [hpos, hstr]
      · rw [setObjRc_other_io st objId rc sid hs, setObjRc_findHeapObj_other_io st objId rc sid hs]
        exact hstr
    | ioErr msg =>
      obtain ⟨eid, oe, sid, rfl, hle, hte, hofe, hsfe, hstr⟩ := href
      refine ⟨eid, oe, sid, rfl, setObjRc_liveHeapObj_pos_io hpos hle, hte, hofe, hsfe, ?_⟩
      unfold HeapState.readStr at hstr ⊢
      by_cases hs : sid = objId
      · subst hs
        rw [setObjRc_self_io, setObjRc_findHeapObj_pos_io st sid rc sid hpos]
        split at hstr
        · cases hstr
        · simp [hpos, hstr]
      · rw [setObjRc_other_io st objId rc sid hs, setObjRc_findHeapObj_other_io st objId rc sid hs]
        exact hstr
  | error msg w =>
    obtain ⟨hw, keepId, errVal, rfl, hrc1, ⟨hobj, oid, o, hEq, hlive, htag, hof, hsf⟩,
      ⟨eid, oe, sid, rfl, hle, hte, hofe, hsfe, hstr⟩⟩ := hres
    cases hEq
    have hne := hneKeep keepId rfl
    refine ⟨by rw [setObjRc_preserves_readIOWorld, hw], keepId, .objPtr eid, rfl,
      by rw [setObjRc_other_io st objId rc keepId (Ne.symm hne)]; exact hrc1,
      ⟨hobj, keepId, o, rfl, setObjRc_liveHeapObj_pos_io hpos hlive, htag, hof, hsf⟩,
      ⟨eid, oe, sid, rfl, setObjRc_liveHeapObj_pos_io hpos hle, hte, hofe, hsfe, ?_⟩⟩
    unfold HeapState.readStr at hstr ⊢
    by_cases hs : sid = objId
    · subst hs
      rw [setObjRc_self_io, setObjRc_findHeapObj_pos_io st sid rc sid hpos]
      split at hstr
      · cases hstr
      · simp [hpos, hstr]
    · rw [setObjRc_other_io st objId rc sid hs, setObjRc_findHeapObj_other_io st objId rc sid hs]
      exact hstr

private theorem valRefinesIOResult_after_setObjRc_zero {st : HeapState} {res : IOSrcResult}
    {v : Val} {objId : Nat}
    (hres : ValRefinesIOResult st res v)
    (hclosed' : HeapClosed (st.setObjRc objId 0))
    (hneKeep : ∀ keepId, v = .objPtr keepId → objId ≠ keepId) :
    ValRefinesIOResult (st.setObjRc objId 0) res v := by
  have hlive_of_rc : ∀ id o, st.liveHeapObj id = .ok o → (st.setObjRc objId 0).getObjRefCount id ≠ 0 →
      (st.setObjRc objId 0).liveHeapObj id = .ok o := by
    intro id o ho hpos
    have hne : id ≠ objId := fun h => hpos (by subst h; exact setObjRc_self_io st id 0)
    exact setObjRc_liveHeapObj_other_io hne ho
  have hstr_of_rc : ∀ sid s, st.readStr sid = .ok s → (st.setObjRc objId 0).getObjRefCount sid ≠ 0 →
      (st.setObjRc objId 0).readStr sid = .ok s := by
    intro sid s hstr hpos
    have hne : sid ≠ objId := fun h => hpos (by subst h; exact setObjRc_self_io st sid 0)
    unfold HeapState.readStr at hstr ⊢
    rw [setObjRc_other_io st objId 0 sid hne, setObjRc_findHeapObj_other_io st objId 0 sid hne]
    exact hstr
  cases res with
  | ok sv w =>
    obtain ⟨hw, keepId, payload, rfl, hrc1, ⟨hobj, oid, o, hEq, hlive, htag, hof, hsf⟩, href⟩ := hres
    cases hEq
    have hne := hneKeep keepId rfl
    have hrcKeep' : (st.setObjRc objId 0).getObjRefCount keepId = 1 := by
      rw [setObjRc_other_io st objId 0 keepId (Ne.symm hne)]; exact hrc1
    have hliveKeep' := setObjRc_liveHeapObj_other_io (rc := 0) (Ne.symm hne) hlive
    obtain ⟨oK, hoK, hchK⟩ := hclosed' keepId (by omega)
    rw [hliveKeep'] at hoK; cases hoK
    refine ⟨by rw [setObjRc_preserves_readIOWorld, hw], keepId, payload, rfl, hrcKeep',
      ⟨hobj, keepId, o, rfl, hliveKeep', htag, hof, hsf⟩, ?_⟩
    cases sv with
    | unit => exact href
    | u32 _ => exact href
    | bool _ => exact href
    | u64 u =>
      obtain ⟨bid, ob, rfl, hlb, htb, hofb, hsfb⟩ := href
      have hrcB := hchK bid (by simp [hof])
      exact ⟨bid, ob, rfl, hlive_of_rc bid ob hlb hrcB, htb, hofb, hsfb⟩
    | str s =>
      obtain ⟨sid, rfl, hstr⟩ := href
      have hrcS := hchK sid (by simp [hof])
      exact ⟨sid, rfl, hstr_of_rc sid s hstr hrcS⟩
    | ioErr msg =>
      obtain ⟨eid, oe, sid, rfl, hle, hte, hofe, hsfe, hstr⟩ := href
      have hrcE := hchK eid (by simp [hof])
      have hliveE' := hlive_of_rc eid oe hle hrcE
      obtain ⟨oE', hoE', hchE⟩ := hclosed' eid hrcE
      rw [hliveE'] at hoE'; cases hoE'
      have hrcS := hchE sid (by simp [hofe])
      exact ⟨eid, oe, sid, rfl, hliveE', hte, hofe, hsfe, hstr_of_rc sid msg hstr hrcS⟩
  | error msg w =>
    obtain ⟨hw, keepId, errVal, rfl, hrc1, ⟨hobj, oid, o, hEq, hlive, htag, hof, hsf⟩,
      ⟨eid, oe, sid, rfl, hle, hte, hofe, hsfe, hstr⟩⟩ := hres
    cases hEq
    have hne := hneKeep keepId rfl
    have hrcKeep' : (st.setObjRc objId 0).getObjRefCount keepId = 1 := by
      rw [setObjRc_other_io st objId 0 keepId (Ne.symm hne)]; exact hrc1
    have hliveKeep' := setObjRc_liveHeapObj_other_io (rc := 0) (Ne.symm hne) hlive
    obtain ⟨oK, hoK, hchK⟩ := hclosed' keepId (by omega)
    rw [hliveKeep'] at hoK; cases hoK
    have hrcE := hchK eid (by simp [hof])
    have hliveE' := hlive_of_rc eid oe hle hrcE
    obtain ⟨oE', hoE', hchE⟩ := hclosed' eid hrcE
    rw [hliveE'] at hoE'; cases hoE'
    have hrcS := hchE sid (by simp [hofe])
    exact ⟨by rw [setObjRc_preserves_readIOWorld, hw], keepId, .objPtr eid, rfl, hrcKeep',
      ⟨hobj, keepId, o, rfl, hliveKeep', htag, hof, hsf⟩,
      ⟨eid, oe, sid, rfl, hliveE', hte, hofe, hsfe, hstr_of_rc sid msg hstr hrcS⟩⟩

/-- Unified scope-exit RC release theorem for `.decRef freshDst 1` / `.decRef freshErr 1`:
    releases a single owned `IOSrcVal` (`vDrop`) while preserving `vKeep`'s `ValRefinesIOResult`,
    `HeapLiveExtends st0 st'`, `OwnedWithFrame st0 st' (fun _ => 0) [vKeep]`, `HeapIdsBounded`,
    `HeapAcyclic`, `HeapClosed`, and `readIOWorld`. -/
private theorem decRefVal_scope_exit_io {st0 st : HeapState} {sv : IOSrcVal} {res : IOSrcResult}
    {vDrop vKeep : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc0 : HeapClosed st0) (hc : HeapClosed st)
    (hext0 : HeapLiveExtends st0 st)
    (hown : OwnedWithFrame st0 st (fun _ => 0) [vDrop, vKeep])
    (hdrop : ValRefinesIOSrc st sv vDrop)
    (hkeep : ValRefinesIOResult st res vKeep) :
    ∃ st',
      decRefVal st vDrop = .ok st' ∧
      ValRefinesIOResult st' res vKeep ∧
      HeapLiveExtends st0 st' ∧
      OwnedWithFrame st0 st' (fun _ => 0) [vKeep] ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      HeapClosed st' := by
  have hkeepPtr : ∃ keepId, vKeep = .objPtr keepId ∧ st.getObjRefCount keepId = 1 := by
    cases res with
    | ok _ _ => obtain ⟨_, kid, _, rfl, hrc1, _, _⟩ := hkeep; exact ⟨kid, rfl, hrc1⟩
    | error _ _ => obtain ⟨_, kid, _, rfl, hrc1, _, _⟩ := hkeep; exact ⟨kid, rfl, hrc1⟩
  obtain ⟨keepId, hvKeepEq, hrcKeep1⟩ := hkeepPtr
  have hdropNeKeep : vDrop ≠ .objPtr keepId := by
    intro hEq
    have h := hown keepId
    rw [hEq, hvKeepEq] at h
    simp only [objPtrCount, beq_self_eq_true, ↓reduceIte] at h
    omega
  -- Helper for leaf object release (`objFields = []`)
  have hLeafCase : ∀ (pid : Nat) (op : HeapObj),
      vDrop = .objPtr pid → st.liveHeapObj pid = .ok op → op.objFields = [] →
      ∃ st',
        decRefVal st vDrop = .ok st' ∧
        ValRefinesIOResult st' res vKeep ∧
        HeapLiveExtends st0 st' ∧
        OwnedWithFrame st0 st' (fun _ => 0) [vKeep] ∧
        HeapIdsBounded st' ∧ HeapAcyclic st' ∧ HeapClosed st' := by
    intro pid op hEq hliveP hofP
    subst hEq
    have hnePK : pid ≠ keepId := fun h => hdropNeKeep (by subst h; rfl)
    have hrcPPos : st.getObjRefCount pid ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveP
    have hleP : pid ≤ st.nextId := liveHeapObj_id_le_nextId hb hliveP
    by_cases hgt : 1 < st.getObjRefCount pid
    · obtain ⟨st', hdec, hnid', hobjs', hself', hother', hliveAll', hb', ha'⟩ :=
        decRefObj_shared_properties hb ha hgt
      have hst'Eq : st' = st.setObjRc pid (st.getObjRefCount pid - 1) := by
        unfold HeapState.decRefObj HeapState.decRefObjFuel at hdec
        have h0 : (st.getObjRefCount pid == 0) = false := beq_false_of_ne (by omega)
        have hng : ¬ (1 > st.getObjRefCount pid) := by omega
        simp [h0, hng, hgt] at hdec
        exact hdec.symm
      have hpos' : st.getObjRefCount pid - 1 ≠ 0 := by omega
      have hfir' : ∀ cid, freshInternalRefs st0 st' cid = freshInternalRefs st0 st cid := by
        intro cid; rw [hst'Eq]; exact setObjRc_pos_freshInternalRefs_io hrcPPos hpos' cid
      have hown' : OwnedWithFrame st0 st' (fun _ => 0) [vKeep] := by
        intro id
        have hp := hown id
        rw [hfir' id]
        by_cases heq : id = pid
        · subst heq
          have hcnt : objPtrCount id [.objPtr id, vKeep] = 1 + objPtrCount id [vKeep] := by
            simp [objPtrCount]
          rw [hcnt] at hp; rw [hself']; omega
        · rw [hother' id heq]
          have hbeq : (pid == id) = false := beq_false_of_ne (Ne.symm heq)
          have hcnt : objPtrCount id [.objPtr pid, vKeep] = objPtrCount id [vKeep] := by
            simp [objPtrCount, hbeq]
          rw [hcnt] at hp; exact hp
      have hext0' : HeapLiveExtends st0 st' := by
        refine ⟨by rw [hnid']; exact hext0.1, ?_, fun id o ho => hliveAll' id o (hext0.2.2 id o ho)⟩
        intro id
        have h := hown' id
        omega
      have hc' : HeapClosed st' := by
        rw [hst'Eq]; exact setObjRc_pos_preserves_closed_io hc hpos' hrcPPos
      have hkeep' : ValRefinesIOResult st' res vKeep := by
        rw [hst'Eq]
        exact valRefinesIOResult_after_setObjRc_pos hkeep hpos'
          (fun kid hvk => by rw [hvKeepEq] at hvk; cases hvk; exact hnePK)
      exact ⟨st', by simp [decRefVal, hdec], hkeep', hext0', hown', hb', ha', hc'⟩
    · have hrcP1 : st.getObjRefCount pid = 1 := by omega
      have hpSelf := hown pid
      have hcntSelf : objPtrCount pid [.objPtr pid, vKeep] = 1 + objPtrCount pid [vKeep] := by
        simp [objPtrCount]
      rw [hcntSelf, hrcP1] at hpSelf
      have hrc0P : st0.getObjRefCount pid = 0 := by omega
      have hnoFreshP : freshInternalRefs st0 st pid = 0 := by omega
      have hcntKeepP : objPtrCount pid [vKeep] = 0 := by omega
      have hdec := decRefObj_exclusive_leaf_io hliveP hrcP1 hofP
      let st' := st.setObjRc pid 0
      have hfir' : ∀ cid, freshInternalRefs st0 st' cid = freshInternalRefs st0 st cid := by
        intro cid
        have h := setObjRc_zero_freshInternalRefs_io hb hliveP hrc0P hrcPPos cid
        simp [hofP, objPtrCount] at h
        exact h.symm
      have hown' : OwnedWithFrame st0 st' (fun _ => 0) [vKeep] := by
        intro id
        have hp := hown id
        rw [hfir' id]
        by_cases heq : id = pid
        · subst heq
          simp only [st', setObjRc_self_io, hrc0P, hnoFreshP, hcntKeepP]
          omega
        · simp only [st', setObjRc_other_io st pid 0 id heq]
          have hbeq : (pid == id) = false := beq_false_of_ne (Ne.symm heq)
          have hcnt : objPtrCount id [.objPtr pid, vKeep] = objPtrCount id [vKeep] := by
            simp [objPtrCount, hbeq]
          rw [hcnt] at hp; exact hp
      have hext0' : HeapLiveExtends st0 st' := by
        refine ⟨by simp [st', setObjRc_nextId_io, hext0.1], ?_, ?_⟩
        · intro id; have := hown' id; omega
        · intro id o ho
          have hne : id ≠ pid := fun h => liveHeapObj_rc_ne_zero_cl ho (h ▸ hrc0P)
          exact setObjRc_liveHeapObj_other_io hne (hext0.2.2 id o ho)
      have hb' : HeapIdsBounded st' := setObjRc_preserves_bounded_io hb hleP
      have ha' : HeapAcyclic st' := setObjRc_preserves_acyclic_io ha pid 0
      have hc' : HeapClosed st' := setObjRc_zero_preserves_closed_io hb hc0 hc hext0 hrc0P hnoFreshP
      have hkeep' : ValRefinesIOResult st' res vKeep :=
        valRefinesIOResult_after_setObjRc_zero hkeep hc'
          (fun kid hvk => by rw [hvKeepEq] at hvk; cases hvk; exact hnePK)
      exact ⟨st', by simp [decRefVal, hdec, st'], hkeep', hext0', hown', hb', ha', hc'⟩
  cases sv with
  | unit =>
    have hEq : vDrop = ioWorldTokenVal := hdrop
    subst hEq
    refine ⟨st, rfl, hkeep, hext0, ?_, hb, ha, hc⟩
    intro id; have h := hown id; simpa [ioWorldTokenVal, objPtrCount] using h
  | u32 c =>
    have hEq : vDrop = ioBoxedUInt32Val c := hdrop
    subst hEq
    refine ⟨st, rfl, hkeep, hext0, ?_, hb, ha, hc⟩
    intro id; have h := hown id; simpa [ioBoxedUInt32Val, objPtrCount] using h
  | bool b =>
    have hEq : vDrop = ioBoxedBoolVal b := hdrop
    subst hEq
    refine ⟨st, rfl, hkeep, hext0, ?_, hb, ha, hc⟩
    intro id; have h := hown id; simpa [ioBoxedBoolVal, objPtrCount] using h
  | u64 w =>
    obtain ⟨pid, op, hEq, hliveP, _, hofP, _⟩ := hdrop
    exact hLeafCase pid op hEq hliveP hofP
  | str s =>
    obtain ⟨sid, hEq, hstr⟩ := hdrop
    obtain ⟨os, hliveS, _, hofS⟩ := readStr_liveHeapObj_io hstr
    exact hLeafCase sid os hEq hliveS hofS
  | ioErr msg =>
    obtain ⟨eid, oe, sid, hEq, hliveE, _, hofE, _, hstr⟩ := hdrop
    subst hEq
    obtain ⟨os, hliveS, _, hofS⟩ := readStr_liveHeapObj_io hstr
    have hneEK : eid ≠ keepId := fun h => hdropNeKeep (by subst h; rfl)
    have hrcEPos : st.getObjRefCount eid ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveE
    have hleE : eid ≤ st.nextId := liveHeapObj_id_le_nextId hb hliveE
    have hmemE := liveHeapObj_mem_heapObjs hliveE
    have hoidE : oe.id = eid := hmemE.2
    have hsidLt : sid < oe.id := ha oe hmemE.1 sid (by simp [hofE])
    have hneSE : sid ≠ eid := by omega
    by_cases hgtE : 1 < st.getObjRefCount eid
    · obtain ⟨st', hdec, hnid', hobjs', hself', hother', hliveAll', hb', ha'⟩ :=
        decRefObj_shared_properties hb ha hgtE
      have hst'Eq : st' = st.setObjRc eid (st.getObjRefCount eid - 1) := by
        unfold HeapState.decRefObj HeapState.decRefObjFuel at hdec
        have h0 : (st.getObjRefCount eid == 0) = false := beq_false_of_ne (by omega)
        have hng : ¬ (1 > st.getObjRefCount eid) := by omega
        simp [h0, hng, hgtE] at hdec
        exact hdec.symm
      have hpos' : st.getObjRefCount eid - 1 ≠ 0 := by omega
      have hfir' : ∀ cid, freshInternalRefs st0 st' cid = freshInternalRefs st0 st cid := by
        intro cid; rw [hst'Eq]; exact setObjRc_pos_freshInternalRefs_io hrcEPos hpos' cid
      have hown' : OwnedWithFrame st0 st' (fun _ => 0) [vKeep] := by
        intro id
        have hp := hown id
        rw [hfir' id]
        by_cases heq : id = eid
        · subst heq
          have hcnt : objPtrCount id [.objPtr id, vKeep] = 1 + objPtrCount id [vKeep] := by
            simp [objPtrCount]
          rw [hcnt] at hp; rw [hself']; omega
        · rw [hother' id heq]
          have hbeq : (eid == id) = false := beq_false_of_ne (Ne.symm heq)
          have hcnt : objPtrCount id [.objPtr eid, vKeep] = objPtrCount id [vKeep] := by
            simp [objPtrCount, hbeq]
          rw [hcnt] at hp; exact hp
      have hext0' : HeapLiveExtends st0 st' := by
        refine ⟨by rw [hnid']; exact hext0.1, ?_, fun id o ho => hliveAll' id o (hext0.2.2 id o ho)⟩
        intro id; have := hown' id; omega
      have hc' : HeapClosed st' := by
        rw [hst'Eq]; exact setObjRc_pos_preserves_closed_io hc hpos' hrcEPos
      have hkeep' : ValRefinesIOResult st' res vKeep := by
        rw [hst'Eq]
        exact valRefinesIOResult_after_setObjRc_pos hkeep hpos'
          (fun kid hvk => by rw [hvKeepEq] at hvk; cases hvk; exact hneEK)
      exact ⟨st', by simp [decRefVal, hdec], hkeep', hext0', hown', hb', ha', hc'⟩
    · have hrcE1 : st.getObjRefCount eid = 1 := by omega
      have hpSelf := hown eid
      have hcntSelf : objPtrCount eid [.objPtr eid, vKeep] = 1 + objPtrCount eid [vKeep] := by
        simp [objPtrCount]
      rw [hcntSelf, hrcE1] at hpSelf
      have hrc0E : st0.getObjRefCount eid = 0 := by omega
      have hnoFreshE : freshInternalRefs st0 st eid = 0 := by omega
      have hcntKeepE : objPtrCount eid [vKeep] = 0 := by omega
      let stMid := st.setObjRc eid 0
      have hbMid : HeapIdsBounded stMid := setObjRc_preserves_bounded_io hb hleE
      have haMid : HeapAcyclic stMid := setObjRc_preserves_acyclic_io ha eid 0
      have hcMid : HeapClosed stMid := setObjRc_zero_preserves_closed_io hb hc0 hc hext0 hrc0E hnoFreshE
      have hfirMid : ∀ cid, freshInternalRefs st0 st cid =
          freshInternalRefs st0 stMid cid + objPtrCount cid [.objPtr sid] := by
        intro cid
        have h := setObjRc_zero_freshInternalRefs_io hb hliveE hrc0E hrcEPos cid
        rw [hofE] at h; exact h
      have hext0Mid : HeapLiveExtends st0 stMid := by
        refine ⟨by simp [stMid, setObjRc_nextId_io, hext0.1], ?_, ?_⟩
        · intro id
          by_cases heq : id = eid
          · subst heq; omega
          · simp only [stMid, setObjRc_other_io st eid 0 id heq]; exact hext0.2.1 id
        · intro id o ho
          have hne : id ≠ eid := fun h => liveHeapObj_rc_ne_zero_cl ho (h ▸ hrc0E)
          exact setObjRc_liveHeapObj_other_io hne (hext0.2.2 id o ho)
      have hkeepMid : ValRefinesIOResult stMid res vKeep :=
        valRefinesIOResult_after_setObjRc_zero hkeep hcMid
          (fun kid hvk => by rw [hvKeepEq] at hvk; cases hvk; exact hneEK)
      have hrcSPos : st.getObjRefCount sid ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveS
      have hleS : sid ≤ st.nextId := liveHeapObj_id_le_nextId hb hliveS
      have hneSK : sid ≠ keepId := by
        intro heq; subst heq
        have hS := hown sid
        have hfirS := hfirMid sid
        simp only [objPtrCount, beq_self_eq_true, ↓reduceIte, beq_false_of_ne (Ne.symm hneSE),
          hvKeepEq] at hS hfirS
        omega
      by_cases hgtS : 1 < st.getObjRefCount sid
      · have hdec := decRefObj_exclusive_single_shared_io hliveE hrcE1 hofE hneSE hgtS
        let st' := stMid.setObjRc sid (st.getObjRefCount sid - 1)
        have hposS' : st.getObjRefCount sid - 1 ≠ 0 := by omega
        have hrcSMid : stMid.getObjRefCount sid = st.getObjRefCount sid :=
          setObjRc_other_io st eid 0 sid hneSE
        have hfir' : ∀ cid, freshInternalRefs st0 st' cid = freshInternalRefs st0 stMid cid := by
          intro cid
          exact setObjRc_pos_freshInternalRefs_io (st0 := st0) (by omega) hposS' cid
        have hown' : OwnedWithFrame st0 st' (fun _ => 0) [vKeep] := by
          intro id
          have hp := hown id
          have hfM := hfirMid id
          rw [hfir' id]
          by_cases heq : id = sid
          · subst heq
            simp only [st', setObjRc_self_io]
            have hbeqE : (eid == id) = false := beq_false_of_ne (Ne.symm hneSE)
            simp only [objPtrCount, hbeqE, beq_self_eq_true, ↓reduceIte] at hp hfM
            omega
          · by_cases heqE : id = eid
            · subst heqE
              simp only [st', stMid, setObjRc_other_io _ sid _ id (Ne.symm hneSE), setObjRc_self_io,
                hrc0E, hcntKeepE]
              have : freshInternalRefs st0 stMid id = 0 := by omega
              change 0 + 0 + freshInternalRefs st0 stMid id + 0 ≤ 0
              omega
            · simp only [st', stMid, setObjRc_other_io _ sid _ id heq,
                setObjRc_other_io st eid 0 id heqE]
              have hbeqE : (eid == id) = false := beq_false_of_ne (Ne.symm heqE)
              have hbeqS : (sid == id) = false := beq_false_of_ne (Ne.symm heq)
              change st0.getObjRefCount id + 0 + freshInternalRefs st0 st id +
                objPtrCount id [.objPtr eid, vKeep] ≤ st.getObjRefCount id at hp
              simp only [objPtrCount, hbeqE, hbeqS, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hp hfM
              change st0.getObjRefCount id + 0 + freshInternalRefs st0 stMid id +
                objPtrCount id [vKeep] ≤ st.getObjRefCount id
              omega
        have hext0' : HeapLiveExtends st0 st' := by
          refine ⟨by simp [st', stMid, setObjRc_nextId_io, hext0.1], ?_, ?_⟩
          · intro id; have := hown' id; omega
          · intro id o ho
            exact setObjRc_liveHeapObj_pos_io hposS' (hext0Mid.2.2 id o ho)
        have hb' : HeapIdsBounded st' :=
          setObjRc_preserves_bounded_io hbMid (by simp [stMid, setObjRc_nextId_io]; exact hleS)
        have ha' : HeapAcyclic st' := setObjRc_preserves_acyclic_io haMid sid _
        have hc' : HeapClosed st' :=
          setObjRc_pos_preserves_closed_io hcMid hposS' (by omega)
        have hkeep' : ValRefinesIOResult st' res vKeep :=
          valRefinesIOResult_after_setObjRc_pos hkeepMid hposS'
            (fun kid hvk => by rw [hvKeepEq] at hvk; cases hvk; exact hneSK)
        exact ⟨st', by simp [decRefVal, hdec, st', stMid], hkeep', hext0', hown', hb', ha', hc'⟩
      · have hrcS1 : st.getObjRefCount sid = 1 := by omega
        have hpS := hown sid
        have hfMS := hfirMid sid
        have hbeqES : (eid == sid) = false := beq_false_of_ne (Ne.symm hneSE)
        simp only [objPtrCount, hbeqES, beq_self_eq_true, ↓reduceIte, hrcS1] at hpS hfMS
        have hrc0S : st0.getObjRefCount sid = 0 := by omega
        have hnoFreshS : freshInternalRefs st0 stMid sid = 0 := by omega
        have hcntKeepS : objPtrCount sid [vKeep] = 0 := by omega
        have hdec := decRefObj_exclusive_single_leaf_io hliveE hrcE1 hofE hneSE hliveS hrcS1 hofS
        let st' := stMid.setObjRc sid 0
        have hliveSMid : stMid.liveHeapObj sid = .ok os :=
          setObjRc_liveHeapObj_other_io hneSE hliveS
        have hrcSMid : stMid.getObjRefCount sid = 1 := by
          rw [setObjRc_other_io st eid 0 sid hneSE]; exact hrcS1
        have hfir' : ∀ cid, freshInternalRefs st0 st' cid = freshInternalRefs st0 stMid cid := by
          intro cid
          have h := setObjRc_zero_freshInternalRefs_io hbMid hliveSMid hrc0S (by omega) cid
          simp [hofS, objPtrCount] at h
          exact h.symm
        have hown' : OwnedWithFrame st0 st' (fun _ => 0) [vKeep] := by
          intro id
          have hp := hown id
          have hfM := hfirMid id
          rw [hfir' id]
          by_cases heq : id = sid
          · subst heq
            simp only [st', setObjRc_self_io, hrc0S, hnoFreshS, hcntKeepS]
            omega
          · by_cases heqE : id = eid
            · subst heqE
              simp only [st', stMid, setObjRc_other_io _ sid 0 id (Ne.symm hneSE), setObjRc_self_io,
                hrc0E, hcntKeepE]
              have : freshInternalRefs st0 stMid id = 0 := by omega
              change 0 + 0 + freshInternalRefs st0 stMid id + 0 ≤ 0
              omega
            · simp only [st', stMid, setObjRc_other_io _ sid 0 id heq,
                setObjRc_other_io st eid 0 id heqE]
              have hbeqE : (eid == id) = false := beq_false_of_ne (Ne.symm heqE)
              have hbeqS : (sid == id) = false := beq_false_of_ne (Ne.symm heq)
              change st0.getObjRefCount id + 0 + freshInternalRefs st0 st id +
                objPtrCount id [.objPtr eid, vKeep] ≤ st.getObjRefCount id at hp
              simp only [objPtrCount, hbeqE, hbeqS, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hp hfM
              change st0.getObjRefCount id + 0 + freshInternalRefs st0 stMid id +
                objPtrCount id [vKeep] ≤ st.getObjRefCount id
              omega
        have hext0' : HeapLiveExtends st0 st' := by
          refine ⟨by simp [st', stMid, setObjRc_nextId_io, hext0.1], ?_, ?_⟩
          · intro id; have := hown' id; omega
          · intro id o ho
            have hneS : id ≠ sid := fun h => liveHeapObj_rc_ne_zero_cl ho (h ▸ hrc0S)
            exact setObjRc_liveHeapObj_other_io hneS (hext0Mid.2.2 id o ho)
        have hb' : HeapIdsBounded st' :=
          setObjRc_preserves_bounded_io hbMid (by simp [stMid, setObjRc_nextId_io]; exact hleS)
        have ha' : HeapAcyclic st' := setObjRc_preserves_acyclic_io haMid sid 0
        have hc' : HeapClosed st' :=
          setObjRc_zero_preserves_closed_io hbMid hc0 hcMid hext0Mid hrc0S hnoFreshS
        have hkeep' : ValRefinesIOResult st' res vKeep :=
          valRefinesIOResult_after_setObjRc_zero hkeepMid hc'
            (fun kid hvk => by rw [hvKeepEq] at hvk; cases hvk; exact hneSK)
        exact ⟨st', by simp [decRefVal, hdec, st', stMid], hkeep', hext0', hown', hb', ha', hc'⟩

private theorem evalIncRef_of_valRefinesIOSrc_io {st : HeapState} {env : VarEnv}
    {x : VarId} {sv : IOSrcVal} {v : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st)
    (hx : env x = some v) (hrev : ValRefinesIOSrc st sv v) :
    ∃ st',
      st.evalIncRef env x 1 = .ok st' ∧
      readIOWorld st' = readIOWorld st ∧
      HeapLiveExtends st st' ∧
      OwnedWithFrame st st' (fun _ => 0) [v] ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      HeapClosed st' := by
  have hvCond : (fun v => match v with | .objPtr id => st.getObjRefCount id ≠ 0 | .u64 _ => True | _ => False) v := by
    cases sv with
    | unit => rw [hrev]; trivial
    | u32 _ => rw [hrev]; trivial
    | bool _ => rw [hrev]; trivial
    | u64 _ =>
      obtain ⟨oid, o, rfl, hlive, _⟩ := hrev
      exact liveHeapObj_rc_ne_zero_cl hlive
    | str _ =>
      obtain ⟨sid, rfl, hstr⟩ := hrev
      obtain ⟨o, hlive, _⟩ := readStr_liveHeapObj_io hstr
      exact liveHeapObj_rc_ne_zero_cl hlive
    | ioErr _ =>
      obtain ⟨eid, oe, _, rfl, hlive, _⟩ := hrev
      exact liveHeapObj_rc_ne_zero_cl hlive
  obtain ⟨st', hinc, hrw, hext, hown, hb', ha', hc'⟩ := ownedWithFrame_incRefVal_self_io hb ha hvCond
  have heval : st.evalIncRef env x 1 = .ok st' := by
    cases v with
    | objPtr oid => simp [HeapState.evalIncRef, hx]; simpa [incRefVal] using hinc
    | u64 w => simp [HeapState.evalIncRef, hx]; simpa [incRefVal] using hinc
    | _ => cases hvCond
  exact ⟨st', heval, hrw, hext, hown, hb', ha', hc' hc⟩

private theorem bind_preserves_below {tmp resVar kVar : Nat} {env : VarEnv} {v : Val}
    (hk : tmp ≤ kVar ∨ kVar = resVar) :
    ∀ (x : Nat), x < tmp → x ≠ resVar → (env.bind kVar v) x = env x := by
  intro x hlt hne
  have hneq : (x == kVar) = false := beq_false_of_ne (by omega)
  simp [VarEnv.bind, hneq]

/-- Main CPS forward-simulation lemma for `lowerIOActionInto`: proves boxed `lean_obj_arg`
    payload refinement, exclusive (`rc = 1`) `EST.Out` ownership, `OwnedWithFrame` RC framing,
    `HeapLiveExtends`, `IO.FS.Stream` closure dispatch, linear `IOWorld` / trace preservation,
    and hygienic non-interference across arbitrary nested `bind`, `tryCatch`, `ite`, and shadowing. -/
theorem lowerIOActionInto_sound {fuel : Nat} {P : Val → HeapState → Prop}
    {resVar tmp : Nat} {ren : IOVarRename} {act : IOAction} {k : LNIRCode}
    {senv : IOSrcEnv} {env : VarEnv} {st : HeapState} {w : IOWorld} {res : IOSrcResult}
    (hresLt : resVar < tmp)
    (hb : HeapIdsBounded st)
    (ha : HeapAcyclic st)
    (hc : HeapClosed st)
    (hw : readIOWorld st = .ok w)
    (href : EnvRefinesIOSrcRen resVar tmp ren st senv env)
    (heval : evalIOAction senv w act = .ok res)
    (hk : ∀ vRes st1 env1,
      env1 resVar = some vRes →
      (∀ (x : Nat), x < tmp → x ≠ resVar → env1 x = env x) →
      ValRefinesIOResult st1 res vRes →
      HeapLiveExtends st st1 →
      OwnedWithFrame st st1 (fun _ => 0) [vRes] →
      HeapIdsBounded st1 →
      HeapAcyclic st1 →
      HeapClosed st1 →
      ∃ vFinal stFinal,
        evalCodeRt ioRuntimeTableFull fuel env1 st1 k = .ok (vFinal, stFinal) ∧
        P vFinal stFinal) :
    ∃ vFinal stFinal,
      evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren act k) =
        .ok (vFinal, stFinal) ∧
      P vFinal stFinal := by
  induction act generalizing resVar tmp ren k senv env st w res with
  | pureUnit =>
    cases heval
    obtain ⟨objId, st1, hmk, hok, hrc1, hworld1, hext1, hb1⟩ :=
      rtIOResultMkOk_sound hb (a := ioWorldTokenVal) (by decide)
    have hst1Eq : (objId, st1) = st.allocHeapCtor ioResultOkTag [ioWorldTokenVal] [] := by
      simp [rtIOResultMkOk, allocIOResultOk, show isLeanObjVal ioWorldTokenVal = true by decide] at hmk
      exact Prod.ext hmk.1.symm hmk.2.symm
    have ha1 : HeapAcyclic st1 := by
      rw [show st1 = (st.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst1Eq]
      exact allocHeapCtor_preserves_acyclic hb ha ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
    have hc1 : HeapClosed st1 := by
      rw [show st1 = (st.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst1Eq]
      exact allocHeapCtor_preserves_closed hb hc ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
    have hown1 : OwnedWithFrame st st1 (fun _ => 0) [.objPtr objId] := by
      rw [show objId = (st.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).1 from congrArg Prod.fst hst1Eq,
          show st1 = (st.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst1Eq]
      exact ownedWithFrame_allocHeapCtor_fresh_io hb ioResultOkTag [ioWorldTokenVal] [] (fun _ => rfl)
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren .pureUnit k) =
          evalCodeRt ioRuntimeTableFull fuel
            ((env.bind tmp ioWorldTokenVal).bind resVar (.objPtr objId)) st1 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, ioRuntimeTableFull_sym,
        IORtSym.entry, IORtSym.sem, rtIOMkWorld, hmk]
    rw [hstep]
    apply hk (.objPtr objId) st1 ((env.bind tmp ioWorldTokenVal).bind resVar (.objPtr objId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2]
    · exact ⟨by rw [hworld1, hw], objId, ioWorldTokenVal, rfl, hrc1, hok, rfl⟩
    · exact heapExtends_imp_heapLiveExtends hext1
    · exact hown1
    · exact hb1
    · exact ha1
    · exact hc1
  | pureU64 n =>
    cases heval
    obtain ⟨boxId, st1, hbox, hrepBox, hrcBox, hworld1, hext1, hown1, hb1, ha1, hc1⟩ :=
      rtBoxUInt64_sound hb ha hc n
    obtain ⟨objId, st2, hmk, hok, hrc2, hworld2, hext2, hb2⟩ :=
      rtIOResultMkOk_sound hb1 (a := .objPtr boxId) rfl
    have hst2Eq : (objId, st2) = st1.allocHeapCtor ioResultOkTag [.objPtr boxId] [] := by
      simp [rtIOResultMkOk, allocIOResultOk, isLeanObjVal] at hmk
      exact Prod.ext hmk.1.symm hmk.2.symm
    have hleBox : boxId ≤ st1.nextId := getObjRefCount_le_nextId_io hb1 (by omega)
    have ha2 : HeapAcyclic st2 := by
      rw [show st2 = (st1.allocHeapCtor ioResultOkTag [.objPtr boxId] []).2 from congrArg Prod.snd hst2Eq]
      exact allocHeapCtor_preserves_acyclic hb1 ha1 ioResultOkTag [.objPtr boxId] []
        (fun id hid => by simp at hid; subst hid; exact hleBox)
    have hc2 : HeapClosed st2 := by
      rw [show st2 = (st1.allocHeapCtor ioResultOkTag [.objPtr boxId] []).2 from congrArg Prod.snd hst2Eq]
      exact allocHeapCtor_preserves_closed hb1 hc1 ioResultOkTag [.objPtr boxId] []
        (fun id hid => by simp at hid; subst hid; omega)
    have hown2 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr objId] := by
      rw [show objId = (st1.allocHeapCtor ioResultOkTag [.objPtr boxId] []).1 from congrArg Prod.fst hst2Eq,
          show st2 = (st1.allocHeapCtor ioResultOkTag [.objPtr boxId] []).2 from congrArg Prod.snd hst2Eq]
      exact ownedWithFrame_allocHeapCtor_child_io hb hb1 hext1 ioResultOkTag (.objPtr boxId) [] hown1
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureU64 n) k) =
          evalCodeRt ioRuntimeTableFull fuel
            (((env.bind tmp (.u64 n)).bind (tmp + 1) (.objPtr boxId)).bind resVar (.objPtr objId)) st2 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hbox, hmk]
    rw [hstep]
    apply hk (.objPtr objId) st2
      (((env.bind tmp (.u64 n)).bind (tmp + 1) (.objPtr boxId)).bind resVar (.objPtr objId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
      have h3 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2, h3]
    · exact ⟨by rw [hworld2, hworld1, hw], objId, .objPtr boxId, rfl, hrc2, hok,
        valRepresentsBoxedUInt64_mono (heapExtends_imp_heapLiveExtends hext2) hrepBox⟩
    · exact heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
    · exact hown2
    · exact hb2
    · exact ha2
    · exact hc2
  | pureU32 c =>
    cases heval
    have hbox := rtBox_uint32_sound st c
    obtain ⟨objId, st1, hmk, hok, hrc1, hworld1, hext1, hb1⟩ :=
      rtIOResultMkOk_sound hb (a := ioBoxedUInt32Val c) (ioBoxedUInt32Val_sound c).1
    have hst1Eq : (objId, st1) = st.allocHeapCtor ioResultOkTag [ioBoxedUInt32Val c] [] := by
      simp [rtIOResultMkOk, allocIOResultOk, (ioBoxedUInt32Val_sound c).1] at hmk
      exact Prod.ext hmk.1.symm hmk.2.symm
    have ha1 : HeapAcyclic st1 := by
      rw [show st1 = (st.allocHeapCtor ioResultOkTag [ioBoxedUInt32Val c] []).2 from congrArg Prod.snd hst1Eq]
      exact allocHeapCtor_preserves_acyclic hb ha ioResultOkTag [ioBoxedUInt32Val c] []
        (fun _ h => by simp [ioBoxedUInt32Val] at h)
    have hc1 : HeapClosed st1 := by
      rw [show st1 = (st.allocHeapCtor ioResultOkTag [ioBoxedUInt32Val c] []).2 from congrArg Prod.snd hst1Eq]
      exact allocHeapCtor_preserves_closed hb hc ioResultOkTag [ioBoxedUInt32Val c] []
        (fun _ h => by simp [ioBoxedUInt32Val] at h)
    have hown1 : OwnedWithFrame st st1 (fun _ => 0) [.objPtr objId] := by
      rw [show objId = (st.allocHeapCtor ioResultOkTag [ioBoxedUInt32Val c] []).1 from congrArg Prod.fst hst1Eq,
          show st1 = (st.allocHeapCtor ioResultOkTag [ioBoxedUInt32Val c] []).2 from congrArg Prod.snd hst1Eq]
      exact ownedWithFrame_allocHeapCtor_fresh_io hb ioResultOkTag [ioBoxedUInt32Val c] []
        (fun _ => by simp [ioBoxedUInt32Val, objPtrCount])
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureU32 c) k) =
          evalCodeRt ioRuntimeTableFull fuel
            (((env.bind tmp (.u64 c.toUInt64)).bind (tmp + 1) (ioBoxedUInt32Val c)).bind resVar (.objPtr objId))
            st1 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hbox, hmk]
    rw [hstep]
    apply hk (.objPtr objId) st1
      (((env.bind tmp (.u64 c.toUInt64)).bind (tmp + 1) (ioBoxedUInt32Val c)).bind resVar (.objPtr objId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
      have h3 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2, h3]
    · exact ⟨by rw [hworld1, hw], objId, ioBoxedUInt32Val c, rfl, hrc1, hok, rfl⟩
    · exact heapExtends_imp_heapLiveExtends hext1
    · exact hown1
    · exact hb1
    · exact ha1
    · exact hc1
  | pureBool b =>
    cases heval
    have hbox := rtBox_bool_sound st b
    obtain ⟨objId, st1, hmk, hok, hrc1, hworld1, hext1, hb1⟩ :=
      rtIOResultMkOk_sound hb (a := ioBoxedBoolVal b) (ioBoxedBoolVal_sound b).1
    have hst1Eq : (objId, st1) = st.allocHeapCtor ioResultOkTag [ioBoxedBoolVal b] [] := by
      simp [rtIOResultMkOk, allocIOResultOk, (ioBoxedBoolVal_sound b).1] at hmk
      exact Prod.ext hmk.1.symm hmk.2.symm
    have ha1 : HeapAcyclic st1 := by
      rw [show st1 = (st.allocHeapCtor ioResultOkTag [ioBoxedBoolVal b] []).2 from congrArg Prod.snd hst1Eq]
      exact allocHeapCtor_preserves_acyclic hb ha ioResultOkTag [ioBoxedBoolVal b] []
        (fun _ h => by simp [ioBoxedBoolVal] at h)
    have hc1 : HeapClosed st1 := by
      rw [show st1 = (st.allocHeapCtor ioResultOkTag [ioBoxedBoolVal b] []).2 from congrArg Prod.snd hst1Eq]
      exact allocHeapCtor_preserves_closed hb hc ioResultOkTag [ioBoxedBoolVal b] []
        (fun _ h => by simp [ioBoxedBoolVal] at h)
    have hown1 : OwnedWithFrame st st1 (fun _ => 0) [.objPtr objId] := by
      rw [show objId = (st.allocHeapCtor ioResultOkTag [ioBoxedBoolVal b] []).1 from congrArg Prod.fst hst1Eq,
          show st1 = (st.allocHeapCtor ioResultOkTag [ioBoxedBoolVal b] []).2 from congrArg Prod.snd hst1Eq]
      exact ownedWithFrame_allocHeapCtor_fresh_io hb ioResultOkTag [ioBoxedBoolVal b] []
        (fun _ => by simp [ioBoxedBoolVal, objPtrCount])
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureBool b) k) =
          evalCodeRt ioRuntimeTableFull fuel
            (((env.bind tmp (.u64 (if b then 1 else 0))).bind (tmp + 1) (ioBoxedBoolVal b)).bind resVar (.objPtr objId))
            st1 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hbox, hmk]
    rw [hstep]
    apply hk (.objPtr objId) st1
      (((env.bind tmp (.u64 (if b then 1 else 0))).bind (tmp + 1) (ioBoxedBoolVal b)).bind resVar (.objPtr objId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
      have h3 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2, h3]
    · exact ⟨by rw [hworld1, hw], objId, ioBoxedBoolVal b, rfl, hrc1, hok, rfl⟩
    · exact heapExtends_imp_heapLiveExtends hext1
    · exact hown1
    · exact hb1
    · exact ha1
    · exact hc1
  | pureStr s =>
    cases heval
    obtain ⟨litEntry, hlitTab, hlitSem⟩ := ioRuntimeTableFull_strLitSym s
    let ps := st.allocStr s
    have hstrLive : ps.2.readStr ps.1 = .ok s := (readStr_allocStr st s).1
    have hext1 : HeapLiveExtends st ps.2 :=
      heapExtends_imp_heapLiveExtends (allocHeapCtor_extends hb strTag [] [bytesVal (utf8Layout s).data])
    have hb1 : HeapIdsBounded ps.2 :=
      allocHeapCtor_preserves_bounded hb strTag [] [bytesVal (utf8Layout s).data]
    have ha1 : HeapAcyclic ps.2 :=
      allocHeapCtor_preserves_acyclic hb ha strTag [] [bytesVal (utf8Layout s).data] (fun _ h => by cases h)
    have hc1 : HeapClosed ps.2 :=
      allocHeapCtor_preserves_closed hb hc strTag [] [bytesVal (utf8Layout s).data] (fun _ h => by cases h)
    have hown1 : OwnedWithFrame st ps.2 (fun _ => 0) [.objPtr ps.1] :=
      ownedWithFrame_allocHeapCtor_fresh_io hb strTag [] [bytesVal (utf8Layout s).data] (fun _ => rfl)
    have hrcStr : ps.2.getObjRefCount ps.1 = 1 :=
      (allocHeapCtor_live_cl hb strTag [] [bytesVal (utf8Layout s).data]).2
    have hleStr : ps.1 ≤ ps.2.nextId := getObjRefCount_le_nextId_io hb1 (by omega)
    obtain ⟨objId, st2, hmk, hok, hrc2, hworld2, hext2, hb2⟩ :=
      rtIOResultMkOk_sound hb1 (a := .objPtr ps.1) rfl
    have hst2Eq : (objId, st2) = ps.2.allocHeapCtor ioResultOkTag [.objPtr ps.1] [] := by
      simp [rtIOResultMkOk, allocIOResultOk, isLeanObjVal] at hmk
      exact Prod.ext hmk.1.symm hmk.2.symm
    have ha2 : HeapAcyclic st2 := by
      rw [show st2 = (ps.2.allocHeapCtor ioResultOkTag [.objPtr ps.1] []).2 from congrArg Prod.snd hst2Eq]
      exact allocHeapCtor_preserves_acyclic hb1 ha1 ioResultOkTag [.objPtr ps.1] []
        (fun id hid => by simp at hid; subst hid; exact hleStr)
    have hc2 : HeapClosed st2 := by
      rw [show st2 = (ps.2.allocHeapCtor ioResultOkTag [.objPtr ps.1] []).2 from congrArg Prod.snd hst2Eq]
      exact allocHeapCtor_preserves_closed hb1 hc1 ioResultOkTag [.objPtr ps.1] []
        (fun id hid => by simp at hid; subst hid; omega)
    have hown2 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr objId] := by
      rw [show objId = (ps.2.allocHeapCtor ioResultOkTag [.objPtr ps.1] []).1 from congrArg Prod.fst hst2Eq,
          show st2 = (ps.2.allocHeapCtor ioResultOkTag [.objPtr ps.1] []).2 from congrArg Prod.snd hst2Eq]
      exact ownedWithFrame_allocHeapCtor_child_io hb hb1 hext1 ioResultOkTag (.objPtr ps.1) [] hown1
    have hlitRun : litEntry.sem [] st = .ok (.objPtr ps.1, ps.2) := by
      simpa [strLitSem, ps] using congrFun hlitSem st
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureStr s) k) =
          evalCodeRt ioRuntimeTableFull fuel
            ((env.bind tmp (.objPtr ps.1)).bind resVar (.objPtr objId)) st2 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hlitTab, hlitRun,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmk]
    rw [hstep]
    apply hk (.objPtr objId) st2 ((env.bind tmp (.objPtr ps.1)).bind resVar (.objPtr objId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2]
    · exact ⟨by rw [hworld2, allocStr_preserves_readIOWorld, hw], objId, .objPtr ps.1, rfl, hrc2,
        hok, ⟨ps.1, rfl, readStr_mono hext2 hstrLive⟩⟩
    · exact heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
    · exact hown2
    · exact hb2
    · exact ha2
    · exact hc2
  | pureVar x =>
    simp only [evalIOAction] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sv =>
      rw [hx] at heval; cases heval
      obtain ⟨_, _, vx, hvx, hrvx⟩ := href x sv hx
      obtain ⟨st1, hinc, hworld1, hext1, hown1, hb1, ha1, hc1⟩ :=
        evalIncRef_of_valRefinesIOSrc_io hb ha hc hvx hrvx
      have hrvx1 := valRefinesIOSrc_mono hext1 hrvx
      obtain ⟨objId, st2, hmk, hok, hrc2, hworld2, hext2, hb2⟩ :=
        rtIOResultMkOk_sound hb1 (valRefinesIOSrc_isLeanObjVal hrvx1)
      have hst2Eq : (objId, st2) = st1.allocHeapCtor ioResultOkTag [vx] [] := by
        simp [rtIOResultMkOk, allocIOResultOk, valRefinesIOSrc_isLeanObjVal hrvx1] at hmk
        exact Prod.ext hmk.1.symm hmk.2.symm
      have hchildRc : ∀ id, (.objPtr id) ∈ [vx] → st1.getObjRefCount id ≠ 0 := by
        intro id hid; simp only [List.mem_singleton] at hid
        cases sv with
        | unit => rw [hrvx1] at hid; cases hid
        | u32 _ => rw [hrvx1] at hid; cases hid
        | bool _ => rw [hrvx1] at hid; cases hid
        | u64 _ => obtain ⟨oid, o, hEq, hlive, _⟩ := hrvx1; rw [hEq] at hid; cases hid; exact liveHeapObj_rc_ne_zero_cl hlive
        | str _ => obtain ⟨sid, hEq, hstr⟩ := hrvx1; rw [hEq] at hid; cases hid; obtain ⟨_, hl, _⟩ := readStr_liveHeapObj_io hstr; exact liveHeapObj_rc_ne_zero_cl hl
        | ioErr _ => obtain ⟨eid, _, _, hEq, hlive, _⟩ := hrvx1; rw [hEq] at hid; cases hid; exact liveHeapObj_rc_ne_zero_cl hlive
      have ha2 : HeapAcyclic st2 := by
        rw [show st2 = (st1.allocHeapCtor ioResultOkTag [vx] []).2 from congrArg Prod.snd hst2Eq]
        exact allocHeapCtor_preserves_acyclic hb1 ha1 ioResultOkTag [vx] []
          (fun id hid => getObjRefCount_le_nextId_io hb1 (hchildRc id hid))
      have hc2 : HeapClosed st2 := by
        rw [show st2 = (st1.allocHeapCtor ioResultOkTag [vx] []).2 from congrArg Prod.snd hst2Eq]
        exact allocHeapCtor_preserves_closed hb1 hc1 ioResultOkTag [vx] [] hchildRc
      have hown2 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr objId] := by
        rw [show objId = (st1.allocHeapCtor ioResultOkTag [vx] []).1 from congrArg Prod.fst hst2Eq,
            show st2 = (st1.allocHeapCtor ioResultOkTag [vx] []).2 from congrArg Prod.snd hst2Eq]
        exact ownedWithFrame_allocHeapCtor_child_io hb hb1 hext1 ioResultOkTag vx [] hown1
      have hstep :
          evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureVar x) k) =
            evalCodeRt ioRuntimeTableFull fuel (env.bind resVar (.objPtr objId)) st2 k := by
        simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hinc, hvx,
          ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmk]
      rw [hstep]
      apply hk (.objPtr objId) st2 (env.bind resVar (.objPtr objId))
      · simp
      · exact bind_preserves_below (Or.inr rfl)
      · exact ⟨by rw [hworld2, hworld1, hw], objId, vx, rfl, hrc2, hok,
          valRefinesIOSrc_mono (heapExtends_imp_heapLiveExtends hext2) hrvx1⟩
      · exact heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
      · exact hown2
      · exact hb2
      · exact ha2
      · exact hc2
  | throwUser msgVar =>
    simp only [evalIOAction] at heval
    cases hx : senv msgVar with
    | none => rw [hx] at heval; cases heval
    | some sv =>
      rw [hx] at heval
      cases sv with
      | str msg =>
        cases heval
        obtain ⟨_, _, vx, hvx, strId, rfl, hstr⟩ := href msgVar (.str msg) hx
        obtain ⟨st1, hinc, hworld1, hext1, hown1, hb1, ha1, hc1⟩ :=
          evalIncRef_of_valRefinesIOSrc_io hb ha hc hvx (sv := .str msg) ⟨strId, rfl, hstr⟩
        have hstr1 := readStr_mono_live hext1 hstr
        obtain ⟨os1, hliveS1, _⟩ := readStr_liveHeapObj_io hstr1
        have hrcS1 : st1.getObjRefCount strId ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveS1
        obtain ⟨errId, st2, hmkErr, hrepErr, hrcErr, hworld2, hext2, hb2⟩ :=
          rtMkIOUserError_sound hb1 hstr1
        have hst2Eq : (errId, st2) = st1.allocHeapCtor ioErrorUserTag [.objPtr strId] [] := by
          simp [rtMkIOUserError, hstr1] at hmkErr
          exact Prod.ext hmkErr.1.symm hmkErr.2.symm
        have ha2 : HeapAcyclic st2 := by
          rw [show st2 = (st1.allocHeapCtor ioErrorUserTag [.objPtr strId] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_acyclic hb1 ha1 ioErrorUserTag [.objPtr strId] []
            (fun id hid => by simp at hid; subst hid; exact getObjRefCount_le_nextId_io hb1 hrcS1)
        have hc2 : HeapClosed st2 := by
          rw [show st2 = (st1.allocHeapCtor ioErrorUserTag [.objPtr strId] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_closed hb1 hc1 ioErrorUserTag [.objPtr strId] []
            (fun id hid => by simp at hid; subst hid; exact hrcS1)
        have hown2 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr errId] := by
          rw [show errId = (st1.allocHeapCtor ioErrorUserTag [.objPtr strId] []).1 from congrArg Prod.fst hst2Eq,
              show st2 = (st1.allocHeapCtor ioErrorUserTag [.objPtr strId] []).2 from congrArg Prod.snd hst2Eq]
          exact ownedWithFrame_allocHeapCtor_child_io hb hb1 hext1 ioErrorUserTag (.objPtr strId) [] hown1
        have hext02 : HeapLiveExtends st st2 :=
          heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
        obtain ⟨resId, st3, hmkRes, hrepRes, hrcRes, hworld3, hext3, hb3⟩ :=
          rtIOResultMkError_sound hb2 (e := .objPtr errId) rfl
        have hst3Eq : (resId, st3) = st2.allocHeapCtor ioResultErrorTag [.objPtr errId] [] := by
          simp [rtIOResultMkError, allocIOResultError, isLeanObjVal] at hmkRes
          exact Prod.ext hmkRes.1.symm hmkRes.2.symm
        have ha3 : HeapAcyclic st3 := by
          rw [show st3 = (st2.allocHeapCtor ioResultErrorTag [.objPtr errId] []).2 from congrArg Prod.snd hst3Eq]
          exact allocHeapCtor_preserves_acyclic hb2 ha2 ioResultErrorTag [.objPtr errId] []
            (fun id hid => by simp at hid; subst hid; exact getObjRefCount_le_nextId_io hb2 (by omega))
        have hc3 : HeapClosed st3 := by
          rw [show st3 = (st2.allocHeapCtor ioResultErrorTag [.objPtr errId] []).2 from congrArg Prod.snd hst3Eq]
          exact allocHeapCtor_preserves_closed hb2 hc2 ioResultErrorTag [.objPtr errId] []
            (fun id hid => by simp at hid; subst hid; omega)
        have hown3 : OwnedWithFrame st st3 (fun _ => 0) [.objPtr resId] := by
          rw [show resId = (st2.allocHeapCtor ioResultErrorTag [.objPtr errId] []).1 from congrArg Prod.fst hst3Eq,
              show st3 = (st2.allocHeapCtor ioResultErrorTag [.objPtr errId] []).2 from congrArg Prod.snd hst3Eq]
          exact ownedWithFrame_allocHeapCtor_child_io hb hb2 hext02 ioResultErrorTag (.objPtr errId) [] hown2
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.throwUser msgVar) k) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env.bind tmp (.objPtr errId)).bind resVar (.objPtr resId)) st3 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hinc, hvx,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmkErr, hmkRes]
        rw [hstep]
        apply hk (.objPtr resId) st3 ((env.bind tmp (.objPtr errId)).bind resVar (.objPtr resId))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2]
        · exact ⟨by rw [hworld3, hworld2, hworld1, hw], resId, .objPtr errId, rfl, hrcRes, hrepRes,
            valRepresentsIOUserError_mono (heapExtends_imp_heapLiveExtends hext3) hrepErr⟩
        · exact heapLiveExtends_trans hext02 (heapExtends_imp_heapLiveExtends hext3)
        · exact hown3
        · exact hb3
        · exact ha3
        · exact hc3
      | _ => cases heval
  | throwErr errVar =>
    simp only [evalIOAction] at heval
    cases hx : senv errVar with
    | none => rw [hx] at heval; cases heval
    | some sv =>
      rw [hx] at heval
      cases sv with
      | ioErr msg =>
        cases heval
        obtain ⟨_, _, vx, hvx, hrepErr⟩ := href errVar (.ioErr msg) hx
        obtain ⟨st1, hinc, hworld1, hext1, hown1, hb1, ha1, hc1⟩ :=
          evalIncRef_of_valRefinesIOSrc_io hb ha hc hvx hrepErr
        have hrepErr1 := valRepresentsIOUserError_mono hext1 hrepErr
        obtain ⟨eid, oe, sid, rfl, hliveE1, _⟩ := hrepErr1
        have hrcE1 : st1.getObjRefCount eid ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveE1
        obtain ⟨resId, st2, hmkRes, hrepRes, hrcRes, hworld2, hext2, hb2⟩ :=
          rtIOResultMkError_sound hb1 (e := .objPtr eid) rfl
        have hst2Eq : (resId, st2) = st1.allocHeapCtor ioResultErrorTag [.objPtr eid] [] := by
          simp [rtIOResultMkError, allocIOResultError, isLeanObjVal] at hmkRes
          exact Prod.ext hmkRes.1.symm hmkRes.2.symm
        have ha2 : HeapAcyclic st2 := by
          rw [show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_acyclic hb1 ha1 ioResultErrorTag [.objPtr eid] []
            (fun id hid => by simp at hid; subst hid; exact getObjRefCount_le_nextId_io hb1 hrcE1)
        have hc2 : HeapClosed st2 := by
          rw [show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_closed hb1 hc1 ioResultErrorTag [.objPtr eid] []
            (fun id hid => by simp at hid; subst hid; exact hrcE1)
        have hown2 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr resId] := by
          rw [show resId = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).1 from congrArg Prod.fst hst2Eq,
              show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 from congrArg Prod.snd hst2Eq]
          exact ownedWithFrame_allocHeapCtor_child_io hb hb1 hext1 ioResultErrorTag (.objPtr eid) [] hown1
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.throwErr errVar) k) =
            evalCodeRt ioRuntimeTableFull fuel (env.bind resVar (.objPtr resId)) st2 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hinc, hvx,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmkRes]
        rw [hstep]
        apply hk (.objPtr resId) st2 (env.bind resVar (.objPtr resId))
        · simp
        · exact bind_preserves_below (Or.inr rfl)
        · exact ⟨by rw [hworld2, hworld1, hw], resId, .objPtr eid, rfl, hrcRes, hrepRes,
            valRepresentsIOUserError_mono (heapExtends_imp_heapLiveExtends hext2)
              (valRepresentsIOUserError_mono hext1 hrepErr)⟩
        · exact heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
        · exact hown2
        · exact hb2
        · exact ha2
        · exact hc2
      | _ => cases heval
  | errMessage errVar =>
    simp only [evalIOAction] at heval
    cases hx : senv errVar with
    | none => rw [hx] at heval; cases heval
    | some sv =>
      rw [hx] at heval
      cases sv with
      | ioErr msg =>
        cases heval
        obtain ⟨_, _, vx, hvx, objId, o, strId, rfl, hlive, _, hof, _, hstr⟩ :=
          href errVar (.ioErr msg) hx
        obtain ⟨st1, hinc, hworld1, hext1, hown1, hb1, ha1, hc1⟩ :=
          evalIncRef_of_valRefinesIOSrc_io hb ha hc (x := tmp) (env := env.bind tmp (.objPtr strId))
            (by simp) (sv := .str msg) ⟨strId, rfl, hstr⟩
        have hstr1 := readStr_mono_live hext1 hstr
        obtain ⟨os1, hliveS1, _⟩ := readStr_liveHeapObj_io hstr1
        have hrcS1 : st1.getObjRefCount strId ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveS1
        obtain ⟨resId, st2, hmkRes, hrepRes, hrcRes, hworld2, hext2, hb2⟩ :=
          rtIOResultMkOk_sound hb1 (a := .objPtr strId) rfl
        have hst2Eq : (resId, st2) = st1.allocHeapCtor ioResultOkTag [.objPtr strId] [] := by
          simp [rtIOResultMkOk, allocIOResultOk, isLeanObjVal] at hmkRes
          exact Prod.ext hmkRes.1.symm hmkRes.2.symm
        have ha2 : HeapAcyclic st2 := by
          rw [show st2 = (st1.allocHeapCtor ioResultOkTag [.objPtr strId] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_acyclic hb1 ha1 ioResultOkTag [.objPtr strId] []
            (fun id hid => by simp at hid; subst hid; exact getObjRefCount_le_nextId_io hb1 hrcS1)
        have hc2 : HeapClosed st2 := by
          rw [show st2 = (st1.allocHeapCtor ioResultOkTag [.objPtr strId] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_closed hb1 hc1 ioResultOkTag [.objPtr strId] []
            (fun id hid => by simp at hid; subst hid; exact hrcS1)
        have hown2 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr resId] := by
          rw [show resId = (st1.allocHeapCtor ioResultOkTag [.objPtr strId] []).1 from congrArg Prod.fst hst2Eq,
              show st2 = (st1.allocHeapCtor ioResultOkTag [.objPtr strId] []).2 from congrArg Prod.snd hst2Eq]
          exact ownedWithFrame_allocHeapCtor_child_io hb hb1 hext1 ioResultOkTag (.objPtr strId) [] hown1
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.errMessage errVar) k) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env.bind tmp (.objPtr strId)).bind resVar (.objPtr resId)) st2 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalCtorGet, hvx, hlive,
            Except.bind, hof, hinc, evalVarList, ioRuntimeTableFull_sym, IORtSym.entry,
            IORtSym.sem, hmkRes]
        rw [hstep]
        apply hk (.objPtr resId) st2 ((env.bind tmp (.objPtr strId)).bind resVar (.objPtr resId))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2]
        · exact ⟨by rw [hworld2, hworld1, hw], resId, .objPtr strId, rfl, hrcRes, hrepRes,
            ⟨strId, rfl, readStr_mono hext2 hstr1⟩⟩
        · exact heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
        · exact hown2
        · exact hb2
        · exact ha2
        · exact hc2
      | _ => cases heval
  | showError errVar =>
    simp only [evalIOAction] at heval
    cases hx : senv errVar with
    | none => rw [hx] at heval; cases heval
    | some sv =>
      rw [hx] at heval
      cases sv with
      | ioErr msg =>
        cases heval
        obtain ⟨_, _, vx, hvx, hrepErr⟩ := href errVar (.ioErr msg) hx
        obtain ⟨eid, oe, sid, rfl, hliveE, htagE, hofE, hsfE, hstrE⟩ := hrepErr
        have hrcEPos : st.getObjRefCount eid ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveE
        obtain ⟨st1, hinc, hnid1, hobjs1, _, hself1, hother1⟩ := incRefObj_ok_of_rc_ne_zero hrcEPos
        have hprops1 := incRefObj_properties hb ha hinc
        have hc1 := incRefObj_preserves_closed hb ha hc hinc
        have hworld1 := incRefObj_preserves_readIOWorld hinc
        have hrepErr1 : ValRepresentsIOUserError st1 (.objPtr eid) msg :=
          valRepresentsIOUserError_mono hprops1.1 ⟨eid, oe, sid, rfl, hliveE, htagE, hofE, hsfE, hstrE⟩
        obtain ⟨errResId, st2, hmkErr, hrepErrRes, hrcErrRes, hworld2, hext2, hb2⟩ :=
          rtIOResultMkError_sound hprops1.2.1 (e := .objPtr eid) rfl
        have hst2Eq : (errResId, st2) = st1.allocHeapCtor ioResultErrorTag [.objPtr eid] [] := by
          simp [rtIOResultMkError, allocIOResultError, isLeanObjVal] at hmkErr
          exact Prod.ext hmkErr.1.symm hmkErr.2.symm
        have hleE1 : eid ≤ st1.nextId := getObjRefCount_le_nextId_io hprops1.2.1 (by omega)
        have ha2 : HeapAcyclic st2 := by
          rw [show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_acyclic hprops1.2.1 hprops1.2.2.1 ioResultErrorTag [.objPtr eid] []
            (fun id hid => by simp at hid; subst hid; exact hleE1)
        have hc2 : HeapClosed st2 := by
          rw [show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 from congrArg Prod.snd hst2Eq]
          exact allocHeapCtor_preserves_closed hprops1.2.1 hc1 ioResultErrorTag [.objPtr eid] []
            (fun id hid => by simp at hid; subst hid; omega)
        have hshow := rtIOResultShowError_sound hrepErrRes
          (valRepresentsIOUserError_mono (heapExtends_imp_heapLiveExtends hext2) hrepErr1)
          (by rw [hworld2, hworld1, hw])
        let st3 := writeIOWorld st2 (w.recordShowError msg)
        have hb3 : HeapIdsBounded st3 := writeIOWorld_preserves_bounded hb2 _
        have ha3 : HeapAcyclic st3 := writeIOWorld_preserves_acyclic ha2 _
        have hc3 : HeapClosed st3 := writeIOWorld_preserves_closed hc2 _
        have hliveErrRes3 : st3.liveHeapObj errResId = .ok ⟨errResId, ioResultErrorTag, [.objPtr eid], []⟩ := by
          obtain ⟨_, _, o', hEq', hl', ht', hof', hsf'⟩ := hrepErrRes
          cases hEq'
          have hoid : o'.id = errResId := by
            have hf := findHeapObj_of_live_io hl'
            unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
          cases o'; simp only at hoid ht' hof' hsf'; subst hoid ht' hof' hsf'; exact hl'
        have hfstErr : errResId = st1.nextId + 1 := congrArg Prod.fst hst2Eq
        have hneE_Res : eid ≠ errResId := by omega
        have hrcE3 : st3.getObjRefCount eid = st.getObjRefCount eid + 1 := by
          have h2 := hext2.2.1 eid (by omega)
          change st2.getObjRefCount eid = _
          omega
        have hdec3 := decRefObj_exclusive_single_shared_io hliveErrRes3 hrcErrRes rfl hneE_Res (by omega)
        let st4 := (st3.setObjRc errResId 0).setObjRc eid (st3.getObjRefCount eid - 1)
        have hrcEq4 : ∀ id, st4.getObjRefCount id = st.getObjRefCount id := by
          intro id
          by_cases hE : id = eid
          · subst hE; simp only [st4, setObjRc_self_io]; omega
          · by_cases hR : id = errResId
            · rw [hR]; simp only [st4, setObjRc_other_io _ eid _ _ (Ne.symm hneE_Res), setObjRc_self_io]
              have hR1 : errResId = st.nextId + 1 := by omega
              exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
            · simp only [st4, setObjRc_other_io _ eid _ _ hE, setObjRc_other_io _ errResId _ _ hR]
              change st2.getObjRefCount id = st.getObjRefCount id
              have hst2R : st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 :=
                congrArg Prod.snd hst2Eq
              have hneR1 : id ≠ st1.nextId + 1 := by omega
              rw [hst2R]; unfold HeapState.allocHeapCtor HeapState.getObjRefCount; dsimp only
              have hbeq : (st1.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm hneR1)
              simp only [List.find?, Bool.true_and, hbeq]
              have hfl := congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0)
                (find?_filter_ne_ref_io (refs := st1.refCounts) hneR1)
              change (match st1.refCounts.filter _ |>.find? _ with | some (_, _, rc) => rc | none => 0) = _
              rw [hfl]
              exact hother1 id hE
        have hfindEq4 : ∀ id, st4.findHeapObj id = st.findHeapObj id := by
          intro id
          have hposE4 : st3.getObjRefCount eid - 1 ≠ 0 := by omega
          simp only [st4, setObjRc_findHeapObj_pos_io _ eid _ id hposE4]
          by_cases hR : id = errResId
          · rw [hR]
            have hR1 : errResId = st.nextId + 1 := by omega
            have hnone : st.findHeapObj errResId = none :=
              findHeapObj_none_of_gt_nextId_io hb (by omega)
            have hnone' : (st3.setObjRc errResId 0).findHeapObj errResId = none :=
              setObjRc_zero_find_self_io st3 errResId
            rw [hnone, hnone']
          · rw [setObjRc_findHeapObj_other_io _ errResId 0 id hR]
            change st2.findHeapObj id = st.findHeapObj id
            have hst2R : st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 :=
              congrArg Prod.snd hst2Eq
            have hneR1 : id ≠ st1.nextId + 1 := by omega
            rw [hst2R]; unfold HeapState.allocHeapCtor HeapState.findHeapObj; dsimp only
            have hbeq : (st1.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm hneR1)
            simp only [List.find?, hbeq, find?_filter_ne_obj_io hneR1]
            simp [hobjs1]
        have hext04 : HeapLiveExtends st st4 := by
          have hnid4 : st4.nextId = st.nextId + 1 := by
            have hst2R : st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr eid] []).2 :=
              congrArg Prod.snd hst2Eq
            have hnid2 : st2.nextId = st1.nextId + 1 := by rw [hst2R]; rfl
            simp only [st4, setObjRc_nextId_io, st3, writeIOWorld]
            omega
          refine ⟨by omega, fun id => by rw [hrcEq4 id]; exact Nat.le_refl _, ?_⟩
          intro id o ho
          unfold HeapState.liveHeapObj at ho ⊢
          rw [hrcEq4 id, hfindEq4 id]; exact ho
        have hb4 : HeapIdsBounded st4 := by
          have hleR3 : errResId ≤ st3.nextId := liveHeapObj_id_le_nextId hb3 hliveErrRes3
          have hleE3 : eid ≤ st3.nextId := getObjRefCount_le_nextId_io hb3 (by omega)
          exact setObjRc_preserves_bounded_io (setObjRc_preserves_bounded_io hb3 hleR3)
            (by rw [setObjRc_nextId_io]; exact hleE3)
        have ha4 : HeapAcyclic st4 :=
          setObjRc_preserves_acyclic_io (setObjRc_preserves_acyclic_io ha3 errResId 0) eid _
        have hc4 : HeapClosed st4 := by
          intro id hne; rw [hrcEq4 id] at hne
          obtain ⟨o, ho, hch⟩ := hc id hne
          refine ⟨o, hext04.2.2 id o ho, fun cid hcid => by rw [hrcEq4 cid]; exact hch cid hcid⟩
        have hworld4 : readIOWorld st4 = .ok (w.recordShowError msg) := by
          simp only [st4, setObjRc_preserves_readIOWorld, st3, readIOWorld_writeIOWorld]
        have hfir04 : ∀ cid, freshInternalRefs st st4 cid = 0 := by
          intro cid
          unfold freshInternalRefs
          have hz : ∀ p ∈ List.range (st4.nextId + 1), freshEdgeCount st st4 p cid = 0 := by
            intro p _; unfold freshEdgeCount; rw [hrcEq4 p]; cases st.getObjRefCount p <;> simp
          rw [list_map_sum_eq_io hz]
          induction (List.range (st4.nextId + 1)) with
          | nil => rfl
          | cons _ tl ih => simp [ih]
        obtain ⟨resId, st5, hmkOk, hrepOk, hrcRes, hworld5, hext5, hb5⟩ :=
          rtIOResultMkOk_sound hb4 (a := ioWorldTokenVal) (by decide)
        have hst5Eq : (resId, st5) = st4.allocHeapCtor ioResultOkTag [ioWorldTokenVal] [] := by
          simp [rtIOResultMkOk, allocIOResultOk, show isLeanObjVal ioWorldTokenVal = true by decide] at hmkOk
          exact Prod.ext hmkOk.1.symm hmkOk.2.symm
        have ha5 : HeapAcyclic st5 := by
          rw [show st5 = (st4.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst5Eq]
          exact allocHeapCtor_preserves_acyclic hb4 ha4 ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
        have hc5 : HeapClosed st5 := by
          rw [show st5 = (st4.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst5Eq]
          exact allocHeapCtor_preserves_closed hb4 hc4 ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
        have hown5 : OwnedWithFrame st st5 (fun _ => 0) [.objPtr resId] := by
          have hown45 : OwnedWithFrame st4 st5 (fun _ => 0) [.objPtr resId] := by
            rw [show resId = (st4.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).1 from congrArg Prod.fst hst5Eq,
                show st5 = (st4.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst5Eq]
            exact ownedWithFrame_allocHeapCtor_fresh_io hb4 ioResultOkTag [ioWorldTokenVal] [] (fun _ => rfl)
          intro id
          have h := hown45 id
          have htr := freshInternalRefs_trans_io hb hb4 hc4 hext04 (heapExtends_imp_heapLiveExtends hext5) id
          rw [hfir04 id] at htr
          rw [hrcEq4 id] at h
          omega
        have hne10 : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.showError errVar) k) =
            evalCodeRt ioRuntimeTableFull fuel
              ((((env.bind tmp (.objPtr errResId)).bind (tmp + 1) .unit).bind (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr resId))
              st5 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, HeapState.evalIncRef,
            HeapState.evalDecRef, hvx, hinc, hne10, ioRuntimeTableFull_sym, IORtSym.entry,
            IORtSym.sem, hmkErr, hshow, hdec3, rtIOMkWorld, hmkOk, st3, st4]
        rw [hstep]
        apply hk (.objPtr resId) st5
          ((((env.bind tmp (.objPtr errResId)).bind (tmp + 1) .unit).bind (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr resId))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
          have h3 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
          have h4 : (x == tmp) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2, h3, h4]
        · exact ⟨by rw [hworld5, hworld4], resId, ioWorldTokenVal, rfl, hrcRes, hrepOk, rfl⟩
        · exact heapLiveExtends_trans hext04 (heapExtends_imp_heapLiveExtends hext5)
        · exact hown5
        · exact hb5
        · exact ha5
        · exact hc5
      | _ => cases heval
  | markEndInit =>
    cases heval
    have hmark := rtIOMarkEndInit_sound hw
    let st1 := writeIOWorld st w.markEndInit
    have hb1 : HeapIdsBounded st1 := writeIOWorld_preserves_bounded hb _
    have ha1 : HeapAcyclic st1 := writeIOWorld_preserves_acyclic ha _
    have hc1 : HeapClosed st1 := writeIOWorld_preserves_closed hc _
    have hext1 : HeapLiveExtends st st1 := heapExtends_imp_heapLiveExtends (writeIOWorld_preserves_heapExtends st _)
    obtain ⟨resId, st2, hmkOk, hrepOk, hrcRes, hworld2, hext2, hb2⟩ :=
      rtIOResultMkOk_sound hb1 (a := ioWorldTokenVal) (by decide)
    have hst2Eq : (resId, st2) = st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] [] := by
      simp [rtIOResultMkOk, allocIOResultOk, show isLeanObjVal ioWorldTokenVal = true by decide] at hmkOk
      exact Prod.ext hmkOk.1.symm hmkOk.2.symm
    have ha2 : HeapAcyclic st2 := by
      rw [show st2 = (st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst2Eq]
      exact allocHeapCtor_preserves_acyclic hb1 ha1 ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
    have hc2 : HeapClosed st2 := by
      rw [show st2 = (st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst2Eq]
      exact allocHeapCtor_preserves_closed hb1 hc1 ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
    have hown2 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr resId] := by
      have hown12 : OwnedWithFrame st1 st2 (fun _ => 0) [.objPtr resId] := by
        rw [show resId = (st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).1 from congrArg Prod.fst hst2Eq,
            show st2 = (st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []).2 from congrArg Prod.snd hst2Eq]
        exact ownedWithFrame_allocHeapCtor_fresh_io hb1 ioResultOkTag [ioWorldTokenVal] [] (fun _ => rfl)
      intro id
      have h := hown12 id
      have htr := freshInternalRefs_trans_io hb hb1 hc1 hext1 (heapExtends_imp_heapLiveExtends hext2) id
      have hf01 : freshInternalRefs st st1 id = 0 := by
        rw [freshInternalRefs_eq_of_same_io (st1 := st1) (st2 := st) rfl (fun _ => rfl) (fun _ => rfl)]
        exact freshInternalRefs_self_io st id
      rw [hf01] at htr
      have hrc1Eq : st1.getObjRefCount id = st.getObjRefCount id := rfl
      rw [hrc1Eq] at h
      omega
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st
          (lowerIOActionInto resVar tmp ren .markEndInit k) =
        evalCodeRt ioRuntimeTableFull fuel
          (((env.bind tmp .unit).bind (tmp + 1) ioWorldTokenVal).bind resVar (.objPtr resId)) st2 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmark, rtIOMkWorld, hmkOk, st1]
    rw [hstep]
    apply hk (.objPtr resId) st2
      (((env.bind tmp .unit).bind (tmp + 1) ioWorldTokenVal).bind resVar (.objPtr resId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
      have h3 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2, h3]
    · exact ⟨by rw [hworld2, readIOWorld_writeIOWorld], resId, ioWorldTokenVal, rfl, hrcRes, hrepOk, rfl⟩
    · exact heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
    · exact hown2
    · exact hb2
    · exact ha2
    · exact hc2
  | putStr ch strVar =>
    simp only [evalIOAction] at heval
    cases hx : senv strVar with
    | none => rw [hx] at heval; cases heval
    | some sv =>
      rw [hx] at heval
      cases sv with
      | str s =>
        cases heval
        obtain ⟨hstrLt, _, vx, hvx, strId, rfl, hstr⟩ := href strVar (.str s) hx
        have hstrLtN : ren strVar < tmp := hstrLt
        have hstrNeTmp : (ren strVar == tmp) = false := beq_false_of_ne (Nat.ne_of_lt hstrLtN)
        have hstrNeTmp1 : (ren strVar == tmp + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hstrLtN))
        have hstrNeTmp2 : (ren strVar == tmp + 2) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hstrLtN)))
        have htmpNe1 : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have htmp1Ne2 : (tmp + 1 == tmp + 2) = false := beq_false_of_ne (by omega)
        obtain ⟨os, hliveS, _⟩ := readStr_liveHeapObj_io hstr
        have hrcSPos : st.getObjRefCount strId ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveS
        have hleS : strId ≤ st.nextId := liveHeapObj_id_le_nextId hb hliveS
        have hneS_c4 : strId ≠ st.nextId + 5 := by omega
        -- Unified proof parameterized by channel
        let putFnId := match ch with | .stdout => ioStdoutPutStrFnId | .stderr => ioStderrPutStrFnId
        have hputFnLt : putFnId < 2 ^ 64 := by cases ch <;> decide
        obtain ⟨stInc, stRel, hsidEq, hliveStream, hincC4, hdecStream, hrepCl, hrcC4, hnidRel,
            hrcOtherRel, hfindOtherRel, hlivePresRel, hrwRel, hbRel, haRel, hcRel⟩ :=
          allocIOStream_extract_putStr_io hb ha hc ioStreamUnsupported1FnId putFnId hputFnLt
        have hstrRel : stRel.readStr strId = .ok s := by
          unfold HeapState.readStr at hstr ⊢
          rw [hrcOtherRel strId hneS_c4, hfindOtherRel strId hneS_c4]; exact hstr
        have hrcSRel : stRel.getObjRefCount strId ≠ 0 := by
          rw [hrcOtherRel strId hneS_c4]; exact hrcSPos
        obtain ⟨stSInc, hincS, hnidSInc, hobjsSInc, _, hselfSInc, hotherSInc⟩ :=
          incRefObj_ok_of_rc_ne_zero hrcSRel
        have hpropsSInc := incRefObj_properties hbRel haRel hincS
        have hrepClS : ValRepresentsClosure stSInc (.objPtr (st.nextId + 5)) putFnId 2 [] :=
          valRepresentsClosure_mono hpropsSInc.1 hrepCl
        have hrcC4S : stSInc.getObjRefCount (st.nextId + 5) = 1 := by
          rw [hotherSInc (st.nextId + 5) (Ne.symm hneS_c4), hrcC4]
        have hliveClS : stSInc.liveHeapObj (st.nextId + 5) =
            .ok ⟨st.nextId + 5, leanClosureTag, [], encodeClosureScalars putFnId 2 0⟩ := by
          obtain ⟨_, _, _, _, _, _, oCl, hEq, hlive, htag, hof, hsf⟩ := hrepClS
          cases hEq
          have hoid : oCl.id = st.nextId + 5 := by
            have hf := findHeapObj_of_live_io hlive
            unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
          cases oCl; simp only at hoid htag hof hsf; subst hoid htag hof hsf; exact hlive
        obtain ⟨stDel, hdelCl, hrcC4Del, hpresDel, hbDel, haDel⟩ :=
          delObjShell_exclusive_properties hpropsSInc.2.1 hpropsSInc.2.2.1 hliveClS hrcC4S
        have hrelApply : releaseClosureForApply stSInc (st.nextId + 5) [] = .ok stDel := by
          simp [releaseClosureForApply, hrcC4S, hdelCl]
        have hdecCl : decodeClosure stSInc (.objPtr (st.nextId + 5)) =
            .ok { objId := st.nextId + 5, funId := putFnId, arity := 2, numFixed := 0, fixed := [] } :=
          decodeClosure_of_represents_ptr hrepClS
        have hrcSDel : stDel.getObjRefCount strId = st.getObjRefCount strId + 1 := by
          have h1 := hpresDel.2.1 strId hneS_c4 (by omega)
          rw [h1, hselfSInc, hrcOtherRel strId hneS_c4]
        have hstrDel : stDel.readStr strId = .ok s := by
          have hliveSInc := hpropsSInc.1.2.2 strId os (hlivePresRel strId os hliveS)
          have hliveSDel := hpresDel.2.2 strId os hneS_c4 hliveSInc
          unfold HeapState.readStr at hstr ⊢
          have hfDel := findHeapObj_of_live_io hliveSDel
          have hf0 := findHeapObj_of_live_io hliveS
          rw [hf0] at hstr
          have hneD : ¬ stDel.getObjRefCount strId = 0 := by omega
          simp only [hrcSPos, ↓reduceIte] at hstr
          simp only [hneD, ↓reduceIte, hfDel, hstr]
        obtain ⟨stSDec, hdecS, hnidSDec, hobjsSDec, hselfSDec, hotherSDec, _, hbSDec, haSDec⟩ :=
          decRefObj_shared_properties hbDel haDel (objId := strId) (by omega)
        have hstSDecEq : stSDec = stDel.setObjRc strId (stDel.getObjRefCount strId - 1) := by
          unfold HeapState.decRefObj HeapState.decRefObjFuel at hdecS
          have h0 : (stDel.getObjRefCount strId == 0) = false := beq_false_of_ne (by omega)
          have hng : ¬ (1 > stDel.getObjRefCount strId) := by omega
          have hgt : 1 < stDel.getObjRefCount strId := by omega
          simp [h0, hng, hgt] at hdecS; exact hdecS.symm
        have hdelEq : stDel = { stSInc with
            refCounts := stSInc.refCounts.filter (fun (isObj, id, _) => !isObj || id != st.nextId + 5)
            heapObjs := stSInc.heapObjs.filter (fun o => o.id != st.nextId + 5) } := by
          simp [HeapState.delObjShell, HeapState.mutateHeapObjExclusive, hliveClS, hrcC4S,
            Except.bind, bind, pure, Except.pure] at hdelCl
          exact hdelCl.symm
        have hrcEqSDec : ∀ id, stSDec.getObjRefCount id = st.getObjRefCount id := by
          intro id
          by_cases hS : id = strId
          · subst hS; omega
          · by_cases h4 : id = st.nextId + 5
            · subst h4
              rw [hotherSDec _ hS, hrcC4Del]
              exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
            · rw [hotherSDec id hS]
              have hrcD : stDel.getObjRefCount id = stSInc.getObjRefCount id := by
                rw [hdelEq]; unfold HeapState.getObjRefCount; dsimp only; exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0) (find?_filter_ne_ref_io h4)
              rw [hrcD, hotherSInc id hS, hrcOtherRel id h4]
        have hfindEqSDec : ∀ id, stSDec.findHeapObj id = st.findHeapObj id := by
          intro id
          have hf1 : stSDec.findHeapObj id = stDel.findHeapObj id := by
            simp [HeapState.findHeapObj, hobjsSDec]
          rw [hf1]
          by_cases h4 : id = st.nextId + 5
          · subst h4
            have hnone : st.findHeapObj (st.nextId + 5) = none := by
              unfold HeapState.findHeapObj; rw [List.find?_eq_none]
              intro o ho; have := hb.2 o ho; simp; omega
            have hnone' : stDel.findHeapObj (st.nextId + 5) = none := by
              rw [hdelEq]; unfold HeapState.findHeapObj; dsimp only
              rw [List.find?_eq_none]; intro o ho
              have := (List.mem_filter.mp ho).2; simp at this; simp [this]
            rw [hnone, hnone']
          · have hf2 : stDel.findHeapObj id = stSInc.findHeapObj id := by
              rw [hdelEq]; unfold HeapState.findHeapObj; dsimp only; exact find?_filter_ne_obj_io h4
            rw [hf2, show stSInc.findHeapObj id = stRel.findHeapObj id by simp [HeapState.findHeapObj, hobjsSInc],
                hfindOtherRel id h4]
        have hrwDel : readIOWorld stDel = .ok w := by
          rw [delObjShell_preserves_readIOWorld hdelCl, incRefObj_preserves_readIOWorld hincS, hrwRel, hw]
        let stW := writeIOWorld stSDec (w.appendOut ch s)
        let pr := stW.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
        have hbW : HeapIdsBounded stW := writeIOWorld_preserves_bounded hbSDec _
        have haW : HeapAcyclic stW := writeIOWorld_preserves_acyclic haSDec _
        have hext0SDec : HeapLiveExtends st stSDec := by
          refine ⟨by rw [hnidSDec, show stDel.nextId = stSInc.nextId by rw [hdelEq], hnidSInc, hnidRel]; omega,
            fun id => by rw [hrcEqSDec id]; exact Nat.le_refl _, ?_⟩
          intro id o ho
          unfold HeapState.liveHeapObj at ho ⊢
          rw [hrcEqSDec id, hfindEqSDec id]; exact ho
        have hcSDec : HeapClosed stSDec := by
          intro id hne; rw [hrcEqSDec id] at hne
          obtain ⟨o, ho, hch⟩ := hc id hne
          refine ⟨o, hext0SDec.2.2 id o ho, fun cid hcid => by rw [hrcEqSDec cid]; exact hch cid hcid⟩
        have hcW : HeapClosed stW := writeIOWorld_preserves_closed hcSDec _
        have hext0W : HeapLiveExtends st stW :=
          heapLiveExtends_trans hext0SDec (heapExtends_imp_heapLiveExtends (writeIOWorld_preserves_heapExtends stSDec _))
        have hliveRes := allocHeapCtor_live_cl hbW ioResultOkTag [ioWorldTokenVal] []
        have hbRes := allocHeapCtor_preserves_bounded_cl hbW ioResultOkTag [ioWorldTokenVal] []
        have haRes := allocHeapCtor_preserves_acyclic hbW haW ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
        have hcRes := allocHeapCtor_preserves_closed hbW hcW ioResultOkTag [ioWorldTokenVal] [] (fun _ h => by simp [ioWorldTokenVal] at h)
        have hextWRes := heapExtends_imp_heapLiveExtends (allocHeapCtor_extends_cl hbW ioResultOkTag [ioWorldTokenVal] [])
        have hownWRes : OwnedWithFrame stW pr.2 (fun _ => 0) [.objPtr pr.1] :=
          ownedWithFrame_allocHeapCtor_fresh_io hbW ioResultOkTag [ioWorldTokenVal] [] (fun _ => rfl)
        have hfir0W : ∀ cid, freshInternalRefs st stW cid = 0 := by
          intro cid; unfold freshInternalRefs
          have hz : ∀ p ∈ List.range (stW.nextId + 1), freshEdgeCount st stW p cid = 0 := by
            intro p _; unfold freshEdgeCount; change (if st.getObjRefCount p == 0 && stSDec.getObjRefCount p != 0 then _ else 0) = 0
            rw [hrcEqSDec p]; cases st.getObjRefCount p <;> simp
          rw [list_map_sum_eq_io hz]
          induction (List.range (stW.nextId + 1)) with
          | nil => rfl
          | cons _ tl ih => simp [ih]
        have hownRes : OwnedWithFrame st pr.2 (fun _ => 0) [.objPtr pr.1] := by
          intro id
          have h := hownWRes id
          have htr := freshInternalRefs_trans_io hb hbW hcW hext0W hextWRes id
          rw [hfir0W id] at htr
          have hrcW : stW.getObjRefCount id = st.getObjRefCount id := hrcEqSDec id
          rw [hrcW] at h
          dsimp only [pr] at h ⊢
          omega
        have hfnLookup : ioStreamFnTable putFnId =
            some ⟨putFnId, (match ch with | .stdout => "lean_native_rt_stdout_put_str" | .stderr => "lean_native_rt_stderr_put_str"), 2, rtStreamPutStr ch⟩ := by
          cases ch <;> rfl
        have hrtPut : rtStreamPutStr ch [.objPtr strId, ioWorldTokenVal] stDel = .ok (.objPtr pr.1, pr.2) := by
          simp [rtStreamPutStr, mkIOBoxedWrapper, strArg, hstrDel, hrwDel, decRefVal, hdecS, stW, pr]
        have happly : rtApplyK 2 2 ioStreamFnTable [.objPtr (st.nextId + 5), .objPtr strId, ioWorldTokenVal] stSInc =
            .ok (.objPtr pr.1, pr.2) := by
          have hwfS : Val.wfField (.objPtr strId) = true := rfl
          have hwfW : Val.wfField ioWorldTokenVal = true := by decide
          simp [rtApplyK, applyClosure, hwfS, hwfW, hdecCl, hrelApply, hfnLookup, hrtPut]
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.putStr ch strVar) k) =
            evalCodeRt ioRuntimeTableFull fuel
              ((((env.bind tmp (.objPtr (st.nextId + 7))).bind (tmp + 1) (.objPtr (st.nextId + 5))).bind
                (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr pr.1))
              pr.2 k := by
          cases ch <;>
          · dsimp only [putFnId] at hsidEq hliveStream hincC4 hdecStream happly
            rw [hsidEq] at hliveStream hdecStream
            simp only [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalCtorGet, evalVarList,
              HeapState.evalIncRef, HeapState.evalDecRef, ioRuntimeTableFull_sym,
              ioRuntimeTableFull_closureSym, IORtSym.entry, IORtSym.sem, ClosureRtSym.entry,
              ClosureRtSym.sem, rtGetStdout, rtGetStderr, rtIOMkWorld, VarEnv.bind_self,
              VarEnv.bind_ne _ _ _ _ htmpNe1, VarEnv.bind_ne _ _ _ _ hstrNeTmp,
              VarEnv.bind_ne _ _ _ _ hstrNeTmp1, VarEnv.bind_ne _ _ _ _ hstrNeTmp2,
              VarEnv.bind_ne _ _ _ _ htmp1Ne2,
              hvx, hsidEq, hliveStream, hincC4, hdecStream, hincS, happly,
              ioStreamPutStrIdx, Except.bind, List.getElem?_cons_succ, List.getElem?_cons_zero,
              ↓reduceIte]
        rw [hstep]
        apply hk (.objPtr pr.1) pr.2
          ((((env.bind tmp (.objPtr (st.nextId + 7))).bind (tmp + 1) (.objPtr (st.nextId + 5))).bind
            (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr pr.1))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
          have h3 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
          have h4 : (x == tmp) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2, h3, h4]
        · exact ⟨by rw [allocHeapCtor_preserves_readIOWorld, readIOWorld_writeIOWorld], pr.1,
            ioWorldTokenVal, rfl, hliveRes.2,
            ⟨by decide, pr.1, _, rfl, hliveRes.1, rfl, rfl, rfl⟩, rfl⟩
        · exact heapLiveExtends_trans hext0W hextWRes
        · exact hownRes
        · exact hbRes
        · exact haRes
        · exact hcRes
      | _ => cases heval
  | getLine =>
    cases heval
    have htmpNe1 : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
    have htmp1Ne2 : (tmp + 1 == tmp + 2) = false := beq_false_of_ne (by omega)
    obtain ⟨stInc, stRel, hsidEq, hliveStream, hincC3, hdecStream, hrepCl, hrcC3, hnidRel,
        hrcOtherRel, hfindOtherRel, hlivePresRel, hrwRel, hbRel, haRel, hcRel⟩ :=
      allocIOStream_extract_getLine_io hb ha hc ioStdinGetLineFnId ioStreamUnsupported2FnId (by decide)
    have hliveCl : stRel.liveHeapObj (st.nextId + 4) =
        .ok ⟨st.nextId + 4, leanClosureTag, [], encodeClosureScalars ioStdinGetLineFnId 1 0⟩ := by
      obtain ⟨_, _, _, _, _, _, oCl, hEq, hlive, htag, hof, hsf⟩ := hrepCl
      cases hEq
      have hoid : oCl.id = st.nextId + 4 := by
        have hf := findHeapObj_of_live_io hlive
        unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
      cases oCl; simp only at hoid htag hof hsf; subst hoid htag hof hsf; exact hlive
    obtain ⟨stDel, hdelCl, hrcC3Del, hpresDel, hbDel, haDel⟩ :=
      delObjShell_exclusive_properties hbRel haRel hliveCl hrcC3
    have hrelApply : releaseClosureForApply stRel (st.nextId + 4) [] = .ok stDel := by
      simp [releaseClosureForApply, hrcC3, hdelCl]
    have hdecCl : decodeClosure stRel (.objPtr (st.nextId + 4)) =
        .ok { objId := st.nextId + 4, funId := ioStdinGetLineFnId, arity := 1, numFixed := 0, fixed := [] } :=
      decodeClosure_of_represents_ptr hrepCl
    have hdelEq : stDel = { stRel with
        refCounts := stRel.refCounts.filter (fun (isObj, id, _) => !isObj || id != st.nextId + 4)
        heapObjs := stRel.heapObjs.filter (fun o => o.id != st.nextId + 4) } := by
      simp [HeapState.delObjShell, HeapState.mutateHeapObjExclusive, hliveCl, hrcC3,
        Except.bind, bind, pure, Except.pure] at hdelCl
      exact hdelCl.symm
    have hrcEqDel : ∀ id, stDel.getObjRefCount id = st.getObjRefCount id := by
      intro id
      by_cases h3 : id = st.nextId + 4
      · subst h3; rw [hrcC3Del]; exact (getObjRefCount_zero_of_gt_nextId_io hb (by omega)).symm
      · have hrcD : stDel.getObjRefCount id = stRel.getObjRefCount id := by
          rw [hdelEq]; unfold HeapState.getObjRefCount; dsimp only
          exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0) (find?_filter_ne_ref_io h3)
        rw [hrcD, hrcOtherRel id h3]
    have hfindEqDel : ∀ id, stDel.findHeapObj id = st.findHeapObj id := by
      intro id
      by_cases h3 : id = st.nextId + 4
      · subst h3
        have hnone : st.findHeapObj (st.nextId + 4) = none := by
          unfold HeapState.findHeapObj; rw [List.find?_eq_none]
          intro o ho; have := hb.2 o ho; simp; omega
        have hnone' : stDel.findHeapObj (st.nextId + 4) = none := by
          rw [hdelEq]; unfold HeapState.findHeapObj; dsimp only
          rw [List.find?_eq_none]; intro o ho
          have := (List.mem_filter.mp ho).2; simp at this; simp [this]
        rw [hnone, hnone']
      · have hfD : stDel.findHeapObj id = stRel.findHeapObj id := by
          rw [hdelEq]; unfold HeapState.findHeapObj; dsimp only; exact find?_filter_ne_obj_io h3
        rw [hfD, hfindOtherRel id h3]
    have hrwDel : readIOWorld stDel = .ok w := by
      rw [delObjShell_preserves_readIOWorld hdelCl, hrwRel, hw]
    have hext0Del : HeapLiveExtends st stDel := by
      refine ⟨by rw [show stDel.nextId = stRel.nextId by rw [hdelEq], hnidRel]; omega,
        fun id => by rw [hrcEqDel id]; exact Nat.le_refl _, ?_⟩
      intro id o ho
      unfold HeapState.liveHeapObj at ho ⊢
      rw [hrcEqDel id, hfindEqDel id]; exact ho
    have hcDel : HeapClosed stDel := by
      intro id hne; rw [hrcEqDel id] at hne
      obtain ⟨o, ho, hch⟩ := hc id hne
      refine ⟨o, hext0Del.2.2 id o ho, fun cid hcid => by rw [hrcEqDel cid]; exact hch cid hcid⟩
    let line := w.popIn.1
    let w' := w.popIn.2
    let stW := writeIOWorld stDel w'
    let ps := stW.allocStr line
    let pr := ps.2.allocHeapCtor ioResultOkTag [.objPtr ps.1] []
    have hbW : HeapIdsBounded stW := writeIOWorld_preserves_bounded hbDel _
    have haW : HeapAcyclic stW := writeIOWorld_preserves_acyclic haDel _
    have hcW : HeapClosed stW := writeIOWorld_preserves_closed hcDel _
    have hext0W : HeapLiveExtends st stW :=
      heapLiveExtends_trans hext0Del (heapExtends_imp_heapLiveExtends (writeIOWorld_preserves_heapExtends stDel _))
    have hstrLive : ps.2.readStr ps.1 = .ok line := (readStr_allocStr stW line).1
    have hbS : HeapIdsBounded ps.2 := allocHeapCtor_preserves_bounded hbW strTag [] [bytesVal (utf8Layout line).data]
    have haS : HeapAcyclic ps.2 := allocHeapCtor_preserves_acyclic hbW haW strTag [] [bytesVal (utf8Layout line).data] (fun _ h => by cases h)
    have hcS : HeapClosed ps.2 := allocHeapCtor_preserves_closed hbW hcW strTag [] [bytesVal (utf8Layout line).data] (fun _ h => by cases h)
    have hextWS : HeapLiveExtends stW ps.2 :=
      heapExtends_imp_heapLiveExtends (allocHeapCtor_extends hbW strTag [] [bytesVal (utf8Layout line).data])
    have hownWS : OwnedWithFrame stW ps.2 (fun _ => 0) [.objPtr ps.1] :=
      ownedWithFrame_allocHeapCtor_fresh_io hbW strTag [] [bytesVal (utf8Layout line).data] (fun _ => rfl)
    have hrcS1 : ps.2.getObjRefCount ps.1 = 1 :=
      (allocHeapCtor_live_cl hbW strTag [] [bytesVal (utf8Layout line).data]).2
    have hleS : ps.1 ≤ ps.2.nextId := getObjRefCount_le_nextId_io hbS (by omega)
    have hliveRes := allocHeapCtor_live_cl hbS ioResultOkTag [.objPtr ps.1] []
    have hbRes := allocHeapCtor_preserves_bounded_cl hbS ioResultOkTag [.objPtr ps.1] []
    have haRes := allocHeapCtor_preserves_acyclic hbS haS ioResultOkTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; exact hleS)
    have hcRes := allocHeapCtor_preserves_closed hbS hcS ioResultOkTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; omega)
    have hextSRes := allocHeapCtor_extends_cl hbS ioResultOkTag [.objPtr ps.1] []
    have hownWRes : OwnedWithFrame stW pr.2 (fun _ => 0) [.objPtr pr.1] :=
      ownedWithFrame_allocHeapCtor_child_io hbW hbS hextWS ioResultOkTag (.objPtr ps.1) [] hownWS
    have hfir0W : ∀ cid, freshInternalRefs st stW cid = 0 := by
      intro cid; unfold freshInternalRefs
      have hz : ∀ p ∈ List.range (stW.nextId + 1), freshEdgeCount st stW p cid = 0 := by
        intro p _; unfold freshEdgeCount; change (if st.getObjRefCount p == 0 && stDel.getObjRefCount p != 0 then _ else 0) = 0
        rw [hrcEqDel p]; cases st.getObjRefCount p <;> simp
      rw [list_map_sum_eq_io hz]
      induction (List.range (stW.nextId + 1)) with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    have hextWRes : HeapLiveExtends stW pr.2 :=
      heapLiveExtends_trans hextWS (heapExtends_imp_heapLiveExtends hextSRes)
    have hownRes : OwnedWithFrame st pr.2 (fun _ => 0) [.objPtr pr.1] := by
      intro id
      have h := hownWRes id
      have htr := freshInternalRefs_trans_io hb hbW hcW hext0W hextWRes id
      rw [hfir0W id] at htr
      have hrcW : stW.getObjRefCount id = st.getObjRefCount id := hrcEqDel id
      rw [hrcW] at h
      omega
    have hfnLookup : ioStreamFnTable ioStdinGetLineFnId =
        some ⟨ioStdinGetLineFnId, "lean_native_rt_stdin_get_line", 1, rtStreamGetLine⟩ := rfl
    have hrtGet : rtStreamGetLine [ioWorldTokenVal] stDel = .ok (.objPtr pr.1, pr.2) := by
      simp [rtStreamGetLine, mkIOBoxedWrapper, hrwDel, line, w', stW, ps, pr]
    have happly : rtApplyK 1 2 ioStreamFnTable [.objPtr (st.nextId + 4), ioWorldTokenVal] stRel =
        .ok (.objPtr pr.1, pr.2) := by
      have hwfW : Val.wfField ioWorldTokenVal = true := by decide
      simp [rtApplyK, applyClosure, hwfW, hdecCl, hrelApply, hfnLookup, hrtGet]
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren .getLine k) =
        evalCodeRt ioRuntimeTableFull fuel
          ((((env.bind tmp (.objPtr (st.nextId + 7))).bind (tmp + 1) (.objPtr (st.nextId + 4))).bind
            (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr pr.1))
          pr.2 k := by
      rw [hsidEq] at hliveStream hdecStream
      simp only [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalCtorGet, evalVarList,
        HeapState.evalIncRef, HeapState.evalDecRef, ioRuntimeTableFull_sym,
        ioRuntimeTableFull_closureSym, IORtSym.entry, IORtSym.sem, ClosureRtSym.entry,
        ClosureRtSym.sem, rtGetStdin, rtIOMkWorld, VarEnv.bind_self,
        VarEnv.bind_ne _ _ _ _ htmpNe1, VarEnv.bind_ne _ _ _ _ htmp1Ne2,
        hsidEq, hliveStream, hincC3, hdecStream, happly,
        ioStreamGetLineIdx, Except.bind, List.getElem?_cons_succ, List.getElem?_cons_zero,
        ↓reduceIte]
    rw [hstep]
    apply hk (.objPtr pr.1) pr.2
      ((((env.bind tmp (.objPtr (st.nextId + 7))).bind (tmp + 1) (.objPtr (st.nextId + 4))).bind
        (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr pr.1))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
      have h3 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
      have h4 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2, h3, h4]
    · exact ⟨by rw [allocHeapCtor_preserves_readIOWorld, allocStr_preserves_readIOWorld,
        readIOWorld_writeIOWorld]; rfl, pr.1, .objPtr ps.1, rfl, hliveRes.2,
        ⟨rfl, pr.1, _, rfl, hliveRes.1, rfl, rfl, rfl⟩,
        ⟨ps.1, rfl, readStr_mono hextSRes hstrLive⟩⟩
    · exact heapLiveExtends_trans hext0W hextWRes
    · exact hownRes
    · exact hbRes
    · exact haRes
    · exact hcRes
  | bind dst act1 act2 ih1 ih2 =>
    simp only [evalIOAction] at heval
    cases h1 : evalIOAction senv w act1 with
    | error err => rw [h1] at heval; cases heval
    | ok res1 =>
      rw [h1] at heval
      have href1 : EnvRefinesIOSrcRen tmp (tmp + 3) ren st senv env := by
        intro x sv hx
        obtain ⟨hlt, _, v, hv, hrv⟩ := href x sv hx
        exact ⟨Nat.lt_trans hlt (by omega), Nat.ne_of_lt hlt, v, hv, hrv⟩
      unfold lowerIOActionInto
      apply ih1 (by omega) hb ha hc hw href1 h1
      intro vR1 st1 env1 hR1 henv1 hrefR1 hext1 hown1 hb1 ha1 hc1
      cases res1 with
      | ok sv1 w1 =>
        obtain ⟨hw1, r1Id, vPayload, rfl, hrcR1, hrepOk, hrefPayload⟩ := hrefR1
        have hisOk := rtIOResultIsOk_of_ok hrepOk
        obtain ⟨st1', htake, hrcR1Zero, hrcEq1, hliveOther1, hrw1', hext01', hown01', hb1', ha1', hc1'⟩ :=
          rtIOResultTakeValue_owned_sound hb1 ha1 hc hc1 hext1 hown1 hrepOk hrcR1
        have hR1_ne : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsOk.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultTakeValue.sym [tmp] .objPtr true)
                    (lowerIOActionInto resVar (tmp + 3) (ren.update dst (tmp + 2)) act2
                      (.decRef (tmp + 2) 1 k)))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) vPayload) st1'
              (lowerIOActionInto resVar (tmp + 3) (ren.update dst (tmp + 2)) act2
                (.decRef (tmp + 2) 1 k)) := by
          simp [evalCodeRt, evalExprRt, evalVarList, hR1, hR1_ne, ioRuntimeTableFull_sym,
            IORtSym.entry, IORtSym.sem, hisOk, htake]
        rw [hstep]
        have hrefPayload' : ValRefinesIOSrc st1' sv1 vPayload := by
          have hownP := hown01'
          cases sv1 with
          | unit => exact hrefPayload
          | u32 _ => exact hrefPayload
          | bool _ => exact hrefPayload
          | u64 u =>
            obtain ⟨bid, ob, rfl, hlb, htb, hofb, hsfb⟩ := hrefPayload
            have hne : bid ≠ r1Id := by
              intro h; subst h; have := hownP bid; simp [objPtrCount, hrcR1Zero] at this
            exact ⟨bid, ob, rfl, hliveOther1 bid ob hne hlb, htb, hofb, hsfb⟩
          | str s =>
            obtain ⟨sid, rfl, hstr⟩ := hrefPayload
            have hne : sid ≠ r1Id := by
              intro h; subst h; have := hownP sid; simp [objPtrCount, hrcR1Zero] at this
            obtain ⟨os, hls, _⟩ := readStr_liveHeapObj_io hstr
            have hls' := hliveOther1 sid os hne hls
            refine ⟨sid, rfl, ?_⟩
            unfold HeapState.readStr at hstr ⊢
            rw [hrcEq1 sid hne]
            have hf0 := findHeapObj_of_live_io hls
            have hf' := findHeapObj_of_live_io hls'
            rw [hf0] at hstr; rw [hf']; exact hstr
          | ioErr msg =>
            obtain ⟨eid, oe, sid, rfl, hle, hte, hofe, hsfe, hstr⟩ := hrefPayload
            have hneE : eid ≠ r1Id := by
              intro h; subst h; have := hownP eid; simp [objPtrCount, hrcR1Zero] at this
            have hle' := hliveOther1 eid oe hneE hle
            obtain ⟨oE', hoE', hchE⟩ := hc1' eid (liveHeapObj_rc_ne_zero_cl hle')
            rw [hle'] at hoE'; cases hoE'
            have hrcS' := hchE sid (by simp [hofe])
            have hneS : sid ≠ r1Id := fun h => hrcS' (by subst h; exact hrcR1Zero)
            obtain ⟨os, hls, _⟩ := readStr_liveHeapObj_io hstr
            have hls' := hliveOther1 sid os hneS hls
            refine ⟨eid, oe, sid, rfl, hle', hte, hofe, hsfe, ?_⟩
            unfold HeapState.readStr at hstr ⊢
            rw [hrcEq1 sid hneS]
            have hf0 := findHeapObj_of_live_io hls
            have hf' := findHeapObj_of_live_io hls'
            rw [hf0] at hstr; rw [hf']; exact hstr
        have href2 : EnvRefinesIOSrcRen resVar (tmp + 3) (ren.update dst (tmp + 2)) st1'
            (senv.bind dst sv1) ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) vPayload) := by
          intro x sv hx
          simp only [IOSrcEnv.bind, IOVarRename.update] at hx ⊢
          by_cases hxd : (x == dst) = true
          · simp only [hxd, ↓reduceIte] at hx ⊢
            cases hx
            exact ⟨by show tmp + 2 < tmp + 3; omega,
                   by show tmp + 2 ≠ resVar; omega, vPayload, by simp, hrefPayload'⟩
          · simp only [hxd, Bool.false_eq_true, ↓reduceIte] at hx ⊢
            obtain ⟨hlt, hne, v, hv, hrv⟩ := href x sv hx
            have hx1 : env1 (ren x) = env (ren x) :=
              henv1 (ren x) (Nat.lt_trans hlt (by omega)) (Nat.ne_of_lt hlt)
            have hne2 : (ren x == tmp + 2) = false :=
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans hlt (by omega)))
            have hne1 : (ren x == tmp + 1) = false :=
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans hlt (by omega)))
            exact ⟨Nat.lt_trans hlt (by omega), hne, v,
              by simp [VarEnv.bind, hne2, hne1, hx1, hv],
              valRefinesIOSrc_mono hext01' hrv⟩
        apply ih2 (by omega) hb1' ha1' hc1' (by rw [hrw1', hw1]) href2 heval
        intro vRes2 st2 env2 hRes2 henv2 hrefRes2 hext2 hown2 hb2 ha2 hc2
        have hown02 : OwnedWithFrame st st2 (fun _ => 0) [vPayload, vRes2] :=
          ownedWithFrame_compose_io hb hb1' hc1' hext01' hext2 hown01' hown2
        have hext02 : HeapLiveExtends st st2 := heapLiveExtends_trans hext01' hext2
        obtain ⟨st3, hdecPayload, hrefRes3, hext03, hown03, hb3, ha3, hc3⟩ :=
          decRefVal_scope_exit_io hb2 ha2 hc hc2 hext02 hown02
            (valRefinesIOSrc_mono hext2 hrefPayload') hrefRes2
        have hfresh2 : env2 (tmp + 2) = some vPayload := by
          have := henv2 (tmp + 2) (by omega) (by omega)
          simpa using this
        have hevalDec : st2.evalDecRef env2 (tmp + 2) 1 = .ok st3 := by
          cases sv1 with
          | unit =>
            have hEq : vPayload = ioWorldTokenVal := hrefPayload
            subst hEq
            simp [HeapState.evalDecRef, hfresh2, ioWorldTokenVal]
            simpa [decRefVal, ioWorldTokenVal] using hdecPayload
          | u32 c =>
            have hEq : vPayload = ioBoxedUInt32Val c := hrefPayload
            subst hEq
            simp [HeapState.evalDecRef, hfresh2, ioBoxedUInt32Val]
            simpa [decRefVal, ioBoxedUInt32Val] using hdecPayload
          | bool b =>
            have hEq : vPayload = ioBoxedBoolVal b := hrefPayload
            subst hEq
            simp [HeapState.evalDecRef, hfresh2, ioBoxedBoolVal]
            simpa [decRefVal, ioBoxedBoolVal] using hdecPayload
          | u64 _ =>
            obtain ⟨bid, _, rfl, _⟩ := hrefPayload
            simp [HeapState.evalDecRef, hfresh2]
            simpa [decRefVal] using hdecPayload
          | str _ =>
            obtain ⟨sid, rfl, _⟩ := hrefPayload
            simp [HeapState.evalDecRef, hfresh2]
            simpa [decRefVal] using hdecPayload
          | ioErr _ =>
            obtain ⟨eid, _, _, rfl, _⟩ := hrefPayload
            simp [HeapState.evalDecRef, hfresh2]
            simpa [decRefVal] using hdecPayload
        simp only [evalCodeRt, hevalDec]
        apply hk vRes2 st3 env2 hRes2 _ hrefRes3 hext03 hown03 hb3 ha3 hc3
        intro x hlt hne
        have hx2 := henv2 x (by omega) hne
        have hx1 := henv1 x (by omega) (by omega)
        have hne2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
        have hne1 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
        rw [hx2]
        simp [VarEnv.bind, hne2, hne1, hx1]
      | error msg w1 =>
        cases heval
        obtain ⟨hw1, r1Id, vErr, rfl, hrcR1, hrepErr, hrefErr⟩ := hrefR1
        have hisOk := rtIOResultIsOk_of_error hrepErr
        have hR1_ne : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsOk.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultTakeValue.sym [tmp] .objPtr true)
                    (lowerIOActionInto resVar (tmp + 3) (ren.update dst (tmp + 2)) act2
                      (.decRef (tmp + 2) 1 k)))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool false)).bind resVar (.objPtr r1Id)) st1 k := by
          simp [evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList, hR1, hR1_ne,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hisOk]
        rw [hstep]
        apply hk (.objPtr r1Id) st1 ((env1.bind (tmp + 1) (.bool false)).bind resVar (.objPtr r1Id))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2, henv1 x (by omega) (by omega)]
        · exact ⟨hw1, r1Id, vErr, rfl, hrcR1, hrepErr, hrefErr⟩
        · exact hext1
        · exact hown1
        · exact hb1
        · exact ha1
        · exact hc1
  | tryCatch errVar act1 handler ih1 ih2 =>
    simp only [evalIOAction] at heval
    cases h1 : evalIOAction senv w act1 with
    | error err => rw [h1] at heval; cases heval
    | ok res1 =>
      rw [h1] at heval
      have href1 : EnvRefinesIOSrcRen tmp (tmp + 3) ren st senv env := by
        intro x sv hx
        obtain ⟨hlt, _, v, hv, hrv⟩ := href x sv hx
        exact ⟨Nat.lt_trans hlt (by omega), Nat.ne_of_lt hlt, v, hv, hrv⟩
      unfold lowerIOActionInto
      apply ih1 (by omega) hb ha hc hw href1 h1
      intro vR1 st1 env1 hR1 henv1 hrefR1 hext1 hown1 hb1 ha1 hc1
      cases res1 with
      | ok sv1 w1 =>
        cases heval
        obtain ⟨hw1, r1Id, vPayload, rfl, hrcR1, hrepOk, hrefPayload⟩ := hrefR1
        have hisErr := rtIOResultIsError_of_ok hrepOk
        have hR1_ne : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsError.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultGetError.sym [tmp] .objPtr true)
                    (.incRef (tmp + 2) 1
                      (.decRef tmp 1
                        (lowerIOActionInto resVar (tmp + 3) (ren.update errVar (tmp + 2)) handler
                          (.decRef (tmp + 2) 1 k)))))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool false)).bind resVar (.objPtr r1Id)) st1 k := by
          simp [evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList, hR1, hR1_ne,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hisErr]
        rw [hstep]
        apply hk (.objPtr r1Id) st1 ((env1.bind (tmp + 1) (.bool false)).bind resVar (.objPtr r1Id))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2, henv1 x (by omega) (by omega)]
        · exact ⟨hw1, r1Id, vPayload, rfl, hrcR1, hrepOk, hrefPayload⟩
        · exact hext1
        · exact hown1
        · exact hb1
        · exact ha1
        · exact hc1
      | error msg w1 =>
        obtain ⟨hw1, r1Id, vErr, rfl, hrcR1, hrepErr, hrefErr⟩ := hrefR1
        have hisErr := rtIOResultIsError_of_error hrepErr
        have hgetErr := rtIOResultGetError_of_error hrepErr
        obtain ⟨hobjErr, oidR1, oR1, hEqR1, hliveR1, _, hofR1, _⟩ := hrepErr
        cases hEqR1
        obtain ⟨st1Inc, st1', hincErr, hdecR1, hrcR1Zero, hrcEq1, _, hliveOther1, hrw1', hext01',
            hown01', hb1', ha1', hc1'⟩ :=
          owned_extract_wrapper_io hb1 ha1 hc hc1 hext1 hown1 hliveR1 hrcR1 hofR1 hobjErr
        obtain ⟨eid, oe, sid, rfl, hle, hte, hofe, hsfe, hstr⟩ := hrefErr
        have hR1_ne1 : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hR1_ne2 : (tmp == tmp + 2) = false := beq_false_of_ne (by omega)
        have hincEval : st1.evalIncRef ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) (.objPtr eid))
            (tmp + 2) 1 = .ok st1Inc := by
          simp [HeapState.evalIncRef]; simpa [incRefVal] using hincErr
        have hdecEval : st1Inc.evalDecRef ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) (.objPtr eid))
            tmp 1 = .ok st1' := by
          simp [HeapState.evalDecRef, hR1_ne2, hR1_ne1, hR1, hdecR1]
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsError.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultGetError.sym [tmp] .objPtr true)
                    (.incRef (tmp + 2) 1
                      (.decRef tmp 1
                        (lowerIOActionInto resVar (tmp + 3) (ren.update errVar (tmp + 2)) handler
                          (.decRef (tmp + 2) 1 k)))))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) (.objPtr eid)) st1'
              (lowerIOActionInto resVar (tmp + 3) (ren.update errVar (tmp + 2)) handler
                (.decRef (tmp + 2) 1 k)) := by
          simp [evalCodeRt, evalExprRt, evalVarList, hR1, hR1_ne1, ioRuntimeTableFull_sym,
            IORtSym.entry, IORtSym.sem, hisErr, hgetErr, hincEval, hdecEval]
        rw [hstep]
        have hrefErr' : ValRepresentsIOUserError st1' (.objPtr eid) msg := by
          have hneE : eid ≠ r1Id := by
            intro h; subst h; have := hown01' eid; simp [objPtrCount, hrcR1Zero] at this
          have hle' := hliveOther1 eid oe hneE hle
          obtain ⟨oE', hoE', hchE⟩ := hc1' eid (liveHeapObj_rc_ne_zero_cl hle')
          rw [hle'] at hoE'; cases hoE'
          have hrcS' := hchE sid (by simp [hofe])
          have hneS : sid ≠ r1Id := fun h => hrcS' (by subst h; exact hrcR1Zero)
          obtain ⟨os, hls, _⟩ := readStr_liveHeapObj_io hstr
          have hls' := hliveOther1 sid os hneS hls
          refine ⟨eid, oe, sid, rfl, hle', hte, hofe, hsfe, ?_⟩
          unfold HeapState.readStr at hstr ⊢
          rw [hrcEq1 sid hneS]
          have hf0 := findHeapObj_of_live_io hls
          have hf' := findHeapObj_of_live_io hls'
          rw [hf0] at hstr; rw [hf']; exact hstr
        have href2 : EnvRefinesIOSrcRen resVar (tmp + 3) (ren.update errVar (tmp + 2)) st1'
            (senv.bind errVar (.ioErr msg))
            ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) (.objPtr eid)) := by
          intro x sv hx
          simp only [IOSrcEnv.bind, IOVarRename.update] at hx ⊢
          by_cases hxe : (x == errVar) = true
          · simp only [hxe, ↓reduceIte] at hx ⊢
            cases hx
            exact ⟨by show tmp + 2 < tmp + 3; omega,
                   by show tmp + 2 ≠ resVar; omega, .objPtr eid, by simp, hrefErr'⟩
          · simp only [hxe, Bool.false_eq_true, ↓reduceIte] at hx ⊢
            obtain ⟨hlt, hne, v, hv, hrv⟩ := href x sv hx
            have hx1 : env1 (ren x) = env (ren x) :=
              henv1 (ren x) (Nat.lt_trans hlt (by omega)) (Nat.ne_of_lt hlt)
            have hne2 : (ren x == tmp + 2) = false :=
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans hlt (by omega)))
            have hne1 : (ren x == tmp + 1) = false :=
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans hlt (by omega)))
            exact ⟨Nat.lt_trans hlt (by omega), hne, v,
              by simp [VarEnv.bind, hne2, hne1, hx1, hv],
              valRefinesIOSrc_mono hext01' hrv⟩
        apply ih2 (by omega) hb1' ha1' hc1' (by rw [hrw1', hw1]) href2 heval
        intro vRes2 st2 env2 hRes2 henv2 hrefRes2 hext2 hown2 hb2 ha2 hc2
        have hown02 : OwnedWithFrame st st2 (fun _ => 0) [.objPtr eid, vRes2] :=
          ownedWithFrame_compose_io hb hb1' hc1' hext01' hext2 hown01' hown2
        have hext02 : HeapLiveExtends st st2 := heapLiveExtends_trans hext01' hext2
        obtain ⟨st3, hdecErr, hrefRes3, hext03, hown03, hb3, ha3, hc3⟩ :=
          decRefVal_scope_exit_io hb2 ha2 hc hc2 hext02 hown02
            (sv := .ioErr msg) (valRepresentsIOUserError_mono hext2 hrefErr') hrefRes2
        have hfresh2 : env2 (tmp + 2) = some (.objPtr eid) := by
          have := henv2 (tmp + 2) (by omega) (by omega)
          simpa using this
        have hevalDec : st2.evalDecRef env2 (tmp + 2) 1 = .ok st3 := by
          simp [HeapState.evalDecRef, hfresh2]
          simpa [decRefVal] using hdecErr
        simp only [evalCodeRt, hevalDec]
        apply hk vRes2 st3 env2 hRes2 _ hrefRes3 hext03 hown03 hb3 ha3 hc3
        intro x hlt hne
        have hx2 := henv2 x (by omega) hne
        have hx1 := henv1 x (by omega) (by omega)
        have hne2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
        have hne1 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
        rw [hx2]
        simp [VarEnv.bind, hne2, hne1, hx1]
  | ite condVar t e iht ihe =>
    simp only [evalIOAction] at heval
    cases hcVar : senv condVar with
    | none => rw [hcVar] at heval; cases heval
    | some sc =>
      rw [hcVar] at heval
      cases sc with
      | bool b =>
        obtain ⟨_, _, vc, hvc, hrc⟩ := href condVar (.bool b) hcVar
        have hvcEq : vc = ioBoxedBoolVal b := hrc
        subst hvcEq
        have hunbox := rtUnbox_bool_sound st b
        have hrefSub : EnvRefinesIOSrcRen resVar (tmp + 1) ren st senv
            (env.bind tmp (.u64 (if b then 1 else 0))) := by
          intro x sv hx
          obtain ⟨hlt, hne, v, hv, hrv⟩ := href x sv hx
          have hneTmp : (ren x == tmp) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
          exact ⟨Nat.lt_succ_of_lt hlt, hne, v, by simp [VarEnv.bind, hneTmp, hv], hrv⟩
        cases b with
        | true =>
          have hstep :
              evalCodeRt ioRuntimeTableFull fuel env st
                (lowerIOActionInto resVar tmp ren (.ite condVar t e) k) =
              evalCodeRt ioRuntimeTableFull fuel (env.bind tmp (.u64 1)) st
                (lowerIOActionInto resVar (tmp + 1) ren t k) := by
            simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hvc,
              ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hunbox]
          rw [hstep]
          apply iht (by omega) hb ha hc hw hrefSub heval
          intro vRes st1 env1 hRes henv1 hrefRes hext1 hown1 hb1 ha1 hc1
          apply hk vRes st1 env1 hRes _ hrefRes hext1 hown1 hb1 ha1 hc1
          intro x hlt hne
          have h1 := henv1 x (by omega) hne
          have hneTmp : (x == tmp) = false := beq_false_of_ne (by omega)
          rw [h1]; simp [VarEnv.bind, hneTmp]
        | false =>
          have hstep :
              evalCodeRt ioRuntimeTableFull fuel env st
                (lowerIOActionInto resVar tmp ren (.ite condVar t e) k) =
              evalCodeRt ioRuntimeTableFull fuel (env.bind tmp (.u64 0)) st
                (lowerIOActionInto resVar (tmp + 1) ren e k) := by
            simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hvc,
              ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hunbox]
          rw [hstep]
          apply ihe (by omega) hb ha hc hw hrefSub heval
          intro vRes st1 env1 hRes henv1 hrefRes hext1 hown1 hb1 ha1 hc1
          apply hk vRes st1 env1 hRes _ hrefRes hext1 hown1 hb1 ha1 hc1
          intro x hlt hne
          have h1 := henv1 x (by omega) hne
          have hneTmp : (x == tmp) = false := beq_false_of_ne (by omega)
          rw [h1]; simp [VarEnv.bind, hneTmp]
      | _ => cases heval

/-- Main H3.3 Step 2 soundness theorem: world-token-erasing `lowerIOAction` refines
    `EStateM IO.Error IO.RealWorld` operational semantics (`evalIOAction`) over
    `ioRuntimeTableFull`, enforcing boxed `lean_obj_arg` payloads, `IO.FS.Stream` closure
    dispatch, exclusive `EST.Out` RC ownership, `OwnedWithFrame` RC framing, `HeapLiveExtends`,
    and exact linear `IOWorld` traces. -/
theorem lowerIOAction_sound :
    IOLoweringSoundSpec ioRuntimeTableFull lowerIOAction := by
  intro fuel (bound : Nat) senv env st w act res hb ha hc hw href heval
  have hrefRen : EnvRefinesIOSrcRen bound (bound + 1) id st senv env := by
    intro (x : Nat) sv hx
    obtain ⟨hlt, v, hv, hrv⟩ := href x sv hx
    have hltN : x < bound := hlt
    exact ⟨by show x < bound + 1; omega, by show x ≠ bound; omega, v, hv, hrv⟩
  unfold lowerIOAction
  exact lowerIOActionInto_sound (P := fun v st' =>
      ValRefinesIOResult st' res v ∧ HeapLiveExtends st st' ∧
      OwnedWithFrame st st' (fun _ => 0) [v] ∧
      HeapIdsBounded st' ∧ HeapAcyclic st' ∧ HeapClosed st')
    (by omega) hb ha hc hw hrefRen heval
    (fun vRes st1 env1 hRes _ hrefRes hext1 hown1 hb1 ha1 hc1 =>
      ⟨vRes, st1, by simp [evalCodeRt, hRes], hrefRes, hext1, hown1, hb1, ha1, hc1⟩)

/-- IO1 `bind` trace sequencing corollary: sequencing two `putStr` actions via `bind` appends
    `s1` strictly before `s2` on `world.stdout` and in `world.trace`. -/
theorem bind_putStr_trace_order (fuel : Nat) (s1 s2 : String) (w : IOWorld) :
    let act : IOAction :=
      .bind 0 (.pureStr s1)
        (.bind 1 (.pureStr s2)
          (.bind 2 (.putStr .stdout 0)
            (.putStr .stdout 1)))
    ∃ v st',
      evalCodeRt ioRuntimeTableFull fuel VarEnv.empty (heapWithIOWorld w)
        (lowerIOAction 4 act) = .ok (v, st') ∧
      readIOWorld st' = .ok
        { w with
          stdout := w.stdout ++ [s1, s2]
          trace := w.trace ++ [.putStr .stdout s1, .putStr .stdout s2] } := by
  intro act
  have heval : evalIOAction IOSrcEnv.empty w act =
      .ok (.ok .unit
        { w with
          stdout := w.stdout ++ [s1, s2]
          trace := w.trace ++ [.putStr .stdout s1, .putStr .stdout s2] }) := by
    simp [act, evalIOAction, IOSrcEnv.bind, IOWorld.appendOut, List.append_assoc]
  obtain ⟨v, st', hrun, href, _, _, _, _, _⟩ :=
    lowerIOAction_sound fuel 4 IOSrcEnv.empty VarEnv.empty (heapWithIOWorld w) w act _
      (writeIOWorld_preserves_bounded heapIdsBounded_empty w)
      (writeIOWorld_preserves_acyclic heapAcyclic_empty w)
      (writeIOWorld_preserves_closed heapClosed_empty w)
      (readIOWorld_heapWithIOWorld w)
      (envRefinesIOSrc_empty 4 _) heval
  exact ⟨v, st', hrun, href.1⟩

/-- Error short-circuiting corollary: if `act1` fails with `(msg, w1)`, then lowering
    `bind dst act1 act2` returns `EST.Out.error (userError msg)` and preserves `w1` with zero
    effects from `act2`. -/
theorem bind_error_short_circuits (fuel bound dst : Nat) (act1 act2 : IOAction)
    (w w1 : IOWorld) (msg : String)
    (h1 : evalIOAction IOSrcEnv.empty w act1 = .ok (.error msg w1)) :
    ∃ v st' errVal,
      evalCodeRt ioRuntimeTableFull fuel VarEnv.empty (heapWithIOWorld w)
        (lowerIOAction bound (.bind dst act1 act2)) = .ok (v, st') ∧
      ValRepresentsIOResultError st' v errVal ∧
      ValRepresentsIOUserError st' errVal msg ∧
      readIOWorld st' = .ok w1 := by
  have heval : evalIOAction IOSrcEnv.empty w (.bind dst act1 act2) = .ok (.error msg w1) := by
    simp [evalIOAction, h1]
  obtain ⟨v, st', hrun, ⟨hw1, _, errVal, _, _, hrepErr, hrepMsg⟩, _, _, _, _, _⟩ :=
    lowerIOAction_sound fuel bound IOSrcEnv.empty VarEnv.empty (heapWithIOWorld w) w
      (.bind dst act1 act2) (.error msg w1)
      (writeIOWorld_preserves_bounded heapIdsBounded_empty w)
      (writeIOWorld_preserves_acyclic heapAcyclic_empty w)
      (writeIOWorld_preserves_closed heapClosed_empty w)
      (readIOWorld_heapWithIOWorld w)
      (envRefinesIOSrc_empty bound _) heval
  exact ⟨v, st', errVal, hrun, hrepErr, hrepMsg, hw1⟩

/-- Exception recovery corollary: if `act1` throws `(msg, w1)`, lowering
    `tryCatch errVar act1 handler` runs `handler` with `errVar` bound to `IO.Error.userError msg`
    and starting from `w1`. -/
theorem tryCatch_recovers_error (fuel bound errVar : Nat) (act1 handler : IOAction)
    (w w1 : IOWorld) (msg : String) (res : IOSrcResult)
    (h1 : evalIOAction IOSrcEnv.empty w act1 = .ok (.error msg w1))
    (h2 : evalIOAction (IOSrcEnv.empty.bind errVar (.ioErr msg)) w1 handler = .ok res) :
    ∃ v st',
      evalCodeRt ioRuntimeTableFull fuel VarEnv.empty (heapWithIOWorld w)
        (lowerIOAction bound (.tryCatch errVar act1 handler)) = .ok (v, st') ∧
      ValRefinesIOResult st' res v := by
  have heval : evalIOAction IOSrcEnv.empty w (.tryCatch errVar act1 handler) = .ok res := by
    simp [evalIOAction, h1, h2]
  obtain ⟨v, st', hrun, href, _, _, _, _, _⟩ :=
    lowerIOAction_sound fuel bound IOSrcEnv.empty VarEnv.empty (heapWithIOWorld w) w
      (.tryCatch errVar act1 handler) res
      (writeIOWorld_preserves_bounded heapIdsBounded_empty w)
      (writeIOWorld_preserves_acyclic heapAcyclic_empty w)
      (writeIOWorld_preserves_closed heapClosed_empty w)
      (readIOWorld_heapWithIOWorld w)
      (envRefinesIOSrc_empty bound _) heval
  exact ⟨v, st', hrun, href⟩

/-- B1 end-to-end runtime separation theorem: `lowerIOAction bound .pureUnit` and
    `lowerIOAction bound (.pureU64 1)` produce distinct boxed runtime payloads
    (`ioWorldTokenVal = .u64 1` vs `.objPtr boxId`). -/
theorem pureUnit_ne_pureU64_one_lowered (fuel bound : Nat) :
    ∃ vU stU pU vN stN pN,
      evalCodeRt ioRuntimeTableFull fuel VarEnv.empty HeapState.empty
        (lowerIOAction bound .pureUnit) = .ok (vU, stU) ∧
      ValRepresentsIOResultOk stU vU pU ∧
      evalCodeRt ioRuntimeTableFull fuel VarEnv.empty HeapState.empty
        (lowerIOAction bound (.pureU64 1)) = .ok (vN, stN) ∧
      ValRepresentsIOResultOk stN vN pN ∧
      pU ≠ pN := by
  obtain ⟨vU, stU, hrunU, ⟨_, _, pU, _, _, hokU, hru⟩, _, _, _, _, _⟩ :=
    lowerIOAction_sound fuel bound IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      .pureUnit (.ok .unit IOWorld.empty)
      heapIdsBounded_empty heapAcyclic_empty heapClosed_empty readIOWorld_empty
      (envRefinesIOSrc_empty bound _) rfl
  obtain ⟨vN, stN, hrunN, ⟨_, _, pN, _, _, hokN, hrn⟩, _, _, _, _, _⟩ :=
    lowerIOAction_sound fuel bound IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      (.pureU64 1) (.ok (.u64 1) IOWorld.empty)
      heapIdsBounded_empty heapAcyclic_empty heapClosed_empty readIOWorld_empty
      (envRefinesIOSrc_empty bound _) rfl
  have hne : pU ≠ pN := by
    have h1 : pU = ioWorldTokenVal := hru
    obtain ⟨bid, _, h2, _⟩ := hrn
    rw [h1, h2]; intro h; cases h
  exact ⟨vU, stU, pU, vN, stN, pN, hrunU, hokU, hrunN, hokN, hne⟩

/-! ## 7. Positive Non-Vacuity Witness & 7 Kernel-Refuted Mutants (`*_killed`) -/

/-- Positive non-vacuity witness: `lowerIOAction_sound` is inhabited on a full multi-effect
    program (`markEndInit`, `putStr .stdout`, `getLine`, `throwUser`, unreachable post-throw
    `putStr`, `tryCatch` + `errMessage` + `putStr .stderr`, returning boxed `42`) with exact
    world/trace equality and boxed `UInt64` payload. -/
theorem ioLowering_posWitness :
    ∃ v st' payload,
      evalIOAction IOSrcEnv.empty witnessIOSeedWorld witnessIOFullAction =
        .ok (.ok (.u64 42) witnessIOExpectedWorld) ∧
      evalCodeRt ioRuntimeTableFull 16 VarEnv.empty (heapWithIOWorld witnessIOSeedWorld)
        (lowerIOAction 16 witnessIOFullAction) = .ok (v, st') ∧
      ValRepresentsIOResultOk st' v payload ∧
      ValRepresentsBoxedUInt64 st' payload 42 ∧
      readIOWorld st' = .ok witnessIOExpectedWorld := by
  have heval : evalIOAction IOSrcEnv.empty witnessIOSeedWorld witnessIOFullAction =
      .ok (.ok (.u64 42) witnessIOExpectedWorld) := rfl
  obtain ⟨v, st', hrun, ⟨hw, _, payload, _, _, hrepOk, hpayload⟩, _, _, _, _, _⟩ :=
    lowerIOAction_sound 16 16 IOSrcEnv.empty VarEnv.empty (heapWithIOWorld witnessIOSeedWorld)
      witnessIOSeedWorld witnessIOFullAction (.ok (.u64 42) witnessIOExpectedWorld)
      (writeIOWorld_preserves_bounded heapIdsBounded_empty witnessIOSeedWorld)
      (writeIOWorld_preserves_acyclic heapAcyclic_empty witnessIOSeedWorld)
      (writeIOWorld_preserves_closed heapClosed_empty witnessIOSeedWorld)
      (readIOWorld_heapWithIOWorld witnessIOSeedWorld)
      (envRefinesIOSrc_empty 16 _) heval
  exact ⟨v, st', payload, heval, hrun, hrepOk, hpayload, hw⟩

/-- Mutant 1 (ok/error tag swap) is kernel-refuted: `pure (42 : UInt64)` allocates tag `1`
    (`error`) instead of tag `0` (`ok`), violating `ValRepresentsIOResultOk`. -/
theorem mutantSwapOkErrorTag_killed :
    ¬ IOLoweringSoundSpec mutantTableSwapOkErrorTag lowerIOAction := by
  intro hsound
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty witnessPure42Action =
      .ok (.ok (.u64 42) IOWorld.empty) := rfl
  obtain ⟨v, st', hrun, ⟨_, objId, _, rfl, _, ⟨_, _, o, hEq, hlive, htag, _, _⟩, _⟩, _, _, _, _, _⟩ :=
    hsound 8 4 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessPure42Action (.ok (.u64 42) IOWorld.empty)
      heapIdsBounded_empty heapAcyclic_empty heapClosed_empty
      readIOWorld_empty (envRefinesIOSrc_empty 4 HeapState.empty) heval
  cases hEq
  obtain ⟨boxId, st1, hbox, _, _, _, _, _, hb1, _, _⟩ :=
    rtBoxUInt64_sound heapIdsBounded_empty heapAcyclic_empty heapClosed_empty 42
  obtain ⟨resId, st2, hmkErr, hrepErr, _, _, _, _⟩ :=
    rtIOResultMkError_sound hb1 (e := .objPtr boxId) rfl
  have htabBox : mutantTableSwapOkErrorTag IORtSym.boxUInt64.sym = some IORtSym.boxUInt64.entry := by
    have h1 : (IORtSym.boxUInt64.sym == IORtSym.ioResultMkOk.sym) = false := by decide
    have h2 : (IORtSym.boxUInt64.sym == IORtSym.ioResultMkError.sym) = false := by decide
    simp [mutantTableSwapOkErrorTag, h1, h2, ioRuntimeTableFull_sym]
  have htabMk : mutantTableSwapOkErrorTag IORtSym.ioResultMkOk.sym =
      some ⟨IORtSym.ioResultMkOk.sym, IORtSym.ioResultMkOk.shim, IORtSym.ioResultMkOk.sig,
        rtIOResultMkError⟩ := by
    simp [mutantTableSwapOkErrorTag]
  have hmut :
      evalCodeRt mutantTableSwapOkErrorTag 8 VarEnv.empty HeapState.empty
        (lowerIOAction 4 witnessPure42Action) = .ok (.objPtr resId, st2) := by
    simp [lowerIOAction, lowerIOActionInto, witnessPure42Action, evalCodeRt, evalExprRt,
      evalExpr, evalScalarExpr, evalVarList, htabBox, htabMk, IORtSym.entry, IORtSym.sem,
      hbox, hmkErr]
  rw [hmut] at hrun
  cases hrun
  obtain ⟨_, _, o', hEq', hlive', htag', _, _⟩ := hrepErr
  cases hEq'
  rw [hlive] at hlive'
  cases hlive'
  rw [htag] at htag'
  cases htag'

/-- Mutant 2a (dropped IO effect in `FS.Stream.putStr`) is kernel-refuted: `stdout` remains `[]`
    instead of `["hello"]`, violating world/trace refinement. -/
theorem mutantDropPutStrEffect_killed :
    ¬ IOLoweringSoundSpec mutantTableDropPutStrEffect lowerIOAction := by
  intro hsound
  let ps := HeapState.empty.allocStr "hello"
  let strId := ps.1
  let st0 := ps.2
  have hstr0 : st0.readStr strId = .ok "hello" := (readStr_allocStr HeapState.empty "hello").1
  have hb0 : HeapIdsBounded st0 :=
    allocHeapCtor_preserves_bounded heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "hello").data]
  have ha0 : HeapAcyclic st0 :=
    allocHeapCtor_preserves_acyclic heapIdsBounded_empty heapAcyclic_empty strTag []
      [bytesVal (utf8Layout "hello").data] (fun _ h => by cases h)
  have hc0 : HeapClosed st0 :=
    allocHeapCtor_preserves_closed heapIdsBounded_empty heapClosed_empty strTag []
      [bytesVal (utf8Layout "hello").data] (fun _ h => by cases h)
  have hw0 : readIOWorld st0 = .ok IOWorld.empty := by
    rw [allocStr_preserves_readIOWorld, readIOWorld_empty]
  let senv : IOSrcEnv := fun x => if x == 0 then some (.str "hello") else none
  let env : VarEnv := VarEnv.empty.bind 0 (.objPtr strId)
  have href0 : EnvRefinesIOSrc 4 st0 senv env := by
    intro x sv hx
    by_cases h0 : x = 0
    · subst h0
      simp only [senv, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      exact ⟨by decide, .objPtr strId, by simp [env], strId, rfl, hstr0⟩
    · simp [senv, h0] at hx
  have heval : evalIOAction senv IOWorld.empty (.putStr .stdout 0) =
      .ok (.ok .unit (IOWorld.empty.appendOut .stdout "hello")) := rfl
  obtain ⟨v, st', hrun, ⟨hw, _⟩, _, _, _, _, _⟩ :=
    hsound 8 4 senv env st0 IOWorld.empty (.putStr .stdout 0)
      (.ok .unit (IOWorld.empty.appendOut .stdout "hello"))
      hb0 ha0 hc0 hw0 href0 heval
  -- Symbolically step `lowerIOAction 4 (.putStr .stdout 0)` under `mutantTableDropPutStrEffect`
  obtain ⟨os, hliveS, _⟩ := readStr_liveHeapObj_io hstr0
  have hrcSPos : st0.getObjRefCount strId ≠ 0 := liveHeapObj_rc_ne_zero_cl hliveS
  have hleS : strId ≤ st0.nextId := liveHeapObj_id_le_nextId hb0 hliveS
  have hneS_c4 : strId ≠ st0.nextId + 5 := by omega
  obtain ⟨stInc, stRel, hsidEq, hliveStream, hincC4, hdecStream, hrepCl, hrcC4, _,
      hrcOtherRel, hfindOtherRel, hlivePresRel, hrwRel, hbRel, haRel, _⟩ :=
    allocIOStream_extract_putStr_io hb0 ha0 hc0 ioStreamUnsupported1FnId ioStdoutPutStrFnId (by decide)
  have hrcSRel : stRel.getObjRefCount strId ≠ 0 := by rw [hrcOtherRel strId hneS_c4]; exact hrcSPos
  obtain ⟨stSInc, hincS, _, _, _, hselfSInc, hotherSInc⟩ := incRefObj_ok_of_rc_ne_zero hrcSRel
  have hpropsSInc := incRefObj_properties hbRel haRel hincS
  have hrepClS := valRepresentsClosure_mono hpropsSInc.1 hrepCl
  have hrcC4S : stSInc.getObjRefCount (st0.nextId + 5) = 1 := by
    rw [hotherSInc (st0.nextId + 5) (Ne.symm hneS_c4), hrcC4]
  have hliveClS : stSInc.liveHeapObj (st0.nextId + 5) =
      .ok ⟨st0.nextId + 5, leanClosureTag, [], encodeClosureScalars ioStdoutPutStrFnId 2 0⟩ := by
    obtain ⟨_, _, _, _, _, _, oCl, hEq, hlive, htag, hof, hsf⟩ := hrepClS
    cases hEq
    have hoid : oCl.id = st0.nextId + 5 := by
      have hf := findHeapObj_of_live_io hlive
      unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
    cases oCl; simp only at hoid htag hof hsf; subst hoid htag hof hsf; exact hlive
  obtain ⟨stDel, hdelCl, _, hpresDel, hbDel, haDel⟩ :=
    delObjShell_exclusive_properties hpropsSInc.2.1 hpropsSInc.2.2.1 hliveClS hrcC4S
  have hrelApply : releaseClosureForApply stSInc (st0.nextId + 5) [] = .ok stDel := by
    simp [releaseClosureForApply, hrcC4S, hdelCl]
  have hdecCl : decodeClosure stSInc (.objPtr (st0.nextId + 5)) =
      .ok { objId := st0.nextId + 5, funId := ioStdoutPutStrFnId, arity := 2, numFixed := 0, fixed := [] } :=
    decodeClosure_of_represents_ptr hrepClS
  have hrcSDel : stDel.getObjRefCount strId = st0.getObjRefCount strId + 1 := by
    have h1 := hpresDel.2.1 strId hneS_c4 (by omega)
    rw [h1, hselfSInc, hrcOtherRel strId hneS_c4]
  have hstrDel : stDel.readStr strId = .ok "hello" := by
    have hliveSDel := hpresDel.2.2 strId os hneS_c4 (hpropsSInc.1.2.2 strId os (hlivePresRel strId os hliveS))
    unfold HeapState.readStr at hstr0 ⊢
    rw [findHeapObj_of_live_io hliveS] at hstr0
    have hneD : ¬ stDel.getObjRefCount strId = 0 := by omega
    simp only [hrcSPos, ↓reduceIte] at hstr0
    simp only [hneD, ↓reduceIte, findHeapObj_of_live_io hliveSDel, hstr0]
  have hrwDel : readIOWorld stDel = .ok IOWorld.empty := by
    rw [delObjShell_preserves_readIOWorld hdelCl, incRefObj_preserves_readIOWorld hincS, hrwRel, hw0]
  obtain ⟨stSDec, hdecS, _, _, _, _, _, _, _⟩ :=
    decRefObj_shared_properties hbDel haDel (objId := strId) (by omega)
  have hstSDecEq : stSDec = stDel.setObjRc strId (stDel.getObjRefCount strId - 1) := by
    unfold HeapState.decRefObj HeapState.decRefObjFuel at hdecS
    have h0 : (stDel.getObjRefCount strId == 0) = false := beq_false_of_ne (by omega)
    have hng : ¬ (1 > stDel.getObjRefCount strId) := by omega
    have hgt : 1 < stDel.getObjRefCount strId := by omega
    simp [h0, hng, hgt] at hdecS; exact hdecS.symm
  let pr := stSDec.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
  have htabStdout : mutantTableDropPutStrEffect IORtSym.getStdout.sym = some IORtSym.getStdout.entry := by
    simp [mutantTableDropPutStrEffect, Option.orElse_eq_orElse, ioRuntimeTable_sym]
  have htabWorld : mutantTableDropPutStrEffect IORtSym.ioMkWorld.sym = some IORtSym.ioMkWorld.entry := by
    simp [mutantTableDropPutStrEffect, Option.orElse_eq_orElse, ioRuntimeTable_sym]
  have htabApply2 : mutantTableDropPutStrEffect ClosureRtSym.apply2.sym =
      some (ClosureRtSym.apply2.entry 2 ioStreamFnTableDropPutStr) := by
    have hnone1 : ioRuntimeTable ClosureRtSym.apply2.sym = none := by decide
    have hnone2 : ioStrLitEntry? ClosureRtSym.apply2.sym = none := by decide
    simp [mutantTableDropPutStrEffect, Option.orElse_eq_orElse, hnone1, hnone2,
      closureRuntimeTable_sym]
  have hfnDrop : ioStreamFnTableDropPutStr ioStdoutPutStrFnId =
      some ⟨ioStdoutPutStrFnId, "lean_native_rt_stdout_put_str", 2, rtStreamPutStrDropEffect⟩ := rfl
  have happlyDrop : rtApplyK 2 2 ioStreamFnTableDropPutStr
      [.objPtr (st0.nextId + 5), .objPtr strId, ioWorldTokenVal] stSInc =
      .ok (.objPtr pr.1, pr.2) := by
    have hwfS : Val.wfField (.objPtr strId) = true := rfl
    have hwfW : Val.wfField ioWorldTokenVal = true := by decide
    simp [rtApplyK, applyClosure, hwfS, hwfW, hdecCl, hrelApply, hfnDrop,
      rtStreamPutStrDropEffect, mkIOBoxedWrapper, strArg, hstrDel, hrwDel, decRefVal, hdecS, pr]
  have hgetOut : rtGetStdout [] st0 =
      .ok (.objPtr (st0.nextId + 7), (allocIOStream st0 ioStreamUnsupported1FnId ioStdoutPutStrFnId).2) := by
    simp [rtGetStdout, hsidEq]
  have hmut :
      evalCodeRt mutantTableDropPutStrEffect 8 env st0 (lowerIOAction 4 (.putStr .stdout 0)) =
      .ok (.objPtr pr.1, pr.2) := by
    rw [hsidEq] at hliveStream hdecStream
    simp [lowerIOAction, lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalCtorGet,
      evalVarList, HeapState.evalIncRef, HeapState.evalDecRef, env, VarEnv.bind,
      htabStdout, htabWorld, htabApply2, IORtSym.entry, IORtSym.sem, ClosureRtSym.entry,
      ClosureRtSym.sem, hgetOut, hliveStream, ioStreamPutStrIdx, Except.bind,
      hincC4, hdecStream, hincS, rtIOMkWorld, happlyDrop]
  rw [hmut] at hrun
  cases hrun
  have hrwPr : readIOWorld pr.2 = .ok IOWorld.empty := by
    rw [allocHeapCtor_preserves_readIOWorld, hstSDecEq, setObjRc_preserves_readIOWorld, hrwDel]
  rw [hrwPr] at hw
  cases hw

/-- Mutant 2b (swapped IO effect ordering in `bind`) is kernel-refuted: `stdout` is
    `["B", "A"]` instead of `["A", "B"]`, violating ordered trace refinement. -/
theorem mutantSwapBindEffectOrder_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerSwapBindOrder := by
  intro hsound
  let pA := HeapState.empty.allocStr "A"
  let pB := pA.2.allocStr "B"
  let st0 := pB.2
  have hbA : HeapIdsBounded pA.2 :=
    allocHeapCtor_preserves_bounded heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "A").data]
  have haA : HeapAcyclic pA.2 :=
    allocHeapCtor_preserves_acyclic heapIdsBounded_empty heapAcyclic_empty strTag []
      [bytesVal (utf8Layout "A").data] (fun _ h => by cases h)
  have hcA : HeapClosed pA.2 :=
    allocHeapCtor_preserves_closed heapIdsBounded_empty heapClosed_empty strTag []
      [bytesVal (utf8Layout "A").data] (fun _ h => by cases h)
  have hb0 : HeapIdsBounded st0 :=
    allocHeapCtor_preserves_bounded hbA strTag [] [bytesVal (utf8Layout "B").data]
  have ha0 : HeapAcyclic st0 :=
    allocHeapCtor_preserves_acyclic hbA haA strTag []
      [bytesVal (utf8Layout "B").data] (fun _ h => by cases h)
  have hc0 : HeapClosed st0 :=
    allocHeapCtor_preserves_closed hbA hcA strTag []
      [bytesVal (utf8Layout "B").data] (fun _ h => by cases h)
  have hstrA : st0.readStr pA.1 = .ok "A" :=
    readStr_mono (allocHeapCtor_extends hbA strTag [] [bytesVal (utf8Layout "B").data])
      (readStr_allocStr HeapState.empty "A").1
  have hstrB : st0.readStr pB.1 = .ok "B" := (readStr_allocStr pA.2 "B").1
  have hw0 : readIOWorld st0 = .ok IOWorld.empty := by
    rw [allocStr_preserves_readIOWorld, allocStr_preserves_readIOWorld, readIOWorld_empty]
  let senv : IOSrcEnv := fun x => if x == 0 then some (.str "A") else if x == 1 then some (.str "B") else none
  let env : VarEnv := (VarEnv.empty.bind 0 (.objPtr pA.1)).bind 1 (.objPtr pB.1)
  have href0 : EnvRefinesIOSrc 4 st0 senv env := by
    intro x sv hx
    by_cases h0 : x = 0
    · subst h0; simp [senv] at hx; subst hx
      exact ⟨by decide, .objPtr pA.1, by simp [env, VarEnv.bind], pA.1, rfl, hstrA⟩
    · by_cases h1 : x = 1
      · subst h1; simp [senv] at hx; subst hx
        exact ⟨by decide, .objPtr pB.1, by simp [env], pB.1, rfl, hstrB⟩
      · simp [senv, h0, h1] at hx
  let actAB : IOAction := .bind 2 (.putStr .stdout 0) (.putStr .stdout 1)
  let actBA : IOAction := .bind 2 (.putStr .stdout 1) (.putStr .stdout 0)
  let wAB := (IOWorld.empty.appendOut .stdout "A").appendOut .stdout "B"
  let wBA := (IOWorld.empty.appendOut .stdout "B").appendOut .stdout "A"
  have hevalAB : evalIOAction senv IOWorld.empty actAB = .ok (.ok .unit wAB) := rfl
  have hevalBA : evalIOAction senv IOWorld.empty actBA = .ok (.ok .unit wBA) := rfl
  obtain ⟨v1, st1, hrun1, ⟨hw1, _⟩, _, _, _, _, _⟩ :=
    hsound 8 4 senv env st0 IOWorld.empty actAB (.ok .unit wAB) hb0 ha0 hc0 hw0 href0 hevalAB
  -- `mutantLowerSwapBindOrder 4 actAB` is definitionally `lowerIOAction 4 actBA`!
  have hcodeEq : mutantLowerSwapBindOrder 4 actAB = lowerIOAction 4 actBA := rfl
  obtain ⟨v2, st2, hrun2, ⟨hw2, _⟩, _, _, _, _, _⟩ :=
    lowerIOAction_sound 8 4 senv env st0 IOWorld.empty actBA (.ok .unit wBA)
      hb0 ha0 hc0 hw0 href0 hevalBA
  rw [hcodeEq, hrun2] at hrun1
  cases hrun1
  rw [hw2] at hw1
  have hneq : wBA ≠ wAB := by decide
  exact hneq (Except.ok.inj hw1)

/-- Mutant 3 (un-erased world token arity mismatch) is kernel-refuted at the ABI level:
    emits a 1-argument call to `lean_get_stdout`, violating `externCallsIOAbiConformant`. -/
theorem mutantUnerasedWorldToken_abi_killed :
    ¬ externCallsIOAbiConformant (mutantLowerUnerasedWorldToken 4 witnessPutHelloAction) := by
  intro hconf
  simp only [mutantLowerUnerasedWorldToken, mutantLowerIOActionIntoUnerasedWorld,
    lowerIOActionInto, witnessPutHelloAction, externCallsIOAbiConformant, List.length_cons,
    List.length_nil] at hconf
  obtain ⟨_, _, _, ⟨_, _, hbad, _⟩, _⟩ := hconf
  rcases hbad with ⟨r, hrsym, hlen⟩ | ⟨c, hcsym, _⟩ | ⟨s, _, hlen⟩
  · have hEq : r = .getStdout := ioRtSym_sym_injective hrsym
    rw [hEq] at hlen
    simp [IORtSym.sig] at hlen
  · exact ioRtSym_disjoint_closure .getStdout c hcsym.symm
  · omega

/-- Mutant 3 (un-erased world token arity mismatch) is kernel-refuted semantically:
    runtime traps with `.typeError` on the 1-operand call to 0-operand `lean_get_stdout`. -/
theorem mutantUnerasedWorldToken_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerUnerasedWorldToken := by
  intro hsound
  let ps := HeapState.empty.allocStr "hello"
  let st0 := ps.2
  have hstr0 : st0.readStr ps.1 = .ok "hello" := (readStr_allocStr HeapState.empty "hello").1
  have hb0 : HeapIdsBounded st0 :=
    allocHeapCtor_preserves_bounded heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "hello").data]
  have ha0 : HeapAcyclic st0 :=
    allocHeapCtor_preserves_acyclic heapIdsBounded_empty heapAcyclic_empty strTag []
      [bytesVal (utf8Layout "hello").data] (fun _ h => by cases h)
  have hc0 : HeapClosed st0 :=
    allocHeapCtor_preserves_closed heapIdsBounded_empty heapClosed_empty strTag []
      [bytesVal (utf8Layout "hello").data] (fun _ h => by cases h)
  have hw0 : readIOWorld st0 = .ok IOWorld.empty := by
    rw [allocStr_preserves_readIOWorld, readIOWorld_empty]
  let senv : IOSrcEnv := fun x => if x == 0 then some (.str "hello") else none
  let env : VarEnv := VarEnv.empty.bind 0 (.objPtr ps.1)
  have href0 : EnvRefinesIOSrc 4 st0 senv env := by
    intro x sv hx
    by_cases h0 : x = 0
    · subst h0; simp [senv] at hx; subst hx
      exact ⟨by decide, .objPtr ps.1, by simp [env], ps.1, rfl, hstr0⟩
    · simp [senv, h0] at hx
  have heval : evalIOAction senv IOWorld.empty (.putStr .stdout 0) =
      .ok (.ok .unit (IOWorld.empty.appendOut .stdout "hello")) := rfl
  obtain ⟨v, st', hrun, _, _, _, _, _, _⟩ :=
    hsound 8 4 senv env st0 IOWorld.empty (.putStr .stdout 0)
      (.ok .unit (IOWorld.empty.appendOut .stdout "hello")) hb0 ha0 hc0 hw0 href0 heval
  have hmut :
      evalCodeRt ioRuntimeTableFull 8 env st0 (mutantLowerUnerasedWorldToken 4 (.putStr .stdout 0)) =
      .error (.typeError "lean_get_stdout expects 0 arguments") := by
    simp [mutantLowerUnerasedWorldToken, mutantLowerIOActionIntoUnerasedWorld, evalCodeRt,
      evalExprRt, evalVarList, ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem,
      rtIOMkWorld, rtGetStdout]
  rw [hmut] at hrun
  cases hrun

/-- Mutant 4 (`tryCatch` drops error payload) is kernel-refuted: replacing
    `lean_io_result_get_error` with `lean_io_mk_world` causes `errMessage` to trap with `.typeError`. -/
theorem mutantCatchDropsError_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerCatchDropsError := by
  intro hsound
  let ps := HeapState.empty.allocStr "boom"
  have hbS : HeapIdsBounded ps.2 :=
    allocHeapCtor_preserves_bounded heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "boom").data]
  have haS : HeapAcyclic ps.2 :=
    allocHeapCtor_preserves_acyclic heapIdsBounded_empty heapAcyclic_empty strTag []
      [bytesVal (utf8Layout "boom").data] (fun _ h => by cases h)
  have hcS : HeapClosed ps.2 :=
    allocHeapCtor_preserves_closed heapIdsBounded_empty heapClosed_empty strTag []
      [bytesVal (utf8Layout "boom").data] (fun _ h => by cases h)
  have hstrS : ps.2.readStr ps.1 = .ok "boom" := (readStr_allocStr HeapState.empty "boom").1
  have hrcS : ps.2.getObjRefCount ps.1 = 1 :=
    (allocHeapCtor_live_cl heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "boom").data]).2
  have hleS : ps.1 ≤ ps.2.nextId := getObjRefCount_le_nextId_io hbS (by omega)
  let pe := ps.2.allocHeapCtor ioErrorUserTag [.objPtr ps.1] []
  let st0 := pe.2
  have hliveE := allocHeapCtor_live_cl hbS ioErrorUserTag [.objPtr ps.1] []
  have hb0 : HeapIdsBounded st0 := allocHeapCtor_preserves_bounded_cl hbS ioErrorUserTag [.objPtr ps.1] []
  have ha0 : HeapAcyclic st0 :=
    allocHeapCtor_preserves_acyclic hbS haS ioErrorUserTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; exact hleS)
  have hc0 : HeapClosed st0 :=
    allocHeapCtor_preserves_closed hbS hcS ioErrorUserTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; omega)
  have hrepE0 : ValRepresentsIOUserError st0 (.objPtr pe.1) "boom" :=
    ⟨pe.1, _, ps.1, rfl, hliveE.1, rfl, rfl, rfl,
      readStr_mono (allocHeapCtor_extends hbS ioErrorUserTag [.objPtr ps.1] []) hstrS⟩
  have hw0 : readIOWorld st0 = .ok IOWorld.empty := by
    rw [allocHeapCtor_preserves_readIOWorld, allocStr_preserves_readIOWorld, readIOWorld_empty]
  let senv : IOSrcEnv := fun x => if x == 0 then some (.ioErr "boom") else none
  let env : VarEnv := VarEnv.empty.bind 0 (.objPtr pe.1)
  have href0 : EnvRefinesIOSrc 4 st0 senv env := by
    intro x sv hx
    by_cases h0 : x = 0
    · subst h0; simp [senv] at hx; subst hx
      exact ⟨by decide, .objPtr pe.1, by simp [env], hrepE0⟩
    · simp [senv, h0] at hx
  let act : IOAction := .tryCatch 1 (.throwErr 0) (.errMessage 1)
  have heval : evalIOAction senv IOWorld.empty act = .ok (.ok (.str "boom") IOWorld.empty) := rfl
  obtain ⟨v, st', hrun, _, _, _, _, _, _⟩ :=
    hsound 8 4 senv env st0 IOWorld.empty act (.ok (.str "boom") IOWorld.empty)
      hb0 ha0 hc0 hw0 href0 heval
  -- Step `throwErr 0` symbolically: incRef pe.1 (rc 1 -> 2), mkError (resId, rc 1)
  have hrcE0 : st0.getObjRefCount pe.1 = 1 := hliveE.2
  obtain ⟨st1, hinc1, hnid1, _, _, hself1, hother1⟩ := incRefObj_ok_of_rc_ne_zero (st := st0) (objId := pe.1) (by omega)
  have hprops1 := incRefObj_properties hb0 ha0 hinc1
  obtain ⟨resId, st2, hmkErr, hrepRes, hrcRes, _, hext2, _⟩ :=
    rtIOResultMkError_sound hprops1.2.1 (e := .objPtr pe.1) rfl
  have hst2Eq : (resId, st2) = st1.allocHeapCtor ioResultErrorTag [.objPtr pe.1] [] := by
    simp [rtIOResultMkError, allocIOResultError, isLeanObjVal] at hmkErr
    exact Prod.ext hmkErr.1.symm hmkErr.2.symm
  have hfst2 : resId = st1.nextId + 1 := congrArg Prod.fst hst2Eq
  have hleE1 : pe.1 ≤ st1.nextId := getObjRefCount_le_nextId_io hprops1.2.1 (by omega)
  have hneER : pe.1 ≠ resId := by omega
  have hrcE2 : st2.getObjRefCount pe.1 = 2 := by
    have h2 := hext2.2.1 pe.1 (by omega); omega
  have hliveRes2 : st2.liveHeapObj resId = .ok ⟨resId, ioResultErrorTag, [.objPtr pe.1], []⟩ := by
    obtain ⟨_, _, o', hEq', hl', ht', hof', hsf'⟩ := hrepRes
    cases hEq'
    have hoid : o'.id = resId := by
      have hf := findHeapObj_of_live_io hl'
      unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
    cases o'; simp only at hoid ht' hof' hsf'; subst hoid ht' hof' hsf'; exact hl'
  have hisErr := rtIOResultIsError_of_error hrepRes
  have hdecRes := decRefObj_exclusive_single_shared_io hliveRes2 hrcRes rfl hneER (by omega)
  have hmut :
      evalCodeRt ioRuntimeTableFull 8 env st0 (mutantLowerCatchDropsError 4 act) =
      .error (.typeError "ctorGet expects heap constructor or constructor tuple") := by
    simp [mutantLowerCatchDropsError, mutantLowerIOActionIntoCatchDropsErr, lowerIOActionInto, act,
      evalCodeRt, evalExprRt, evalExpr, evalCtorGet, evalVarList, HeapState.evalIncRef,
      HeapState.evalDecRef, env, VarEnv.bind, IOVarRename.update, ioRuntimeTableFull_sym,
      IORtSym.entry, IORtSym.sem, hinc1, hmkErr, hisErr, hdecRes, rtIOMkWorld, ioWorldTokenVal]
  rw [hmut] at hrun
  cases hrun

/-- Mutant 5 (`bind` does not short-circuit on error) is kernel-refuted: on `throwErr`
    followed by `putStr .stdout`, the mutant executes the unreachable `putStr` and writes
    `"fatal"` to `stdout` instead of preserving `IOWorld.empty`. -/
theorem mutantBindNoShortCircuit_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerBindNoShortCircuit := by
  intro hsound
  let ps := HeapState.empty.allocStr "fatal"
  have hbS : HeapIdsBounded ps.2 :=
    allocHeapCtor_preserves_bounded heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "fatal").data]
  have haS : HeapAcyclic ps.2 :=
    allocHeapCtor_preserves_acyclic heapIdsBounded_empty heapAcyclic_empty strTag []
      [bytesVal (utf8Layout "fatal").data] (fun _ h => by cases h)
  have hcS : HeapClosed ps.2 :=
    allocHeapCtor_preserves_closed heapIdsBounded_empty heapClosed_empty strTag []
      [bytesVal (utf8Layout "fatal").data] (fun _ h => by cases h)
  have hstrS : ps.2.readStr ps.1 = .ok "fatal" := (readStr_allocStr HeapState.empty "fatal").1
  have hrcS : ps.2.getObjRefCount ps.1 = 1 :=
    (allocHeapCtor_live_cl heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "fatal").data]).2
  have hleS : ps.1 ≤ ps.2.nextId := getObjRefCount_le_nextId_io hbS (by omega)
  let pe := ps.2.allocHeapCtor ioErrorUserTag [.objPtr ps.1] []
  let st0 := pe.2
  have hliveE := allocHeapCtor_live_cl hbS ioErrorUserTag [.objPtr ps.1] []
  have hb0 : HeapIdsBounded st0 := allocHeapCtor_preserves_bounded_cl hbS ioErrorUserTag [.objPtr ps.1] []
  have ha0 : HeapAcyclic st0 :=
    allocHeapCtor_preserves_acyclic hbS haS ioErrorUserTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; exact hleS)
  have hc0 : HeapClosed st0 :=
    allocHeapCtor_preserves_closed hbS hcS ioErrorUserTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; omega)
  have hstr0 : st0.readStr ps.1 = .ok "fatal" :=
    readStr_mono (allocHeapCtor_extends hbS ioErrorUserTag [.objPtr ps.1] []) hstrS
  have hrepE0 : ValRepresentsIOUserError st0 (.objPtr pe.1) "fatal" :=
    ⟨pe.1, _, ps.1, rfl, hliveE.1, rfl, rfl, rfl, hstr0⟩
  have hw0 : readIOWorld st0 = .ok IOWorld.empty := by
    rw [allocHeapCtor_preserves_readIOWorld, allocStr_preserves_readIOWorld, readIOWorld_empty]
  let senv : IOSrcEnv := fun x => if x == 0 then some (.str "fatal") else if x == 1 then some (.ioErr "fatal") else none
  let env : VarEnv := (VarEnv.empty.bind 0 (.objPtr ps.1)).bind 1 (.objPtr pe.1)
  have href0 : EnvRefinesIOSrc 4 st0 senv env := by
    intro x sv hx
    by_cases h0 : x = 0
    · subst h0; simp [senv] at hx; subst hx
      exact ⟨by decide, .objPtr ps.1, by simp [env, VarEnv.bind], ps.1, rfl, hstr0⟩
    · by_cases h1 : x = 1
      · subst h1; simp [senv] at hx; subst hx
        exact ⟨by decide, .objPtr pe.1, by simp [env], hrepE0⟩
      · simp [senv, h0, h1] at hx
  let act : IOAction := .bind 2 (.throwErr 1) (.putStr .stdout 0)
  have heval : evalIOAction senv IOWorld.empty act = .ok (.error "fatal" IOWorld.empty) := rfl
  obtain ⟨v, st', hrun, ⟨hw, _⟩, _, _, _, _, _⟩ :=
    hsound 8 4 senv env st0 IOWorld.empty act (.error "fatal" IOWorld.empty)
      hb0 ha0 hc0 hw0 href0 heval
  -- Step `throwErr 1`, `isOk` (= 0), `.decRef 5 1`, `lean_io_mk_world`, then apply `lowerIOActionInto_sound` to `putStr .stdout 0`!
  have hrcE0 : st0.getObjRefCount pe.1 = 1 := hliveE.2
  obtain ⟨st1, hinc1, hnid1, hobjs1, _, hself1, hother1⟩ := incRefObj_ok_of_rc_ne_zero (st := st0) (objId := pe.1) (by omega)
  have hprops1 := incRefObj_properties hb0 ha0 hinc1
  have hc1 := incRefObj_preserves_closed hb0 ha0 hc0 hinc1
  obtain ⟨resId, st2, hmkErr, hrepRes, hrcRes, hworld2, hext2, hb2⟩ :=
    rtIOResultMkError_sound hprops1.2.1 (e := .objPtr pe.1) rfl
  have hst2Eq : (resId, st2) = st1.allocHeapCtor ioResultErrorTag [.objPtr pe.1] [] := by
    simp [rtIOResultMkError, allocIOResultError, isLeanObjVal] at hmkErr
    exact Prod.ext hmkErr.1.symm hmkErr.2.symm
  have hfst2 : resId = st1.nextId + 1 := congrArg Prod.fst hst2Eq
  have hleE1 : pe.1 ≤ st1.nextId := getObjRefCount_le_nextId_io hprops1.2.1 (by omega)
  have ha2 : HeapAcyclic st2 := by
    rw [show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr pe.1] []).2 from congrArg Prod.snd hst2Eq]
    exact allocHeapCtor_preserves_acyclic hprops1.2.1 hprops1.2.2.1 ioResultErrorTag [.objPtr pe.1] []
      (fun id hid => by simp at hid; subst hid; exact hleE1)
  have hneER : pe.1 ≠ resId := by omega
  have hrcE2 : st2.getObjRefCount pe.1 = 2 := by
    have h2 := hext2.2.1 pe.1 (by omega); omega
  have hliveRes2 : st2.liveHeapObj resId = .ok ⟨resId, ioResultErrorTag, [.objPtr pe.1], []⟩ := by
    obtain ⟨_, _, o', hEq', hl', ht', hof', hsf'⟩ := hrepRes
    cases hEq'
    have hoid : o'.id = resId := by
      have hf := findHeapObj_of_live_io hl'
      unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
    cases o'; simp only at hoid ht' hof' hsf'; subst hoid ht' hof' hsf'; exact hl'
  have hisOk := rtIOResultIsOk_of_error hrepRes
  have hdecRes := decRefObj_exclusive_single_shared_io hliveRes2 hrcRes rfl hneER (by omega)
  let st3 := (st2.setObjRc resId 0).setObjRc pe.1 (st2.getObjRefCount pe.1 - 1)
  have hrcEq3 : ∀ id, st3.getObjRefCount id = st0.getObjRefCount id := by
    intro id
    by_cases hE : id = pe.1
    · rw [hE]; simp only [st3, setObjRc_self_io]; omega
    · by_cases hR : id = resId
      · rw [hR]; simp only [st3, setObjRc_other_io _ pe.1 _ _ (Ne.symm hneER), setObjRc_self_io]
        exact (getObjRefCount_zero_of_gt_nextId_io hb0 (by omega)).symm
      · simp only [st3, setObjRc_other_io _ pe.1 _ _ hE, setObjRc_other_io _ resId _ _ hR]
        rw [show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr pe.1] []).2 from congrArg Prod.snd hst2Eq,
            allocHeapCtor_rc_ne_io _ _ _ (by omega), hother1 id hE]
  have hfindEq3 : ∀ id, st3.findHeapObj id = st0.findHeapObj id := by
    intro id
    have hposE : st2.getObjRefCount pe.1 - 1 ≠ 0 := by omega
    simp only [st3, setObjRc_findHeapObj_pos_io _ pe.1 _ id hposE]
    by_cases hR : id = resId
    · rw [hR, setObjRc_zero_find_self_io, findHeapObj_none_of_gt_nextId_io hb0 (by omega)]
    · rw [setObjRc_findHeapObj_other_io _ resId 0 id hR,
          show st2 = (st1.allocHeapCtor ioResultErrorTag [.objPtr pe.1] []).2 from congrArg Prod.snd hst2Eq,
          allocHeapCtor_find_ne_io _ _ _ (by omega)]
      simp [HeapState.findHeapObj, hobjs1]
  have hb3 : HeapIdsBounded st3 :=
    setObjRc_preserves_bounded_io (setObjRc_preserves_bounded_io hb2 (liveHeapObj_id_le_nextId hb2 hliveRes2))
      (by rw [setObjRc_nextId_io]; exact getObjRefCount_le_nextId_io hb2 (by omega))
  have ha3 : HeapAcyclic st3 :=
    setObjRc_preserves_acyclic_io (setObjRc_preserves_acyclic_io ha2 resId 0) pe.1 _
  have hc3 : HeapClosed st3 := by
    intro id hne; rw [hrcEq3 id] at hne
    obtain ⟨o, ho, hch⟩ := hc0 id hne
    refine ⟨o, ?_, fun cid hcid => by rw [hrcEq3 cid]; exact hch cid hcid⟩
    unfold HeapState.liveHeapObj at ho ⊢; rw [hrcEq3 id, hfindEq3 id]; exact ho
  have hw3 : readIOWorld st3 = .ok IOWorld.empty := by
    simp only [st3, setObjRc_preserves_readIOWorld, hworld2, incRefObj_preserves_readIOWorld hinc1, hw0]
  have hstr3 : st3.readStr ps.1 = .ok "fatal" := by
    unfold HeapState.readStr at hstr0 ⊢; rw [hrcEq3 ps.1, hfindEq3 ps.1]; exact hstr0
  let env3 := (((env.bind 5 (.objPtr resId)).bind 6 (.bool false)).bind 7 ioWorldTokenVal)
  let senv3 : IOSrcEnv := fun x => if x == 0 then some (.str "fatal") else none
  let ren3 : IOVarRename := IOVarRename.update id 2 7
  have href3 : EnvRefinesIOSrcRen 4 8 ren3 st3 senv3 env3 := by
    intro x sv hx
    by_cases h0 : x = 0
    · subst h0; simp [senv3] at hx; subst hx
      exact ⟨by decide, by decide, .objPtr ps.1, by simp [ren3, IOVarRename.update, env3, env, VarEnv.bind], ps.1, rfl, hstr3⟩
    · simp [senv3, h0] at hx
  have hstepPrefix :
      evalCodeRt ioRuntimeTableFull 8 env st0 (mutantLowerBindNoShortCircuit 4 act) =
      evalCodeRt ioRuntimeTableFull 8 env3 st3
        (lowerIOActionInto 4 8 ren3 (.putStr .stdout 0) (.ret 4)) := by
    let kPut := lowerIOActionInto 4 8 ren3 (.putStr .stdout 0) (.ret 4)
    change evalCodeRt ioRuntimeTableFull 8 env st0
        (.incRef 1 1
          (.letBind 5 .objPtr (.call IORtSym.ioResultMkError.sym [1] .objPtr true)
            (.letBind 6 .i1 (.call IORtSym.ioResultIsOk.sym [5] .i1 true)
              (.ite 6
                (.letBind 7 .objPtr (.call IORtSym.ioResultTakeValue.sym [5] .objPtr true)
                  (lowerIOActionInto 4 8 ren3 (.putStr .stdout 0) (.decRef 7 1 (.ret 4))))
                (.decRef 5 1
                  (.letBind 7 .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true) kPut)))))) =
      evalCodeRt ioRuntimeTableFull 8 env3 st3 kPut
    simp [evalCodeRt, evalExprRt, evalVarList,
      HeapState.evalIncRef, HeapState.evalDecRef, env, env3, VarEnv.bind,
      ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hinc1, hmkErr, hisOk, hdecRes,
      rtIOMkWorld, st3]
  have hevalPut : evalIOAction senv3 IOWorld.empty (.putStr .stdout 0) =
      .ok (.ok .unit (IOWorld.empty.appendOut .stdout "fatal")) := rfl
  obtain ⟨vFinal, stFinal, hrunPut, hworldFinal⟩ :=
    lowerIOActionInto_sound (fuel := 8) (P := fun _ s => readIOWorld s = .ok (IOWorld.empty.appendOut .stdout "fatal"))
      (resVar := 4) (tmp := 8) (ren := ren3) (act := .putStr .stdout 0) (k := .ret 4)
      (by decide) hb3 ha3 hc3 hw3 href3 hevalPut
      (fun vRes stF envF hRes _ ⟨hwF, _⟩ _ _ _ _ _ =>
        ⟨vRes, stF, by simp [evalCodeRt, hRes], hwF⟩)
  rw [hstepPrefix, hrunPut] at hrun
  cases hrun
  rw [hworldFinal] at hw
  cases hw

/-- Mutant 6 (B3 RC regression — borrowed extraction UAF in `bind`) is kernel-refuted:
    extracting via borrowed `lean_io_result_get_value` without `incRef` before releasing `r1`
    frees the boxed `UInt64` payload, trapping with `.useAfterFree 1` when `pureVar` increments it. -/
theorem mutantBindBorrowedUAF_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerBindBorrowedUAF := by
  intro hsound
  let act : IOAction := .bind 0 (.pureU64 42) (.pureVar 0)
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty act =
      .ok (.ok (.u64 42) IOWorld.empty) := rfl
  obtain ⟨v, st', hrun, _, _, _, _, _, _⟩ :=
    hsound 8 4 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty act
      (.ok (.u64 42) IOWorld.empty)
      heapIdsBounded_empty heapAcyclic_empty heapClosed_empty
      readIOWorld_empty (envRefinesIOSrc_empty 4 HeapState.empty) heval
  obtain ⟨boxId, st1, hbox, hrepBox, hrcBox, _, hext1, _, hb1, _, _⟩ :=
    rtBoxUInt64_sound heapIdsBounded_empty heapAcyclic_empty heapClosed_empty 42
  obtain ⟨resId, st2, hmkOk, hrepOk, hrcRes, _, hext2, hb2⟩ :=
    rtIOResultMkOk_sound hb1 (a := .objPtr boxId) rfl
  have hst2Eq : (resId, st2) = st1.allocHeapCtor ioResultOkTag [.objPtr boxId] [] := by
    simp [rtIOResultMkOk, allocIOResultOk, isLeanObjVal] at hmkOk
    exact Prod.ext hmkOk.1.symm hmkOk.2.symm
  have hfst2 : resId = st1.nextId + 1 := congrArg Prod.fst hst2Eq
  have hleBox : boxId ≤ st1.nextId := getObjRefCount_le_nextId_io hb1 (by omega)
  have hneBR : boxId ≠ resId := by omega
  have hrcBox2 : st2.getObjRefCount boxId = 1 := by
    have h2 := hext2.2.1 boxId (by omega); omega
  have hliveBox2 : st2.liveHeapObj boxId = .ok ⟨boxId, 0, [], [.u64 42]⟩ := by
    obtain ⟨_, ob, hEq, hlb, htb, hofb, hsfb⟩ :=
      valRepresentsBoxedUInt64_mono (heapExtends_imp_heapLiveExtends hext2) hrepBox
    cases hEq
    have hoid : ob.id = boxId := by
      have hf := findHeapObj_of_live_io hlb
      unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
    cases ob; simp only at hoid htb hofb hsfb; subst hoid htb hofb hsfb; exact hlb
  have hliveRes2 : st2.liveHeapObj resId = .ok ⟨resId, ioResultOkTag, [.objPtr boxId], []⟩ := by
    obtain ⟨_, _, o', hEq', hl', ht', hof', hsf'⟩ := hrepOk
    cases hEq'
    have hoid : o'.id = resId := by
      have hf := findHeapObj_of_live_io hl'
      unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
    cases o'; simp only at hoid ht' hof' hsf'; subst hoid ht' hof' hsf'; exact hl'
  have hisOk := rtIOResultIsOk_of_ok hrepOk
  have hgetVal := rtIOResultGetValue_of_ok hrepOk
  have hdecBoth := decRefObj_exclusive_single_leaf_io hliveRes2 hrcRes rfl hneBR hliveBox2 hrcBox2 rfl
  let st3 := (st2.setObjRc resId 0).setObjRc boxId 0
  have hrcBox3 : st3.getObjRefCount boxId = 0 := setObjRc_self_io _ boxId 0
  have hincUAF : st3.incRefObj boxId 1 = .error (.useAfterFree boxId) := by
    unfold HeapState.incRefObj; simp [hrcBox3]
  have hmut :
      evalCodeRt ioRuntimeTableFull 8 VarEnv.empty HeapState.empty
        (mutantLowerBindBorrowedUAF 4 act) = .error (.useAfterFree boxId) := by
    simp [mutantLowerBindBorrowedUAF, mutantLowerIOActionIntoBindBorrowedUAF, lowerIOActionInto, act,
      evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList, HeapState.evalIncRef,
      HeapState.evalDecRef, VarEnv.bind, IOVarRename.update, ioRuntimeTableFull_sym,
      IORtSym.entry, IORtSym.sem, hbox, hmkOk, hisOk, hgetVal, hdecBoth, st3, hincUAF]
  rw [hmut] at hrun
  cases hrun

/-! ## 8. H3.3-IO2: `main` process exit (exit code, `lean_io_result_show_error` on stderr) -/

theorem ioMainExit_ok_code (code : UInt32) : (IOMainExit.ok code).code = code := rfl

theorem ioMainExit_error_code (msg : String) : (IOMainExit.error msg).code = 1 := rfl

/-- The line `lean_io_result_show_error` appends is exactly the prefix plus the payload. -/
theorem ioMainExit_error_stderr (prior : List String) (msg : String) :
    (IOMainExit.error msg).stderrLines prior = prior ++ [ioUncaughtExceptionPrefix ++ msg] := rfl

/-- `main : IO Unit` exits `0`; `main : IO UInt32` exits with the returned value. -/
theorem ioMainOkCode_unit : ioMainOkCode? .unit = some 0 := rfl

theorem ioMainOkCode_u32 (code : UInt32) : ioMainOkCode? (.u32 code) = some code := rfl

theorem evalIOMain_error (env : IOSrcEnv) (w : IOWorld) (act : IOAction) (msg : String) (w1 : IOWorld)
    (h : evalIOAction env w act = .ok (.error msg w1)) :
    evalIOMain env w act = .ok (.error msg, w1.recordShowError msg) := by
  simp [evalIOMain, h]

theorem evalIOMain_ok (env : IOSrcEnv) (w : IOWorld) (act : IOAction) (sv : IOSrcVal) (w1 : IOWorld)
    (code : UInt32) (h : evalIOAction env w act = .ok (.ok sv w1))
    (hcode : ioMainOkCode? sv = some code) :
    evalIOMain env w act = .ok (.ok code, w1) := by
  simp [evalIOMain, h, hcode]

/-- A `main` body returning neither `Unit` nor `UInt32` has no process exit: `evalIOMain` refuses
    it rather than inventing an exit code. -/
theorem evalIOMain_rejects_u64_payload :
    evalIOMain IOSrcEnv.empty IOWorld.empty (.pureU64 7) =
      .error (.typeError "evalIOMain: main must return Unit or UInt32") := rfl

private theorem envRefines_to_ren (bound : VarId) {st : HeapState} {senv : IOSrcEnv} {env : VarEnv}
    (href : EnvRefinesIOSrc bound st senv env) :
    EnvRefinesIOSrcRen bound (bound + 2) id st senv env := by
  intro x sv hx
  obtain ⟨hlt, v, hv, hrel⟩ := href x sv hx
  exact ⟨Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)), Nat.ne_of_lt hlt, v, hv, hrel⟩

/-- Every `main` lowerer here is `lowerIOActionInto bound (bound + 2) id act epi` for some
    epilogue `epi`: run the body with `lowerIOActionInto_sound`, then the epilogue on the
    `EST.Out` it left in `bound`. -/
private theorem lowerIOActionInto_main_run {fuel bound : Nat} {senv : IOSrcEnv} {env : VarEnv}
    {st : HeapState} {w : IOWorld} {act : IOAction} {res : IOSrcResult} {epi : LNIRCode}
    {P : Val → HeapState → Prop}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st)
    (hw : readIOWorld st = .ok w) (href : EnvRefinesIOSrc bound st senv env)
    (hact : evalIOAction senv w act = .ok res)
    (hk : ∀ vRes st1 env1, env1 bound = some vRes → ValRefinesIOResult st1 res vRes →
      ∃ vF stF, evalCodeRt ioRuntimeTableFull fuel env1 st1 epi = .ok (vF, stF) ∧ P vF stF) :
    ∃ vF stF,
      evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto bound (bound + 2) id act epi) =
        .ok (vF, stF) ∧ P vF stF :=
  lowerIOActionInto_sound (by omega) hb ha hc hw (envRefines_to_ren bound href) hact
    (fun vRes st1 env1 hres _ hrefR _ _ _ _ _ => hk vRes st1 env1 hres hrefR)

/-- `lean_unbox_uint32(lean_io_result_get_value(res))` on a payload refining `sv` is the exit
    code `ioMainOkCode? sv` (`lean_box(0)` for `Unit` unboxes to the emitted constant `0`). -/
private theorem rtUnbox_ioMainOkCode {st : HeapState} {sv : IOSrcVal} {payload : Val} {code : UInt32}
    (href : ValRefinesIOSrc st sv payload) (hcode : ioMainOkCode? sv = some code) :
    rtUnbox [payload] st = .ok (.u64 code.toUInt64, st) := by
  cases sv with
  | unit =>
    simp only [ioMainOkCode?, Option.some.injEq] at hcode
    subst hcode
    have hEq : payload = ioWorldTokenVal := href
    subst hEq
    rfl
  | u32 c =>
    simp only [ioMainOkCode?, Option.some.injEq] at hcode
    subst hcode
    have hEq : payload = ioBoxedUInt32Val c := href
    subst hEq
    exact rtUnbox_uint32_sound st _
  | u64 _ => simp [ioMainOkCode?] at hcode
  | bool _ => simp [ioMainOkCode?] at hcode
  | str _ => simp [ioMainOkCode?] at hcode
  | ioErr _ => simp [ioMainOkCode?] at hcode

/-- `lowerIOMain` on an `EST.Out.ok sv` body: the lowered `main` returns `ioMainOkCode? sv`
    (`Unit ↦ 0`, `UInt32 c ↦ c`) and leaves the world unchanged. -/
theorem lowerIOMain_ok {fuel bound : Nat} {senv : IOSrcEnv} {env : VarEnv} {st : HeapState}
    {w w1 : IOWorld} {act : IOAction} {sv : IOSrcVal} {code : UInt32}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st)
    (hw : readIOWorld st = .ok w) (href : EnvRefinesIOSrc bound st senv env)
    (hact : evalIOAction senv w act = .ok (.ok sv w1)) (hcode : ioMainOkCode? sv = some code) :
    ∃ st',
      evalCodeRt ioRuntimeTableFull fuel env st (lowerIOMain bound act) = .ok (.u64 code.toUInt64, st') ∧
      readIOWorld st' = .ok w1 := by
  have hk : ∀ vRes st1 env1, env1 bound = some vRes → ValRefinesIOResult st1 (.ok sv w1) vRes →
      ∃ vF stF, evalCodeRt ioRuntimeTableFull fuel env1 st1 (ioMainEpilogue bound) = .ok (vF, stF) ∧
        (vF = .u64 code.toUInt64 ∧ readIOWorld stF = .ok w1) := by
    intro vRes st1 env1 hres hrefR
    obtain ⟨hw1, objId, payload, hv, _, hok, hpay⟩ := hrefR
    subst hv
    refine ⟨.u64 code.toUInt64, st1, ?_, rfl, hw1⟩
    simp [ioMainEpilogue, evalCodeRt, evalExprRt, evalVarList, hres, ioRuntimeTableFull_sym,
      IORtSym.entry, IORtSym.sem, rtIOResultIsOk_of_ok hok, rtIOResultGetValue_of_ok hok,
      rtUnbox_ioMainOkCode hpay hcode]
  obtain ⟨vF, stF, hrun, hv, hwF⟩ := lowerIOActionInto_main_run hb ha hc hw href hact hk
  subst hv
  exact ⟨stF, hrun, hwF⟩

/-- `lowerIOMain` on an `EST.Out.error` body: the runtime calls `lean_io_result_show_error`,
    which appends `"uncaught exception: " ++ msg` to stderr, and `main` returns `1`. -/
theorem lowerIOMain_error {fuel bound : Nat} {senv : IOSrcEnv} {env : VarEnv} {st : HeapState}
    {w w1 : IOWorld} {act : IOAction} {msg : String}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hc : HeapClosed st)
    (hw : readIOWorld st = .ok w) (href : EnvRefinesIOSrc bound st senv env)
    (hact : evalIOAction senv w act = .ok (.error msg w1)) :
    ∃ st',
      evalCodeRt ioRuntimeTableFull fuel env st (lowerIOMain bound act) =
        .ok (.u64 (IOMainExit.error msg).code.toUInt64, st') ∧
      readIOWorld st' = .ok (w1.recordShowError msg) := by
  have hk : ∀ vRes st1 env1, env1 bound = some vRes → ValRefinesIOResult st1 (.error msg w1) vRes →
      ∃ vF stF, evalCodeRt ioRuntimeTableFull fuel env1 st1 (ioMainEpilogue bound) = .ok (vF, stF) ∧
        (vF = .u64 (IOMainExit.error msg).code.toUInt64 ∧
          readIOWorld stF = .ok (w1.recordShowError msg)) := by
    intro vRes st1 env1 hres hrefR
    obtain ⟨hw1, objId, errVal, hv, _, herr, hue⟩ := hrefR
    subst hv
    refine ⟨.u64 1, writeIOWorld st1 (w1.recordShowError msg), ?_, rfl,
      readIOWorld_writeIOWorld st1 _⟩
    simp [ioMainEpilogue, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList, hres,
      ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, rtIOResultIsOk_of_error herr,
      rtIOResultShowError_sound herr hue hw1]
  obtain ⟨vF, stF, hrun, hv, hwF⟩ := lowerIOActionInto_main_run hb ha hc hw href hact hk
  subst hv
  exact ⟨stF, hrun, hwF⟩

/-- `lowerIOMain` refines `evalIOMain` for every `main` body the IO1 lowerer already simulates:
    the lowered `main` returns exactly the exit code and leaves exactly the world. -/
theorem lowerIOMain_sound : IOMainExitSound ioRuntimeTableFull := by
  intro fuel bound senv env st w act exit w' hb ha hc hw href heval
  cases hact : evalIOAction senv w act with
  | error err => simp [evalIOMain, hact] at heval
  | ok res =>
    cases res with
    | ok sv w0 =>
      cases hcode : ioMainOkCode? sv with
      | none => simp [evalIOMain, hact, hcode] at heval
      | some code =>
        simp [evalIOMain, hact, hcode] at heval
        rcases heval with ⟨rfl, rfl⟩
        exact lowerIOMain_ok hb ha hc hw href hact hcode
    | error msg w0 =>
      simp [evalIOMain, hact] at heval
      rcases heval with ⟨rfl, rfl⟩
      exact lowerIOMain_error hb ha hc hw href hact

/-- `main : IO UInt32 := pure 3` exits with code `3`, end to end through `lowerIOMain`. -/
theorem mainExit3_witness :
    evalIOMain IOSrcEnv.empty IOWorld.empty witnessMainExit3Action = .ok (.ok 3, IOWorld.empty) ∧
    (IOMainExit.ok 3).code = 3 ∧
    ∃ st', evalCodeRt ioRuntimeTableFull 8 VarEnv.empty HeapState.empty
      (lowerIOMain 0 witnessMainExit3Action) = .ok (.u64 3, st') := by
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨st', hrun, _⟩ :=
    lowerIOMain_sound 8 0 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessMainExit3Action (.ok 3) IOWorld.empty heapIdsBounded_empty heapAcyclic_empty
      heapClosed_empty readIOWorld_empty (envRefinesIOSrc_empty 0 _) rfl
  exact ⟨st', hrun⟩

/-- `throw (IO.userError "boom")` as `main`: exit code 1, and stderr is exactly
    `uncaught exception: boom`. -/
theorem mainError_exit1_witness :
    evalIOMain IOSrcEnv.empty IOWorld.empty witnessMainThrowAction =
      .ok (.error "boom", IOWorld.empty.recordShowError "boom") ∧
    (IOMainExit.error "boom").code = 1 ∧
    (IOMainExit.error "boom").stderrLines [] = ["uncaught exception: boom"] := by
  refine ⟨rfl, rfl, ?_⟩
  simp [IOMainExit.stderrLines, ioUncaughtExceptionPrefix]

/-- A `catch` that handles the error returns `EST.Out.ok ()`, so `main : IO Unit` exits 0 and adds
    nothing to stderr. -/
theorem mainCatchSwallows_exit0_witness :
    evalIOMain IOSrcEnv.empty IOWorld.empty
      (.tryCatch 0 (.bind 1 (.pureStr "boom") (.throwUser 1)) (.pureUnit)) =
      .ok (.ok 0, IOWorld.empty) ∧
    (IOMainExit.ok 0).code = 0 ∧
    (IOMainExit.ok 0).stderrLines [] = [] := ⟨rfl, rfl, rfl⟩

/-- `main`-boundary mutant A (`Unit`-only exit model: every `EST.Out.ok` exits `0`) is refuted
    against `IOMainExitSound'`: `main : IO UInt32 := pure 3` must exit `3`, the mutant exits `0`. -/
theorem mutantLowerIOMainExitZero_killed :
    ¬ IOMainExitSound' ioRuntimeTableFull mutantLowerIOMainExitZero := by
  intro hsound
  obtain ⟨st', hrun, _⟩ :=
    hsound 8 0 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessMainExit3Action (.ok 3) IOWorld.empty heapIdsBounded_empty heapAcyclic_empty
      heapClosed_empty readIOWorld_empty (envRefinesIOSrc_empty 0 _) rfl
  have hact : evalIOAction IOSrcEnv.empty IOWorld.empty witnessMainExit3Action =
      .ok (.ok (.u32 3) IOWorld.empty) := rfl
  have hk : ∀ vRes st1 env1, env1 0 = some vRes →
      ValRefinesIOResult st1 (.ok (.u32 3) IOWorld.empty) vRes →
      ∃ vF stF, evalCodeRt ioRuntimeTableFull 8 env1 st1 (mutantIOMainEpilogueExitZero 0) =
        .ok (vF, stF) ∧ vF = .u64 0 := by
    intro vRes st1 env1 hres hrefR
    obtain ⟨_, objId, payload, hv, _, hok, _⟩ := hrefR
    subst hv
    refine ⟨.u64 0, st1, ?_, rfl⟩
    simp [mutantIOMainEpilogueExitZero, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr,
      evalVarList, hres, ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem,
      rtIOResultIsOk_of_ok hok]
  obtain ⟨vF, stF, hmut, hv⟩ :=
    lowerIOActionInto_main_run heapIdsBounded_empty heapAcyclic_empty heapClosed_empty
      readIOWorld_empty (envRefinesIOSrc_empty 0 _) hact hk
  subst hv
  have hlow : mutantLowerIOMainExitZero 0 witnessMainExit3Action =
      lowerIOActionInto 0 (0 + 2) id witnessMainExit3Action (mutantIOMainEpilogueExitZero 0) := rfl
  rw [hlow, hmut] at hrun
  simp at hrun
  exact absurd hrun.1 (by decide)

/-- `main`-boundary mutant B (error branch skips `lean_io_result_show_error`) is refuted against
    `IOMainExitSound'`: `throw (IO.userError "boom")` must leave `uncaught exception: boom` on
    stderr, the mutant leaves stderr empty. -/
theorem mutantLowerIOMainNoShowError_killed :
    ¬ IOMainExitSound' ioRuntimeTableFull mutantLowerIOMainNoShowError := by
  intro hsound
  obtain ⟨st', hrun, hw'⟩ :=
    hsound 8 1 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessMainThrowAction (.error "boom") (IOWorld.empty.recordShowError "boom")
      heapIdsBounded_empty heapAcyclic_empty heapClosed_empty readIOWorld_empty
      (envRefinesIOSrc_empty 1 _) rfl
  have hact : evalIOAction IOSrcEnv.empty IOWorld.empty witnessMainThrowAction =
      .ok (.error "boom" IOWorld.empty) := rfl
  have hk : ∀ vRes st1 env1, env1 1 = some vRes →
      ValRefinesIOResult st1 (.error "boom" IOWorld.empty) vRes →
      ∃ vF stF, evalCodeRt ioRuntimeTableFull 8 env1 st1 (mutantIOMainEpilogueNoShowError 1) =
        .ok (vF, stF) ∧ readIOWorld stF = .ok IOWorld.empty := by
    intro vRes st1 env1 hres hrefR
    obtain ⟨hw1, objId, errVal, hv, _, herr, _⟩ := hrefR
    subst hv
    refine ⟨.u64 1, st1, ?_, hw1⟩
    simp [mutantIOMainEpilogueNoShowError, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr,
      evalVarList, hres, ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem,
      rtIOResultIsOk_of_error herr]
  obtain ⟨vF, stF, hmut, hwF⟩ :=
    lowerIOActionInto_main_run heapIdsBounded_empty heapAcyclic_empty heapClosed_empty
      readIOWorld_empty (envRefinesIOSrc_empty 1 _) hact hk
  have hlow : mutantLowerIOMainNoShowError 1 witnessMainThrowAction =
      lowerIOActionInto 1 (1 + 2) id witnessMainThrowAction (mutantIOMainEpilogueNoShowError 1) := rfl
  rw [hlow, hmut] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨_, rfl⟩ := hrun
  rw [hwF] at hw'
  have hstderr := congrArg IOWorld.stderr (Except.ok.inj hw')
  simp [IOWorld.recordShowError, IOWorld.empty] at hstderr

/-- `main`-boundary mutant C (the §3.6 IO2 mutant: `catch` drops the error payload, lowered as a
    whole `main` with the real epilogue) is refuted against `IOMainExitSound'`. The `main`
    catches `IO.userError "boom"` and prints the payload to stderr, so the real program exits `0`
    with `stderr = ["boom"]`; the mutant hands the handler the world token, `errMessage` reads
    field 0 of a scalar, and the lowered `main` faults instead of exiting. -/
theorem mutantLowerIOMainCatchDropsError_killed :
    ¬ IOMainExitSound' ioRuntimeTableFull mutantLowerIOMainCatchDropsError := by
  intro hsound
  let ps := HeapState.empty.allocStr "boom"
  have hbS : HeapIdsBounded ps.2 :=
    allocHeapCtor_preserves_bounded heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "boom").data]
  have haS : HeapAcyclic ps.2 :=
    allocHeapCtor_preserves_acyclic heapIdsBounded_empty heapAcyclic_empty strTag []
      [bytesVal (utf8Layout "boom").data] (fun _ h => by cases h)
  have hcS : HeapClosed ps.2 :=
    allocHeapCtor_preserves_closed heapIdsBounded_empty heapClosed_empty strTag []
      [bytesVal (utf8Layout "boom").data] (fun _ h => by cases h)
  have hstrS : ps.2.readStr ps.1 = .ok "boom" := (readStr_allocStr HeapState.empty "boom").1
  have hrcS : ps.2.getObjRefCount ps.1 = 1 :=
    (allocHeapCtor_live_cl heapIdsBounded_empty strTag [] [bytesVal (utf8Layout "boom").data]).2
  have hleS : ps.1 ≤ ps.2.nextId := getObjRefCount_le_nextId_io hbS (by omega)
  let pe := ps.2.allocHeapCtor ioErrorUserTag [.objPtr ps.1] []
  let st0 := pe.2
  have hliveE := allocHeapCtor_live_cl hbS ioErrorUserTag [.objPtr ps.1] []
  have hb0 : HeapIdsBounded st0 := allocHeapCtor_preserves_bounded_cl hbS ioErrorUserTag [.objPtr ps.1] []
  have ha0 : HeapAcyclic st0 :=
    allocHeapCtor_preserves_acyclic hbS haS ioErrorUserTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; exact hleS)
  have hc0 : HeapClosed st0 :=
    allocHeapCtor_preserves_closed hbS hcS ioErrorUserTag [.objPtr ps.1] []
      (fun id hid => by simp at hid; subst hid; omega)
  have hrepE0 : ValRepresentsIOUserError st0 (.objPtr pe.1) "boom" :=
    ⟨pe.1, _, ps.1, rfl, hliveE.1, rfl, rfl, rfl,
      readStr_mono (allocHeapCtor_extends hbS ioErrorUserTag [.objPtr ps.1] []) hstrS⟩
  have hw0 : readIOWorld st0 = .ok IOWorld.empty := by
    rw [allocHeapCtor_preserves_readIOWorld, allocStr_preserves_readIOWorld, readIOWorld_empty]
  let senv : IOSrcEnv := fun x => if x == 0 then some (.ioErr "boom") else none
  let env : VarEnv := VarEnv.empty.bind 0 (.objPtr pe.1)
  have href0 : EnvRefinesIOSrc 4 st0 senv env := by
    intro x sv hx
    by_cases h0 : x = 0
    · subst h0; simp [senv] at hx; subst hx
      exact ⟨by decide, .objPtr pe.1, by simp [env], hrepE0⟩
    · simp [senv, h0] at hx
  let act : IOAction := .tryCatch 1 (.throwErr 0) (.bind 2 (.errMessage 1) (.putStr .stderr 2))
  have heval : evalIOMain senv IOWorld.empty act =
      .ok (.ok 0, IOWorld.empty.appendOut .stderr "boom") := rfl
  obtain ⟨st', hrun, _⟩ :=
    hsound 8 4 senv env st0 IOWorld.empty act (.ok 0) (IOWorld.empty.appendOut .stderr "boom")
      hb0 ha0 hc0 hw0 href0 heval
  -- Step `throwErr 0` symbolically: incRef pe.1 (rc 1 -> 2), mkError (resId, rc 1)
  have hrcE0 : st0.getObjRefCount pe.1 = 1 := hliveE.2
  obtain ⟨st1, hinc1, hnid1, _, _, hself1, hother1⟩ := incRefObj_ok_of_rc_ne_zero (st := st0) (objId := pe.1) (by omega)
  have hprops1 := incRefObj_properties hb0 ha0 hinc1
  obtain ⟨resId, st2, hmkErr, hrepRes, hrcRes, _, hext2, _⟩ :=
    rtIOResultMkError_sound hprops1.2.1 (e := .objPtr pe.1) rfl
  have hst2Eq : (resId, st2) = st1.allocHeapCtor ioResultErrorTag [.objPtr pe.1] [] := by
    simp [rtIOResultMkError, allocIOResultError, isLeanObjVal] at hmkErr
    exact Prod.ext hmkErr.1.symm hmkErr.2.symm
  have hfst2 : resId = st1.nextId + 1 := congrArg Prod.fst hst2Eq
  have hleE1 : pe.1 ≤ st1.nextId := getObjRefCount_le_nextId_io hprops1.2.1 (by omega)
  have hneER : pe.1 ≠ resId := by omega
  have hrcE2 : st2.getObjRefCount pe.1 = 2 := by
    have h2 := hext2.2.1 pe.1 (by omega); omega
  have hliveRes2 : st2.liveHeapObj resId = .ok ⟨resId, ioResultErrorTag, [.objPtr pe.1], []⟩ := by
    obtain ⟨_, _, o', hEq', hl', ht', hof', hsf'⟩ := hrepRes
    cases hEq'
    have hoid : o'.id = resId := by
      have hf := findHeapObj_of_live_io hl'
      unfold HeapState.findHeapObj at hf; simpa using List.find?_some hf
    cases o'; simp only at hoid ht' hof' hsf'; subst hoid ht' hof' hsf'; exact hl'
  have hisErr := rtIOResultIsError_of_error hrepRes
  have hdecRes := decRefObj_exclusive_single_shared_io hliveRes2 hrcRes rfl hneER (by omega)
  have hmut :
      evalCodeRt ioRuntimeTableFull 8 env st0 (mutantLowerIOMainCatchDropsError 4 act) =
      .error (.typeError "ctorGet expects heap constructor or constructor tuple") := by
    simp [mutantLowerIOMainCatchDropsError, mutantLowerIOActionIntoCatchDropsErr, lowerIOActionInto,
      act, evalCodeRt, evalExprRt, evalExpr, evalCtorGet, evalVarList, HeapState.evalIncRef,
      HeapState.evalDecRef, env, VarEnv.bind, IOVarRename.update, ioRuntimeTableFull_sym,
      IORtSym.entry, IORtSym.sem, hinc1, hmkErr, hisErr, hdecRes, rtIOMkWorld, ioWorldTokenVal]
  rw [hmut] at hrun
  cases hrun

end LeanNative.Proofs.H3.IO
