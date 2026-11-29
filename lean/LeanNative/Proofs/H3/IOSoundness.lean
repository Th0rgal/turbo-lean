import LeanNative.Runtime.IOLowering
import LeanNative.Proofs.H3.NatSoundness
import LeanNative.Proofs.H3.StringSoundness

/-!
# H3.3 Step 2: `IO` / `EStateM` World-Token Erasure & Runtime Lowering Soundness (`IOSoundness.lean`)

Mechanized soundness proofs for Lean 4's `IO` / `EStateM` runtime lowering (`lean.h` v4.35.0,
`docs/H3_RUNTIME_OBJECTS.md` §2.4 CC2, §3.6):
1. **`IO.Result` layout & closed `IORtSym` ABI table**:
   - `EST.Out.ok` (`tag = 0`) vs `EST.Out.error` (`tag = 1`) vs `IO.Error.userError` (`tag = 18`)
     vs `LeanExternal` (`tag = 254`) disjointness;
   - `IORtSym` closure (17 entries), distinctness, ABI agreement with H3.2-0 `RtSym.ioMkWorld`
     and `RtSym.ioResultMkOk`, preservation of all other `RtSym` entries, and 100% disjointness
     from `NatRtSym`, `StrSym`, and `ClosureRtSym`;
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
     `HeapExtends`, and live string objects, and `allocHeapCtor`/`allocStr` preserving `readIOWorld`.
4. **Runtime entry soundness & end-to-end `lowerIOAction_sound`**:
   - Exact soundness of all 17 `IORtSym` primitives including `lean_io_result_take_value` RC
     accounting and fail-closed rejection of non-standard handles;
   - End-to-end forward simulation `lowerIOAction_sound : IOLoweringSoundSpec ioRuntimeTableFull lowerIOAction`
     with exact `IOWorld` / trace refinement (`stdout`, `stderr`, `stdin`, ordered `trace`,
     `initialized`), `bind` effect sequencing, error short-circuiting, and `tryCatch` recovery.
5. **Positive non-vacuity witness & 5 kernel-refuted mutants**:
   - `ioLowering_posWitness`;
   - `mutantSwapOkErrorTag_killed`, `mutantDropPutStrEffect_killed`,
     `mutantSwapBindEffectOrder_killed`, `mutantUnerasedWorldToken_abi_killed`,
     `mutantUnerasedWorldToken_killed`, `mutantCatchDropsError_killed`.

Zero `inductive`, `structure`, or spec `def` declarations live in this file so
`audit-spec --policy strict-proofs` passes with `0 forbidden_scope_decls`.
-/

namespace LeanNative.Proofs.H3.IO

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Nat
open LeanNative.Proofs.H3.StringSoundness

/-! ## 1. `IO.Result` layout, tag disjointness, & closed `IORtSym` ABI table theorems -/

theorem ioResultOkTag_ne_errorTag : ioResultOkTag ≠ ioResultErrorTag := by decide

theorem ioResultTags_le_maxCtor :
    ioResultOkTag ≤ leanMaxCtorTag ∧
    ioResultErrorTag ≤ leanMaxCtorTag ∧
    ioErrorUserTag ≤ leanMaxCtorTag := by
  decide

theorem leanExternalTag_disjoint_all :
    leanMaxCtorTag < leanExternalTag ∧
    leanExternalTag ≠ leanClosureTag ∧
    leanExternalTag ≠ strTag ∧
    leanExternalTag ≠ leanMPZTag := by
  decide

theorem ioWorldTokenVal_is_lean_box_zero :
    ioWorldTokenVal = .u64 (tagSmallWord 0) ∧
    untagSmallWord (tagSmallWord 0) = 0 ∧
    ioWorldTokenVal.owns = false ∧
    ioWorldTokenVal.wfField = true :=
  ⟨rfl, by decide, by simp [ioWorldTokenVal, Val.owns], by simp [ioWorldTokenVal, Val.wfField]⟩

theorem ioRtSym_count : IORtSym.all.length = 17 := by decide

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

/-- Exact ABI signature agreement between H3.3 Step 2 `IORtSym` and H3.2-0 `RuntimeTable.lean`. -/
theorem ioRtSym_h320_sig_agreement :
    IORtSym.ioMkWorld.sig = RtSym.ioMkWorld.sig ∧
    IORtSym.ioResultMkOk.sig = RtSym.ioResultMkOk.sig :=
  ⟨rfl, rfl⟩

/-- Every `IORtSym` symbol is disjoint from the H3.2-0 base `RtSym` table except for the two
    intentionally overridden IO stubs (`lean_io_mk_world`, `lean_io_result_mk_ok`). -/
theorem ioRtSym_disjoint_base (r : IORtSym) (b : RtSym) (h : r.sym = b.sym) :
    r = .ioMkWorld ∨ r = .ioResultMkOk := by
  have hall : ∀ r ∈ IORtSym.all, ∀ b ∈ RtSym.all,
      r.sym = b.sym → r = .ioMkWorld ∨ r = .ioResultMkOk := by decide
  exact hall r (ioRtSym_mem_all r) b (RtSym.mem_all b) h

/-- No `ioStrLitSym` collides with any `RtSym` symbol (`lean_native_rt_io_str_lit_*` vs `lean_*`). -/
private theorem ioStrLitEntry?_base_none (b : RtSym) : ioStrLitEntry? b.sym = none := by
  cases b <;> decide

/-- Every non-IO H3.2-0 base entry `b : RtSym` is preserved without shadowing in `ioRuntimeTableFull`. -/
theorem ioRuntimeTableFull_preserves_base (b : RtSym)
    (hnotWorld : b ≠ .ioMkWorld) (hnotOk : b ≠ .ioResultMkOk) :
    ioRuntimeTableFull b.sym = some b.entry := by
  unfold ioRuntimeTableFull
  cases hio : ioRuntimeTable b.sym with
  | none =>
    simp [Option.orElse_eq_orElse, ioStrLitEntry?_base_none, leanRuntimeTable_sym]
  | some e =>
    obtain ⟨r, -, hrsym⟩ := ioRuntimeTable_closed hio
    rcases ioRtSym_disjoint_base r b hrsym with rfl | rfl
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotWorld
    · exact absurd (RtSym.sym_injective hrsym.symm) hnotOk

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
  all_goals first | rfl | (simp [IORtSym.sem, rtIOMkWorld, rtVoidMk, rtIOResultMkOk,
    rtIOResultMkError, rtIOResultIsOk, rtIOResultIsError, rtIOResultGetValue,
    rtIOResultGetError, rtIOResultTakeValue, rtIOResultShowError, rtIOMarkEndInit,
    rtMkIOUserError, rtGetStdout, rtGetStderr, rtGetStdin, rtIOPrimHandlePutStr,
    rtIOPrimHandleGetLine] at hok)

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

/-- No `ioStrLitSym` collides with any `IORtSym` (`lean_native_rt_io_str_lit_*` vs `lean_*`). -/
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

/-! ## 4. `IO.Result`, `IO.Error`, and `IO.FS.Handle` runtime entry soundness -/

theorem readStr_mono {st st' : HeapState} (hext : HeapExtends st st') {id : Nat} {s : String}
    (h : st.readStr id = .ok s) : st'.readStr id = .ok s := by
  unfold HeapState.readStr at h ⊢
  split at h
  · cases h
  · next hrc =>
    have hrc' : st'.getObjRefCount id = st.getObjRefCount id := hext.2.1 id hrc
    have hrcNe : st'.getObjRefCount id ≠ 0 := by rw [hrc']; exact hrc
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

theorem valRepresentsIOResultOk_mono {st st' : HeapState} (hext : HeapExtends st st')
    {v val : Val} (h : ValRepresentsIOResultOk st v val) :
    ValRepresentsIOResultOk st' v val := by
  obtain ⟨hwf, objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  exact ⟨hwf, objId, o, rfl, hext.2.2 objId o hlive, htag, hof, hsf⟩

theorem valRepresentsIOResultError_mono {st st' : HeapState} (hext : HeapExtends st st')
    {v err : Val} (h : ValRepresentsIOResultError st v err) :
    ValRepresentsIOResultError st' v err := by
  obtain ⟨hwf, objId, o, rfl, hlive, htag, hof, hsf⟩ := h
  exact ⟨hwf, objId, o, rfl, hext.2.2 objId o hlive, htag, hof, hsf⟩

theorem valRepresentsIOUserError_mono {st st' : HeapState} (hext : HeapExtends st st')
    {v : Val} {msg : String} (h : ValRepresentsIOUserError st v msg) :
    ValRepresentsIOUserError st' v msg := by
  obtain ⟨objId, o, strId, rfl, hlive, htag, hof, hsf, hstr⟩ := h
  exact ⟨objId, o, strId, rfl, hext.2.2 objId o hlive, htag, hof, hsf, readStr_mono hext hstr⟩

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

theorem rtIOResultMkOk_sound {st : HeapState} (hb : HeapIdsBounded st) {a : Val}
    (hwf : a.wfField = true) :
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
    (hwf : e.wfField = true) :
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

/-- `lean_io_result_take_value` on an exclusive `EST.Out.ok` holding a scalar returns the scalar
    and releases the wrapper object. -/
theorem rtIOResultTakeValue_u64_sound {st st' : HeapState} {v : Val} {objId : Nat} {w : UInt64}
    (hok : ValRepresentsIOResultOk st v (.u64 w))
    (hv : v = .objPtr objId)
    (hdec : st.decRefObj objId 1 = .ok st') :
    rtIOResultTakeValue [v] st = .ok (.u64 w, st') := by
  obtain ⟨oid, hv', hdecode⟩ := decodeIOResult_of_ok hok
  rw [hv] at hv'
  cases hv'
  simp [rtIOResultTakeValue, hdecode, incRefVal, hdec]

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

theorem rtGetStdout_sound {st : HeapState} (hb : HeapIdsBounded st) :
    ∃ objId st',
      rtGetStdout [] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOHandle st' (.objPtr objId) ioStdoutHandleId ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let p := allocIOHandle st ioStdoutHandleId
  have hlive := allocHeapCtor_live hb leanExternalTag [] [.u64 ioStdoutHandleId.toUInt64]
  have hext := allocHeapCtor_extends hb leanExternalTag [] [.u64 ioStdoutHandleId.toUInt64]
  have hb' := allocHeapCtor_preserves_bounded hb leanExternalTag [] [.u64 ioStdoutHandleId.toUInt64]
  exact ⟨p.1, p.2, rfl, ⟨by decide, p.1, ⟨p.1, leanExternalTag, [], [.u64 ioStdoutHandleId.toUInt64]⟩,
    rfl, hlive.1, rfl, rfl, rfl⟩, rfl, hext, hb'⟩

theorem rtGetStderr_sound {st : HeapState} (hb : HeapIdsBounded st) :
    ∃ objId st',
      rtGetStderr [] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOHandle st' (.objPtr objId) ioStderrHandleId ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let p := allocIOHandle st ioStderrHandleId
  have hlive := allocHeapCtor_live hb leanExternalTag [] [.u64 ioStderrHandleId.toUInt64]
  have hext := allocHeapCtor_extends hb leanExternalTag [] [.u64 ioStderrHandleId.toUInt64]
  have hb' := allocHeapCtor_preserves_bounded hb leanExternalTag [] [.u64 ioStderrHandleId.toUInt64]
  exact ⟨p.1, p.2, rfl, ⟨by decide, p.1, ⟨p.1, leanExternalTag, [], [.u64 ioStderrHandleId.toUInt64]⟩,
    rfl, hlive.1, rfl, rfl, rfl⟩, rfl, hext, hb'⟩

theorem rtGetStdin_sound {st : HeapState} (hb : HeapIdsBounded st) :
    ∃ objId st',
      rtGetStdin [] st = .ok (.objPtr objId, st') ∧
      ValRepresentsIOHandle st' (.objPtr objId) ioStdinHandleId ∧
      readIOWorld st' = readIOWorld st ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  let p := allocIOHandle st ioStdinHandleId
  have hlive := allocHeapCtor_live hb leanExternalTag [] [.u64 ioStdinHandleId.toUInt64]
  have hext := allocHeapCtor_extends hb leanExternalTag [] [.u64 ioStdinHandleId.toUInt64]
  have hb' := allocHeapCtor_preserves_bounded hb leanExternalTag [] [.u64 ioStdinHandleId.toUInt64]
  exact ⟨p.1, p.2, rfl, ⟨by decide, p.1, ⟨p.1, leanExternalTag, [], [.u64 ioStdinHandleId.toUInt64]⟩,
    rfl, hlive.1, rfl, rfl, rfl⟩, rfl, hext, hb'⟩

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

/-! ## 5. ABI conformance, `lowerIOAction_sound`, & trace/error corollaries -/

theorem lowerIOActionInto_externCallsIOAbiConformant (resVar tmp : VarId) (ren : IOVarRename)
    (act : IOAction) (k : LNIRCode) (hk : externCallsIOAbiConformant k) :
    externCallsIOAbiConformant (lowerIOActionInto resVar tmp ren act k) := by
  induction act generalizing resVar tmp ren k with
  | pureUnit =>
    exact ⟨Or.inl ⟨.ioMkWorld, rfl, rfl⟩, Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureU64 _ =>
    exact ⟨Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureBool _ =>
    exact ⟨Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
  | pureStr s =>
    exact ⟨Or.inr ⟨s, rfl, rfl⟩, Or.inl ⟨.ioResultMkOk, rfl, rfl⟩, hk⟩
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
    · exact ⟨Or.inl ⟨.getStdout, rfl, rfl⟩, Or.inl ⟨.ioPrimHandlePutStr, rfl, rfl⟩, hk⟩
    · exact ⟨Or.inl ⟨.getStderr, rfl, rfl⟩, Or.inl ⟨.ioPrimHandlePutStr, rfl, rfl⟩, hk⟩
  | getLine =>
    exact ⟨Or.inl ⟨.getStdin, rfl, rfl⟩, Or.inl ⟨.ioPrimHandleGetLine, rfl, rfl⟩, hk⟩
  | bind dst act1 act2 ih1 ih2 =>
    apply ih1
    exact ⟨Or.inl ⟨.ioResultIsOk, rfl, rfl⟩,
      ⟨Or.inl ⟨.ioResultGetValue, rfl, rfl⟩, ih2 _ _ _ _ hk⟩, hk⟩
  | tryCatch errVar act1 handler ih1 ih2 =>
    apply ih1
    exact ⟨Or.inl ⟨.ioResultIsError, rfl, rfl⟩,
      ⟨Or.inl ⟨.ioResultGetError, rfl, rfl⟩, ih2 _ _ _ _ hk⟩, hk⟩
  | ite _ t e iht ihe =>
    exact ⟨iht _ _ _ _ hk, ihe _ _ _ _ hk⟩

/-- Every extern call emitted by `lowerIOAction` conforms to its exact `lean.h` v4.35.0 ABI
    operand count (guaranteeing complete `IO.RealWorld` erasure). -/
theorem lowerIOAction_externCallsIOAbiConformant (bound : VarId) (act : IOAction) :
    externCallsIOAbiConformant (lowerIOAction bound act) :=
  lowerIOActionInto_externCallsIOAbiConformant bound (bound + 1) id act (.ret bound) trivial

theorem valRefinesIOSrc_mono {st st' : HeapState} (hext : HeapExtends st st')
    {sv : IOSrcVal} {v : Val} (h : ValRefinesIOSrc st sv v) :
    ValRefinesIOSrc st' sv v := by
  cases sv with
  | unit => exact h
  | u64 _ => exact h
  | bool _ => exact h
  | str s =>
    obtain ⟨strId, rfl, hstr⟩ := h
    exact ⟨strId, rfl, readStr_mono hext hstr⟩
  | ioErr msg => exact valRepresentsIOUserError_mono hext h

theorem valRefinesIOSrc_wfField {st : HeapState} {sv : IOSrcVal} {v : Val}
    (h : ValRefinesIOSrc st sv v) : v.wfField = true := by
  cases sv with
  | unit => subst h; decide
  | u64 _ => subst h; rfl
  | bool _ => subst h; rfl
  | str _ => obtain ⟨_, rfl, _⟩ := h; rfl
  | ioErr _ => obtain ⟨_, _, _, rfl, _⟩ := h; rfl

theorem envRefinesIOSrc_empty (bound : VarId) (st : HeapState) :
    EnvRefinesIOSrc bound st IOSrcEnv.empty VarEnv.empty := by
  intro x sv h; cases h

private theorem envRefinesIOSrcRen_mono {resVar tmp : VarId} {ren : IOVarRename}
    {st st' : HeapState} {senv : IOSrcEnv} {env : VarEnv}
    (hext : HeapExtends st st') (href : EnvRefinesIOSrcRen resVar tmp ren st senv env) :
    EnvRefinesIOSrcRen resVar tmp ren st' senv env := by
  intro x sv hx
  obtain ⟨hlt, hne, v, hv, hrv⟩ := href x sv hx
  exact ⟨hlt, hne, v, hv, valRefinesIOSrc_mono hext hrv⟩

private theorem envRefinesIOSrcRen_bind_hi {resVar tmp kVar : Nat} {ren : IOVarRename}
    {st : HeapState} {senv : IOSrcEnv} {env : VarEnv} {kv : Val}
    (hk : tmp ≤ kVar) (href : EnvRefinesIOSrcRen resVar tmp ren st senv env) :
    EnvRefinesIOSrcRen resVar tmp ren st senv (env.bind kVar kv) := by
  intro x sv hx
  obtain ⟨hlt, hne, v, hv, hrv⟩ := href x sv hx
  have hneq : (ren x == kVar) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hk))
  exact ⟨hlt, hne, v, by simp [VarEnv.bind, hneq, hv], hrv⟩

private theorem bind_preserves_below {tmp resVar kVar : Nat} {env : VarEnv} {v : Val}
    (hk : tmp ≤ kVar ∨ kVar = resVar) :
    ∀ (x : Nat), x < tmp → x ≠ resVar → (env.bind kVar v) x = env x := by
  intro x hlt hne
  have hneq : (x == kVar) = false := beq_false_of_ne (by omega)
  simp [VarEnv.bind, hneq]

/-- Main CPS forward-simulation lemma for `lowerIOActionInto`: proves exact value, `EST.Out`
    constructor layout, linear `IOWorld` / trace preservation, and hygienic non-interference
    for arbitrary nested `bind`, `tryCatch`, `ite`, and variable shadowing. -/
theorem lowerIOActionInto_sound {fuel : Nat} {P : Val → HeapState → Prop}
    {resVar tmp : Nat} {ren : IOVarRename} {act : IOAction} {k : LNIRCode}
    {senv : IOSrcEnv} {env : VarEnv} {st : HeapState} {w : IOWorld} {res : IOSrcResult}
    (hresLt : resVar < tmp)
    (hb : HeapIdsBounded st)
    (hw : readIOWorld st = .ok w)
    (href : EnvRefinesIOSrcRen resVar tmp ren st senv env)
    (heval : evalIOAction senv w act = .ok res)
    (hk : ∀ vRes st1 env1,
      env1 resVar = some vRes →
      (∀ (x : Nat), x < tmp → x ≠ resVar → env1 x = env x) →
      ValRefinesIOResult st1 res vRes →
      HeapExtends st st1 →
      HeapIdsBounded st1 →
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
    obtain ⟨objId, st1, hmk, hok, _, hworld1, hext1, hb1⟩ :=
      rtIOResultMkOk_sound hb (a := ioWorldTokenVal) (by decide)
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
    · exact ⟨by rw [hworld1, hw], ioWorldTokenVal, hok, rfl⟩
    · exact hext1
    · exact hb1
  | pureU64 n =>
    cases heval
    obtain ⟨objId, st1, hmk, hok, _, hworld1, hext1, hb1⟩ :=
      rtIOResultMkOk_sound hb (a := .u64 n) rfl
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureU64 n) k) =
          evalCodeRt ioRuntimeTableFull fuel
            ((env.bind tmp (.u64 n)).bind resVar (.objPtr objId)) st1 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmk]
    rw [hstep]
    apply hk (.objPtr objId) st1 ((env.bind tmp (.u64 n)).bind resVar (.objPtr objId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2]
    · exact ⟨by rw [hworld1, hw], .u64 n, hok, rfl⟩
    · exact hext1
    · exact hb1
  | pureBool b =>
    cases heval
    obtain ⟨objId, st1, hmk, hok, _, hworld1, hext1, hb1⟩ :=
      rtIOResultMkOk_sound hb (a := .bool b) rfl
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureBool b) k) =
          evalCodeRt ioRuntimeTableFull fuel
            ((env.bind tmp (.bool b)).bind resVar (.objPtr objId)) st1 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmk]
    rw [hstep]
    apply hk (.objPtr objId) st1 ((env.bind tmp (.bool b)).bind resVar (.objPtr objId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2]
    · exact ⟨by rw [hworld1, hw], .bool b, hok, rfl⟩
    · exact hext1
    · exact hb1
  | pureStr s =>
    cases heval
    obtain ⟨litEntry, hlitTab, hlitSem⟩ := ioRuntimeTableFull_strLitSym s
    let ps := st.allocStr s
    have hstrLive : ps.2.readStr ps.1 = .ok s := (readStr_allocStr st s).1
    have hext1 : HeapExtends st ps.2 :=
      allocHeapCtor_extends hb strTag [] [bytesVal (utf8Layout s).data]
    have hb1 : HeapIdsBounded ps.2 :=
      allocHeapCtor_preserves_bounded hb strTag [] [bytesVal (utf8Layout s).data]
    obtain ⟨objId, st2, hmk, hok, _, hworld2, hext2, hb2⟩ :=
      rtIOResultMkOk_sound hb1 (a := .objPtr ps.1) rfl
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
    · exact ⟨by rw [hworld2, allocStr_preserves_readIOWorld, hw], .objPtr ps.1, hok,
        ⟨ps.1, rfl, readStr_mono hext2 hstrLive⟩⟩
    · exact heapExtends_trans hext1 hext2
    · exact hb2
  | pureVar x =>
    simp only [evalIOAction] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sv =>
      rw [hx] at heval; cases heval
      obtain ⟨_, _, vx, hvx, hrvx⟩ := href x sv hx
      obtain ⟨objId, st1, hmk, hok, _, hworld1, hext1, hb1⟩ :=
        rtIOResultMkOk_sound hb (valRefinesIOSrc_wfField hrvx)
      have hstep :
          evalCodeRt ioRuntimeTableFull fuel env st (lowerIOActionInto resVar tmp ren (.pureVar x) k) =
            evalCodeRt ioRuntimeTableFull fuel (env.bind resVar (.objPtr objId)) st1 k := by
        simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hvx,
          ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmk]
      rw [hstep]
      apply hk (.objPtr objId) st1 (env.bind resVar (.objPtr objId))
      · simp
      · exact bind_preserves_below (Or.inr rfl)
      · exact ⟨by rw [hworld1, hw], vx, hok, valRefinesIOSrc_mono hext1 hrvx⟩
      · exact hext1
      · exact hb1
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
        obtain ⟨errId, st1, hmkErr, hrepErr, _, hworld1, hext1, hb1⟩ :=
          rtMkIOUserError_sound hb hstr
        obtain ⟨resId, st2, hmkRes, hrepRes, _, hworld2, hext2, hb2⟩ :=
          rtIOResultMkError_sound hb1 (e := .objPtr errId) rfl
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.throwUser msgVar) k) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env.bind tmp (.objPtr errId)).bind resVar (.objPtr resId)) st2 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hvx,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmkErr, hmkRes]
        rw [hstep]
        apply hk (.objPtr resId) st2 ((env.bind tmp (.objPtr errId)).bind resVar (.objPtr resId))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2]
        · exact ⟨by rw [hworld2, hworld1, hw], .objPtr errId, hrepRes,
            valRepresentsIOUserError_mono hext2 hrepErr⟩
        · exact heapExtends_trans hext1 hext2
        · exact hb2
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
        obtain ⟨resId, st1, hmkRes, hrepRes, _, hworld1, hext1, hb1⟩ :=
          rtIOResultMkError_sound hb (valRefinesIOSrc_wfField hrepErr)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.throwErr errVar) k) =
            evalCodeRt ioRuntimeTableFull fuel (env.bind resVar (.objPtr resId)) st1 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hvx,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmkRes]
        rw [hstep]
        apply hk (.objPtr resId) st1 (env.bind resVar (.objPtr resId))
        · simp
        · exact bind_preserves_below (Or.inr rfl)
        · exact ⟨by rw [hworld1, hw], vx, hrepRes, valRepresentsIOUserError_mono hext1 hrepErr⟩
        · exact hext1
        · exact hb1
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
        obtain ⟨resId, st1, hmkRes, hrepRes, _, hworld1, hext1, hb1⟩ :=
          rtIOResultMkOk_sound hb (a := .objPtr strId) rfl
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.errMessage errVar) k) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env.bind tmp (.objPtr strId)).bind resVar (.objPtr resId)) st1 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalExpr, evalCtorGet, hvx, hlive,
            Except.bind, hof, evalVarList, ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem,
            hmkRes]
        rw [hstep]
        apply hk (.objPtr resId) st1 ((env.bind tmp (.objPtr strId)).bind resVar (.objPtr resId))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2]
        · exact ⟨by rw [hworld1, hw], .objPtr strId, hrepRes,
            ⟨strId, rfl, readStr_mono hext1 hstr⟩⟩
        · exact hext1
        · exact hb1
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
        obtain ⟨errResId, st1, hmkErr, hrepErrRes, _, hworld1, hext1, hb1⟩ :=
          rtIOResultMkError_sound hb (valRefinesIOSrc_wfField hrepErr)
        have hshow := rtIOResultShowError_sound hrepErrRes
          (valRepresentsIOUserError_mono hext1 hrepErr) (by rw [hworld1, hw])
        let st2 := writeIOWorld st1 (w.recordShowError msg)
        have hb2 : HeapIdsBounded st2 := writeIOWorld_preserves_bounded hb1 _
        have hext2 : HeapExtends st1 st2 := writeIOWorld_preserves_heapExtends st1 _
        obtain ⟨resId, st3, hmkOk, hrepOk, _, hworld3, hext3, hb3⟩ :=
          rtIOResultMkOk_sound hb2 (a := ioWorldTokenVal) (by decide)
        have hne10 : ((tmp == tmp + 1) = false) := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env st
              (lowerIOActionInto resVar tmp ren (.showError errVar) k) =
            evalCodeRt ioRuntimeTableFull fuel
              ((((env.bind tmp (.objPtr errResId)).bind (tmp + 1) .unit).bind (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr resId))
              st3 k := by
          simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList, hvx,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hmkErr, hshow,
            rtIOMkWorld, hmkOk, st2]
        rw [hstep]
        apply hk (.objPtr resId) st3
          ((((env.bind tmp (.objPtr errResId)).bind (tmp + 1) .unit).bind (tmp + 2) ioWorldTokenVal).bind resVar (.objPtr resId))
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
          have h3 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
          have h4 : (x == tmp) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2, h3, h4]
        · exact ⟨by rw [hworld3, readIOWorld_writeIOWorld], ioWorldTokenVal, hrepOk, rfl⟩
        · exact heapExtends_trans (heapExtends_trans hext1 hext2) hext3
        · exact hb3
      | _ => cases heval
  | markEndInit =>
    cases heval
    have hmark := rtIOMarkEndInit_sound hw
    let st1 := writeIOWorld st w.markEndInit
    have hb1 : HeapIdsBounded st1 := writeIOWorld_preserves_bounded hb _
    have hext1 : HeapExtends st st1 := writeIOWorld_preserves_heapExtends st _
    obtain ⟨resId, st2, hmkOk, hrepOk, _, hworld2, hext2, hb2⟩ :=
      rtIOResultMkOk_sound hb1 (a := ioWorldTokenVal) (by decide)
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
    · exact ⟨by rw [hworld2, readIOWorld_writeIOWorld], ioWorldTokenVal, hrepOk, rfl⟩
    · exact heapExtends_trans hext1 hext2
    · exact hb2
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
        have hstrLtN : (ren strVar : Nat) < tmp := hstrLt
        have hstrNeTmp : (ren strVar == tmp) = false := beq_false_of_ne (Nat.ne_of_lt hstrLtN)
        cases ch with
        | stdout =>
          obtain ⟨hid, st1, hgetH, hrepH, hworld1, hext1, hb1⟩ := rtGetStdout_sound hb
          obtain ⟨resId, st2, hput, hrepRes, hworld2, hext2, hb2⟩ :=
            rtIOPrimHandlePutStr_stdout_sound hb1 hrepH (readStr_mono hext1 hstr) (by rw [hworld1, hw])
          have hstep :
              evalCodeRt ioRuntimeTableFull fuel env st
                (lowerIOActionInto resVar tmp ren (.putStr .stdout strVar) k) =
              evalCodeRt ioRuntimeTableFull fuel
                ((env.bind tmp (.objPtr hid)).bind resVar (.objPtr resId)) st2 k := by
            simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList,
              ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hgetH, hstrNeTmp, hvx, hput]
          rw [hstep]
          apply hk (.objPtr resId) st2 ((env.bind tmp (.objPtr hid)).bind resVar (.objPtr resId))
          · simp
          · intro x hlt hne
            have h1 : (x == resVar) = false := beq_false_of_ne hne
            have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
            simp [VarEnv.bind, h1, h2]
          · exact ⟨hworld2, ioWorldTokenVal, hrepRes, rfl⟩
          · exact heapExtends_trans hext1 hext2
          · exact hb2
        | stderr =>
          obtain ⟨hid, st1, hgetH, hrepH, hworld1, hext1, hb1⟩ := rtGetStderr_sound hb
          obtain ⟨resId, st2, hput, hrepRes, hworld2, hext2, hb2⟩ :=
            rtIOPrimHandlePutStr_stderr_sound hb1 hrepH (readStr_mono hext1 hstr) (by rw [hworld1, hw])
          have hstep :
              evalCodeRt ioRuntimeTableFull fuel env st
                (lowerIOActionInto resVar tmp ren (.putStr .stderr strVar) k) =
              evalCodeRt ioRuntimeTableFull fuel
                ((env.bind tmp (.objPtr hid)).bind resVar (.objPtr resId)) st2 k := by
            simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList,
              ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hgetH, hstrNeTmp, hvx, hput]
          rw [hstep]
          apply hk (.objPtr resId) st2 ((env.bind tmp (.objPtr hid)).bind resVar (.objPtr resId))
          · simp
          · intro x hlt hne
            have h1 : (x == resVar) = false := beq_false_of_ne hne
            have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
            simp [VarEnv.bind, h1, h2]
          · exact ⟨hworld2, ioWorldTokenVal, hrepRes, rfl⟩
          · exact heapExtends_trans hext1 hext2
          · exact hb2
      | _ => cases heval
  | getLine =>
    cases heval
    obtain ⟨hid, st1, hgetH, hrepH, hworld1, hext1, hb1⟩ := rtGetStdin_sound hb
    obtain ⟨resId, strId, st2, hgetL, hrepRes, hstr2, hworld2, hext2, hb2⟩ :=
      rtIOPrimHandleGetLine_stdin_sound hb1 hrepH (by rw [hworld1, hw])
    have hstep :
        evalCodeRt ioRuntimeTableFull fuel env st
          (lowerIOActionInto resVar tmp ren .getLine k) =
        evalCodeRt ioRuntimeTableFull fuel
          ((env.bind tmp (.objPtr hid)).bind resVar (.objPtr resId)) st2 k := by
      simp [lowerIOActionInto, evalCodeRt, evalExprRt, evalVarList,
        ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hgetH, hgetL]
    rw [hstep]
    apply hk (.objPtr resId) st2 ((env.bind tmp (.objPtr hid)).bind resVar (.objPtr resId))
    · simp
    · intro x hlt hne
      have h1 : (x == resVar) = false := beq_false_of_ne hne
      have h2 : (x == tmp) = false := beq_false_of_ne (by omega)
      simp [VarEnv.bind, h1, h2]
    · exact ⟨hworld2, .objPtr strId, hrepRes, ⟨strId, rfl, hstr2⟩⟩
    · exact heapExtends_trans hext1 hext2
    · exact hb2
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
      apply ih1 (by omega) hb hw href1 h1
      intro vR1 st1 env1 hR1 henv1 hrefR1 hext1 hb1
      cases res1 with
      | ok sv1 w1 =>
        obtain ⟨hw1, vPayload, hrepOk, hrefPayload⟩ := hrefR1
        have hisOk := rtIOResultIsOk_of_ok hrepOk
        have hgetVal := rtIOResultGetValue_of_ok hrepOk
        have hR1_ne : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsOk.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultGetValue.sym [tmp] .objPtr true)
                    (lowerIOActionInto resVar (tmp + 3) (ren.update dst (tmp + 2)) act2 k))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) vPayload) st1
              (lowerIOActionInto resVar (tmp + 3) (ren.update dst (tmp + 2)) act2 k) := by
          simp [evalCodeRt, evalExprRt, evalVarList, hR1, hR1_ne, ioRuntimeTableFull_sym,
            IORtSym.entry, IORtSym.sem, hisOk, hgetVal]
        rw [hstep]
        have href2 : EnvRefinesIOSrcRen resVar (tmp + 3) (ren.update dst (tmp + 2)) st1
            (senv.bind dst sv1) ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) vPayload) := by
          intro x sv hx
          simp only [IOSrcEnv.bind, IOVarRename.update] at hx ⊢
          by_cases hxd : (x == dst) = true
          · simp only [hxd, ↓reduceIte] at hx ⊢
            cases hx
            exact ⟨by show tmp + 2 < tmp + 3; omega,
                   by show tmp + 2 ≠ resVar; omega, vPayload, by simp, hrefPayload⟩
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
              valRefinesIOSrc_mono hext1 hrv⟩
        apply ih2 (by omega) hb1 hw1 href2 heval
        intro vRes2 st2 env2 hRes2 henv2 hrefRes2 hext2 hb2
        apply hk vRes2 st2 env2 hRes2 _ hrefRes2 (heapExtends_trans hext1 hext2) hb2
        intro x hlt hne
        have hx2 := henv2 x (by omega) hne
        have hx1 := henv1 x (by omega) (by omega)
        have hne2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
        have hne1 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
        rw [hx2]
        simp [VarEnv.bind, hne2, hne1, hx1]
      | error msg w1 =>
        cases heval
        obtain ⟨hw1, vErr, hrepErr, hrefErr⟩ := hrefR1
        have hisOk := rtIOResultIsOk_of_error hrepErr
        have hR1_ne : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsOk.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultGetValue.sym [tmp] .objPtr true)
                    (lowerIOActionInto resVar (tmp + 3) (ren.update dst (tmp + 2)) act2 k))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool false)).bind resVar vR1) st1 k := by
          simp [evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList, hR1, hR1_ne,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hisOk]
        rw [hstep]
        apply hk vR1 st1 ((env1.bind (tmp + 1) (.bool false)).bind resVar vR1)
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2, henv1 x (by omega) (by omega)]
        · exact ⟨hw1, vErr, hrepErr, hrefErr⟩
        · exact hext1
        · exact hb1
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
      apply ih1 (by omega) hb hw href1 h1
      intro vR1 st1 env1 hR1 henv1 hrefR1 hext1 hb1
      cases res1 with
      | ok sv1 w1 =>
        cases heval
        obtain ⟨hw1, vPayload, hrepOk, hrefPayload⟩ := hrefR1
        have hisErr := rtIOResultIsError_of_ok hrepOk
        have hR1_ne : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsError.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultGetError.sym [tmp] .objPtr true)
                    (lowerIOActionInto resVar (tmp + 3) (ren.update errVar (tmp + 2)) handler k))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool false)).bind resVar vR1) st1 k := by
          simp [evalCodeRt, evalExprRt, evalExpr, evalScalarExpr, evalVarList, hR1, hR1_ne,
            ioRuntimeTableFull_sym, IORtSym.entry, IORtSym.sem, hisErr]
        rw [hstep]
        apply hk vR1 st1 ((env1.bind (tmp + 1) (.bool false)).bind resVar vR1)
        · simp
        · intro x hlt hne
          have h1 : (x == resVar) = false := beq_false_of_ne hne
          have h2 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
          simp [VarEnv.bind, h1, h2, henv1 x (by omega) (by omega)]
        · exact ⟨hw1, vPayload, hrepOk, hrefPayload⟩
        · exact hext1
        · exact hb1
      | error msg w1 =>
        obtain ⟨hw1, vErr, hrepErr, hrefErr⟩ := hrefR1
        have hisErr := rtIOResultIsError_of_error hrepErr
        have hgetErr := rtIOResultGetError_of_error hrepErr
        have hR1_ne : (tmp == tmp + 1) = false := beq_false_of_ne (by omega)
        have hstep :
            evalCodeRt ioRuntimeTableFull fuel env1 st1
              (.letBind (tmp + 1) .i1 (.call IORtSym.ioResultIsError.sym [tmp] .i1 true)
                (.ite (tmp + 1)
                  (.letBind (tmp + 2) .objPtr (.call IORtSym.ioResultGetError.sym [tmp] .objPtr true)
                    (lowerIOActionInto resVar (tmp + 3) (ren.update errVar (tmp + 2)) handler k))
                  (.letBind resVar .objPtr (.scalar (.var tmp)) k))) =
            evalCodeRt ioRuntimeTableFull fuel
              ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) vErr) st1
              (lowerIOActionInto resVar (tmp + 3) (ren.update errVar (tmp + 2)) handler k) := by
          simp [evalCodeRt, evalExprRt, evalVarList, hR1, hR1_ne, ioRuntimeTableFull_sym,
            IORtSym.entry, IORtSym.sem, hisErr, hgetErr]
        rw [hstep]
        have href2 : EnvRefinesIOSrcRen resVar (tmp + 3) (ren.update errVar (tmp + 2)) st1
            (senv.bind errVar (.ioErr msg)) ((env1.bind (tmp + 1) (.bool true)).bind (tmp + 2) vErr) := by
          intro x sv hx
          simp only [IOSrcEnv.bind, IOVarRename.update] at hx ⊢
          by_cases hxe : (x == errVar) = true
          · simp only [hxe, ↓reduceIte] at hx ⊢
            cases hx
            exact ⟨by show tmp + 2 < tmp + 3; omega,
                   by show tmp + 2 ≠ resVar; omega, vErr, by simp, hrefErr⟩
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
              valRefinesIOSrc_mono hext1 hrv⟩
        apply ih2 (by omega) hb1 hw1 href2 heval
        intro vRes2 st2 env2 hRes2 henv2 hrefRes2 hext2 hb2
        apply hk vRes2 st2 env2 hRes2 _ hrefRes2 (heapExtends_trans hext1 hext2) hb2
        intro x hlt hne
        have hx2 := henv2 x (by omega) hne
        have hx1 := henv1 x (by omega) (by omega)
        have hne2 : (x == tmp + 2) = false := beq_false_of_ne (by omega)
        have hne1 : (x == tmp + 1) = false := beq_false_of_ne (by omega)
        rw [hx2]
        simp [VarEnv.bind, hne2, hne1, hx1]
  | ite condVar t e iht ihe =>
    simp only [evalIOAction] at heval
    cases hc : senv condVar with
    | none => rw [hc] at heval; cases heval
    | some sc =>
      rw [hc] at heval
      cases sc with
      | bool b =>
        obtain ⟨_, _, vc, hvc, hrc⟩ := href condVar (.bool b) hc
        have hvcEq : vc = .bool b := hrc
        subst hvcEq
        cases b with
        | true =>
          simp only [lowerIOActionInto, evalCodeRt, hvc]
          exact iht hresLt hb hw href heval hk
        | false =>
          simp only [lowerIOActionInto, evalCodeRt, hvc]
          exact ihe hresLt hb hw href heval hk
      | _ => cases heval

/-- Main H3.3 Step 2 soundness theorem: world-token-erasing `lowerIOAction` refines
    `EStateM IO.Error IO.RealWorld` operational semantics (`evalIOAction`) over
    `ioRuntimeTableFull`, preserving both `EST.Out` layout and exact linear `IOWorld` traces. -/
theorem lowerIOAction_sound :
    IOLoweringSoundSpec ioRuntimeTableFull lowerIOAction := by
  intro fuel (bound : Nat) senv env st w act res hb hw href heval
  have hrefRen : EnvRefinesIOSrcRen bound (bound + 1) id st senv env := by
    intro (x : Nat) sv hx
    obtain ⟨hlt, v, hv, hrv⟩ := href x sv hx
    have hltN : x < bound := hlt
    exact ⟨by show x < bound + 1; omega, by show x ≠ bound; omega, v, hv, hrv⟩
  unfold lowerIOAction
  exact lowerIOActionInto_sound (P := fun v st' =>
      ValRefinesIOResult st' res v ∧ HeapExtends st st' ∧ HeapIdsBounded st')
    (by omega) hb hw hrefRen heval
    (fun vRes st1 env1 hRes _ hrefRes hext1 hb1 =>
      ⟨vRes, st1, by simp [evalCodeRt, hRes], hrefRes, hext1, hb1⟩)

/-- IO `bind` sequencing corollary: lowering `putStr ch s1 >>= fun _ => putStr ch s2` preserves
    exact output channel and trace order (`w.stdout ++ [s1, s2]` and
    `w.trace ++ [.putStr .stdout s1, .putStr .stdout s2]`). -/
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
  obtain ⟨v, st', hrun, href, _, _⟩ :=
    lowerIOAction_sound fuel 4 IOSrcEnv.empty VarEnv.empty (heapWithIOWorld w) w act _
      (writeIOWorld_preserves_bounded heapIdsBounded_empty w)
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
  obtain ⟨v, st', hrun, ⟨hw1, errVal, hrepErr, hrepMsg⟩, _, _⟩ :=
    lowerIOAction_sound fuel bound IOSrcEnv.empty VarEnv.empty (heapWithIOWorld w) w
      (.bind dst act1 act2) (.error msg w1)
      (writeIOWorld_preserves_bounded heapIdsBounded_empty w)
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
  obtain ⟨v, st', hrun, href, _, _⟩ :=
    lowerIOAction_sound fuel bound IOSrcEnv.empty VarEnv.empty (heapWithIOWorld w) w
      (.tryCatch errVar act1 handler) res
      (writeIOWorld_preserves_bounded heapIdsBounded_empty w)
      (readIOWorld_heapWithIOWorld w)
      (envRefinesIOSrc_empty bound _) heval
  exact ⟨v, st', hrun, href⟩

/-! ## 6. Positive Non-Vacuity Witness & 5 Kernel-Refuted Mutants (`*_killed`) -/

/-- Positive non-vacuity witness: `lowerIOAction_sound` is inhabited on a full multi-effect
    program (`markEndInit`, `putStr .stdout`, `getLine`, `throwUser`, unreachable post-throw
    `putStr`, `tryCatch` + `errMessage` + `putStr .stderr`, returning `42`) with exact world
    and trace equality. -/
theorem ioLowering_posWitness :
    ∃ v st',
      evalIOAction IOSrcEnv.empty witnessIOSeedWorld witnessIOFullAction =
        .ok (.ok (.u64 42) witnessIOExpectedWorld) ∧
      evalCodeRt ioRuntimeTableFull 16 VarEnv.empty (heapWithIOWorld witnessIOSeedWorld)
        (lowerIOAction 16 witnessIOFullAction) = .ok (v, st') ∧
      ValRepresentsIOResultOk st' v (.u64 42) ∧
      readIOWorld st' = .ok witnessIOExpectedWorld := by
  have heval : evalIOAction IOSrcEnv.empty witnessIOSeedWorld witnessIOFullAction =
      .ok (.ok (.u64 42) witnessIOExpectedWorld) := rfl
  obtain ⟨v, st', hrun, ⟨hw, payload, hrepOk, hpayload⟩, _, _⟩ :=
    lowerIOAction_sound 16 16 IOSrcEnv.empty VarEnv.empty (heapWithIOWorld witnessIOSeedWorld)
      witnessIOSeedWorld witnessIOFullAction (.ok (.u64 42) witnessIOExpectedWorld)
      (writeIOWorld_preserves_bounded heapIdsBounded_empty witnessIOSeedWorld)
      (readIOWorld_heapWithIOWorld witnessIOSeedWorld)
      (envRefinesIOSrc_empty 16 _) heval
  have hp : payload = .u64 42 := hpayload
  subst hp
  exact ⟨v, st', heval, hrun, hrepOk, hw⟩

/-- Mutant 1 (ok/error tag swap) is kernel-refuted: `pure 42` allocates tag `1` (`error`)
    instead of tag `0` (`ok`), violating `ValRepresentsIOResultOk`. -/
theorem mutantSwapOkErrorTag_killed :
    ¬ IOLoweringSoundSpec mutantTableSwapOkErrorTag lowerIOAction := by
  intro hsound
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty witnessPure42Action =
      .ok (.ok (.u64 42) IOWorld.empty) := rfl
  obtain ⟨v, st', hrun, ⟨_, _, ⟨_, objId, o, rfl, hlive, htag, _, _⟩, _⟩, _, _⟩ :=
    hsound 8 4 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessPure42Action (.ok (.u64 42) IOWorld.empty)
      heapIdsBounded_empty readIOWorld_empty (envRefinesIOSrc_empty 4 HeapState.empty) heval
  have hmut :
      evalCodeRt mutantTableSwapOkErrorTag 8 VarEnv.empty HeapState.empty
        (lowerIOAction 4 witnessPure42Action) =
      .ok (.objPtr 1, (HeapState.empty.allocHeapCtor ioResultErrorTag [.u64 42] []).2) := rfl
  rw [hmut] at hrun
  cases hrun
  have hlive1 :
      (HeapState.empty.allocHeapCtor ioResultErrorTag [.u64 42] []).2.liveHeapObj 1 =
        .ok ⟨1, ioResultErrorTag, [.u64 42], []⟩ := rfl
  rw [hlive1] at hlive
  cases hlive
  cases htag

/-- Mutant 2a (dropped IO effect in `put_str`) is kernel-refuted: `stdout` remains `[]`
    instead of `["hello"]`, violating world/trace refinement. -/
theorem mutantDropPutStrEffect_killed :
    ¬ IOLoweringSoundSpec mutantTableDropPutStrEffect lowerIOAction := by
  intro hsound
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty witnessPutHelloAction =
      .ok (.ok .unit (IOWorld.empty.appendOut .stdout "hello")) := rfl
  obtain ⟨v, st', hrun, ⟨hw, _⟩, _, _⟩ :=
    hsound 8 4 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessPutHelloAction (.ok .unit (IOWorld.empty.appendOut .stdout "hello"))
      heapIdsBounded_empty readIOWorld_empty (envRefinesIOSrc_empty 4 HeapState.empty) heval
  have hmut :
      (match evalCodeRt mutantTableDropPutStrEffect 8 VarEnv.empty HeapState.empty
          (lowerIOAction 4 witnessPutHelloAction) with
       | .ok (_, s) => readIOWorld s
       | .error e => .error e) = .ok IOWorld.empty := rfl
  rw [hrun] at hmut
  dsimp only at hmut
  rw [hw] at hmut
  cases hmut

/-- Mutant 2b (swapped IO effect ordering in `bind`) is kernel-refuted: `stdout` is
    `["B", "A"]` instead of `["A", "B"]`, violating ordered trace refinement. -/
theorem mutantSwapBindEffectOrder_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerSwapBindOrder := by
  intro hsound
  let wExpected := (IOWorld.empty.appendOut .stdout "A").appendOut .stdout "B"
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty witnessSeqPutStrAction =
      .ok (.ok .unit wExpected) := rfl
  obtain ⟨v, st', hrun, ⟨hw, _⟩, _, _⟩ :=
    hsound 8 4 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessSeqPutStrAction (.ok .unit wExpected)
      heapIdsBounded_empty readIOWorld_empty (envRefinesIOSrc_empty 4 HeapState.empty) heval
  have hmut :
      (match evalCodeRt ioRuntimeTableFull 8 VarEnv.empty HeapState.empty
          (mutantLowerSwapBindOrder 4 witnessSeqPutStrAction) with
       | .ok (_, s) => readIOWorld s
       | .error e => .error e) =
      .ok ((IOWorld.empty.appendOut .stdout "B").appendOut .stdout "A") := rfl
  rw [hrun] at hmut
  dsimp only at hmut
  rw [hw] at hmut
  have hneq : wExpected ≠ (IOWorld.empty.appendOut .stdout "B").appendOut .stdout "A" := by decide
  exact hneq (Except.ok.inj hmut)

/-- Mutant 3 (un-erased world token arity mismatch) is kernel-refuted at the ABI level:
    emits a 3-argument call to `lean_io_prim_handle_put_str`, violating `externCallsIOAbiConformant`. -/
theorem mutantUnerasedWorldToken_abi_killed :
    ¬ externCallsIOAbiConformant (mutantLowerUnerasedWorldToken 4 witnessPutHelloAction) := by
  intro hconf
  simp only [mutantLowerUnerasedWorldToken, mutantLowerIOActionIntoUnerasedWorld,
    lowerIOActionInto, witnessPutHelloAction, externCallsIOAbiConformant, List.length_cons,
    List.length_nil] at hconf
  obtain ⟨_, _, _, ⟨_, _, _, hbad, _⟩, _⟩ := hconf
  rcases hbad with ⟨r, hrsym, hlen⟩ | ⟨s, hsym, hlen⟩
  · have hEq : r = .ioPrimHandlePutStr := ioRtSym_sym_injective hrsym
    rw [hEq] at hlen
    simp [IORtSym.sig] at hlen
  · omega

/-- Mutant 3 (un-erased world token arity mismatch) is kernel-refuted semantically:
    runtime traps with `.typeError` on the 3-operand call to 2-operand `lean_io_prim_handle_put_str`. -/
theorem mutantUnerasedWorldToken_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerUnerasedWorldToken := by
  intro hsound
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty witnessPutHelloAction =
      .ok (.ok .unit (IOWorld.empty.appendOut .stdout "hello")) := rfl
  obtain ⟨v, st', hrun, _, _, _⟩ :=
    hsound 8 4 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessPutHelloAction (.ok .unit (IOWorld.empty.appendOut .stdout "hello"))
      heapIdsBounded_empty readIOWorld_empty (envRefinesIOSrc_empty 4 HeapState.empty) heval
  have hmut :
      evalCodeRt ioRuntimeTableFull 8 VarEnv.empty HeapState.empty
        (mutantLowerUnerasedWorldToken 4 witnessPutHelloAction) =
      .error (.typeError "lean_io_prim_handle_put_str expects 2 arguments (handle, string)") := rfl
  rw [hmut] at hrun
  cases hrun

/-- Mutant 4 (`tryCatch` drops error payload) is kernel-refuted: replacing
    `lean_io_result_get_error` with `lean_io_mk_world` causes `errMessage` to trap with `.typeError`. -/
theorem mutantCatchDropsError_killed :
    ¬ IOLoweringSoundSpec ioRuntimeTableFull mutantLowerCatchDropsError := by
  intro hsound
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty witnessCatchMsgAction =
      .ok (.ok .unit (IOWorld.empty.appendOut .stderr "boom")) := rfl
  obtain ⟨v, st', hrun, _, _, _⟩ :=
    hsound 8 4 IOSrcEnv.empty VarEnv.empty HeapState.empty IOWorld.empty
      witnessCatchMsgAction (.ok .unit (IOWorld.empty.appendOut .stderr "boom"))
      heapIdsBounded_empty readIOWorld_empty (envRefinesIOSrc_empty 4 HeapState.empty) heval
  have hmut :
      evalCodeRt ioRuntimeTableFull 8 VarEnv.empty HeapState.empty
        (mutantLowerCatchDropsError 4 witnessCatchMsgAction) =
      .error (.typeError "ctorGet expects heap constructor or constructor tuple") := rfl
  rw [hmut] at hrun
  cases hrun

end LeanNative.Proofs.H3.IO
