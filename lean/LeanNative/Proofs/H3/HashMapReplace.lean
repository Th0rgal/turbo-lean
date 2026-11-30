import LeanNative.Proofs.H3.HashMapInsert

/-!
# H3.2-A2 slice 4: key-present `insert` (`replace`) refines `Std` (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

The key-present branch of the lowered `insertCode` (`replaceCode`: `lean_is_exclusive(buckets)`,
the in-place `hm_ac_set` walk, `Raw.mk szv buckets`, `lean_dec` of the replaced value) computes
`Raw₀.insert m k b` when `m.contains k` (`replace_refines`).

**Premises.** The bucket array has count `1` **and every represented chain cell of every bucket**
(not only the cells the walk visits) has count `1`, with no cell shared within or across chains
(`ExclRep`). This is stronger than what the code checks (it tests only the array and the visited
cells) and stronger than the key-absent `insert_refines`, which needs only an exclusive array.

**What is proved, and on which heap (`ReplacePre`).** The run returns
`relOut st₂ (ev bold) _` with `bold = Raw₀.Const.get? m k`, i.e. *exactly* the semantics'
`lean_dec (ev bold)` applied to a heap `st₂` taken **before** that release, and `st₂` satisfies
`ReplacePre`: the `Std` size is unchanged, the fresh map cell (count `1`) holds `lean_box` of it
and the same array, which represents `(m.insert k b).1.buckets` with all cells still exclusive;
the new value is moved into the cell (no `lean_inc`); every pre-existing count is unchanged and
every object outside the buckets' cells is kept. **All map / RC framing is pre-release only.**

**No unconditional final-heap claim.** For a generic owned `β` the final heap is not stated: a
unique old value is freed *recursively* (`decRefValsFuel`, children whose count reaches `0` are
freed too), and nothing here relates the old value's sub-graph to the map or to the new value.
In particular a **self-replacement** `insert k v` where `v` is the very object already stored,
passed without a second owned reference (count `1`), lets that release free the payload the map
now stores. That is a *missing premise* (an under-owned caller: a valid caller that passes `v`
owned while the map also owns it holds count `≥ 2`), not a bug for valid callers; the `#guard`s
"Self-replacement" in `Tests/H3HashMapTests.lean` show both sides. Final-state theorems:
* `replace_refines_scalar`: non-owning (unboxed) values — the release is the identity and the
  final heap *is* the `ReplacePre` heap;
* `replace_refines_sharedOld`: the old value is a heap object of count `> 1` (this covers the valid
  self-replacement) — the release only lowers that one count.
The "Recursive release" `#guard` witnesses a unique old value with an owning sub-graph (evaluator
example only, not a theorem and not a G2 result).

On this key-present path a shared bucket array (`replace_sharedArray_failClosed`) or a shared
cell fails closed (`unreachable`): at the head (`acSet_shared_head`) or after any exclusive prefix
of non-matching cells (`acSet_shared_suffix_failClosed`; an exclusive miss only reads,
`acSet_excl_miss`). The copying path is not lowered *for replace*; the key-absent insert path does
copy a shared array (see `HashMapInsert.lean`). Keys are `UInt64` (`uint64_key_contract`), values
an arbitrary `β` via `ev`.
-/

namespace LeanNative.Proofs.H3.HashMapReplace

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.HashMapSoundness LeanNative.Proofs.H3.HashMapLookup
open LeanNative.Proofs.H3.HashMapInsert LeanNative.Proofs.H3.ArraySoundness
open Std.DHashMap.Internal

/-! ### Cell-tracking chain representation -/

/-- `ListRep` together with the list `cs` of the chain's cell ids, in order. -/
def ChainRep {β : Type} (ev : β → Val) (st : HeapState) :
    AssocList UInt64 (fun _ => β) → Val → List Nat → Prop
  | .nil, v, cs => v = .tuple [.u64 0] ∧ cs = []
  | .cons k b t, v, cs => ∃ p o tv cs', v = .objPtr p ∧ st.liveHeapObj p = .ok o ∧ o.tag = 1 ∧
      o.objFields = [.u64 k, ev b, tv] ∧ cs = p :: cs' ∧ ChainRep ev st t tv cs'

theorem ChainRep.toListRep {β : Type} {ev : β → Val} {st : HeapState} :
    ∀ {l : AssocList UInt64 (fun _ => β)} {v : Val} {cs : List Nat}, ChainRep ev st l v cs →
      ListRep ev st l v
  | .nil, _, _, h => h.1
  | .cons .., _, _, ⟨p, o, tv, _, hv, ho, ht, hf, _, hr⟩ => ⟨p, o, tv, hv, ho, ht, hf, hr.toListRep⟩

/-- A chain survives any heap step that keeps each of its cells. -/
theorem ChainRep.mono {β : Type} {ev : β → Val} {st st' : HeapState} :
    ∀ {l : AssocList UInt64 (fun _ => β)} {v : Val} {cs : List Nat},
      (∀ p ∈ cs, st'.liveHeapObj p = st.liveHeapObj p) → ChainRep ev st l v cs → ChainRep ev st' l v cs
  | .nil, _, _, _, h => h
  | .cons .., _, _, hp, ⟨p, o, tv, cs', hv, ho, ht, hf, hcs, hr⟩ => by
    subst hcs
    refine ⟨p, o, tv, cs', hv, by rw [hp p (List.mem_cons_self ..)]; exact ho, ht, hf, rfl, ?_⟩
    exact hr.mono fun q hq => hp q (List.mem_cons_of_mem _ hq)

theorem ChainRep.live {β : Type} {ev : β → Val} {st : HeapState} :
    ∀ {l : AssocList UInt64 (fun _ => β)} {v : Val} {cs : List Nat}, ChainRep ev st l v cs →
      ∀ p ∈ cs, ∃ o, st.liveHeapObj p = .ok o ∧ o.tag = 1
  | .nil, _, _, h, p, hp => by rw [h.2] at hp; cases hp
  | .cons .., _, _, ⟨q, o, _, cs', _, ho, ht, _, hcs, hr⟩, p, hp => by
    subst hcs
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨o, ho, ht⟩
    · exact hr.live p hp

/-! ### Heap step: in-place object-field write of an exclusive cell -/

/-- The heap after `lean_ctor_set` replaced the object at `p` by `o'`. -/
def putObj (st : HeapState) (p : Nat) (o' : HeapObj) : HeapState :=
  { st with heapObjs := st.heapObjs.map fun o => if o.id == p then o' else o }

theorem putObj_rc (st : HeapState) (p : Nat) (o' : HeapObj) (x : Nat) :
    (putObj st p o').getObjRefCount x = st.getObjRefCount x := rfl

theorem putObj_nextId (st : HeapState) (p : Nat) (o' : HeapObj) :
    (putObj st p o').nextId = st.nextId := rfl

theorem putObj_find_ne (st : HeapState) {p x : Nat} (o' : HeapObj) (ho' : o'.id = p) (hx : x ≠ p) :
    (putObj st p o').findHeapObj x = st.findHeapObj x := by
  show (st.heapObjs.map _).find? (fun o : HeapObj => o.id == x) = _
  rw [LeanNative.Proofs.H3.StringSoundness.find_map_id _ _
    (fun (o : HeapObj) => by by_cases h : o.id = p <;> simp [h, ho'])]
  show _ = st.heapObjs.find? (fun o : HeapObj => o.id == x)
  cases hq : st.heapObjs.find? (fun o : HeapObj => o.id == x) with
  | none => rfl
  | some o =>
    have : o.id = x := by simpa using List.find?_some hq
    simp [this]; intro h; exact absurd h hx

theorem putObj_find_self (st : HeapState) {p : Nat} {o o' : HeapObj} (hf : st.findHeapObj p = some o)
    (ho' : o'.id = p) : (putObj st p o').findHeapObj p = some o' := by
  show (st.heapObjs.map _).find? (fun o : HeapObj => o.id == p) = _
  rw [LeanNative.Proofs.H3.StringSoundness.find_map_id _ _
    (fun (o : HeapObj) => by by_cases h : o.id = p <;> simp [h, ho'])]
  have hf' : st.heapObjs.find? (fun o : HeapObj => o.id == p) = some o := hf
  have : o.id = p := by simpa using List.find?_some hf'
  rw [hf']; simp [this]

theorem putObj_live_ne (st : HeapState) {p x : Nat} (o' : HeapObj) (ho' : o'.id = p) (hx : x ≠ p) :
    (putObj st p o').liveHeapObj x = st.liveHeapObj x := by
  simp only [HeapState.liveHeapObj, putObj_rc, putObj_find_ne st o' ho' hx]

theorem putObj_live_self (st : HeapState) {p : Nat} {o o' : HeapObj} (ho : st.liveHeapObj p = .ok o)
    (ho' : o'.id = p) : (putObj st p o').liveHeapObj p = .ok o' := by
  obtain ⟨hrc, hf⟩ := liveHeapObj_inv ho
  simp only [HeapState.liveHeapObj, putObj_rc, putObj_find_self st hf ho']
  simp [hrc]

theorem putObj_readArr_ne (st : HeapState) {p a : Nat} (o' : HeapObj) (ho' : o'.id = p) (ha : a ≠ p) :
    (putObj st p o').readArr a = st.readArr a := by
  simp only [HeapState.readArr, putObj_rc, putObj_find_ne st o' ho' ha]

theorem live_id {st : HeapState} {p : Nat} {o : HeapObj} (ho : st.liveHeapObj p = .ok o) : o.id = p := by
  have hf := (liveHeapObj_inv ho).2
  simpa [HeapState.findHeapObj] using List.find?_some hf

/-! ### Step lemmas -/

theorem evalExpr_isExcl {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId} {p : Nat}
    (hx : env x = some (.objPtr p)) (h1 : st.getObjRefCount p = 1) :
    evalExpr env st (.isExclusive x) funcs = .ok (.bool true, st) := by
  simp [evalExpr, hx, h1]

theorem evalExpr_isExcl_shared {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {p : Nat} (hx : env x = some (.objPtr p)) (h2 : 1 < st.getObjRefCount p) :
    evalExpr env st (.isExclusive x) funcs = .ok (.bool false, st) := by
  have hne0 : st.getObjRefCount p ≠ 0 := by omega
  have hne1 : (st.getObjRefCount p == 1) = false := beq_false_of_ne (by omega)
  simp [evalExpr, hx, hne0, hne1]

theorem evalExpr_ctorSet {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x y z : VarId}
    {p : Nat} {o : HeapObj} {w : Val} (hx : env x = some (.objPtr p)) (hy : env y = some (.u64 1))
    (hz : env z = some w) (ho : st.liveHeapObj p = .ok o) (h1 : st.getObjRefCount p = 1)
    (hwf : w.wfField = true) (hlen : 1 < o.objFields.length) :
    evalExpr env st (.call "lean_native_ctor_set" [x, y, z] .i64) funcs =
      .ok (.unit, putObj st p { o with objFields := o.objFields.set 1 w }) := by
  simp only [evalExpr, evalVarList, hx, hy, hz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [HeapState.writeHeapObjFieldExclusive, HeapState.mutateHeapObjExclusive, ho, h1, hwf, hlen,
    bind, Except.bind, pure, Except.pure, Except.map, putObj]

theorem evalExpr_call3 {env : VarEnv} {st : HeapState} {funcs : FuncTable} {f : String}
    {x y z : VarId} {a b c : Val} {ty : LNIRType} {F : FnSem} (hx : env x = some a)
    (hy : env y = some b) (hz : env z = some c) (hnb : f ∉ builtinCallNames) (hf : funcs f = some F) :
    evalExpr env st (.call f [x, y, z] ty) funcs = F [a, b, c] st := by
  simp only [builtinCallNames, List.mem_cons, not_or] at hnb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hnb
  simp [evalExpr, evalVarList, hx, hy, hz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hf]

theorem T_set (fuel d : Nat) :
    T fuel (d + 1) acSetName = some (evalDeclWith fuel (T fuel d) acSetDecl) := by
  simp [T, recFuncTable, moduleFuncTableWith, hmDecls, acSetDecl, acContainsDecl, acGetDecl,
    acContainsName, acGetName, acSetName]

theorem evalCode_ret {fuel : Nat} {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {v : Val} (h : env x = some v) : evalCode fuel env st (.ret x) funcs = .ok (v, st) := by
  simp [evalCode, h]

/-! ### The in-place `AssocList.replace` walk -/

theorem replace_length {β : Type} (k : UInt64) (b : β) :
    ∀ l : AssocList UInt64 (fun _ => β), (l.replace k b).length = l.length
  | .nil => rfl
  | .cons k' _ t => by
    cases h : k' == k
    · simp only [AssocList.replace, h, Bool.cond_false, AssocList.length_eq, AssocList.toList_cons,
        List.length_cons]
      have := replace_length k b t; simp only [AssocList.length_eq] at this; omega
    · simp [AssocList.replace, h, AssocList.length_eq]

/-- `hm_ac_set` environment after reading the head key `k'` of cell `p` (vars `3`..`7`). -/
abbrev acEnv (p : Nat) (k : UInt64) (w : Val) (k' : UInt64) : VarEnv :=
  (((((((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)).bind vv w).bind 3
    (.u64 (1 : Nat).toUInt64)).bind 4 (.bool false)).bind 5 (.bool true)).bind 6 (.u64 k')).bind 7
    (.bool (k' == k))

/-- Shared prefix of every exclusive `hm_ac_set` step: tag check, `isExclusive`, read the key. -/
theorem acSet_enter {fuel d : Nat} {st : HeapState} {k k' : UInt64} {w vb tv : Val} {p : Nat}
    {o : HeapObj} (ho : st.liveHeapObj p = .ok o) (htag : o.tag = 1)
    (hf : o.objFields = [.u64 k', vb, tv]) (h1 : st.getObjRefCount p = 1)
    {R : Except UBError (Val × HeapState)}
    (hR : evalCode fuel (acEnv p k w k') st
      (.ite 7 (.letBind 8 .taggedPtr (.ctorGetObj lv 1) <|
          .letBind 9 .i64 (.scalar (.constU64 1)) <|
          .letBind 10 .i64 (.call "lean_native_ctor_set" [lv, 9, vv] .i64) (.ret 8))
        (.letBind 11 .taggedPtr (.ctorGetObj lv 2) <|
          .letBind 12 .taggedPtr (.call acSetName [11, kv, vv] .taggedPtr) (.ret 12)))
      (T fuel (d + 1)) = R) :
    evalDeclWith fuel (T fuel (d + 1)) acSetDecl [.objPtr p, .u64 k, w] st = R := by
  show evalCode fuel (((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)).bind vv w) st acSetBody _ = _
  rw [acSetBody, evalCode_letBind_ok (evalExpr_ctorTag_obj rfl ho)]
  rw [evalCode_letBind_ok (evalExpr_eqConst (VarEnv.bind_self _ _ _)),
    evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [htag]
  rw [show ((1 : Nat).toUInt64 == 0) = false from rfl]; simp only [Bool.false_eq_true, ite_false]
  rw [evalCode_letBind_ok (evalExpr_isExcl rfl h1), evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [ite_true]
  rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := .u64 k') rfl ho (by simp [hf])),
    evalCode_letBind_ok (evalExpr_eqVars (VarEnv.bind_self _ _ _) rfl)]
  exact hR

/-- A miss on an exclusive cell performs no write: `hm_ac_set` only reads the key and the tail
and returns exactly the recursive call's result (`ctor_set` is on the hit branch only). -/
theorem acSet_excl_miss (fuel d : Nat) (st : HeapState) (k k' : UInt64) (w vb tv : Val) {p : Nat}
    {o : HeapObj} (ho : st.liveHeapObj p = .ok o) (htag : o.tag = 1)
    (hf : o.objFields = [.u64 k', vb, tv]) (h1 : st.getObjRefCount p = 1) (hkk : (k' == k) = false) :
    evalDeclWith fuel (T fuel (d + 1)) acSetDecl [.objPtr p, .u64 k, w] st =
      evalDeclWith fuel (T fuel d) acSetDecl [tv, .u64 k, w] st := by
  refine acSet_enter ho htag hf h1 ?_
  rw [evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [hkk, Bool.false_eq_true, ite_false]
  rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := tv) rfl ho (by simp [hf])), evalCode_letBind_ret,
    evalExpr_call3 (VarEnv.bind_self _ _ _) rfl rfl (by decide) (T_set fuel d)]

/-- `hm_ac_set` on an exclusive chain holding `k`: returns the old value `get? k` (now owned),
writes `ev b` into the matching cell in place, and the chain then represents `replace k b`. -/
theorem acSet_run {β : Type} (ev : β → Val) (fuel : Nat) (k : UInt64) (b : β)
    (hwf : (ev b).wfField = true) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (cs : List Nat) (d : Nat) (st : HeapState),
      ChainRep ev st l v cs → cs.Nodup → (∀ p ∈ cs, st.getObjRefCount p = 1) →
      l.contains k = true → l.length < d →
      ∃ bold st₁, evalDeclWith fuel (T fuel d) acSetDecl [v, .u64 k, ev b] st = .ok (ev bold, st₁) ∧
        l.get? k = some bold ∧ ChainRep ev st₁ (l.replace k b) v cs ∧ st₁.nextId = st.nextId ∧
        (∀ x, st₁.getObjRefCount x = st.getObjRefCount x) ∧
        (∀ x, x ∉ cs → st₁.findHeapObj x = st.findHeapObj x)
  | .nil, _, _, _, _, _, _, _, hc, _ => by simp [AssocList.contains] at hc
  | .cons k' b' t, v, cs, d, st, hr, hnd, hex, hc, hd => by
    obtain ⟨p, o, tv, cs', rfl, ho, htag, hf, rfl, ht⟩ := hr
    simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hlen : t.length < d := by rw [AssocList.length_eq]; omega
    have hp1 : st.getObjRefCount p = 1 := hex p (List.mem_cons_self ..)
    have hpn : p ∉ cs' := (List.nodup_cons.mp hnd).1
    have hnd' : cs'.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hkk : (k' == k) = true
    · -- hit: the matching cell is rewritten in place
      have hk : k' = k := by simpa using hkk
      subst hk
      let o' : HeapObj := { o with objFields := o.objFields.set 1 (ev b) }
      have ho'id : o'.id = p := (live_id ho : o.id = p)
      refine ⟨b', putObj st p o', acSet_enter ho htag hf hp1 ?_, by simp [AssocList.get?], ?_, rfl,
        putObj_rc st p o', fun x hx => putObj_find_ne st o' ho'id (fun h => hx (h ▸ List.mem_cons_self ..))⟩
      · rw [evalCode_ite_bool (VarEnv.bind_self _ _ _)]
        simp only [hkk, ite_true]
        rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := ev b') rfl ho (by simp [hf]))]
        refine (evalCode_letBind_ok (v := .u64 1) (st' := st) ?_).trans ?_
        · simp [evalExpr, evalScalarExpr]
        refine (evalCode_letBind_ok (v := .unit) (st' := putObj st p o') ?_).trans ?_
        · exact evalExpr_ctorSet rfl rfl rfl ho hp1 hwf (by simp [hf])
        exact evalCode_ret rfl
      · simp only [AssocList.replace, hkk, Bool.cond_true]
        refine ⟨p, o', tv, cs', rfl, putObj_live_self st ho ho'id, htag, by simp [o', hf], rfl, ?_⟩
        exact ht.mono (fun q hq => putObj_live_ne st o' ho'id (fun h => hpn (h ▸ hq)))
    · -- miss: recurse on the tail, the head cell is kept
      simp only [Bool.not_eq_true] at hkk
      have hct : t.contains k = true := by simpa [AssocList.contains, hkk] using hc
      obtain ⟨bold, st₁, hrun, hget, hrep, hn₁, hrc₁, hf₁⟩ :=
        acSet_run ev fuel k b hwf t tv cs' d st ht hnd'
          (fun q hq => hex q (List.mem_cons_of_mem _ hq)) hct hlen
      refine ⟨bold, st₁, by rw [acSet_excl_miss fuel d st k k' _ _ tv ho htag hf hp1 hkk, hrun],
        by simpa [AssocList.get?, hkk] using hget, ?_, hn₁, hrc₁,
        fun x hx => hf₁ x (fun h => hx (List.mem_cons_of_mem _ h))⟩
      simp only [AssocList.replace, hkk, Bool.cond_false]
      have hpl : st₁.liveHeapObj p = st.liveHeapObj p := live_congr (hrc₁ p) (hf₁ p hpn)
      exact ⟨p, o, tv, cs', rfl, by rw [hpl]; exact ho, htag, hf, rfl, hrep⟩

/-! ### Exclusive representation of a whole bucket array -/

/-- Every bucket `bs[i]` is a chain with cell list `css[i]`; all cells are pairwise distinct
(no sharing within or across chains) and have reference count `1`. -/
structure ExclRep {β : Type} (ev : β → Val) (st : HeapState)
    (bs : Array (AssocList UInt64 (fun _ => β))) (es : List Val) (css : List (List Nat)) : Prop where
  clen : css.length = bs.size
  chain : ∀ i (h₁ : i < bs.size) (h₂ : i < es.length) (h₃ : i < css.length),
    ChainRep ev st bs[i] es[i] css[i]
  nodup : css.flatten.Nodup
  excl : ∀ p ∈ css.flatten, st.getObjRefCount p = 1

theorem mem_flatten_of {css : List (List Nat)} {i : Nat} (h : i < css.length) {p : Nat}
    (hp : p ∈ css[i]) : p ∈ css.flatten :=
  List.mem_flatten.mpr ⟨css[i], List.getElem_mem h, hp⟩

theorem disjoint_of_nodup {css : List (List Nat)} (hnd : css.flatten.Nodup) {i j : Nat}
    (hi : i < css.length) (hj : j < css.length) (hij : i ≠ j) {p : Nat} (hp : p ∈ css[i]) :
    p ∉ css[j] := by
  have hpw := (List.pairwise_flatten.mp hnd).2
  rw [List.pairwise_iff_getElem] at hpw
  intro hq
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hpw i j hi hj h p hp p hq rfl
  · exact hpw j i hj hi h p hq p hp rfl

theorem nodup_of_flatten {css : List (List Nat)} (hnd : css.flatten.Nodup) {i : Nat}
    (hi : i < css.length) : (css[i]).Nodup :=
  (List.pairwise_flatten.mp hnd).1 _ (List.getElem_mem hi)

/-- Both representations survive any step that keeps every cell (payload and count) and the
bucket array. -/
theorem reps_transfer {β : Type} {ev : β → Val} {st st' : HeapState} {arch : TargetArch}
    {bs : Array (AssocList UInt64 (fun _ => β))} {a D : Nat} {es : List Val} {css : List (List Nat)}
    (hB : BucketsRep ev st arch bs a D es) (hE : ExclRep ev st bs es css)
    (hcell : ∀ p ∈ css.flatten, st'.liveHeapObj p = st.liveHeapObj p ∧
      st'.getObjRefCount p = st.getObjRefCount p)
    (hrd : st'.readArr a = st.readArr a) :
    BucketsRep ev st' arch bs a D es ∧ ExclRep ev st' bs es css := by
  have hch : ∀ i (h₁ : i < bs.size) (h₂ : i < es.length) (h₃ : i < css.length),
      ChainRep ev st' bs[i] es[i] css[i] := fun i h₁ h₂ h₃ =>
    (hE.chain i h₁ h₂ h₃).mono fun p hp => (hcell p (mem_flatten_of h₃ hp)).1
  refine ⟨⟨by rw [hrd]; exact hB.read, hB.len, fun i h₁ h₂ => ?_, hB.depth, hB.small, hB.usize⟩,
    ⟨hE.clen, hch, hE.nodup, fun p hp => by rw [(hcell p hp).2]; exact hE.excl p hp⟩⟩
  exact (hch i h₁ h₂ (by rw [hE.clen]; exact h₁)).toListRep

/-! ### Release of the replaced value -/

/-- The heap effect of `lean_dec v` (`decRef v 1`). -/
def release (st : HeapState) : Val → Except UBError HeapState
  | .objPtr p => st.decRefObj p 1
  | .sarrayId b => st.decRefBuf b 1
  | _ => .ok st

/-- Result of `lean_dec v; return w` from heap `st`. -/
def relOut (st : HeapState) (v w : Val) : Except UBError (Val × HeapState) :=
  match release st v with
  | .ok s => .ok (w, s)
  | .error e => .error e

theorem evalCodeRt_decRef_ret {rt : RuntimeTable} {fuel : Nat} {env : VarEnv} {st : HeapState}
    {funcs : FuncTable} {x y : VarId} {v w : Val} (hx : env x = some v) (hy : env y = some w) :
    evalCodeRt rt fuel env st (.decRef x 1 (.ret y)) funcs = relOut st v w := by
  rw [evalCodeRt]
  have : st.evalDecRef env x 1 = release st v := by
    cases v <;> simp [HeapState.evalDecRef, hx, release]
  rw [this]; unfold relOut
  cases release st v <;> simp [evalCodeRt, hy]

theorem release_nonOwning {st : HeapState} {v : Val} (h : v.owns = false) : release st v = .ok st := by
  cases v <;> simp_all [release, Val.owns]

/-! ### `Std` side: `Raw₀.insert` on a present key -/

theorem std_insert_present {β : Type} (size : Nat) (bs : Array (AssocList UInt64 (fun _ => β)))
    (hpos : 0 < bs.size) (k : UInt64) (b : β)
    (hc : (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).contains k = true) :
    (Raw₀.insert ⟨⟨size, bs⟩, hpos⟩ k b).1 =
      ⟨size, bs.set (mkIdx bs.size hpos (hash k)).1.toNat
        ((bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).replace k b)
        (mkIdx bs.size hpos (hash k)).2⟩ := by
  simp only [Raw₀.insert, Array.uset, Array.ugetElem_eq_getElem, hc, ite_true, Array.set_set]

/-! ### The lowered key-present branch -/

theorem replace_run {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    {st : HeapState} (hhb : HeapIdsBounded st) {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch bs a D es) (hx : ExclRep ev st bs es css)
    (h1 : st.getObjRefCount a = 1)
    (env : VarEnv) (k : UInt64) (b : β) (hwf : (ev b).wfField = true) (size : Nat)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord size)))
    (cap bump : UInt64)
    (i : Nat) (hi_def : (mkIdx bs.size hpos k).1.toNat = i) (hi : i < bs.size)
    (hc : (bs[i]'hi).contains k = true) :
    ∃ bold st₂, (bs[i]'hi).get? k = some bold ∧
      evalCodeRt (withArrays arch rt) fuel env st (insertWith cap bump) (T fuel (D + 1)) =
        relOut st₂ (ev bold) (.objPtr (st.nextId + 1)) ∧
      st₂.liveHeapObj (st.nextId + 1) =
        .ok ⟨st.nextId + 1, 0, [.u64 (tagSmallWord size), .objPtr a], []⟩ ∧
      BucketsRep ev st₂ arch (bs.set i ((bs[i]'hi).replace k b) hi) a D es ∧
      ExclRep ev st₂ (bs.set i ((bs[i]'hi).replace k b) hi) es css ∧
      st₂.getObjRefCount a = 1 ∧ st₂.getObjRefCount (st.nextId + 1) = 1 ∧
      st₂.nextId = st.nextId + 1 ∧
      (∀ x, x ≤ st.nextId → st₂.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id o, id ∉ css.flatten → st.liveHeapObj id = .ok o → st₂.liveHeapObj id = .ok o) := by
  obtain ⟨⟨c, hrd⟩, hlen, hel, hdep, hs, hU⟩ := hm
  have hpos' : 0 < es.length := hlen ▸ hpos
  have hke : evalScalarExpr env (.var key) = .ok (.u64 k) := by simp [evalScalarExpr, hk]
  rw [insertWith, evalCodeRt_letBind_ok (evalExprRt_scalar_ok hke)]
  obtain ⟨env', hfr, hbk', hrun, -, -⟩ := bucketThen_refines arch rt fuel (T fuel (D + 1))
    (env := env.bind hsh (.u64 k)) (h := k) _ hpos' (hlen ▸ hs) (hlen ▸ hU) hrd
    (by rw [VarEnv.bind_ne _ _ _ _ rfl]; exact hbk) (VarEnv.bind_self _ _ _)
  rw [hrun]
  have hfr' : ∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → x ≠ hsh → env' x = env x := by
    intro x h1 h2 h3 h4 h5
    rw [hfr x h1 h2 h3 h4, VarEnv.bind_ne _ _ _ _ (beq_false_of_ne h5)]
  have hk' : env' key = some (.u64 k) := by rw [hfr' key (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have hv' : env' val = some (ev b) := by rw [hfr' val (by decide) (by decide) (by decide) (by decide) (by decide), hv]
  have hszv' : env' szv = some (.u64 (tagSmallWord size)) := by
    rw [hfr' szv (by decide) (by decide) (by decide) (by decide) (by decide), hsz]
  have hbk'' : env' bkts = some (.objPtr a) := by
    rw [hfr' bkts (by decide) (by decide) (by decide) (by decide) (by decide), hbk]
  have hidx : (mkIdx es.length hpos' k).1.toNat = i := by
    rw [← hi_def]; simp only [mkIdx_toNat hpos' (hlen ▸ hU), mkIdx_toNat hpos hU, hlen]
  have hi' : i < es.length := by rw [hlen]; exact hi
  have hic : i < css.length := by rw [hx.clen]; exact hi
  have hbkt : env' bkt = some (es[i]'hi') := by rw [hbk']; simp only [hidx]
  have hch : ChainRep ev st (bs[i]'hi) (es[i]'hi') (css[i]'hic) := hx.chain i hi hi' hic
  have hrep : ListRep ev st (bs[i]'hi) (es[i]'hi') := hch.toListRep
  -- `contains` is true
  have hcont : evalExprRt (withArrays arch rt) env' st (.call acContainsName [bkt, key] .i1)
      (T fuel (D + 1)) = .ok (.bool true, st) := by
    rw [evalExprRt_localCall, evalExpr_selfCall hbkt hk' (by decide) (T_contains fuel D),
      acContains_run ev st fuel k _ _ D hrep (hdep _ hi), hc]
  rw [evalCodeRt_letBind_ok hcont, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  rw [replaceCode]
  -- the bucket array is exclusive
  let E₁ := env'.bind 10 (.bool true)
  have hb1 : E₁ bkts = some (.objPtr a) := (VarEnv.bind_ne env' 10 bkts _ (by decide)).trans hbk''
  have h24 : evalExprRt (withArrays arch rt) E₁ st (.isExclusive bkts) (T fuel (D + 1)) =
      .ok (.bool true, st) := evalExpr_isExcl (funcs := T fuel (D + 1)) hb1 h1
  rw [evalCodeRt_letBind_ok h24, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  -- the in-place walk
  let E₂ := E₁.bind 24 (.bool true)
  have hcnd := nodup_of_flatten hx.nodup hic
  have hcex : ∀ p ∈ css[i], st.getObjRefCount p = 1 := fun p hp => hx.excl p (mem_flatten_of hic hp)
  obtain ⟨bold, st₁, hwalk, hget, hrep₁, hn₁, hrc₁, hf₁⟩ :=
    acSet_run ev fuel k b hwf (bs[i]'hi) _ _ D st hch hcnd hcex hc (hdep _ hi)
  have hset : evalExprRt (withArrays arch rt) E₂ st (.call acSetName [bkt, key, val] .taggedPtr)
      (T fuel (D + 1)) = .ok (ev bold, st₁) := by
    rw [evalExprRt_localCall, evalExpr_call3
      ((VarEnv.bind_ne _ 24 bkt _ (by decide)).trans ((VarEnv.bind_ne env' 10 bkt _ (by decide)).trans hbkt))
      ((VarEnv.bind_ne _ 24 key _ (by decide)).trans ((VarEnv.bind_ne env' 10 key _ (by decide)).trans hk'))
      ((VarEnv.bind_ne _ 24 val _ (by decide)).trans ((VarEnv.bind_ne env' 10 val _ (by decide)).trans hv'))
      (by decide) (T_set fuel D), hwalk]
  rw [evalCodeRt_letBind_ok hset]
  -- `Raw.mk szv buckets`
  let E₃ := E₂.bind 22 (ev bold)
  have hE3 : evalVarList E₃ [szv, bkts] = .ok [.u64 (tagSmallWord size), .objPtr a] := by
    have h9 : E₃ szv = some (.u64 (tagSmallWord size)) :=
      (VarEnv.bind_ne _ 22 szv _ (by decide)).trans ((VarEnv.bind_ne _ 24 szv _ (by decide)).trans
        ((VarEnv.bind_ne env' 10 szv _ (by decide)).trans hszv'))
    have h0 : E₃ bkts = some (.objPtr a) :=
      (VarEnv.bind_ne _ 22 bkts _ (by decide)).trans ((VarEnv.bind_ne _ 24 bkts _ (by decide)).trans hb1)
    simp [evalVarList, h9, h0]
  rw [evalCodeRt_letBind_ok (evalExprRt_allocCtor hE3 (by simp) (by simp [Val.wfField]))]
  let st₂ := (st₁.allocHeapCtor 0 [.u64 (tagSmallWord size), .objPtr a] []).2
  have hfst : (st₁.allocHeapCtor 0 [.u64 (tagSmallWord size), .objPtr a] []).1 = st.nextId + 1 := by
    rw [alloc_fst, hn₁]
  rw [hfst]
  refine ⟨bold, st₂, hget, evalCodeRt_decRef_ret
    ((VarEnv.bind_ne _ 23 22 _ (by decide)).trans (VarEnv.bind_self _ _ _)) (VarEnv.bind_self _ _ _),
    ?_, ?_⟩
  · have := alloc_live_self st₁ 0 [.u64 (tagSmallWord size), .objPtr a] []
    rw [hn₁] at this; exact this
  -- framing
  have haN : a ≤ st.nextId := rc_ne_zero_le_nextId hhb (by omega)
  have hcellN : ∀ p ∈ css.flatten, p ≤ st.nextId := fun p hp =>
    rc_ne_zero_le_nextId hhb (by rw [hx.excl p hp]; decide)
  have hne : ∀ x, x ≤ st.nextId → x ≠ st₁.nextId + 1 := fun x hx' => by rw [hn₁]; omega
  have hrc₂ : ∀ x, x ≤ st.nextId → st₂.getObjRefCount x = st.getObjRefCount x := fun x hx' => by
    rw [alloc_rc_ne _ _ _ _ (hne x hx'), hrc₁]
  have hcells_ne_a : ∀ p ∈ css[i], p ≠ a := fun p hp => by
    obtain ⟨o, ho, ht⟩ := hch.live p hp
    exact cell_ne_arr hrd ho ht
  have hrdA : st₂.readArr a = st.readArr a := by
    rw [alloc_readArr_ne _ _ _ _ (hne a haN)]
    exact readArr_congr (hrc₁ a) (hf₁ a fun h => hcells_ne_a a h rfl)
  -- the updated bucket `i` and the untouched buckets `j ≠ i`
  have hlive₂ : ∀ p, p ≤ st.nextId → st₂.liveHeapObj p = st₁.liveHeapObj p := fun p hp =>
    alloc_live_ne _ _ _ _ (hne p hp)
  have hrepI : ChainRep ev st₂ ((bs[i]'hi).replace k b) (es[i]'hi') (css[i]'hic) :=
    hrep₁.mono fun p hp => hlive₂ p (hcellN p (mem_flatten_of hic hp))
  have hother : ∀ p, p ∉ css[i]'hic → p ≤ st.nextId → st₂.liveHeapObj p = st.liveHeapObj p :=
    fun p hp hpn => by rw [hlive₂ p hpn]; exact live_congr (hrc₁ p) (hf₁ p hp)
  let bs' := bs.set i ((bs[i]'hi).replace k b) hi
  have hsz' : bs'.size = bs.size := Array.size_set ..
  have hchain' : ∀ j (h₁ : j < bs'.size) (h₂ : j < es.length) (h₃ : j < css.length),
      ChainRep ev st₂ bs'[j] es[j] css[j] := by
    intro j h₁ h₂ h₃
    by_cases hj : j = i
    · subst hj; show ChainRep ev st₂ (bs.set j _ hi)[j] _ _
      simp only [Array.getElem_set_self]; exact hrepI
    · show ChainRep ev st₂ (bs.set i _ hi)[j] _ _
      rw [Array.getElem_set_ne hi (hsz' ▸ h₁) (Ne.symm hj)]
      exact (hx.chain j (hsz' ▸ h₁) h₂ h₃).mono fun p hp => hother p
        (disjoint_of_nodup hx.nodup h₃ hic hj hp) (hcellN p (mem_flatten_of h₃ hp))
  refine ⟨⟨⟨c, by rw [hrdA]; exact hrd⟩, by rw [hsz', hlen], fun j h₁ h₂ => ?_, fun j hj => ?_,
      by rw [hsz']; exact hs, by rw [hsz']; exact hU⟩,
    ⟨by rw [hsz', hx.clen], hchain', hx.nodup, fun p hp => by
      rw [hrc₂ p (hcellN p hp)]; exact hx.excl p hp⟩,
    by rw [hrc₂ a haN, h1], ?_, by rw [alloc_nextId, hn₁], hrc₂, fun id o hid ho => ?_⟩
  · exact (hchain' j h₁ h₂ (by rw [hx.clen]; exact hsz' ▸ h₁)).toListRep
  · by_cases hji : j = i
    · subst hji; show (bs.set j _ hi)[j].length < D
      simp only [Array.getElem_set_self]
      rw [replace_length]; exact hdep j hi
    · show (bs.set i _ hi)[j].length < D
      rw [Array.getElem_set_ne hi (hsz' ▸ hj) (Ne.symm hji)]
      exact hdep j (hsz' ▸ hj)
  · have := LeanNative.Proofs.H3.StringSoundness.rc_alloc_self st₁ 0
      [.u64 (tagSmallWord size), .objPtr a] []
    rw [alloc_fst, hn₁] at this; exact this
  · have hidN := LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hhb ho
    rw [hother id (fun h => hid (mem_flatten_of hic h)) hidN]; exact ho

/-! ### Top-level refinement -/

theorem get?_of_bucket {β : Type} (size : Nat) (bs : Array (AssocList UInt64 (fun _ => β)))
    (hpos : 0 < bs.size) (k : UInt64) :
    Raw₀.Const.get? ⟨⟨size, bs⟩, hpos⟩ k =
      (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).get? k := rfl

/-- **Pre-release** post-state of the key-present `insert` run from `st` to `st₂` (the heap just
before `lean_dec` of the replaced value): the `Std` size is unchanged, the fresh map cell holds
`lean_box` of it and the same array `a`, which represents `(m.insert k b).1.buckets` with every
represented cell still exclusive; pre-existing counts are unchanged and every object outside the
buckets' cells is kept. Nothing here is about the heap *after* the release. -/
structure ReplacePre {β : Type} (ev : β → Val) (arch : TargetArch) (m : Raw₀ UInt64 (fun _ => β))
    (k : UInt64) (b : β) (st st₂ : HeapState) (a D : Nat) (es : List Val) (css : List (List Nat)) :
    Prop where
  size : (m.insert k b).1.size = m.1.size
  cell : st₂.liveHeapObj (st.nextId + 1) =
    .ok ⟨st.nextId + 1, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr a], []⟩
  buckets : BucketsRep ev st₂ arch (m.insert k b).1.buckets a D es
  excl : ExclRep ev st₂ (m.insert k b).1.buckets es css
  arrRc : st₂.getObjRefCount a = 1
  cellRc : st₂.getObjRefCount (st.nextId + 1) = 1
  nextId : st₂.nextId = st.nextId + 1
  rc : ∀ x, x ≤ st.nextId → st₂.getObjRefCount x = st.getObjRefCount x
  live : ∀ id o, id ∉ css.flatten → st.liveHeapObj id = .ok o → st₂.liveHeapObj id = .ok o

/-- Layer I: the key-present branch of `insertWith cap bump` on a whole `Raw₀` (any `cap`/`bump`:
the branch never reads them) ends in `lean_dec` of `Raw₀.Const.get? m k` from a `ReplacePre`
heap. -/
theorem replace_core {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (b : β)
    (hwf : (ev b).wfField = true)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord m.1.size)))
    (cap bump : UInt64) (hc : m.contains k = true) :
    ∃ bold st₂, Raw₀.Const.get? m k = some bold ∧
      evalCodeRt (withArrays arch rt) fuel env st (insertWith cap bump) (T fuel (D + 1)) =
        relOut st₂ (ev bold) (.objPtr (st.nextId + 1)) ∧
      ReplacePre ev arch m k b st st₂ a D es css := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  have hc' : (bs[(mkIdx bs.size hpos k).1.toNat]'(mkIdx bs.size hpos k).2).contains k = true := hc
  obtain ⟨bold, st₂, hget, hrun, hcell, hB, hE, hra, hrc, hnx, hrcx, hlive⟩ :=
    replace_run arch rt fuel D ev bs hpos hhb hm hx h1 env k b hwf size hbk hk hv hsz
      cap bump _ rfl (mkIdx bs.size hpos k).2 hc'
  have hstd := std_insert_present size bs hpos k b hc'
  refine ⟨bold, st₂, by rw [get?_of_bucket]; exact hget, hrun,
    ⟨by rw [hstd], ?_, ?_, ?_, hra, hrc, hnx, hrcx, hlive⟩⟩
  · rw [hstd]; exact hcell
  · rw [hstd]; exact hB
  · rw [hstd]; exact hE

theorem wfField_of_owns_false {v : Val} (h : v.owns = false) : v.wfField = true := by
  cases v <;> simp_all [Val.wfField]

/-- Layer I: `lean_dec` of a heap object of count `> 1` (count read in `st`, preserved to `st₂`)
only lowers that count; every other count `≤ st.nextId` keeps its `st` value. -/
theorem relOut_sharedObj {st st₂ : HeapState} (hhb : HeapIdsBounded st) {q : Nat}
    (hsh : 1 < st.getObjRefCount q)
    (hrc : ∀ x, x ≤ st.nextId → st₂.getObjRefCount x = st.getObjRefCount x) (w : Val) :
    relOut st₂ (.objPtr q) w = .ok (w, st₂.setObjRc q (st.getObjRefCount q - 1)) ∧
      ∀ x, x ≤ st.nextId → x ≠ q →
        (st₂.setObjRc q (st.getObjRefCount q - 1)).getObjRefCount x = st.getObjRefCount x := by
  have hq := hrc q (rc_ne_zero_le_nextId hhb (by omega))
  refine ⟨by rw [relOut, release, decRefObj_shared (by omega), hq], fun x hx hxq => ?_⟩
  rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_ne _ _ hxq, hrc x hx]

/-- **`Raw₀.insert` refinement, key present** (`UInt64` keys), **pre-release**: on a map whose
array **and every represented chain cell** (all buckets, not only the walked one) are exclusive
(`ExclRep`), the lowered `insertCode` returns `lean_dec (Raw₀.Const.get? m k)` applied to a
`ReplacePre` heap: the representation of `(m.insert k b).1.buckets` and the RC frame are stated
*before* that release only (it may recursively free the old value's children). -/
theorem replace_refines {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (b : β)
    (hwf : (ev b).wfField = true)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord m.1.size)))
    (hc : m.contains k = true) :
    ∃ bold st₂, Raw₀.Const.get? m k = some bold ∧
      evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 1)) =
        relOut st₂ (ev bold) (.objPtr (st.nextId + 1)) ∧
      ReplacePre ev arch m k b st st₂ a D es css :=
  replace_core arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz _ 1 hc

/-- **Final state, unboxed (non-owning) values**: the release is the identity, so the run
returns `.ok` with exactly the `ReplacePre` heap. -/
theorem replace_refines_scalar {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (hown : ∀ x, (ev x).owns = false)
    (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (b : β)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord m.1.size)))
    (hc : m.contains k = true) :
    ∃ st₂, evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 1)) =
        .ok (.objPtr (st.nextId + 1), st₂) ∧ ReplacePre ev arch m k b st st₂ a D es css := by
  obtain ⟨bold, st₂, -, hrun, hP⟩ := replace_refines arch rt fuel D ev m hhb hm hx h1 env k b
    (wfField_of_owns_false (hown b)) hbk hk hv hsz hc
  exact ⟨st₂, by rw [hrun, relOut, release_nonOwning (hown bold)], hP⟩

/-- **Final state, shared owned old value**: if the replaced value is a heap object `q` of count
`> 1` (another owner holds it), `lean_dec` only lowers `q`'s count; the run returns `.ok` with
`st₂.setObjRc q (rc - 1)` over a `ReplacePre` heap `st₂`, and every other pre-existing count is
unchanged. -/
theorem replace_refines_sharedOld {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (b : β)
    (hwf : (ev b).wfField = true)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord m.1.size)))
    (hc : m.contains k = true) {bold : β} {q : Nat} (hold : Raw₀.Const.get? m k = some bold)
    (hq : ev bold = .objPtr q) (hsh : 1 < st.getObjRefCount q) :
    ∃ st₂, evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 1)) =
        .ok (.objPtr (st.nextId + 1), st₂.setObjRc q (st.getObjRefCount q - 1)) ∧
      ReplacePre ev arch m k b st st₂ a D es css ∧
      (∀ x, x ≤ st.nextId → x ≠ q →
        (st₂.setObjRc q (st.getObjRefCount q - 1)).getObjRefCount x = st.getObjRefCount x) := by
  obtain ⟨bold', st₂, hget, hrun, hP⟩ := replace_refines arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hc
  obtain ⟨hr, hfr⟩ := relOut_sharedObj hhb hsh hP.rc (.objPtr (st.nextId + 1))
  exact ⟨st₂, by rw [hrun, Option.some.inj (hget.symm.trans hold), hq, hr], hP, hfr⟩

/-! ### Key / value contract

Keys are fixed to `UInt64`: `Std`'s hash is the identity and its `BEq` is lawful, and the
lowered key test (`ScalarExpr.binOp .eq` on two `.u64`) is that same `==` (`eq_u64`, `rfl`).
The value type `β` is arbitrary, encoded by any `ev : β → Val`; values are never compared. -/

theorem uint64_key_contract (k k' : UInt64) :
    hash k = k ∧ ((k' == k) = true ↔ k' = k) ∧
      evalBinOp .eq (.u64 k') (.u64 k) = .ok (.bool (k' == k)) :=
  ⟨rfl, beq_iff_eq, eq_u64 k' k⟩

/-! ### Fail-closed: shared bucket array or shared cell -/

/-- A shared cell is never written: `hm_ac_set` reaches `unreachable` on a cell whose count
exceeds `1`, before reading its key. -/
theorem acSet_shared_head (fuel d : Nat) (st : HeapState) (k : UInt64)
    (w : Val) {p : Nat} {o : HeapObj} (ho : st.liveHeapObj p = .ok o) (htag : o.tag = 1)
    (h2 : 1 < st.getObjRefCount p) :
    evalDeclWith fuel (T fuel (d + 1)) acSetDecl [.objPtr p, .u64 k, w] st =
      .error (.typeError "reached unreachable code") := by
  let e0 : VarEnv := ((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)).bind vv w
  show evalCode fuel e0 st acSetBody _ = _
  rw [acSetBody, evalCode_letBind_ok (evalExpr_ctorTag_obj (rfl : e0 lv = _) ho)]
  rw [evalCode_letBind_ok (evalExpr_eqConst (VarEnv.bind_self _ _ _)),
    evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [htag]
  rw [show ((1 : Nat).toUInt64 == 0) = false from rfl]; simp only [Bool.false_eq_true, ite_false]
  have hex : evalExpr (((e0.bind 3 (.u64 (1 : Nat).toUInt64)).bind 4 (.bool false))) st
      (.isExclusive lv) (T fuel (d + 1)) = .ok (.bool false, st) := by
    exact evalExpr_isExcl_shared rfl h2
  rw [evalCode_letBind_ok hex, evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  simp [evalCode]

/-- **Shared tail after an exclusive prefix fails closed.** If the walk for `k` meets a shared
cell (count `> 1`) at or before the cell holding `k` — every earlier cell exclusive with a key
`≠ k` — `hm_ac_set` reaches `unreachable`. No cell is written on the way (`acSet_excl_miss`:
misses only read), so no in-place mutation of a shared suffix can happen; the whole run is an
`.error`, which carries no heap. -/
theorem acSet_shared_suffix_failClosed {β : Type} (ev : β → Val) (fuel : Nat) (k : UInt64) (w : Val) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (cs : List Nat) (d : Nat) (st : HeapState),
      ChainRep ev st l v cs → l.length < d →
      (∃ (n q : Nat), cs[n]? = some q ∧ 1 < st.getObjRefCount q ∧
        (∀ j : Nat, j < n → ∀ q' : Nat, cs[j]? = some q' → st.getObjRefCount q' = 1) ∧
        (∀ j : Nat, j < n → ∀ e : (_ : UInt64) × β, l.toList[j]? = some e → e.1 ≠ k)) →
      evalDeclWith fuel (T fuel d) acSetDecl [v, .u64 k, w] st =
        .error (.typeError "reached unreachable code")
  | .nil, _, cs, _, _, hr, _, ⟨n, q, hq, _⟩ => by rw [hr.2] at hq; simp at hq
  | .cons k' b' t, v, cs, d, st, hr, hd, ⟨n, q, hq, hsh, hpre, hkeys⟩ => by
    obtain ⟨p, o, tv, cs', rfl, ho, htag, hf, rfl, ht⟩ := hr
    simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      exact acSet_shared_head fuel d st k w ho htag hsh
    | succ n =>
      have hp1 : st.getObjRefCount p = 1 := hpre 0 (by omega) p rfl
      have hkk : (k' == k) = false := by
        have := hkeys 0 (by omega) ⟨k', b'⟩ (by simp)
        simpa using this
      rw [acSet_excl_miss fuel d st k k' w (ev b') tv ho htag hf hp1 hkk]
      refine acSet_shared_suffix_failClosed ev fuel k w t tv cs' d st ht
        (by rw [AssocList.length_eq]; omega) ⟨n, q, by simpa using hq, hsh, fun j hj q' hq' => ?_,
          fun j hj e he => ?_⟩
      · exact hpre (j + 1) (by omega) q' (by simpa using hq')
      · exact hkeys (j + 1) (by omega) e (by simpa using he)

/-- A shared bucket array (`count > 1`) on the key-present path fails closed: the lowered
`insertCode` reaches `unreachable` instead of mutating a shared array (the copying path is not
lowered). -/
theorem replace_sharedArray_failClosed {β : Type} (arch : TargetArch) (rt : RuntimeTable)
    (fuel D : Nat) (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState}
    {a : Nat} {es : List Val} (hm : BucketsRep ev st arch m.1.buckets a D es)
    (h2 : 1 < st.getObjRefCount a) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k)) (hc : m.contains k = true) :
    evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 1)) =
      .error (.typeError "reached unreachable code") := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  obtain ⟨⟨c, hrd⟩, hlen, hel, hdep, hs, hU⟩ := hm
  have hpos' : 0 < es.length := hlen ▸ hpos
  have hke : evalScalarExpr env (.var key) = .ok (.u64 k) := by simp [evalScalarExpr, hk]
  rw [insertCode, insertWith, evalCodeRt_letBind_ok (evalExprRt_scalar_ok hke)]
  obtain ⟨env', hfr, hbk', hrun, -, -⟩ := bucketThen_refines arch rt fuel (T fuel (D + 1))
    (env := env.bind hsh (.u64 k)) (h := k) _ hpos' (hlen ▸ hs) (hlen ▸ hU) hrd
    (by rw [VarEnv.bind_ne _ _ _ _ rfl]; exact hbk) (VarEnv.bind_self _ _ _)
  rw [hrun]
  have hk' : env' key = some (.u64 k) := by
    rw [hfr key (by decide) (by decide) (by decide) (by decide), VarEnv.bind_ne _ _ _ _ rfl, hk]
  have hbk'' : env' bkts = some (.objPtr a) := by
    rw [hfr bkts (by decide) (by decide) (by decide) (by decide), VarEnv.bind_ne _ _ _ _ rfl, hbk]
  have hi := (mkIdx bs.size hpos k).2
  have hidx : (mkIdx es.length hpos' k).1.toNat = (mkIdx bs.size hpos k).1.toNat := by
    simp only [mkIdx_toNat hpos' (hlen ▸ hU), mkIdx_toNat hpos hU, hlen]
  have hi' : (mkIdx bs.size hpos k).1.toNat < es.length := by rw [hlen]; exact hi
  have hrep : ListRep ev st (bs[(mkIdx bs.size hpos k).1.toNat]'hi)
      (es[(mkIdx es.length hpos' k).1.toNat]'(mkIdx es.length hpos' k).2) := by
    have := hel _ hi hi'; simp only [hidx]; exact this
  have hcont : evalExprRt (withArrays arch rt) env' st (.call acContainsName [bkt, key] .i1)
      (T fuel (D + 1)) = .ok (.bool true, st) := by
    rw [evalExprRt_localCall, evalExpr_selfCall hbk' hk' (by decide) (T_contains fuel D),
      acContains_run ev st fuel k _ _ D hrep (hdep _ hi)]
    exact congrArg (fun x => Except.ok (Val.bool x, st)) hc
  rw [evalCodeRt_letBind_ok hcont, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  rw [replaceCode]
  have hb1 : (env'.bind 10 (.bool true)) bkts = some (.objPtr a) :=
    (VarEnv.bind_ne env' 10 bkts _ (by decide)).trans hbk''
  have h24 : evalExprRt (withArrays arch rt) (env'.bind 10 (.bool true)) st (.isExclusive bkts)
      (T fuel (D + 1)) = .ok (.bool false, st) := evalExpr_isExcl_shared (funcs := T fuel (D + 1)) hb1 h2
  rw [evalCodeRt_letBind_ok h24, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp [evalCodeRt]

end LeanNative.Proofs.H3.HashMapReplace
