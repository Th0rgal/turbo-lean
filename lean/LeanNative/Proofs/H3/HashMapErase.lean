import LeanNative.Proofs.H3.HashMapReplace

/-!
# H3.2-A2 slice 5: `erase` refines `Std` (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

The lowered `eraseCode` (`Runtime/HashMapLowering.lean`) against `Std.DHashMap.Internal.Raw₀.erase`
on `UInt64` keys. Mirrors slice 4 (`HashMapReplace`): the same exclusive premises — the bucket
array **and every represented chain cell** (`ExclRep`) have count `1` — and the same
pre-release framing.

* `acErase_run`: the in-place `hm_ac_erase` walk, assuming only that the cells it **visits** (up to
  and including the hit, `VisitExcl`) are exclusive, returns `(chain', v₀)` where `chain'`
  represents `AssocList.erase k` and `v₀ = ev (get? k)`; exactly the cell holding `k` is freed
  with `lean_del_object` (shell only: its value and tail are moved out, never released), every
  other count is unchanged; a shared tail beyond the hit is moved, not touched.
* `acErase_shared`: a shared visited cell (`VisitShared`) makes the walk reach `unreachable`.
  This is fail-stop only: in `eraseCode` the bucket slot is already detached by then, so it is
  not a no-write statement about the map.
* The whole-map theorems keep the stronger `ExclRep` (all represented cells exclusive); a size
  premise `m.1.size ≤ maxSmallNat arch` is explicit wherever the boxed size is decoded
  (`lean_box` wraps: `tagSmallWord (2^63) = tagSmallWord 0`, pinned in the tests).
* `erase_core` / `erase_refines` (**pre-release**): the run ends in `lean_dec` of the removed
  value applied to an `ErasePre` heap — a fresh map cell `[lean_box((m.erase k).1.size), a]`, the
  same array `a` representing `(m.erase k).1.buckets` with all surviving cells still exclusive.
  No claim is made about the heap after that release (it may recursively free the value).
* Final-state corollaries only where the release is known: `erase_refines_scalar` (non-owning
  values), `erase_absent_refines` (key absent: `Raw₀.erase m k = m`, one allocation).
* `erase_sharedArray_failClosed`: a shared array reaches `unreachable` (no copying path).
* `mutantEraseNoDec_separated`: keeping the size word changes the pre-release size field when the
  stored size is positive (a premise) and small; `mutantEraseNoDec_killed_scalar`: for
  non-owning values (release is the identity) the two final results differ observably.
* `erase_absent_fresh`: freshness of the key-absent result cell and preservation of the old heap
  need `HeapIdsBounded`; `erase_absent_refines` alone is only the exact `allocHeapCtor` equation.
-/

namespace LeanNative.Proofs.H3.HashMapErase

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.HashMapSoundness LeanNative.Proofs.H3.HashMapLookup
open LeanNative.Proofs.H3.HashMapInsert LeanNative.Proofs.H3.HashMapReplace
open LeanNative.Proofs.H3.ArraySoundness
open Std.DHashMap.Internal

/-! ### Heap step: `lean_del_object` of an exclusive cell (the shell only) -/

/-- The heap after `lean_del_object p`: the count entry and the object of `p` are dropped. -/
def delState (st : HeapState) (p : Nat) : HeapState :=
  { st with
    refCounts := st.refCounts.filter (fun (isObj, id, _) => !isObj || id != p)
    heapObjs := st.heapObjs.filter (fun o => o.id != p) }

theorem delState_rc_ne (st : HeapState) {p x : Nat} (hx : x ≠ p) :
    (delState st p).getObjRefCount x = st.getObjRefCount x := by
  simp only [delState, HeapState.getObjRefCount]; rw [find_filter_ne hx]

theorem delState_find_ne (st : HeapState) {p x : Nat} (hx : x ≠ p) :
    (delState st p).findHeapObj x = st.findHeapObj x := by
  simp only [delState, HeapState.findHeapObj]; exact find_objs_filter_ne hx

theorem delState_live_ne (st : HeapState) {p x : Nat} (hx : x ≠ p) :
    (delState st p).liveHeapObj x = st.liveHeapObj x :=
  live_congr (delState_rc_ne st hx) (delState_find_ne st hx)

theorem delState_rc_self (st : HeapState) (p : Nat) : (delState st p).getObjRefCount p = 0 := by
  have : (st.refCounts.filter (fun (isObj, id, _) => !isObj || id != p)).find?
      (fun (isObj, id, _) => isObj && id == p) = none := by
    rw [List.find?_eq_none]
    rintro ⟨b, i, r⟩ hm
    have := (List.mem_filter.mp hm).2
    cases b <;> simp_all
  simp only [delState, HeapState.getObjRefCount, this]

theorem delState_nextId (st : HeapState) (p : Nat) : (delState st p).nextId = st.nextId := rfl

theorem evalExpr_delObj {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {p : Nat} {o : HeapObj} (hx : env x = some (.objPtr p)) (ho : st.liveHeapObj p = .ok o)
    (h1 : st.getObjRefCount p = 1) :
    evalExpr env st (.call "lean_native_del_obj" [x] .i64) funcs = .ok (.unit, delState st p) := by
  simp only [evalExpr, evalVarList, hx]
  simp [HeapState.delObjShell, HeapState.mutateHeapObjExclusive, ho, h1, bind, Except.bind, pure,
    Except.pure, Except.map, delState]

/-! ### Step lemmas -/

theorem evalExpr_ctorSetN {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x y z : VarId}
    {p : Nat} {o : HeapObj} {w : Val} {n : UInt64} (hx : env x = some (.objPtr p))
    (hy : env y = some (.u64 n)) (hz : env z = some w) (ho : st.liveHeapObj p = .ok o)
    (h1 : st.getObjRefCount p = 1) (hwf : w.wfField = true) (hlen : n.toNat < o.objFields.length) :
    evalExpr env st (.call "lean_native_ctor_set" [x, y, z] .i64) funcs =
      .ok (.unit, putObj st p { o with objFields := o.objFields.set n.toNat w }) := by
  simp only [evalExpr, evalVarList, hx, hy, hz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [HeapState.writeHeapObjFieldExclusive, HeapState.mutateHeapObjExclusive, ho, h1, hwf, hlen,
    bind, Except.bind, pure, Except.pure, Except.map, putObj]

theorem evalExpr_mkTuple2 {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x y : VarId}
    {a b : Val} (hx : env x = some a) (hy : env y = some b) :
    evalExpr env st (.mkTuple [x, y]) funcs = .ok (.tuple [a, b], st) := by
  simp [evalExpr, evalVarList, hx, hy]

theorem evalExpr_proj {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {vs : List Val} {i : Nat} {v : Val} (hx : env x = some (.tuple vs)) (hi : vs[i]? = some v) :
    evalExpr env st (.projTuple x i) funcs = .ok (v, st) := by
  simp [evalExpr, hx, hi]

theorem T_erase (fuel d : Nat) :
    T fuel (d + 1) acEraseName = some (evalDeclWith fuel (T fuel d) acEraseDecl) := by
  simp [T, recFuncTable, moduleFuncTableWith, hmDecls, acSetDecl, acEraseDecl, acContainsDecl,
    acGetDecl, acContainsName, acGetName, acSetName, acEraseName]

/-! ### The in-place `AssocList.erase` walk -/

theorem erase_length_le {β : Type} (k : UInt64) :
    ∀ l : AssocList UInt64 (fun _ => β), (l.erase k).length ≤ l.length
  | .nil => Nat.le_refl _
  | .cons k' b t => by
    have ih := erase_length_le k t
    cases h : k' == k
    · simp only [AssocList.erase, h, Bool.cond_false]
      simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at ih ⊢; omega
    · simp only [AssocList.erase, h, Bool.cond_true]
      simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons]; omega

/-- `hm_ac_erase` environment after reading the head key `k'` of cell `p` (vars `3`..`7`). -/
abbrev aeEnv (p : Nat) (k k' : UInt64) : VarEnv :=
  ((((((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)).bind 3
    (.u64 (1 : Nat).toUInt64)).bind 4 (.bool false)).bind 5 (.bool true)).bind 6 (.u64 k')).bind 7
    (.bool (k' == k))

/-- Shared prefix of every exclusive `hm_ac_erase` step: tag check, `isExclusive`, read the key. -/
theorem acErase_enter {fuel d : Nat} {st : HeapState} {k k' : UInt64} {vb tv : Val} {p : Nat}
    {o : HeapObj} (ho : st.liveHeapObj p = .ok o) (htag : o.tag = 1)
    (hf : o.objFields = [.u64 k', vb, tv]) (h1 : st.getObjRefCount p = 1)
    {R : Except UBError (Val × HeapState)}
    (hR : evalCode fuel (aeEnv p k k') st
      (.ite 7 (.letBind 8 .taggedPtr (.ctorGetObj lv 1) <|
          .letBind 9 .taggedPtr (.ctorGetObj lv 2) <|
          .letBind 10 .i64 (.call "lean_native_del_obj" [lv] .i64) <|
          .letBind 11 .taggedPtr (.mkTuple [9, 8]) (.ret 11))
        (.letBind 12 .taggedPtr (.ctorGetObj lv 2) <|
          .letBind 13 .taggedPtr (.call acEraseName [12, kv] .taggedPtr) <|
          .letBind 14 .taggedPtr (.projTuple 13 0) <|
          .letBind 15 .taggedPtr (.projTuple 13 1) <|
          .letBind 16 .i64 (.scalar (.constU64 2)) <|
          .letBind 17 .i64 (.call "lean_native_ctor_set" [lv, 16, 14] .i64) <|
          .letBind 18 .taggedPtr (.mkTuple [lv, 15]) (.ret 18)))
      (T fuel (d + 1)) = R) :
    evalDeclWith fuel (T fuel (d + 1)) acEraseDecl [.objPtr p, .u64 k] st = R := by
  show evalCode fuel ((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)) st acEraseBody _ = _
  rw [acEraseBody, evalCode_letBind_ok (evalExpr_ctorTag_obj rfl ho)]
  rw [evalCode_letBind_ok (evalExpr_eqConst (VarEnv.bind_self _ _ _)),
    evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [htag]
  rw [show ((1 : Nat).toUInt64 == 0) = false from rfl]; simp only [Bool.false_eq_true, ite_false]
  rw [evalCode_letBind_ok (evalExpr_isExcl rfl h1), evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [ite_true]
  rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := .u64 k') rfl ho (by simp [hf])),
    evalCode_letBind_ok (evalExpr_eqVars (VarEnv.bind_self _ _ _) rfl)]
  exact hR

/-- The cells `hm_ac_erase` *visits* looking for `k` (every cell up to and including the first
one holding `k`) are exclusive. Cells beyond the hit are unconstrained: they may be shared. -/
def VisitExcl (st : HeapState) (k : UInt64) {β : Type} :
    AssocList UInt64 (fun _ => β) → List Nat → Prop
  | .nil, _ => True
  | .cons k' _ t, p :: cs => st.getObjRefCount p = 1 ∧ ((k' == k) = false → VisitExcl st k t cs)
  | .cons .., [] => False

/-- Some visited cell is shared: the cells before it are exclusive misses. -/
def VisitShared (st : HeapState) (k : UInt64) {β : Type} :
    AssocList UInt64 (fun _ => β) → List Nat → Prop
  | .cons k' _ t, p :: cs =>
      1 < st.getObjRefCount p ∨ (st.getObjRefCount p = 1 ∧ (k' == k) = false ∧ VisitShared st k t cs)
  | _, _ => False

theorem VisitExcl.of_all {β : Type} {ev : β → Val} {st : HeapState} (k : UInt64) :
    ∀ {l : AssocList UInt64 (fun _ => β)} {v : Val} {cs : List Nat}, ChainRep ev st l v cs →
      (∀ p ∈ cs, st.getObjRefCount p = 1) → VisitExcl st k l cs
  | .nil, _, _, _, _ => trivial
  | .cons .., _, _, ⟨p, _, _, _, _, _, _, _, hcs, hr⟩, h => by
    subst hcs
    exact ⟨h p (List.mem_cons_self ..), fun _ => of_all k hr fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- `hm_ac_erase` on a chain holding `k` whose **visited** cells are exclusive (`VisitExcl`):
returns the pair `(chain', get? k)`, where `chain'` represents `erase k` over the surviving cells
`cs'` (a sublist of `cs`); exactly one cell `r ∈ cs` (the one holding `k`) is freed (shell only:
its tail and value move to the caller); every other count is unchanged and every object outside
`cs` is untouched. A (possibly shared) tail beyond the hit is moved, not touched. -/
theorem acErase_run {β : Type} (ev : β → Val) (fuel : Nat) (k : UInt64) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (cs : List Nat) (d : Nat) (st : HeapState),
      ChainRep ev st l v cs → cs.Nodup → VisitExcl st k l cs →
      l.contains k = true → l.length < d →
      ∃ bold v' st₁ r cs', evalDeclWith fuel (T fuel d) acEraseDecl [v, .u64 k] st =
          .ok (.tuple [v', ev bold], st₁) ∧
        l.get? k = some bold ∧ ChainRep ev st₁ (l.erase k) v' cs' ∧ cs'.Sublist cs ∧
        r ∈ cs ∧ r ∉ cs' ∧ st₁.nextId = st.nextId ∧ st₁.getObjRefCount r = 0 ∧
        (∀ x, x ≠ r → st₁.getObjRefCount x = st.getObjRefCount x) ∧
        (∀ x, x ∉ cs → st₁.findHeapObj x = st.findHeapObj x)
  | .nil, _, _, _, _, _, _, _, hc, _ => by simp [AssocList.contains] at hc
  | .cons k' b' t, v, cs, d, st, hr, hnd, hex, hc, hd => by
    obtain ⟨p, o, tv, cs', rfl, ho, htag, hf, rfl, ht⟩ := hr
    simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hlen : t.length < d := by rw [AssocList.length_eq]; omega
    have hp1 : st.getObjRefCount p = 1 := hex.1
    have hpn : p ∉ cs' := (List.nodup_cons.mp hnd).1
    have hnd' : cs'.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hkk : (k' == k) = true
    · -- hit: read value and tail, free the shell
      refine ⟨b', tv, delState st p, p, cs', acErase_enter ho htag hf hp1 ?_, ?_, ?_,
        List.sublist_cons_self p cs', List.mem_cons_self .., hpn, rfl, delState_rc_self st p,
        fun x hx => delState_rc_ne st hx,
        fun x hx => delState_find_ne st (fun h => hx (h ▸ List.mem_cons_self ..))⟩
      · rw [evalCode_ite_bool (VarEnv.bind_self _ _ _)]
        simp only [hkk, ite_true]
        rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := ev b') rfl ho (by simp [hf])),
          evalCode_letBind_ok (evalExpr_ctorGetObj (v := tv) rfl ho (by simp [hf])),
          evalCode_letBind_ok (evalExpr_delObj rfl ho hp1),
          evalCode_letBind_ok (evalExpr_mkTuple2 rfl rfl)]
        exact evalCode_ret rfl
      · simp [AssocList.get?, hkk]
      · simp only [AssocList.erase, hkk, Bool.cond_true]
        exact ht.mono fun q hq => delState_live_ne st (fun h => hpn (h ▸ hq))
    · -- miss: recurse on the tail, then relink the head cell in place
      simp only [Bool.not_eq_true] at hkk
      have hct : t.contains k = true := by simpa [AssocList.contains, hkk] using hc
      obtain ⟨bold, v', st₁, r, cs₁, hrun, hget, hrep, hsub, hr, hrn, hn₁, hr0, hrc₁, hf₁⟩ :=
        acErase_run ev fuel k t tv cs' d st ht hnd' (hex.2 hkk) hct hlen
      have hpr : p ≠ r := fun h => hpn (h ▸ hr)
      have hpl : st₁.liveHeapObj p = .ok o := by
        rw [live_congr (hrc₁ p hpr) (hf₁ p hpn)]; exact ho
      have hp1' : st₁.getObjRefCount p = 1 := by rw [hrc₁ p hpr, hp1]
      let o' : HeapObj := { o with objFields := o.objFields.set (2 : UInt64).toNat v' }
      have ho'id : o'.id = p := (live_id ho : o.id = p)
      have hwf : v'.wfField = true := ListRep_wf hrep.toListRep
      refine ⟨bold, .objPtr p, putObj st₁ p o', r, p :: cs₁, ?_, by simpa [AssocList.get?, hkk] using hget,
        ?_, hsub.cons_cons p, List.mem_cons_of_mem _ hr, ?_, hn₁, by rw [putObj_rc]; exact hr0,
        fun x hx => by rw [putObj_rc]; exact hrc₁ x hx, fun x hx => ?_⟩
      · refine acErase_enter ho htag hf hp1 ?_
        rw [evalCode_ite_bool (VarEnv.bind_self _ _ _)]
        simp only [hkk, Bool.false_eq_true, ite_false]
        rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := tv) rfl ho (by simp [hf])),
          evalCode_letBind_ok ((evalExpr_selfCall rfl rfl (by decide) (T_erase fuel d)).trans hrun),
          evalCode_letBind_ok (evalExpr_proj (v := v') rfl rfl),
          evalCode_letBind_ok (evalExpr_proj (v := ev bold) rfl rfl)]
        refine (evalCode_letBind_ok (v := .u64 2) (st' := st₁) ?_).trans ?_
        · simp [evalExpr, evalScalarExpr]
        rw [evalCode_letBind_ok (evalExpr_ctorSetN rfl rfl rfl hpl hp1' hwf (by simp [hf])),
          evalCode_letBind_ok (evalExpr_mkTuple2 rfl rfl)]
        exact evalCode_ret rfl
      · simp only [AssocList.erase, hkk, Bool.cond_false]
        refine ⟨p, o', v', cs₁, rfl, putObj_live_self st₁ hpl ho'id, htag, by simp [o', hf], rfl, ?_⟩
        exact hrep.mono fun q hq => putObj_live_ne st₁ o' ho'id (fun h => hpn (h ▸ hsub.subset hq))
      · simp only [List.mem_cons, not_or]; exact ⟨fun h => hpr h.symm, hrn⟩
      · have hxp : x ≠ p := fun h => hx (h ▸ List.mem_cons_self ..)
        rw [putObj_find_ne st₁ o' ho'id hxp]
        exact hf₁ x (fun h => hx (List.mem_cons_of_mem _ h))

/-! ### List / size helpers -/

theorem mem_flatten_set {css : List (List Nat)} {i : Nat} {cs' : List Nat} {q : Nat}
    (h : q ∈ (css.set i cs').flatten) :
    q ∈ cs' ∨ ∃ j, ∃ hj : j < css.length, j ≠ i ∧ q ∈ css[j] := by
  obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
  by_cases hji : i = j
  · subst hji; left; simpa using hq
  · right
    have hj' : j < css.length := by simpa using hj
    exact ⟨j, hj', Ne.symm hji, by rwa [List.getElem_set_ne hji] at hq⟩

theorem flatten_set_sublist : ∀ (css : List (List Nat)) (i : Nat) (hi : i < css.length)
    (cs' : List Nat), cs'.Sublist css[i] → (css.set i cs').flatten.Sublist css.flatten
  | [], _, hi, _, _ => absurd hi (by simp)
  | c :: cs, 0, _, cs', h => by
    simp only [List.set_cons_zero, List.flatten_cons]
    exact (show cs'.Sublist c from h).append (List.Sublist.refl cs.flatten)
  | c :: cs, i + 1, hi, cs', h => by
    simpa using (flatten_set_sublist cs i (by simpa using hi) cs' (by simpa using h)).append_left c

theorem chainRep_head {β : Type} {ev : β → Val} {st : HeapState} {k : UInt64} :
    ∀ {l : AssocList UInt64 (fun _ => β)} {v : Val} {cs : List Nat}, ChainRep ev st l v cs →
      l.contains k = true → ∃ p cs', v = .objPtr p ∧ cs = p :: cs'
  | .nil, _, _, _, hc => by simp [AssocList.contains] at hc
  | .cons .., _, _, ⟨p, _, _, cs', hv, _, _, _, hcs, _⟩, _ => ⟨p, cs', hv, hcs⟩

/-- `lean_box(n - 1)` (`Nat` truncation) computed on the boxed word by `predBoxExpr`. -/
theorem eval_predBox {arch : TargetArch} {E : VarEnv} {n : Nat} (hs : n ≤ maxSmallNat arch)
    (hE : E szv = some (.u64 (tagSmallWord n))) :
    evalScalarExpr E predBoxExpr = .ok (.u64 (tagSmallWord (n - 1))) := by
  have ht := LeanNative.Proofs.H3.Nat.tagSmallWord_toNat hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : tagSmallWord 0 = 1 := rfl
    simp only [predBoxExpr, evalScalarExpr, hE, eq_u64, h1]; rfl
  · have hne : (tagSmallWord n == 1) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg UInt64.toNat h
      simp [ht] at this; omega
    have hs' : n - 1 ≤ maxSmallNat arch := by omega
    have hsub : tagSmallWord n - 2 = tagSmallWord (n - 1) := by
      apply UInt64.toNat.inj
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ht]; simp; omega), ht,
        LeanNative.Proofs.H3.Nat.tagSmallWord_toNat hs']
      simp; omega
    simp only [predBoxExpr, evalScalarExpr, hE, eq_u64, hne]
    show evalBinOp .sub (.u64 (tagSmallWord n)) (.u64 2) = _
    rw [← hsub]; rfl

/-! ### `Std` side -/

theorem std_erase_present {β : Type} (size : Nat) (bs : Array (AssocList UInt64 (fun _ => β)))
    (hpos : 0 < bs.size) (k : UInt64)
    (hc : (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).contains k = true) :
    (Raw₀.erase ⟨⟨size, bs⟩, hpos⟩ k).1 =
      ⟨size - 1, bs.set (mkIdx bs.size hpos (hash k)).1.toNat
        ((bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).erase k)
        (mkIdx bs.size hpos (hash k)).2⟩ := by
  simp only [Raw₀.erase, Array.uset, Array.ugetElem_eq_getElem, hc, ite_true, Array.set_set]

theorem std_erase_absent {β : Type} (m : Raw₀ UInt64 (fun _ => β)) (k : UInt64)
    (hn : m.contains k = false) : Raw₀.erase m k = m := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  have hn' : (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).contains k
    = false := hn
  simp only [Raw₀.erase, Array.ugetElem_eq_getElem, hn', Bool.false_eq_true, ite_false]

theorem evalCode_letBind_err {fuel : Nat} {env : VarEnv} {st : HeapState} {funcs : FuncTable}
    {d : VarId} {ty : LNIRType} {e : LNIRExpr} {k : LNIRCode} {err : UBError}
    (h : evalExpr env st e funcs = .error err) :
    evalCode fuel env st (.letBind d ty e k) funcs = .error err := by
  rw [evalCode, h]

/-- **Rejection of a shared visited cell**: if a cell `hm_ac_erase` visits is shared, the walk
reaches `unreachable`. The walk itself writes nothing before that point (relinks happen only
after the recursive call returns); in the whole `eraseCode` run the bucket slot was already
detached, so this is fail-stop, not a no-write guarantee for the map. -/
theorem acErase_shared {β : Type} (ev : β → Val) (fuel : Nat) (k : UInt64) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (cs : List Nat) (d : Nat) (st : HeapState),
      ChainRep ev st l v cs → VisitShared st k l cs → l.length < d →
      evalDeclWith fuel (T fuel d) acEraseDecl [v, .u64 k] st =
        .error (.typeError "reached unreachable code")
  | .nil, _, _, _, _, _, hs, _ => by cases hs
  | .cons k' b' t, v, cs, d, st, hr, hs, hd => by
    obtain ⟨p, o, tv, cs', rfl, ho, htag, hf, rfl, ht⟩ := hr
    simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hlen : t.length < d := by rw [AssocList.length_eq]; omega
    rcases hs with h2 | ⟨hp1, hkk, hs'⟩
    · show evalCode fuel ((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)) st acEraseBody _ = _
      rw [acEraseBody, evalCode_letBind_ok (evalExpr_ctorTag_obj rfl ho)]
      rw [evalCode_letBind_ok (evalExpr_eqConst (VarEnv.bind_self _ _ _)),
        evalCode_ite_bool (VarEnv.bind_self _ _ _)]
      simp only [htag]
      rw [show ((1 : Nat).toUInt64 == 0) = false from rfl]; simp only [Bool.false_eq_true, ite_false]
      rw [evalCode_letBind_ok (evalExpr_isExcl_shared rfl h2), evalCode_ite_bool (VarEnv.bind_self _ _ _)]
      simp [evalCode]
    · refine acErase_enter ho htag hf hp1 ?_
      rw [evalCode_ite_bool (VarEnv.bind_self _ _ _)]
      simp only [hkk, Bool.false_eq_true, ite_false]
      rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := tv) rfl ho (by simp [hf]))]
      exact evalCode_letBind_err ((evalExpr_selfCall rfl rfl (by decide) (T_erase fuel d)).trans
        (acErase_shared ev fuel k t tv cs' d st ht hs' hlen))

/-! ### Shared prefix: bucket selection and `contains` -/

/-- Every `eraseWith hit` run first selects bucket `i = mkIdx k` (borrowed in `bkt`, heap
untouched) and evaluates `hm_ac_contains` on it; the run continues at the `ite` on that Boolean. -/
theorem eraseWith_select {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    {st : HeapState} {a : Nat} {es : List Val} (hm : BucketsRep ev st arch bs a D es)
    (env : VarEnv) (k : UInt64) (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hit : LNIRCode) (i : Nat) (hi_def : (mkIdx bs.size hpos k).1.toNat = i) (hi : i < bs.size)
    (hi' : i < es.length) :
    ∃ env' : VarEnv, (∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → x ≠ hsh → env' x = env x) ∧
      env' bkt = some (es[i]'hi') ∧ env' idxB = some (.u64 (tagSmallWord i)) ∧
      evalCodeRt (withArrays arch rt) fuel env st (eraseWith hit) (T fuel (D + 1)) =
        evalCodeRt (withArrays arch rt) fuel (env'.bind 10 (.bool ((bs[i]'hi).contains k))) st
          (.ite 10 hit (.letBind 23 .objPtr (.allocCtor 0 [szv, bkts] []) (.ret 23))) (T fuel (D + 1)) := by
  subst hi_def
  obtain ⟨⟨c, hrd⟩, hlen, hel, hdep, hs, hU⟩ := hm
  have hpos' : 0 < es.length := hlen ▸ hpos
  have hke : evalScalarExpr env (.var key) = .ok (.u64 k) := by simp [evalScalarExpr, hk]
  rw [eraseWith, evalCodeRt_letBind_ok (evalExprRt_scalar_ok hke)]
  obtain ⟨env', hfr, hbk', hrun, -, hidx'⟩ := bucketThen_refines arch rt fuel (T fuel (D + 1))
    (env := env.bind hsh (.u64 k)) (h := k) _ hpos' (hlen ▸ hs) (hlen ▸ hU) hrd
    (by rw [VarEnv.bind_ne _ _ _ _ rfl]; exact hbk) (VarEnv.bind_self _ _ _)
  rw [hrun]
  have hfr' : ∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → x ≠ hsh → env' x = env x :=
    fun x h1 h2 h3 h4 h5 => by rw [hfr x h1 h2 h3 h4, VarEnv.bind_ne _ _ _ _ (beq_false_of_ne h5)]
  have hidx : (mkIdx es.length hpos' k).1.toNat = (mkIdx bs.size hpos k).1.toNat := by
    simp only [mkIdx_toNat hpos' (hlen ▸ hU), mkIdx_toNat hpos hU, hlen]
  have hb : env' bkt = some (es[(mkIdx bs.size hpos k).1.toNat]'hi') := by rw [hbk']; simp only [hidx]
  have hk' : env' key = some (.u64 k) := by
    rw [hfr' key (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have hcont : evalExprRt (withArrays arch rt) env' st (.call acContainsName [bkt, key] .i1)
      (T fuel (D + 1)) = .ok (.bool ((bs[(mkIdx bs.size hpos k).1.toNat]'hi).contains k), st) := by
    rw [evalExprRt_localCall, evalExpr_selfCall hb hk' (by decide) (T_contains fuel D),
      acContains_run ev st fuel k _ _ D (hel _ hi hi') (hdep _ hi)]
  refine ⟨env', hfr', hb, by rw [hidx']; simp only [hidx], ?_⟩
  rw [evalCodeRt_letBind_ok hcont]

/-! ### The lowered key-present branch -/

/-- **Pre-release** post-state of the key-present `erase` run from `st` to `st₂` (the heap just
before `lean_dec` of the removed value): the fresh map cell holds the size word `W` and the same
array `a`, which represents `bs'` with every represented cell still exclusive (cell lists `css'`,
a sublist of `css`); exactly one cell `r` (the one that held the key) is freed; every other
pre-existing count is unchanged and every object outside the array and the buckets' cells is
kept. -/
structure ErasePre {β : Type} (ev : β → Val) (arch : TargetArch)
    (bs' : Array (AssocList UInt64 (fun _ => β))) (W : UInt64) (st st₂ : HeapState) (a D : Nat)
    (es' : List Val) (css css' : List (List Nat)) (r : Nat) : Prop where
  cell : st₂.liveHeapObj (st.nextId + 1) = .ok ⟨st.nextId + 1, 0, [.u64 W, .objPtr a], []⟩
  buckets : BucketsRep ev st₂ arch bs' a D es'
  excl : ExclRep ev st₂ bs' es' css'
  arrRc : st₂.getObjRefCount a = 1
  cellRc : st₂.getObjRefCount (st.nextId + 1) = 1
  nextId : st₂.nextId = st.nextId + 1
  freed : r ∈ css.flatten ∧ r ∉ css'.flatten ∧ st₂.getObjRefCount r = 0
  sub : css'.flatten.Sublist css.flatten
  rc : ∀ x, x ≤ st.nextId → x ≠ r → st₂.getObjRefCount x = st.getObjRefCount x
  live : ∀ id o, id ∉ css.flatten → id ≠ a → st.liveHeapObj id = .ok o → st₂.liveHeapObj id = .ok o

theorem eraseHit_run {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    {st : HeapState} (hhb : HeapIdsBounded st) {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch bs a D es) (hx : ExclRep ev st bs es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (size : Nat)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord size)))
    (se : ScalarExpr) (W : UInt64)
    (hse : ∀ E : VarEnv, E szv = some (.u64 (tagSmallWord size)) → evalScalarExpr E se = .ok (.u64 W))
    (i : Nat) (hi_def : (mkIdx bs.size hpos k).1.toNat = i) (hi : i < bs.size)
    (hc : (bs[i]'hi).contains k = true) :
    ∃ bold st₂ v' cs' r, (bs[i]'hi).get? k = some bold ∧
      evalCodeRt (withArrays arch rt) fuel env st (eraseWith (eraseHitWith se)) (T fuel (D + 1)) =
        relOut st₂ (ev bold) (.objPtr (st.nextId + 1)) ∧
      ErasePre ev arch (bs.set i ((bs[i]'hi).erase k) hi) W st st₂ a D (es.set i v') css
        (css.set i cs') r := by
  have hi' : i < es.length := by rw [hm.len]; exact hi
  obtain ⟨env', hfr', e5, e4, hrun⟩ := eraseWith_select arch rt fuel D ev bs hpos hm env k hbk hk
    (eraseHitWith se) i hi_def hi hi'
  replace e5 : env' 5 = some (es[i]'hi') := e5
  replace e4 : env' 4 = some (.u64 (tagSmallWord i)) := e4
  rw [hrun]
  obtain ⟨⟨c, hrd⟩, hlen, hel, hdep, hs, hU⟩ := hm
  have e6 : env' 6 = some (.u64 k) := by
    show env' key = _; rw [hfr' key (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have e9 : env' 9 = some (.u64 (tagSmallWord size)) := by
    show env' szv = _; rw [hfr' szv (by decide) (by decide) (by decide) (by decide) (by decide), hsz]
  have e0 : env' 0 = some (.objPtr a) := by
    show env' bkts = _; rw [hfr' bkts (by decide) (by decide) (by decide) (by decide) (by decide), hbk]
  have hic : i < css.length := by rw [hx.clen]; exact hi
  have hns : i ≤ maxSmallNat arch := by omega
  have hch : ChainRep ev st (bs[i]'hi) (es[i]'hi') (css[i]'hic) := hx.chain i hi hi' hic
  obtain ⟨p, cs₀, hesp, hcsp⟩ := chainRep_head hch hc
  have hpi : p ∈ css[i]'hic := by rw [hcsp]; exact List.mem_cons_self ..
  have hp1 : st.getObjRefCount p = 1 := hx.excl p (mem_flatten_of hic hpi)
  have hcellN : ∀ q ∈ css.flatten, q ≤ st.nextId := fun q hq =>
    rc_ne_zero_le_nextId hhb (by rw [hx.excl q hq]; decide)
  have haN : a ≤ st.nextId := rc_ne_zero_le_nextId hhb (by omega)
  have hcells_ne_a : ∀ j (hj : j < css.length) (h₁ : j < bs.size) (h₂ : j < es.length),
      ∀ q ∈ css[j], q ≠ a := fun j hj h₁ h₂ q hq => by
    obtain ⟨o, ho, ht⟩ := (hx.chain j h₁ h₂ hj).live q hq
    exact cell_ne_arr hrd ho ht
  have hai : a ∉ css[i]'hic := fun h => hcells_ne_a i hic hi hi' a h rfl
  rw [hc, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  rw [eraseHitWith]
  -- exclusive array
  have h24 : evalExprRt (withArrays arch rt) (env'.bind 10 (.bool true)) st (.isExclusive bkts)
      (T fuel (D + 1)) = .ok (.bool true, st) :=
    evalExpr_isExcl (funcs := T fuel (D + 1)) (by simp [VarEnv.bind, bkts, e0]) h1
  rw [evalCodeRt_letBind_ok h24, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  -- detach: `lean_inc(bkt)`; `fset(bkts, i, nil)` (its `lean_dec` of the slot cancels the inc)
  obtain ⟨st₀, hinc, hn₀, hself₀, hother₀, hf₀, -⟩ := incRef_live (st := st) (p := p) (by omega)
  let E₂ := (env'.bind 10 (.bool true)).bind 24 (.bool true)
  have hinc' : st.evalIncRef E₂ bkt 1 = .ok st₀ := by
    simp [HeapState.evalIncRef, E₂, VarEnv.bind, bkt, e5, hesp, hinc]
  rw [evalCodeRt_incRef hinc']
  have h25 : evalExprRt (withArrays arch rt) E₂ st₀ (.allocCtor 0 [] []) (T fuel (D + 1)) =
      .ok (.tuple [.u64 0], st₀) := rfl
  rw [evalCodeRt_letBind_ok h25]
  let st₀' := st₀.setObjRc p 1
  have hrc₀' : ∀ x, st₀'.getObjRefCount x = st.getObjRefCount x := fun x => by
    by_cases hxp : x = p
    · subst hxp; rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_self _ _ _ (by decide), hp1]
    · rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_ne _ _ hxp, hother₀ x hxp]
  have hf₀' : ∀ x, st₀'.findHeapObj x = st.findHeapObj x := fun x => by
    rw [LeanNative.Proofs.H3.StringSoundness.find_setObjRc _ _ _ _ (by decide), hf₀]
  have hrd₀ : st₀.readArr a = .ok (es, c) := by
    rw [readArr_congr (hother₀ a (fun h => hai (h ▸ hpi))) (hf₀ a)]; exact hrd
  have hdec₀ : decRefVal st₀ (es.getD i .unit) = .ok st₀' := by
    have hg : es.getD i .unit = .objPtr p := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', hesp]
    rw [hg]; simp only [decRefVal]
    rw [decRefObj_shared (by rw [hself₀, hp1]; decide), hself₀, hp1]
  have hcap : es.length ≤ c.toNat := (arr?_tag (readArr_inv hrd).2.choose_spec.2).2.2.2
  let nilV : Val := .tuple [.u64 0]
  let st₃ := st₀'.writeArr a (es.set i nilV) c
  let E₃ := E₂.bind 25 nilV
  have h26 : evalExprRt (withArrays arch rt) E₃ st₀ (lowerArrCall .fset [bkts, idxB, 25])
      (T fuel (D + 1)) = .ok (.objPtr a, st₃) := by
    rw [evalExprRt_lowerArrCall arch rt .fset E₃ st₀ _ [.objPtr a, .u64 (tagSmallWord i), nilV]
      (by simp [evalVarList, E₃, E₂, VarEnv.bind, bkts, idxB, e0, e4])]
    exact fset_excl_explicit hrd₀ (by rw [hother₀ a (fun h => hai (h ▸ hpi)), h1])
      (idxOf_box arch hns) hi' hdec₀
  rw [evalCodeRt_letBind_ok h26]
  have hrc₃ : ∀ x, st₃.getObjRefCount x = st.getObjRefCount x := fun x => by
    rw [writeArr_rc, hrc₀']
  have hf₃ : ∀ x, x ≠ a → st₃.findHeapObj x = st.findHeapObj x := fun x hx' => by
    rw [writeArr_find_ne _ _ _ hx', hf₀']
  have hrd₃ : st₃.readArr a = .ok (es.set i nilV, c) :=
    writeArr_read (by rw [readArr_congr (hrc₀' a) (hf₀' a)]; exact hrd) (by simpa using hcap)
  -- the in-place walk
  have hch₃ : ChainRep ev st₃ (bs[i]'hi) (es[i]'hi') (css[i]'hic) := hch.mono fun q hq =>
    live_congr (hrc₃ q) (hf₃ q (fun h => hai (h ▸ hq)))
  obtain ⟨bold, v', st₄, r, cs', hwalk, hget, hrep₄, hsub, hr, hrn, hn₄, hr0, hrc₄, hf₄⟩ :=
    acErase_run ev fuel k (bs[i]'hi) _ _ D st₃ hch₃ (nodup_of_flatten hx.nodup hic)
      (VisitExcl.of_all k hch₃ fun q hq => by rw [hrc₃]; exact hx.excl q (mem_flatten_of hic hq))
      hc (hdep _ hi)
  let E₄ := E₃.bind 26 (.objPtr a)
  have h27 : evalExprRt (withArrays arch rt) E₄ st₃ (.call acEraseName [bkt, key] .taggedPtr)
      (T fuel (D + 1)) = .ok (.tuple [v', ev bold], st₄) := by
    rw [evalExprRt_localCall, evalExpr_selfCall
      (show E₄ bkt = some (es[i]'hi') by simp [E₄, E₃, E₂, VarEnv.bind, bkt, e5])
      (show E₄ key = some (.u64 k) by simp [E₄, E₃, E₂, VarEnv.bind, key, e6])
      (by decide) (T_erase fuel D), hwalk]
  rw [evalCodeRt_letBind_ok h27]
  let E₅ := E₄.bind 27 (.tuple [v', ev bold])
  have h28 : evalExprRt (withArrays arch rt) E₅ st₄ (.projTuple 27 0) (T fuel (D + 1)) =
      .ok (v', st₄) := by
    simp only [evalExprRt]; exact evalExpr_proj (vs := [v', ev bold]) (by simp [E₅]) rfl
  rw [evalCodeRt_letBind_ok h28]
  have h22 : evalExprRt (withArrays arch rt) (E₅.bind 28 v') st₄ (.projTuple 27 1) (T fuel (D + 1)) =
      .ok (ev bold, st₄) := by
    simp only [evalExprRt]; exact evalExpr_proj (vs := [v', ev bold]) (by simp [E₅, VarEnv.bind]) rfl
  rw [evalCodeRt_letBind_ok h22]
  -- store the new chain
  have har : a ≠ r := fun h => hai (h ▸ hr)
  have hrd₄ : st₄.readArr a = .ok (es.set i nilV, c) := by
    rw [readArr_congr (hrc₄ a har) (hf₄ a hai)]; exact hrd₃
  let st₅ := st₄.writeArr a (es.set i v') c
  let E₇ := (E₅.bind 28 v').bind 22 (ev bold)
  have h29 : evalExprRt (withArrays arch rt) E₇ st₄ (lowerArrCall .fset [26, idxB, 28])
      (T fuel (D + 1)) = .ok (.objPtr a, st₅) := by
    rw [evalExprRt_lowerArrCall arch rt .fset E₇ st₄ _ [.objPtr a, .u64 (tagSmallWord i), v']
      (by simp [evalVarList, E₇, E₅, E₄, E₃, E₂, VarEnv.bind, idxB, e4])]
    have := fset_excl_explicit (v := v') hrd₄ (by rw [hrc₄ a har, hrc₃, h1]) (idxOf_box arch hns)
      (by simpa using hi') (st₂ := st₄)
      (by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi', decRefVal, nilV, Val.owns])
    rw [this, List.set_set]
  rw [evalCodeRt_letBind_ok h29]
  let E₈ := E₇.bind 29 (.objPtr a)
  have h16 : evalScalarExpr E₈ se = .ok (.u64 W) := hse E₈ (by simp [E₈, E₇, E₅, E₄, E₃, E₂,
    VarEnv.bind, szv, e9])
  rw [evalCodeRt_letBind_ok (evalExprRt_scalar_ok h16)]
  let E₉ := E₈.bind 16 (.u64 W)
  have hE9 : evalVarList E₉ [16, 29] = .ok [.u64 W, .objPtr a] := by
    simp [evalVarList, E₉, E₈, VarEnv.bind]
  rw [evalCodeRt_letBind_ok (evalExprRt_allocCtor hE9 (by simp) (by simp [Val.wfField]))]
  have hn₅ : st₅.nextId = st.nextId := by
    show st₄.nextId = _
    rw [hn₄]; exact hn₀
  let st₆ := (st₅.allocHeapCtor 0 [.u64 W, .objPtr a] []).2
  have hfst : (st₅.allocHeapCtor 0 [.u64 W, .objPtr a] []).1 = st.nextId + 1 := by
    rw [alloc_fst, hn₅]
  rw [hfst]
  -- framing
  have hne : ∀ x, x ≤ st.nextId → x ≠ st₅.nextId + 1 := fun x hx' => by rw [hn₅]; omega
  have hrc₆ : ∀ x, x ≤ st.nextId → x ≠ r → st₆.getObjRefCount x = st.getObjRefCount x :=
    fun x hx' hxr => by rw [alloc_rc_ne _ _ _ _ (hne x hx'), writeArr_rc, hrc₄ x hxr, hrc₃]
  have hframe : ∀ q, q ≤ st.nextId → q ≠ a → q ≠ r → q ∉ css[i]'hic →
      st₆.liveHeapObj q = st.liveHeapObj q := fun q hq hqa hqr hqi => by
    rw [alloc_live_ne _ _ _ _ (hne q hq), writeArr_liveHeapObj_ne _ _ _ hqa,
      live_congr (hrc₄ q hqr) (hf₄ q hqi), live_congr (hrc₃ q) (hf₃ q hqa)]
  have hcap' : (es.set i v').length ≤ c.toNat := by simpa using hcap
  have hrd₆ : st₆.readArr a = .ok (es.set i v', c) := by
    rw [alloc_readArr_ne _ _ _ _ (hne a haN)]; exact writeArr_read hrd₄ hcap'
  have hrI : ChainRep ev st₆ ((bs[i]'hi).erase k) v' cs' := hrep₄.mono fun q hq => by
    have hqi : q ∈ css[i]'hic := hsub.subset hq
    rw [alloc_live_ne _ _ _ _ (hne q (hcellN q (mem_flatten_of hic hqi)))]
    exact writeArr_liveHeapObj_ne _ _ _ (fun h => hai (by rw [← h]; exact hqi))
  let bs' := bs.set i ((bs[i]'hi).erase k) hi
  have hsz' : bs'.size = bs.size := Array.size_set ..
  have hrj : ∀ j (hj : j < css.length), j ≠ i → r ∉ css[j] := fun j hj hji =>
    disjoint_of_nodup hx.nodup hic hj (Ne.symm hji) hr
  have hchain' : ∀ j (h₁ : j < bs'.size) (h₂ : j < (es.set i v').length)
      (h₃ : j < (css.set i cs').length), ChainRep ev st₆ bs'[j] (es.set i v')[j] (css.set i cs')[j] := by
    intro j h₁ h₂ h₃
    by_cases hj : j = i
    · subst hj; simp only [bs', Array.getElem_set_self, List.getElem_set_self]; exact hrI
    · have hj₁ : j < bs.size := hsz' ▸ h₁
      have hj₃ : j < css.length := by simpa using h₃
      have hj₂ : j < es.length := by simpa using h₂
      simp only [bs', Array.getElem_set_ne hi hj₁ (Ne.symm hj), List.getElem_set_ne (Ne.symm hj)]
      exact (hx.chain j hj₁ hj₂ hj₃).mono fun q hq => hframe q (hcellN q (mem_flatten_of hj₃ hq))
        (hcells_ne_a j hj₃ hj₁ hj₂ q hq) (fun h => hrj j hj₃ hj (h ▸ hq))
        (disjoint_of_nodup hx.nodup hj₃ hic hj hq)
  have hsubF : (css.set i cs').flatten.Sublist css.flatten :=
    flatten_set_sublist css i hic cs' (by rw [hcsp] at hsub ⊢; exact hsub)
  have hrF : r ∉ (css.set i cs').flatten := fun h => by
    rcases mem_flatten_set h with h | ⟨j, hj, hji, hq⟩
    · exact hrn h
    · exact hrj j hj hji hq
  refine ⟨bold, st₆, v', cs', r, hget, evalCodeRt_decRef_ret (by simp [E₉, E₈, E₇, VarEnv.bind])
    (VarEnv.bind_self _ _ _), ?_⟩
  refine ⟨?_, ⟨⟨c, hrd₆⟩, by simp [hlen], fun j h₁ h₂ => ?_, fun j hj => ?_,
      by rw [hsz']; exact hs, by rw [hsz']; exact hU⟩,
    ⟨by simp [hx.clen], hchain', hsubF.nodup hx.nodup, fun q hq => ?_⟩, ?_, ?_,
    by rw [alloc_nextId, hn₅], ⟨mem_flatten_of hic hr, hrF, ?_⟩, hsubF, hrc₆,
    fun id o hid hida ho => ?_⟩
  · have := alloc_live_self st₅ 0 [.u64 W, .objPtr a] []; rw [hn₅] at this; exact this
  · exact (hchain' j h₁ h₂ (by simp [hx.clen]; exact hsz' ▸ h₁)).toListRep
  · by_cases hji : j = i
    · subst hji; simp only [Array.getElem_set_self]
      exact Nat.lt_of_le_of_lt (erase_length_le k _) (hdep j hi)
    · simp only [Array.getElem_set_ne hi (hsz' ▸ hj) (Ne.symm hji)]; exact hdep j (hsz' ▸ hj)
  · have hqF := hsubF.subset hq
    rw [hrc₆ q (hcellN q hqF) (fun h => hrF (h ▸ hq))]; exact hx.excl q hqF
  · rw [hrc₆ a haN har, h1]
  · have := LeanNative.Proofs.H3.StringSoundness.rc_alloc_self st₅ 0 [.u64 W, .objPtr a] []
    rw [alloc_fst, hn₅] at this; exact this
  · rw [alloc_rc_ne _ _ _ _ (hne r (hcellN r (mem_flatten_of hic hr))), writeArr_rc]; exact hr0
  · have hidN := LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hhb ho
    rw [hframe id hidN hida (fun h => hid (h ▸ mem_flatten_of hic hr))
      (fun h => hid (mem_flatten_of hic h))]; exact ho

/-! ### Layer I: whole-map statements -/

theorem erase_size {β : Type} (m : Raw₀ UInt64 (fun _ => β)) (k : UInt64) (hc : m.contains k = true) :
    (m.erase k).1.size = m.1.size - 1 := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  rw [std_erase_present size bs hpos k hc]

/-- The boxed size word computed by `predBoxExpr` is `lean_box` of the erased map's size. -/
theorem predBox_erase {β : Type} {arch : TargetArch} (m : Raw₀ UInt64 (fun _ => β)) (k : UInt64)
    (hc : m.contains k = true) (hs : m.1.size ≤ maxSmallNat arch) (E : VarEnv)
    (hE : E szv = some (.u64 (tagSmallWord m.1.size))) :
    evalScalarExpr E predBoxExpr = .ok (.u64 (tagSmallWord (m.erase k).1.size)) := by
  rw [erase_size m k hc]; exact eval_predBox hs hE

/-- Layer I: the key-present branch of `eraseWith (eraseHitWith se)` on a whole `Raw₀` (any size
expression `se` evaluating to `W`) ends in `lean_dec` of `Raw₀.Const.get? m k` from an
`ErasePre` heap over `(m.erase k).1.buckets`. -/
theorem erase_core {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord m.1.size))) (se : ScalarExpr) (W : UInt64)
    (hse : ∀ E : VarEnv, E szv = some (.u64 (tagSmallWord m.1.size)) → evalScalarExpr E se = .ok (.u64 W))
    (hc : m.contains k = true) :
    ∃ bold st₂ es' css' r, Raw₀.Const.get? m k = some bold ∧
      evalCodeRt (withArrays arch rt) fuel env st (eraseWith (eraseHitWith se)) (T fuel (D + 1)) =
        relOut st₂ (ev bold) (.objPtr (st.nextId + 1)) ∧
      ErasePre ev arch (m.erase k).1.buckets W st st₂ a D es' css css' r := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  have hc' : (bs[(mkIdx bs.size hpos k).1.toNat]'(mkIdx bs.size hpos k).2).contains k = true := hc
  obtain ⟨bold, st₂, v', cs', r, hget, hrun, hP⟩ :=
    eraseHit_run arch rt fuel D ev bs hpos hhb hm hx h1 env k size hbk hk hsz se W hse _ rfl
      (mkIdx bs.size hpos k).2 hc'
  refine ⟨bold, st₂, es.set (mkIdx bs.size hpos k).1.toNat v',
    css.set (mkIdx bs.size hpos k).1.toNat cs', r, by rw [get?_of_bucket]; exact hget, hrun, ?_⟩
  rw [std_erase_present size bs hpos k hc']; exact hP

/-- Layer I: on the key-absent path `eraseWith` only allocates a fresh map cell holding the same
size word and the same array; nothing else changes. -/
theorem eraseAbsent_core {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} {a : Nat} {es : List Val}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord m.1.size))) (hit : LNIRCode)
    (hn : m.contains k = false) :
    evalCodeRt (withArrays arch rt) fuel env st (eraseWith hit) (T fuel (D + 1)) =
      .ok (.objPtr (st.nextId + 1),
        (st.allocHeapCtor 0 [.u64 (tagSmallWord m.1.size), .objPtr a] []).2) := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  obtain ⟨env', hfr', -, -, hrun⟩ := eraseWith_select arch rt fuel D ev bs hpos hm env k hbk hk hit
    _ rfl (mkIdx bs.size hpos k).2 (by rw [hm.len]; exact (mkIdx bs.size hpos k).2)
  rw [hrun, show (bs[(mkIdx bs.size hpos k).1.toNat]'_).contains k = false from hn,
    evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hbk'' : env' bkts = some (.objPtr a) := by
    rw [hfr' bkts (by decide) (by decide) (by decide) (by decide) (by decide), hbk]
  have hsz' : env' szv = some (.u64 (tagSmallWord size)) := by
    rw [hfr' szv (by decide) (by decide) (by decide) (by decide) (by decide), hsz]
  have hE : evalVarList (env'.bind 10 (.bool false)) [szv, bkts] =
      .ok [.u64 (tagSmallWord size), .objPtr a] := by
    simp [evalVarList, VarEnv.bind, szv, bkts, show env' 9 = _ from hsz', show env' 0 = _ from hbk'']
  rw [evalCodeRt_letBind_ok (evalExprRt_allocCtor hE (by simp) (by simp [Val.wfField])), alloc_fst]
  simp [evalCodeRt, VarEnv.bind]

/-- Layer I: with ids bounded by `nextId`, the map cell allocated at `st.nextId + 1` is fresh: it
is not the array, every object live in `st` keeps its identity and contents, and the buckets are
still represented. (Without `HeapIdsBounded` the exact `allocHeapCtor` equation still holds, but
`nextId + 1` may collide with an existing id, so no freshness follows.) -/
theorem allocCell_fresh {β : Type} {ev : β → Val} {arch : TargetArch} {st : HeapState}
    (hhb : HeapIdsBounded st) {bs : Array (AssocList UInt64 (fun _ => β))} {a D : Nat}
    {es : List Val} (hm : BucketsRep ev st arch bs a D es) (fs : List Val) :
    a ≠ st.nextId + 1 ∧
      (∀ id o, st.liveHeapObj id = .ok o → (st.allocHeapCtor 0 fs []).2.liveHeapObj id = .ok o) ∧
      BucketsRep ev (st.allocHeapCtor 0 fs []).2 arch bs a D es := by
  obtain ⟨⟨c, hrd⟩, hlen, hel, hdep, hs, hU⟩ := hm
  have haN : a ≠ st.nextId + 1 := fun h => by
    have := rc_ne_zero_le_nextId hhb (readArr_inv hrd).1; omega
  have hpres : ∀ id o, st.liveHeapObj id = .ok o → (st.allocHeapCtor 0 fs []).2.liveHeapObj id = .ok o :=
    fun id o ho => by
      have := LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hhb ho
      rw [alloc_live_ne _ _ _ _ (by omega)]; exact ho
  refine ⟨haN, hpres, ⟨⟨c, by rw [alloc_readArr_ne _ _ _ _ haN]; exact hrd⟩, hlen,
    fun i h₁ h₂ => ListRep_mono (fun id o _ => hpres id o) _ _ (hel i h₁ h₂), hdep, hs, hU⟩⟩

/-- Layer I: a shared bucket array (count `> 1`) on the key-present path reaches `unreachable`
for any hit continuation guarded by `isExclusive bkts` (the copying path is not lowered). -/
theorem eraseShared_core {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} {a : Nat} {es : List Val}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (h2 : 1 < st.getObjRefCount a) (env : VarEnv)
    (k : UInt64) (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (se : ScalarExpr) (hc : m.contains k = true) :
    evalCodeRt (withArrays arch rt) fuel env st (eraseWith (eraseHitWith se)) (T fuel (D + 1)) =
      .error (.typeError "reached unreachable code") := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  obtain ⟨env', hfr', -, -, hrun⟩ := eraseWith_select arch rt fuel D ev bs hpos hm env k hbk hk _
    _ rfl (mkIdx bs.size hpos k).2 (by rw [hm.len]; exact (mkIdx bs.size hpos k).2)
  rw [hrun, show (bs[(mkIdx bs.size hpos k).1.toNat]'_).contains k = true from hc,
    evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  rw [eraseHitWith]
  have hbk'' : env' bkts = some (.objPtr a) := by
    rw [hfr' bkts (by decide) (by decide) (by decide) (by decide) (by decide), hbk]
  have hb1 : (env'.bind 10 (.bool true)) bkts = some (.objPtr a) :=
    (VarEnv.bind_ne env' 10 bkts _ (by decide)).trans hbk''
  have h24 : evalExprRt (withArrays arch rt) (env'.bind 10 (.bool true)) st (.isExclusive bkts)
      (T fuel (D + 1)) = .ok (.bool false, st) := evalExpr_isExcl_shared (funcs := T fuel (D + 1)) hb1 h2
  rw [evalCodeRt_letBind_ok h24, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp [evalCodeRt]

/-- Layer I: `lean_box (n - 1) ≠ lean_box n` for `0 < n` small. -/
theorem box_pred_ne {arch : TargetArch} {n : Nat} (hs : n ≤ maxSmallNat arch) (hn : 0 < n) :
    tagSmallWord n ≠ tagSmallWord (n - 1) := fun h =>
  absurd (LeanNative.Proofs.H3.Nat.tagSmallWord_injective hs (by omega) h) (by omega)

/-- Layer I: two `lean_dec v; return p` runs with non-owning `v` that return the cell `p`
holding size words `W₁ ≠ W₂` succeed with observably different cells. -/
theorem cells_differ {s₁ s₂ : HeapState} {v₁ v₂ : Val} {p a : Nat} {W₁ W₂ : UInt64}
    {R₁ R₂ : Except UBError (Val × HeapState)} (h₁ : v₁.owns = false) (h₂ : v₂.owns = false)
    (hr₁ : R₁ = relOut s₁ v₁ (.objPtr p)) (hr₂ : R₂ = relOut s₂ v₂ (.objPtr p))
    (hc₁ : s₁.liveHeapObj p = .ok ⟨p, 0, [.u64 W₁, .objPtr a], []⟩)
    (hc₂ : s₂.liveHeapObj p = .ok ⟨p, 0, [.u64 W₂, .objPtr a], []⟩) (hne : W₁ ≠ W₂) :
    ∃ t₁ t₂ o₁ o₂, R₁ = .ok (.objPtr p, t₁) ∧ R₂ = .ok (.objPtr p, t₂) ∧
      t₁.liveHeapObj p = .ok o₁ ∧ t₂.liveHeapObj p = .ok o₂ ∧ o₁.objFields ≠ o₂.objFields := by
  refine ⟨s₁, s₂, _, _, by rw [hr₁, relOut, release_nonOwning h₁], by rw [hr₂, relOut,
    release_nonOwning h₂], hc₁, hc₂, fun h => hne ?_⟩
  simpa using (List.cons.inj h).1

/-! ### Layer II: final statements (`erase` refines `Std`) -/

/-- **`Raw₀.erase` refinement, key present** (`UInt64` keys), **pre-release**: on a map whose
array **and every represented chain cell** are exclusive (`ExclRep`) and whose size is small, the
lowered `eraseCode` returns `lean_dec (Raw₀.Const.get? m k)` applied to an `ErasePre` heap: a
fresh map cell holding `lean_box((m.erase k).1.size)` and the same array, which represents
`(m.erase k).1.buckets`; exactly the cell that held `k` is freed (shell only). Nothing is stated
about the heap *after* that release (it may recursively free the old value's children). -/
theorem erase_refines {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord m.1.size))) (hs : m.1.size ≤ maxSmallNat arch)
    (hc : m.contains k = true) :
    ∃ bold st₂ es' css' r, Raw₀.Const.get? m k = some bold ∧
      evalCodeRt (withArrays arch rt) fuel env st eraseCode (T fuel (D + 1)) =
        relOut st₂ (ev bold) (.objPtr (st.nextId + 1)) ∧
      ErasePre ev arch (m.erase k).1.buckets (tagSmallWord (m.erase k).1.size) st st₂ a D es' css
        css' r :=
  erase_core arch rt fuel D ev m hhb hm hx h1 env k hbk hk hsz predBoxExpr _
    (predBox_erase m k hc hs) hc

/-- **Final state, unboxed (non-owning) values**: the release is the identity. -/
theorem erase_refines_scalar {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (hown : ∀ x, (ev x).owns = false)
    (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord m.1.size))) (hs : m.1.size ≤ maxSmallNat arch)
    (hc : m.contains k = true) :
    ∃ st₂ es' css' r, evalCodeRt (withArrays arch rt) fuel env st eraseCode (T fuel (D + 1)) =
        .ok (.objPtr (st.nextId + 1), st₂) ∧
      ErasePre ev arch (m.erase k).1.buckets (tagSmallWord (m.erase k).1.size) st st₂ a D es' css
        css' r := by
  obtain ⟨bold, st₂, es', css', r, -, hrun, hP⟩ := erase_refines arch rt fuel D ev m hhb hm hx h1 env k hbk hk hsz hs hc
  exact ⟨st₂, es', css', r, by rw [hrun, relOut, release_nonOwning (hown bold)], hP⟩

/-- **Key absent**: `erase` returns a fresh map cell with the same size word and the same array
(`Raw₀.erase m k = m`); the only heap change is that allocation. -/
theorem erase_absent_refines {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} {a : Nat} {es : List Val}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord m.1.size))) (hn : m.contains k = false) :
    Raw₀.erase m k = m ∧ evalCodeRt (withArrays arch rt) fuel env st eraseCode (T fuel (D + 1)) =
      .ok (.objPtr (st.nextId + 1),
        (st.allocHeapCtor 0 [.u64 (tagSmallWord m.1.size), .objPtr a] []).2) :=
  ⟨std_erase_absent m k hn, eraseAbsent_core arch rt fuel D ev m hm env k hbk hk hsz _ hn⟩

/-- **Key absent, fresh result** (needs `HeapIdsBounded`): the returned cell is fresh and
distinct from the array, the old heap is preserved and the result still represents `m`. -/
theorem erase_absent_fresh {β : Type} {ev : β → Val} {arch : TargetArch} {st : HeapState}
    (hhb : HeapIdsBounded st) (m : Raw₀ UInt64 (fun _ => β)) {a D : Nat} {es : List Val}
    (hm : BucketsRep ev st arch m.1.buckets a D es) :
    a ≠ st.nextId + 1 ∧
      (∀ id o, st.liveHeapObj id = .ok o →
        (st.allocHeapCtor 0 [.u64 (tagSmallWord m.1.size), .objPtr a] []).2.liveHeapObj id = .ok o) ∧
      BucketsRep ev (st.allocHeapCtor 0 [.u64 (tagSmallWord m.1.size), .objPtr a] []).2 arch
        m.1.buckets a D es :=
  allocCell_fresh hhb hm _

/-- A shared bucket array on the key-present path fails closed: `eraseCode` reaches
`unreachable` instead of mutating a shared array. -/
theorem erase_sharedArray_failClosed {β : Type} (arch : TargetArch) (rt : RuntimeTable)
    (fuel D : Nat) (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState}
    {a : Nat} {es : List Val} (hm : BucketsRep ev st arch m.1.buckets a D es)
    (h2 : 1 < st.getObjRefCount a) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k)) (hc : m.contains k = true) :
    evalCodeRt (withArrays arch rt) fuel env st eraseCode (T fuel (D + 1)) =
      .error (.typeError "reached unreachable code") :=
  eraseShared_core arch rt fuel D ev m hm h2 env k hbk hk predBoxExpr hc

/-- **Mutant separated (pre-release)**: an `erase` that keeps the size word writes
`lean_box(m.1.size)` into the fresh map cell of its pre-release heap, which differs from
`lean_box((m.erase k).1.size)` when the stored size is positive and small. `0 < m.1.size` is a
premise (it is not derived from `contains` without `WFImp`). This is a separation of pre-release
heaps only: for an owning payload both runs may end in the same release error, so it is not a
statement about the observable result; see `mutantEraseNoDec_killed_scalar`. -/
theorem mutantEraseNoDec_separated {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord m.1.size))) (hs : m.1.size ≤ maxSmallNat arch)
    (hc : m.contains k = true) (hne : 0 < m.1.size) :
    ∃ bold st₂ es' css' r, evalCodeRt (withArrays arch rt) fuel env st mutantEraseNoDec
        (T fuel (D + 1)) = relOut st₂ (ev bold) (.objPtr (st.nextId + 1)) ∧
      ErasePre ev arch (m.erase k).1.buckets (tagSmallWord m.1.size) st st₂ a D es' css css' r ∧
      tagSmallWord m.1.size ≠ tagSmallWord (m.erase k).1.size := by
  obtain ⟨bold, st₂, es', css', r, -, hrun, hP⟩ := erase_core arch rt fuel D ev m hhb hm hx h1 env k
    hbk hk hsz (.var szv) (tagSmallWord m.1.size) (fun E hE => by simp [evalScalarExpr, hE]) hc
  exact ⟨bold, st₂, es', css', r, hrun, hP, by rw [erase_size m k hc]; exact box_pred_ne hs hne⟩

/-- **Mutant killed, observably, for non-owning values**: both runs succeed (release is the
identity) and return the cell at `st.nextId + 1`, whose size fields differ. Positive stored size
is a premise. -/
theorem mutantEraseNoDec_killed_scalar {β : Type} (arch : TargetArch) (rt : RuntimeTable)
    (fuel D : Nat) (ev : β → Val) (hown : ∀ x, (ev x).owns = false)
    (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (hx : ExclRep ev st m.1.buckets es css)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hsz : env szv = some (.u64 (tagSmallWord m.1.size))) (hs : m.1.size ≤ maxSmallNat arch)
    (hc : m.contains k = true) (hne : 0 < m.1.size) :
    ∃ s₁ s₂ o₁ o₂,
      evalCodeRt (withArrays arch rt) fuel env st eraseCode (T fuel (D + 1)) =
        .ok (.objPtr (st.nextId + 1), s₁) ∧
      evalCodeRt (withArrays arch rt) fuel env st mutantEraseNoDec (T fuel (D + 1)) =
        .ok (.objPtr (st.nextId + 1), s₂) ∧
      s₁.liveHeapObj (st.nextId + 1) = .ok o₁ ∧ s₂.liveHeapObj (st.nextId + 1) = .ok o₂ ∧
      o₁.objFields ≠ o₂.objFields := by
  obtain ⟨b₁, s₁, _, _, _, -, hr₁, hP₁⟩ := erase_refines arch rt fuel D ev m hhb hm hx h1 env k hbk hk hsz hs hc
  obtain ⟨b₂, s₂, _, _, _, hr₂, hP₂, hne'⟩ :=
    mutantEraseNoDec_separated arch rt fuel D ev m hhb hm hx h1 env k hbk hk hsz hs hc hne
  exact cells_differ (hown b₁) (hown b₂) hr₁ hr₂ hP₁.cell hP₂.cell (Ne.symm hne')

end LeanNative.Proofs.H3.HashMapErase
