import LeanNative.Proofs.H3.HashMapErase

/-!
# H3.2-A2 slice 6c: resize (`expand`) refinement (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

Proved here, under explicit ownership premises only (exclusive array and exclusive cells):
`hm_ac_len` computes `AssocList.length` (`acLen_run`); a generic `seqFor` invariant
(`evalSeqLoop_inv`) and the `fill` prefix (`fill_then`); the exact `Std` bridge `expand_eq_model` /
`expandIfNecessary_grow` / `std_insert_grow` (bucket-for-bucket, not up to permutation); the relink
and move loops against `expandModel` (`relinkLoop_run`, `moveLoop_run`); their composition into the
whole `expandThen` block, including the release of the old all-nil source (`expandThen_run`); and the
growing `insert` (`insert_refines_grow`: commit, `expandThen`, `Raw.mk`, against `Raw₀.insert`).
The `_bnd` versions add `HeapIdsBounded` (and, for the insert, `ExclRep`) of the result; the base
`89f88b56` names and statements (and `MoveInv`'s constructor, `HashMapErase.scratch_frame`) are kept
as derived wrappers. After a growing insert, a second insert on the returned heap refines the double
`Raw₀.insert` whether it grows again or fits, with no load premise on it (`insert_grow_then`, and
`insert_grow_take_then` after the handoff `takeThen`, which consumes an exclusive returned cell,
moving its fields into `szv` / `bkts` and freeing only the shell, `takeThen_run`); both split on the
load test via `insert_refines_any`. The earlier branch-specific forms (`insert_grow_grow`,
`insert_grow_take_insert`, `insert_grow_take_grow`) are kept with their statements. Not covered: more than two successive inserts, a closed full heap-premise
witness, shared-map (non-exclusive) success, native / G2 and the G5 mutant. Mutation evidence for this
slice is limited to the `#guard` discrimination noted in the PR; no mutant theorem is stated here.
-/

namespace LeanNative.Proofs.H3.HashMapResize

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.HashMapSoundness LeanNative.Proofs.H3.HashMapLookup
open LeanNative.Proofs.H3.HashMapInsert LeanNative.Proofs.H3.HashMapReplace LeanNative.Proofs.H3.HashMapErase
open LeanNative.Proofs.H3.ArraySoundness
open Std.DHashMap.Internal

theorem T_len (fuel d : Nat) :
    T fuel (d + 1) acLenName = some (evalDeclWith fuel (T fuel d) acLenDecl) := by
  simp [T, recFuncTable, moduleFuncTableWith, hmDecls, acSetDecl, acEraseDecl, acContainsDecl,
    acGetDecl, acLenDecl, acContainsName, acGetName, acSetName, acEraseName, acLenName]

/-- One-argument non-builtin call through the module table. -/
theorem evalExpr_call1 {env : VarEnv} {st : HeapState} {funcs : FuncTable} {f : String}
    {x : VarId} {a : Val} {ty : LNIRType} {F : FnSem} (hx : env x = some a)
    (hnb : f ∉ builtinCallNames) (hf : funcs f = some F) :
    evalExpr env st (.call f [x] ty) funcs = F [a] st := by
  simp only [builtinCallNames, List.mem_cons, not_or] at hnb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hnb
  simp [evalExpr, evalVarList, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hf]

/-- **`hm_ac_len` computes `AssocList.length`** (borrowed walk, heap unchanged). -/
theorem acLen_run {β : Type} (ev : β → Val) (st : HeapState) (fuel : Nat) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (d : Nat), ListRep ev st l v → l.length < d →
      evalDeclWith fuel (T fuel d) acLenDecl [v] st = .ok (.u64 l.length.toUInt64, st)
  | .nil, v, d, hv, _ => by
    simp only [ListRep] at hv; subst hv
    rfl
  | .cons k' b t, v, d, hv, hd => by
    obtain ⟨p, o, tv, rfl, ho, htag, hf, ht⟩ := hv
    obtain ⟨d, rfl, hlen⟩ := depth_pred hd
    have ih := acLen_run ev st fuel t tv d ht hlen
    let e0 : VarEnv := VarEnv.empty.bind lv (.objPtr p)
    show evalCode fuel e0 st acLenBody _ = _
    rw [acLenBody, evalCode_letBind_ok (evalExpr_ctorTag_obj rfl ho),
      evalCode_letBind_ok (evalExpr_eqConst (VarEnv.bind_self _ _ _)), evalCode_ite_bool (VarEnv.bind_self _ _ _)]
    simp only [htag, show ((1 : Nat).toUInt64 == 0) = false from rfl, Bool.false_eq_true, ite_false]
    rw [evalCode_letBind_ok (evalExpr_ctorGetObj (v := tv) rfl ho (by simp [hf])),
      evalCode_letBind_ok ((evalExpr_call1 (VarEnv.bind_self _ _ _) (by decide) (T_len fuel d)).trans ih)]
    have hl : (AssocList.cons k' b t).length = t.length + 1 := by simp [AssocList.length_eq]
    rw [hl, show (t.length + 1).toUInt64 = t.length.toUInt64 + 1 from UInt64.ofNat_add _ _]
    simp only [evalCode, evalExpr, evalScalarExpr, VarEnv.bind_self]
    rfl

/-- **Generic `seqFor` invariant.** If every step from an `I i` state at index `lo + i`, `i < N`,
yields an `I (i+1)` state, then `n` steps from `I i` with `i + n ≤ N` end in an `I (i + n)` state. -/
theorem evalSeqLoop_inv (I : Nat → Val → HeapState → Prop) (N : Nat) (idxVar accVar : VarId) (env : VarEnv)
    (lo : Nat) (step : VarEnv → HeapState → Except UBError (Val × HeapState))
    (hstep : ∀ i a st, i < N → I i a st → ∃ a' st',
      step ((env.bind idxVar (.u64 (lo + i).toUInt64)).bind accVar a) st = .ok (a', st') ∧ I (i + 1) a' st') :
    ∀ n i a st, i + n ≤ N → I i a st → ∃ a' st',
      evalSeqLoop n (lo + i) idxVar accVar a env st step = .ok (a', st') ∧ I (i + n) a' st'
  | 0, i, a, st, _, h => ⟨a, st, rfl, h⟩
  | n + 1, i, a, st, hn, h => by
    obtain ⟨a₁, st₁, he, h₁⟩ := hstep i a st (by omega) h
    obtain ⟨a', st', hr, h'⟩ :=
      evalSeqLoop_inv I N idxVar accVar env lo step hstep n (i + 1) a₁ st₁ (by omega) h₁
    refine ⟨a', st', ?_, by rwa [show i + (n + 1) = i + 1 + n by omega]⟩
    rw [evalSeqLoop, he]
    simpa [Nat.add_assoc] using hr

/-- Frame step: a write framed outside a fresh id `a > s0.nextId` keeps `HeapExtends s0`. -/
theorem heapExtends_of_other {s0 st st' : HeapState} {a : Nat} (hb : HeapIdsBounded s0)
    (h0 : HeapExtends s0 st) (ha : s0.nextId < a) (hp : HeapPreservesOther a st st') : HeapExtends s0 st' := by
  refine ⟨Nat.le_trans h0.1 hp.1, fun x hx => ?_, fun x o ho => ?_⟩
  · have hxa : x ≠ a := by have := rc_ne_zero_le_nextId hb hx; omega
    rw [hp.2.1 x hxa (by rw [h0.2.1 x hx]; exact hx), h0.2.1 x hx]
  · have hxa : x ≠ a := by have := rc_ne_zero_le_nextId hb (Nat.liveHeapObj_rc_ne_zero ho); omega
    exact hp.2.2 x o hxa (h0.2.2 x o ho)

/-- `fill` loop state after `i` pushes: a fresh exclusive array of `i` nils, capacity in `[i, 2i+2]`. -/
def FillInv (s0 : HeapState) (i : Nat) (a : Val) (st : HeapState) : Prop :=
  ∃ id c, a = .objPtr id ∧ st.readArr id = .ok (List.replicate i (.tuple [.u64 0]), c) ∧
    st.getObjRefCount id = 1 ∧ i ≤ c.toNat ∧ c.toNat ≤ 2 * i + 2 ∧ s0.nextId < id ∧
    HeapIdsBounded st ∧ HeapExtends s0 st

/-- One `fillStep` (`lean_array_push(acc, lean_box(0))`) keeps `FillInv`, for `i < 2^61`. -/
theorem fillStep_inv (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat) (funcs : FuncTable)
    {s0 : HeapState} (hb0 : HeapIdsBounded s0) (env : VarEnv) {i : Nat} (hi : i < 2 ^ 61) {a : Val}
    {st : HeapState} (h : FillInv s0 i a st) (w : Val) :
    ∃ a' st', evalCodeRt (withArrays arch rt) fuel ((env.bind 36 w).bind 37 a) st fillStep funcs = .ok (a', st') ∧
      FillInv s0 (i + 1) a' st' := by
  obtain ⟨id, c, rfl, hr, h1, hlo, hhi, hid, hb, hx⟩ := h
  let e1 := (env.bind 36 w).bind 37 (.objPtr id)
  have hnil : evalExprRt (withArrays arch rt) e1 st (.allocCtor 0 [] []) funcs = .ok (.tuple [.u64 0], st) := by
    simp [evalExprRt, evalExpr, evalVarList]
  have hv : evalVarList (e1.bind 42 (.tuple [.u64 0])) [37, 42] = .ok [.objPtr id, .tuple [.u64 0]] := by
    simp [evalVarList, e1, VarEnv.bind]
  have hret : ∀ q st', evalCodeRt (withArrays arch rt) fuel ((e1.bind 42 (.tuple [.u64 0])).bind 43 (.objPtr q)) st'
      (.ret 43) funcs = .ok (.objPtr q, st') := fun _ _ => by simp [evalCodeRt, VarEnv.bind]
  have hpush := evalExprRt_lowerArrCall arch rt .push _ st _ _ hv funcs
  rw [fillStep, evalCodeRt_letBind_ok hnil]
  have hlen := @List.length_replicate _ i (Val.tuple [.u64 0])
  by_cases hroom : i < c.toNat
  · obtain ⟨hp, hr', h1', hpo⟩ := rt_push_excl arch hr h1 (by omega) (.tuple [.u64 0])
    rw [evalCodeRt_letBind_ok (hpush.trans hp), hret]
    refine ⟨_, _, rfl, id, c, rfl, by rw [hr', List.replicate_succ'], h1', by omega, by omega, hid,
      writeArr_heapIdsBounded hb _ _ _, heapExtends_of_other hb0 hx hid hpo⟩
  · have hc : c.toNat < 2 ^ 63 - 1 := by omega
    obtain ⟨st', hp, hr', h1', -, hpo, hb'⟩ := rt_push_excl_full arch hr h1 (by omega) hb hc (.tuple [.u64 0])
    have he := expandCap_toNat hc
    rw [evalCodeRt_letBind_ok (hpush.trans hp), hret]
    have hle : s0.nextId ≤ st.nextId := hx.1
    refine ⟨_, _, rfl, st.nextId + 1, expandCap c, rfl, by rw [hr', List.replicate_succ'], h1', by omega,
      by omega, by omega, hb', heapExtends_of_other hb0 hx hid hpo⟩

/-- **The `fill` prefix of `expandThen` builds `Array.replicate m .nil`** (encoded): from
`lean_mk_empty_array`, `m < 2^61` pushes of `lean_box(0)` give a fresh exclusive array `id` bound
to `37`; every previously live object keeps its payload and reference count (`HeapExtends`). -/
theorem fill_then (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat) (funcs : FuncTable) {env : VarEnv}
    {st : HeapState} (hb : HeapIdsBounded st) {m : Nat} (hm : m < 2 ^ 61) (h33 : env 33 = some (.u64 m.toUInt64))
    (h34 : env 34 = some (.u64 0)) (k : LNIRCode) :
    ∃ id c st', evalCodeRt (withArrays arch rt) fuel env st (.letBind 35 .objPtr (lowerArrCall .mkEmpty []) <|
        .seqFor 36 34 33 37 35 .objPtr fillStep k) funcs =
      evalCodeRt (withArrays arch rt) fuel ((env.bind 35 (.objPtr (st.allocArr [] 0).1)).bind 37 (.objPtr id)) st' k funcs ∧
      st'.readArr id = .ok (List.replicate m (.tuple [.u64 0]), c) ∧ st'.getObjRefCount id = 1 ∧
      st.nextId < id ∧ HeapIdsBounded st' ∧ HeapExtends st st' := by
  let e1 := env.bind 35 (.objPtr (st.allocArr [] 0).1)
  obtain ⟨hr, h1⟩ := readArr_allocArr st (es := []) (c := 0) (by simp)
  have h0 : FillInv st 0 (.objPtr (st.allocArr [] 0).1) (st.allocArr [] 0).2 :=
    ⟨_, 0, rfl, hr, h1, Nat.le_refl _, by simp, by simp [HeapState.allocArr, HeapState.allocHeapCtor],
      allocArr_heapIdsBounded hb [] 0, allocArr_heapExtends hb [] 0⟩
  obtain ⟨a, st', hl, id, c, rfl, hr', h1', -, -, hid, hb', hx⟩ :=
    evalSeqLoop_inv (FillInv st) m 36 37 e1 0 (fun e s => evalCodeRt (withArrays arch rt) fuel e s fillStep funcs)
      (fun i a s hi h => by simpa using fillStep_inv arch rt fuel funcs hb e1 (by omega) h (.u64 (0 + i).toUInt64))
      m 0 _ _ (by omega) h0
  have hm' : (m.toUInt64).toNat = m := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  refine ⟨id, c, st', ?_, by simpa using hr', h1', hid, hb', hx⟩
  rw [evalCodeRt_letBind_ok (evalExprRt_lowerArrCall arch rt .mkEmpty _ st [] [] rfl funcs)]
  simp only [evalCodeRt, VarEnv.bind_ne _ 35 33 _ rfl, VarEnv.bind_ne _ 35 34 _ rfl, VarEnv.bind_self, h33, h34, hm',
    UInt64.toNat_zero, Nat.sub_zero]
  have hl' := hl
  simp only [e1, HeapState.allocArr, HeapState.allocHeapCtor] at hl' ⊢
  rw [hl']

/-! ### Exact `Std` bridge for `Raw₀.expand`

`Raw₀.expand.go` and its equations are `private` in `Std` (Lean v4.36.0,
`Std/Data/DHashMap/Internal/Defs.lean`); the public `Raw₀.expand.eq_1` already mentions it and the
only public `expand` lemma (`toListModel_expand`) is up to permutation. The two `local` macros
below are the **only** references to it: they name the kernel constant
`_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go` (and its
`eq_def`), so they are **pinned to the v4.36.0 toolchain** (`lean-toolchain`); a Std change of the
private-name mangling fails `go_initial` / `go_step` at compile time, never silently. No axiom or
unchecked code is involved; the adapter theorems are `private` and every public statement uses only
public `Std` names (`Raw₀.expand`, `Raw₀.reinsertAux`, `AssocList.foldl`). -/

open Lean in
/-- Pinned (v4.36.0) kernel name of `Std`'s private `Raw₀.expand.go`, extended by `sfx`. -/
private def stdGoName (sfx : List String) : Name :=
  (["Std", "DHashMap", "Internal", "Raw₀", "expand", "go"] ++ sfx).foldl Name.mkStr
    (Name.mkNum `_private.Std.Data.DHashMap.Internal.Defs 0)

/-- `Std`'s private `Raw₀.expand.go` (pinned to v4.36.0). -/
local macro "stdExpandGo%" : term => return Lean.mkIdent (stdGoName [])

/-- The `eq_def` equation of `Std`'s private `Raw₀.expand.go` (pinned to v4.36.0). -/
local macro "stdExpandGoEq%" : term => return Lean.mkIdent (stdGoName ["eq_def"])

/-- A `Std` bucket array with at least one bucket. -/
abbrev Bkts (β : Type) := { d : Array (AssocList UInt64 (fun _ => β)) // 0 < d.size }

/-- Public model of `expand.go`: reinsert every source bucket, in index order (`reinsertAux` per cell). -/
def expandModel {β : Type} (src : List (AssocList UInt64 (fun _ => β))) (t : Bkts β) : Bkts β :=
  src.foldl (fun t es => es.foldl (Raw₀.reinsertAux hash) t) t

/-- Adapter, initial equation: `expand` is `go 0` on `replicate (2 * size) nil`. -/
private theorem go_initial {β : Type} (d : Array (AssocList UInt64 (fun _ => β))) (hd : 0 < d.size) :
    Raw₀.expand ⟨d, hd⟩ = stdExpandGo% 0 d ⟨Array.replicate (d.size * 2) .nil, by simp; omega⟩ := by
  simp [Raw₀.expand, Array.propagateMark]

/-- Adapter, step equation of `go`. -/
private theorem go_step {β : Type} (i : Nat) (s : Array (AssocList UInt64 (fun _ => β))) (t : Bkts β) :
    stdExpandGo% i s t = if h : i < s.size then
      stdExpandGo% (i + 1) (s.set i .nil) (s[i].foldl (Raw₀.reinsertAux hash) t) else t := by
  rw [stdExpandGoEq%]

private theorem go_model {β : Type} : ∀ (n i : Nat) (s : Array (AssocList UInt64 (fun _ => β))) (t : Bkts β),
    s.size - i = n → stdExpandGo% i s t = expandModel (s.toList.drop i) t
  | 0, i, s, t, hn => by
    rw [go_step, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | n + 1, i, s, t, hn => by
    have hi : i < s.size := by omega
    rw [go_step, dite_eq_left hi, go_model n (i + 1) _ _ (by simp; omega), Array.toList_set,
      List.drop_set_of_lt (by omega), List.drop_eq_getElem_cons (i := i) (by simpa using hi)]
    simp [expandModel]

/-- **Exact `Raw₀.expand`** (bucket-for-bucket): it reinserts the source buckets, in index order,
into `replicate (2 * size) nil`. -/
theorem expand_eq_model {β : Type} (d : Array (AssocList UInt64 (fun _ => β))) (hd : 0 < d.size) :
    Raw₀.expand ⟨d, hd⟩ = expandModel d.toList ⟨Array.replicate (d.size * 2) .nil, by simp; omega⟩ := by
  rw [go_initial, go_model _ 0 _ _ rfl, List.drop_zero]

/-- **Resize branch of `expandIfNecessary`**: past the `4/3` load bound the size is kept and the
buckets are exactly `expandModel` of the old ones. -/
theorem expandIfNecessary_grow {β : Type} (size : Nat) (bs : Array (AssocList UInt64 (fun _ => β)))
    (hpos : 0 < bs.size) (hc : ¬ size * 4 / 3 ≤ bs.size) :
    (Raw₀.expandIfNecessary ⟨⟨size, bs⟩, hpos⟩).1 =
      ⟨size, (expandModel bs.toList ⟨Array.replicate (bs.size * 2) .nil, by simp; omega⟩).1⟩ := by
  rw [Raw₀.expandIfNecessary.eq_1]
  split
  · next h => exact absurd h hc
  · rw [expand_eq_model]

/-- **`Raw₀.insert` with resize** (key absent, past the load bound): the `Std` result is the
cons onto `bs[mkIdx k]`, then exactly `expandModel` of that array (the resize-case counterpart of
`std_insert_absent`). -/
theorem std_insert_grow {β : Type} (size : Nat) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    (k : UInt64) (b : β)
    (hn : (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).contains k = false)
    (hc : ¬ (size + 1) * 4 / 3 ≤ bs.size) :
    (Raw₀.insert ⟨⟨size, bs⟩, hpos⟩ k b).1 = ⟨size + 1, (expandModel (bs.set (mkIdx bs.size hpos (hash k)).1.toNat
        (AssocList.cons k b (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2))
        (mkIdx bs.size hpos (hash k)).2).toList ⟨Array.replicate (bs.size * 2) .nil, by simp; omega⟩).1⟩ := by
  simp only [Raw₀.insert, Array.uset, Array.ugetElem_eq_getElem, hn, Bool.false_eq_true, ite_false]
  rw [expandIfNecessary_grow _ _ _ (by simpa using hc)]
  simp

/-! ### The exclusive-cell relink loop (`relinkStep` `seqFor` = `AssocList.foldl reinsertAux`) -/

theorem reinsertAux_eq {β : Type} (t : Bkts β) (k : UInt64) (b : β) :
    (Raw₀.reinsertAux hash t k b).1 = t.1.set (mkIdx t.1.size t.2 k).1.toNat
      ((t.1[(mkIdx t.1.size t.2 k).1.toNat]'(mkIdx t.1.size t.2 k).2).cons k b) (mkIdx t.1.size t.2 k).2 := by
  obtain ⟨d, hd⟩ := t; rfl

theorem reinsertAux_size {β : Type} (t : Bkts β) (k : UInt64) (b : β) :
    (Raw₀.reinsertAux hash t k b).1.size = t.1.size := by
  rw [reinsertAux_eq]; simp

/-- `lean_inc` of a bucket value, then (after any rc-preserving step) `lean_dec` of it: counts restored. -/
theorem inc_dec_bucket_bnd {st : HeapState} {E : VarEnv} {x : VarId} {v : Val} (hx : E x = some v)
    (hv : v = .tuple [.u64 0] ∨ ∃ q, v = .objPtr q ∧ st.getObjRefCount q ≠ 0) :
    ∃ st₀, st.evalIncRef E x 1 = .ok st₀ ∧ st₀.nextId = st.nextId ∧
      (∀ id, st₀.findHeapObj id = st.findHeapObj id) ∧
      (∀ y, (∀ q, v = .objPtr q → y ≠ q) → st₀.getObjRefCount y = st.getObjRefCount y) ∧
      (HeapIdsBounded st → HeapIdsBounded st₀) ∧
      ∀ σ : HeapState, (∀ y, σ.getObjRefCount y = st₀.getObjRefCount y) →
        ∃ σ', decRefVal σ v = .ok σ' ∧ σ'.nextId = σ.nextId ∧
          (∀ y, σ'.getObjRefCount y = st.getObjRefCount y) ∧ (∀ id, σ'.findHeapObj id = σ.findHeapObj id) ∧
          (HeapIdsBounded σ → HeapIdsBounded σ') := by
  rcases hv with rfl | ⟨q, rfl, hq⟩
  · refine ⟨st, by simp [HeapState.evalIncRef, hx], rfl, fun _ => rfl, fun _ _ => rfl, id, fun σ hσ => ?_⟩
    exact ⟨σ, decRefVal_of_not_owns (by simp [Val.owns]) σ, rfl, hσ, fun _ => rfl, id⟩
  obtain ⟨st₀, hi, hn, hself, hother, hf, -⟩ := incRef_live hq
  refine ⟨st₀, by simp [HeapState.evalIncRef, hx, hi], hn, hf, fun y hy => hother y (hy q rfl),
    fun hb => incRefVals_heapIdsBounded hb (es := [.objPtr q]) (by simp [incRefVals, incRefVal, hi]), fun σ hσ => ?_⟩
  have hgt : 1 < σ.getObjRefCount q := by rw [hσ, hself]; omega
  have hsub : σ.getObjRefCount q - 1 ≠ 0 := by omega
  refine ⟨σ.setObjRc q (σ.getObjRefCount q - 1), by simp [decRefVal, decRefObj_shared hgt],
    by simp [HeapState.setObjRc, hsub], fun y => ?_,
    fun _ => LeanNative.Proofs.H3.StringSoundness.find_setObjRc _ _ _ _ hsub,
    fun hb => setObjRc_nonzero_heapIdsBounded hb (rc_ne_zero_le_nextId hb (by omega)) hsub⟩
  by_cases hy : y = q
  · subst hy; rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_self _ _ _ hsub, hσ, hself]; omega
  · rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_ne _ _ hy, hσ, hother y hy]

theorem chainRep_head {β : Type} {ev : β → Val} {st : HeapState} {l : AssocList UInt64 (fun _ => β)}
    {v : Val} {cs : List Nat} (h : ChainRep ev st l v cs) :
    v = .tuple [.u64 0] ∨ ∃ q, v = .objPtr q ∧ q ∈ cs ∧ st.getObjRefCount q ≠ 0 := by
  cases l with
  | nil => exact .inl h.1
  | cons =>
    obtain ⟨q, o, _, _, rfl, ho, _, _, rfl, _⟩ := h
    exact .inr ⟨q, rfl, List.mem_cons_self .., (liveHeapObj_inv ho).1⟩

/-- A bucket value is nil or a live pointer, distinct from every object outside its chain. -/
theorem chainRep_head_ne {β : Type} {ev : β → Val} {st : HeapState} {l : AssocList UInt64 (fun _ => β)}
    {v : Val} {cs : List Nat} (h : ChainRep ev st l v cs) :
    (v = .tuple [.u64 0] ∨ ∃ q, v = .objPtr q ∧ st.getObjRefCount q ≠ 0) ∧
      ∀ X, X ∉ cs → ∀ q, v = .objPtr q → X ≠ q := by
  rcases chainRep_head h with h | ⟨q, h, hm, h'⟩
  · exact ⟨.inl h, fun _ _ q hq => by rw [hq] at h; cases h⟩
  · refine ⟨.inr ⟨q, h, h'⟩, fun X hX q' hq => ?_⟩
    rw [hq] at h; cases h
    rintro rfl; exact hX hm

/-- Destructuring a pair `x = (a, b)` by `projTuple 0` then `projTuple 1`. -/
theorem evalCodeRt_proj2 {rt : RuntimeTable} {fuel : Nat} {E : VarEnv} {st : HeapState} {funcs : FuncTable}
    {x d₁ d₂ : VarId} {t₁ t₂ : LNIRType} {k : LNIRCode} {a b : Val} (hx : E x = some (.tuple [a, b]))
    (hd : (x == d₁) = false) :
    evalCodeRt rt fuel E st (.letBind d₁ t₁ (.projTuple x 0) <| .letBind d₂ t₂ (.projTuple x 1) k) funcs =
      evalCodeRt rt fuel ((E.bind d₁ a).bind d₂ b) st k funcs := by
  have hx' : (E.bind d₁ a) x = some (.tuple [a, b]) := by rw [VarEnv.bind_ne _ _ _ _ hd]; exact hx
  rw [evalCodeRt_letBind_ok (by simp only [evalExprRt]; exact evalExpr_proj (i := 0) hx rfl),
    evalCodeRt_letBind_ok (by simp only [evalExprRt]; exact evalExpr_proj (i := 1) hx' rfl)]

theorem flatten_set_cons_perm {css : List (List Nat)} {j : Nat} (hj : j < css.length) (p : Nat) :
    (css.set j (p :: css[j])).flatten.Perm (p :: css.flatten) := by
  have hc : css = css.take j ++ css[j] :: css.drop (j + 1) := by simp
  rw [List.set_eq_take_append_cons_drop]; simp only [hj, ↓reduceIte]
  conv => rhs; rw [hc]
  simp only [List.flatten_append, List.flatten_cons, List.cons_append]
  exact List.perm_middle

theorem reinsertAux_getElem {β : Type} (t : Bkts β) (k : UInt64) (b : β) (i : Nat)
    (h : i < (Raw₀.reinsertAux hash t k b).1.size) :
    (Raw₀.reinsertAux hash t k b).1[i] = if (mkIdx t.1.size t.2 k).1.toNat = i then
      (t.1[(mkIdx t.1.size t.2 k).1.toNat]'(mkIdx t.1.size t.2 k).2).cons k b
      else t.1[i]'(reinsertAux_size t k b ▸ h) := by
  simp only [reinsertAux_eq, Array.getElem_set]

/-- The relink loop's target: exclusive array `A` whose slots are the chains of `t` (cells `css`). -/
structure TgtRep {β : Type} (ev : β → Val) (arch : TargetArch) (st : HeapState)
    (t : Array (AssocList UInt64 (fun _ => β))) (A : Nat) (ets : List Val) (css : List (List Nat)) : Prop where
  read : ∃ c, st.readArr A = .ok (ets, c)
  arrRc : st.getObjRefCount A = 1
  len : ets.length = t.size
  clen : css.length = t.size
  chain : ∀ i (h₁ : i < t.size) (h₂ : i < ets.length) (h₃ : i < css.length), ChainRep ev st t[i] ets[i] css[i]
  small : t.size ≤ maxSmallNat arch
  usize : t.size < USize.size

theorem putObj_heapIdsBounded {st : HeapState} (hb : HeapIdsBounded st) {p : Nat} {o' : HeapObj}
    (ho' : o'.id = p) (hp : p ≤ st.nextId) : HeapIdsBounded (putObj st p o') := by
  refine ⟨hb.1, fun o hm => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  show (if q.id == p then o' else q).id ≤ st.nextId
  split
  · rw [ho']; exact hp
  · exact hb.2 q hq

/-- **One relink step** (`relinkStep`) on an exclusive head cell `p = cons k b rest`: the cell is
relinked in place onto target bucket `mkIdx k`, i.e. the target now represents `reinsertAux t k b`
and the accumulator carries `rest`. Counts unchanged; only `p` and `A` are rewritten. -/
theorem relinkStep_run_bnd {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) {st : HeapState} {t : Bkts β} {A : Nat} {ets : List Val} {css : List (List Nat)}
    (hT : TgtRep ev arch st t.1 A ets css) {k : UInt64} {b : β} {rest : AssocList UInt64 (fun _ => β)}
    {p : Nat} {cs : List Nat} (hc : ChainRep ev st (.cons k b rest) (.objPtr p) (p :: cs))
    (hnd : (p :: cs ++ css.flatten).Nodup) (hex : ∀ q ∈ p :: cs ++ css.flatten, st.getObjRefCount q = 1)
    (E : VarEnv) (h50 : E 50 = some (.tuple [.objPtr A, .objPtr p])) :
    ∃ st' tv ets' css', evalCodeRt (withArrays arch rt) fuel E st relinkStep funcs = .ok (.tuple [.objPtr A, tv], st') ∧
      ChainRep ev st' rest tv cs ∧ TgtRep ev arch st' (Raw₀.reinsertAux hash t k b).1 A ets' css' ∧
      (cs ++ css'.flatten).Perm (p :: cs ++ css.flatten) ∧ st'.nextId = st.nextId ∧
      (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ x, x ≠ p → x ≠ A → st'.findHeapObj x = st.findHeapObj x) ∧ (HeapIdsBounded st → HeapIdsBounded st') := by
  obtain ⟨_, o, tv, cs₀, hpv, ho, htag, hf, hcs, hrest⟩ := hc
  cases hpv; cases hcs
  obtain ⟨⟨c, hrd⟩, hA1, hlen, hclen, hch, hs, hU⟩ := hT
  obtain ⟨d, hd⟩ := t
  let j := (mkIdx d.size hd k).1.toNat
  have hj : j < d.size := (mkIdx d.size hd k).2
  have hje : j < ets.length := hlen ▸ hj
  have hjc : j < css.length := hclen ▸ hj
  have hp1 : st.getObjRefCount p = 1 := hex p (List.mem_cons_self ..)
  have hpA : p ≠ A := cell_ne_arr hrd ho htag
  have hjrep : ChainRep ev st d[j] ets[j] css[j] := hch j hj hje hjc
  have hpj : p ∉ css[j] := fun h => by
    have := (List.nodup_cons.mp hnd).1; exact this (List.mem_append_right _ (mem_flatten_of hjc h))
  -- the selected target bucket: `lean_inc`, later cancelled by the `fset`'s `lean_dec`
  obtain ⟨hhead, hne⟩ := chainRep_head_ne hjrep
  have hqp := hne p hpj
  have hqA := hne A fun h => by obtain ⟨o', ho', ht'⟩ := hjrep.live _ h; exact cell_ne_arr hrd ho' ht' rfl
  let E₄ := (((E.bind bkts (.objPtr A)).bind 53 (.objPtr p)).bind 54 (.bool true)).bind hsh (.u64 k)
  have hpos' : 0 < ets.length := hlen ▸ hd
  obtain ⟨env', hfr, hbk', hrun, -, hidx'⟩ := bucketThen_refines arch rt fuel funcs (env := E₄) (h := k)
    (.incRef bkt 1 <| .letBind 55 .taggedPtr (.ctorGetObj 53 2) <| .letBind 56 .i64 (.scalar (.constU64 2)) <|
      .letBind 57 .i64 (.call "lean_native_ctor_set" [53, 56, bkt] .i64) <|
      .letBind 58 .objPtr (lowerArrCall .fset [bkts, idxB, 53]) <|
      .letBind 59 .taggedPtr (.mkTuple [58, 55]) (.ret 59))
    hpos' (hlen ▸ hs) (hlen ▸ hU) hrd (by simp [E₄, VarEnv.bind, bkts, hsh]) (VarEnv.bind_self _ _ _)
  have hidx : (mkIdx ets.length hpos' k).1.toNat = j := by
    simp only [j, mkIdx_toNat hpos' (hlen ▸ hU), mkIdx_toNat hd hU, hlen]
  have hbkt : env' bkt = some ets[j] := by rw [hbk']; simp only [hidx]
  have hidxB : env' idxB = some (.u64 (tagSmallWord j)) := by rw [hidx']; simp only [hidx]
  have h53 : env' 53 = some (.objPtr p) := by rw [hfr 53 (by decide) (by decide) (by decide) (by decide)]; rfl
  have h0 : env' bkts = some (.objPtr A) := by rw [hfr bkts (by decide) (by decide) (by decide) (by decide)]; rfl
  obtain ⟨st₀, hinc, hn₀, hf₀, hrc₀, hb₀, hdec₀⟩ := inc_dec_bucket_bnd hbkt hhead
  have hp0 : st₀.getObjRefCount p = 1 := by rw [hrc₀ p (fun q hq => hqp q hq)]; exact hp1
  have ho₀ : st₀.liveHeapObj p = .ok o := by rw [live_congr (hrc₀ p (fun q hq => hqp q hq)) (hf₀ p)]; exact ho
  let o' : HeapObj := { o with objFields := o.objFields.set 2 ets[j] }
  have ho'id : o'.id = p := (live_id ho : o.id = p)
  let st₁ := putObj st₀ p o'
  obtain ⟨σ, hdec, hnσ, hrcσ, hfσ, hbσ⟩ := hdec₀ st₁ (fun y => putObj_rc st₀ p o' y)
  have hrd₁ : st₁.readArr A = .ok (ets, c) := by
    rw [putObj_readArr_ne st₀ o' ho'id (Ne.symm hpA), readArr_congr (hrc₀ A hqA) (hf₀ A)]; exact hrd
  have hA₁ : st₁.getObjRefCount A = 1 := by rw [putObj_rc, hrc₀ A hqA]; exact hA1
  have hgetD : ets.getD j .unit = ets[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hje]
  have hjs : j ≤ maxSmallNat arch := by omega
  let st₂ := σ.writeArr A (ets.set j (.objPtr p)) c
  let F₂ := env'.bind 55 tv
  have hfs : evalExprRt (withArrays arch rt) ((F₂.bind 56 (.u64 2)).bind 57 .unit) st₁
      (lowerArrCall .fset [bkts, idxB, 53]) funcs = .ok (.objPtr A, st₂) := by
    rw [evalExprRt_lowerArrCall arch rt .fset _ st₁ _ [.objPtr A, .u64 (tagSmallWord j), .objPtr p]
      (by have h0' : env' 0 = some (.objPtr A) := h0
          have h4' : env' 4 = some (.u64 (tagSmallWord j)) := hidxB
          simp [evalVarList, F₂, VarEnv.bind, h0', h4', h53, bkts, idxB])]
    exact fset_excl_explicit hrd₁ hA₁ (idxOf_box arch hjs) hje (by rw [hgetD]; exact hdec)
  have hwf : ets[j].wfField = true := ListRep_wf hjrep.toListRep
  have hexec : evalCodeRt (withArrays arch rt) fuel E st relinkStep funcs = .ok (.tuple [.objPtr A, tv], st₂) := by
    have e3 : evalExprRt (withArrays arch rt) ((E.bind bkts (.objPtr A)).bind 53 (.objPtr p)) st
        (.isExclusive 53) funcs = .ok (.bool true, st) := by
      simp only [evalExprRt]; exact evalExpr_isExcl (VarEnv.bind_self _ _ _) hp1
    have e4 : evalExprRt (withArrays arch rt) (((E.bind bkts (.objPtr A)).bind 53 (.objPtr p)).bind 54
        (.bool true)) st (.ctorGetObj 53 0) funcs = .ok (.u64 k, st) := by
      simp only [evalExprRt]; exact evalExpr_ctorGetObj (by simp [VarEnv.bind]) ho (by simp [hf])
    have e5 : evalExprRt (withArrays arch rt) env' st₀ (.ctorGetObj 53 2) funcs = .ok (tv, st₀) := by
      simp only [evalExprRt]; exact evalExpr_ctorGetObj h53 ho₀ (by simp [hf])
    have e6 : evalExprRt (withArrays arch rt) (F₂.bind 56 (.u64 2)) st₀
        (.call "lean_native_ctor_set" [53, 56, bkt] .i64) funcs = .ok (.unit, st₁) := by
      rw [evalExprRt_localCall]
      exact evalExpr_ctorSetN (n := 2) (by simp [F₂, VarEnv.bind, h53]) (VarEnv.bind_self _ _ _)
        (by simp [F₂, VarEnv.bind, bkt]; exact hbkt) ho₀ hp0 hwf (by simp [hf])
    have e7 : evalExprRt (withArrays arch rt) (((F₂.bind 56 (.u64 2)).bind 57 .unit).bind 58 (.objPtr A)) st₂
        (.mkTuple [58, 55]) funcs = .ok (.tuple [.objPtr A, tv], st₂) := by
      simp only [evalExprRt]; exact evalExpr_mkTuple2 (VarEnv.bind_self _ _ _) (by simp [F₂, VarEnv.bind])
    rw [relinkStep, evalCodeRt_proj2 h50 (by decide), evalCodeRt_letBind_ok e3,
      evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
    simp only [↓reduceIte]
    rw [evalCodeRt_letBind_ok e4, hrun, evalCodeRt_incRef hinc, evalCodeRt_letBind_ok e5,
      evalCodeRt_letBind_ok (evalExprRt_scalar_ok (by rfl : evalScalarExpr F₂ (.constU64 2) = .ok (.u64 2))),
      evalCodeRt_letBind_ok e6, evalCodeRt_letBind_ok hfs, evalCodeRt_letBind_ok e7]
    simp [evalCodeRt]
  -- heap frame of the step
  have hfind : ∀ x, x ≠ p → x ≠ A → st₂.findHeapObj x = st.findHeapObj x := fun x hxp hxA => by
    rw [writeArr_find_ne _ _ _ hxA, hfσ, putObj_find_ne _ _ ho'id hxp, hf₀]
  have hlive : ∀ x, x ≠ p → x ≠ A → st₂.liveHeapObj x = st.liveHeapObj x := fun x hxp hxA =>
    live_congr (hrcσ x) (hfind x hxp hxA)
  have hlp : st₂.liveHeapObj p = .ok o' := by
    rw [live_congr (st := st₁) (by rw [writeArr_rc, hrcσ, putObj_rc, hrc₀ p (fun q hq => hqp q hq)])
      (by rw [writeArr_find_ne _ _ _ hpA, hfσ])]
    exact putObj_live_self _ ho₀ ho'id
  have hnA : ∀ q, (∃ o, st.liveHeapObj q = .ok o ∧ o.tag = 1) → q ≠ A := fun q ⟨_, h, ht⟩ => cell_ne_arr hrd h ht
  have hmono : ∀ {l v cs'}, ChainRep ev st l v cs' → p ∉ cs' → ChainRep ev st₂ l v cs' := fun h hp =>
    h.mono fun q hq => hlive q (fun e => hp (e ▸ hq)) (hnA q (h.live q hq))
  have hpcs : p ∉ cs := fun h => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ h)
  have hpF : p ∉ css.flatten := fun h => (List.nodup_cons.mp hnd).1 (List.mem_append_right _ h)
  have hsz := reinsertAux_size ⟨d, hd⟩ k b
  refine ⟨st₂, tv, ets.set j (.objPtr p), css.set j (p :: css[j]), hexec, hmono hrest hpcs, ?_, ?_,
    rfl.trans (hnσ.trans hn₀), fun y => hrcσ y, hfind, fun hb => writeArr_heapIdsBounded (hbσ
      (putObj_heapIdsBounded (hb₀ hb) ho'id (by rw [hn₀]; exact rc_ne_zero_le_nextId hb (by omega)))) _ _ _⟩
  · have hle : (ets.set j (.objPtr p)).length ≤ c.toNat := by
      obtain ⟨-, o₁, -, ho₁⟩ := readArr_inv hrd; simpa using (arr?_tag ho₁).2.2.2
    have hrdσ : σ.readArr A = .ok (ets, c) := by
      rw [readArr_congr (st := st₁) (by rw [hrcσ, putObj_rc, hrc₀ A hqA]) (hfσ A)]; exact hrd₁
    refine ⟨⟨c, writeArr_read hrdσ hle⟩, by
      rw [writeArr_rc, hrcσ]; exact hA1, by simp [hlen, hsz], by simp [hclen, hsz], ?_, hsz ▸ hs, hsz ▸ hU⟩
    intro i h₁ h₂ h₃
    rw [reinsertAux_getElem]
    by_cases hji : j = i
    · subst hji
      simp only [j, ↓reduceIte, List.getElem_set_self]
      exact ⟨p, o', ets[j], css[j], rfl, hlp, htag, by simp [o', hf], rfl, hmono hjrep hpj⟩
    · have hji' : (mkIdx d.size hd k).1.toNat ≠ i := hji
      simp only [hji', hji, ↓reduceIte, List.getElem_set]
      exact hmono (hch i (hsz ▸ h₁) (by simpa using h₂) (by simpa using h₃))
        (fun h => hpF (mem_flatten_of (by simpa using h₃) (by simpa [List.getElem_set, hji] using h)))
  · exact ((List.perm_append_left_iff _).mpr (flatten_set_cons_perm hjc p)).trans List.perm_middle

/-- **The relink loop is `AssocList.foldl (reinsertAux hash)`**: `n = l.length` relink steps on an
exclusive source chain `l` (cells `cs`) relink every cell in place into target `A`, which then
represents `l.foldl reinsertAux t`; the accumulator ends at nil. Counts are unchanged. -/
theorem relinkLoop_run_bnd {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) (env : VarEnv) :
    ∀ (l : AssocList UInt64 (fun _ => β)) {st : HeapState} {t : Bkts β} {A : Nat} {ets : List Val}
      {css : List (List Nat)} {v : Val} {cs : List Nat} (lo : Nat), TgtRep ev arch st t.1 A ets css →
      ChainRep ev st l v cs → (cs ++ css.flatten).Nodup → (∀ q ∈ cs ++ css.flatten, st.getObjRefCount q = 1) →
      ∃ st' ets' css', evalSeqLoop l.length lo 49 50 (.tuple [.objPtr A, v]) env st
        (fun e s => evalCodeRt (withArrays arch rt) fuel e s relinkStep funcs) =
          .ok (.tuple [.objPtr A, .tuple [.u64 0]], st') ∧
        TgtRep ev arch st' (l.foldl (Raw₀.reinsertAux hash) t).1 A ets' css' ∧
        css'.flatten.Perm (cs ++ css.flatten) ∧ st'.nextId = st.nextId ∧
        (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
        (∀ x, x ∉ cs → x ≠ A → st'.findHeapObj x = st.findHeapObj x) ∧ (HeapIdsBounded st → HeapIdsBounded st')
  | .nil, st, t, A, ets, css, v, cs, lo, hT, hc, _, _ => by
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨st, ets, css, rfl, hT, List.Perm.refl _, rfl, fun _ => rfl, fun _ _ _ => rfl, id⟩
  | .cons k b rest, st, t, A, ets, css, v, cs, lo, hT, hc, hnd, hex => by
    obtain ⟨p, o, tv, cs', rfl, ho, htag, hf, rfl, hr⟩ := hc
    obtain ⟨st₁, tv₁, ets₁, css₁, hrun, hc₁, hT₁, hperm, hn₁, hrc₁, hf₁, hb₁⟩ :=
      relinkStep_run_bnd ev arch rt fuel funcs hT ⟨p, o, tv, cs', rfl, ho, htag, hf, rfl, hr⟩ hnd hex _
        (VarEnv.bind_self _ _ _)
    have hnd₁ : (cs' ++ css₁.flatten).Nodup := hperm.nodup_iff.mpr hnd
    have hex₁ : ∀ q ∈ cs' ++ css₁.flatten, st₁.getObjRefCount q = 1 := fun q hq => by
      rw [hrc₁]; exact hex q (hperm.subset hq)
    obtain ⟨st', ets', css', hl, hT', hperm', hn', hrc', hf', hb'⟩ :=
      relinkLoop_run_bnd ev arch rt fuel funcs env rest (lo + 1) hT₁ hc₁ hnd₁ hex₁
    refine ⟨st', ets', css', ?_, hT', hperm'.trans ((List.perm_append_left_iff _).mpr ?_ |>.trans hperm),
      hn'.trans hn₁, fun y => (hrc' y).trans (hrc₁ y), fun x hx hxA => ?_, fun hb => hb' (hb₁ hb)⟩
    · simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hl ⊢
      rw [evalSeqLoop, hrun]
      simpa [AssocList.length_eq] using hl
    · exact List.Perm.refl _
    · have hxp : x ≠ p := fun h => hx (h ▸ List.mem_cons_self ..)
      rw [hf' x (fun h => hx (List.mem_cons_of_mem _ h)) hxA, hf₁ x hxp hxA]

/-! ### The move loop (`moveStep` `seqFor` = `expandModel`) -/

/-- A `seqFor` whose bounded loop succeeds continues with the final accumulator. -/
theorem evalCodeRt_seqFor {rt : RuntimeTable} {fuel : Nat} {env : VarEnv} {st st' : HeapState}
    {funcs : FuncTable} {i lo hi acc a : VarId} {ty : LNIRType} {body k : LNIRCode} {l h : UInt64} {v v' : Val}
    (hlo : env lo = some (.u64 l)) (hhi : env hi = some (.u64 h)) (ha : env a = some v)
    (hl : evalSeqLoop (h.toNat - l.toNat) l.toNat i acc v env st
      (fun e s => evalCodeRt rt fuel e s body funcs) = .ok (v', st')) :
    evalCodeRt rt fuel env st (.seqFor i lo hi acc a ty body k) funcs =
      evalCodeRt rt fuel (env.bind acc v') st' k funcs := by
  simp only [evalCodeRt, hlo, hhi, ha, hl]

theorem TgtRep.cell {β : Type} {ev : β → Val} {arch : TargetArch} {st : HeapState}
    {t : Array (AssocList UInt64 (fun _ => β))} {A : Nat} {ets : List Val} {css : List (List Nat)}
    (h : TgtRep ev arch st t A ets css) {p : Nat} (hp : p ∈ css.flatten) :
    ∃ o, st.liveHeapObj p = .ok o ∧ o.tag = 1 := by
  obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
  have hit : i < t.size := h.clen ▸ hi
  exact (h.chain i hit (h.len ▸ hit) hi).live p hpl

theorem _root_.LeanNative.Proofs.H3.HashMapReplace.ExclRep.cell {β : Type} {ev : β → Val} {st : HeapState}
    {t : Array (AssocList UInt64 (fun _ => β))}
    {es : List Val} {css : List (List Nat)} (h : ExclRep ev st t es css) (hl : es.length = t.size) {p : Nat}
    (hp : p ∈ css.flatten) : ∃ o, st.liveHeapObj p = .ok o ∧ o.tag = 1 := by
  obtain ⟨l, hl', hpl⟩ := List.mem_flatten.mp hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl'
  have hit : i < t.size := h.clen ▸ hi
  exact (h.chain i hit (hl ▸ hit) hi).live p hpl

theorem _root_.LeanNative.Proofs.H3.HashMapReplace.ChainRep.length_eq {β : Type} {ev : β → Val} {st : HeapState} :
    ∀ {l : AssocList UInt64 (fun _ => β)} {v : Val} {cs : List Nat}, ChainRep ev st l v cs → l.length = cs.length
  | .nil, _, _, h => by rw [h.2]; rfl
  | .cons .., _, _, ⟨_, _, _, _, _, _, _, _, hcs, hr⟩ => by
    subst hcs; simpa [AssocList.length_eq] using hr.length_eq

/-- A target is a `BucketsRep` for any depth above its total cell count (chains may merge on growth). -/
theorem TgtRep.toBuckets {β : Type} {ev : β → Val} {arch : TargetArch} {st : HeapState}
    {t : Array (AssocList UInt64 (fun _ => β))} {A : Nat} {ets : List Val} {css : List (List Nat)}
    (h : TgtRep ev arch st t A ets css) {D : Nat} (hD : css.flatten.length < D) : BucketsRep ev st arch t A D ets :=
  ⟨h.read, h.len, fun i h₁ h₂ => (h.chain i h₁ h₂ (h.clen ▸ h₁)).toListRep, fun i hi => by
    rw [(h.chain i hi (h.len ▸ hi) (h.clen ▸ hi)).length_eq]
    exact Nat.lt_of_le_of_lt (List.sublist_flatten_of_mem (List.getElem_mem _)).length_le hD, h.small, h.usize⟩

/-- A live tag-`0` object (a `Raw` cell) is neither the target array nor one of its chain cells. -/
theorem TgtRep.not_cell {β : Type} {ev : β → Val} {arch : TargetArch} {st : HeapState}
    {t : Array (AssocList UInt64 (fun _ => β))} {A : Nat} {ets : List Val} {css : List (List Nat)}
    (h : TgtRep ev arch st t A ets css) {p : Nat} {o : HeapObj} (hp : st.liveHeapObj p = .ok o) (ht : o.tag = 0) :
    p ≠ A ∧ p ∉ css.flatten := by
  refine ⟨fun e => ?_, fun hc => ?_⟩
  · obtain ⟨-, o', hf, ho⟩ := readArr_inv h.read.choose_spec
    rw [← e, (liveHeapObj_inv hp).2] at hf; cases hf
    have := (arr?_tag ho).1; simp [arrTag, ht] at this
  · obtain ⟨o', ho', ht'⟩ := h.cell hc
    rw [hp] at ho'; cases ho'; simp [ht] at ht'

/-- A target survives a step that keeps every object, and every count, except a non-member `X`. -/
theorem TgtRep.congr {β : Type} {ev : β → Val} {arch : TargetArch} {st st' : HeapState}
    {t : Array (AssocList UInt64 (fun _ => β))} {A : Nat} {ets : List Val} {css : List (List Nat)}
    (h : TgtRep ev arch st t A ets css) {X : Nat} (hr : ∀ y, y ≠ X → st'.getObjRefCount y = st.getObjRefCount y)
    (hf : ∀ x, x ≠ X → st'.findHeapObj x = st.findHeapObj x) (hXA : X ≠ A) (hX : X ∉ css.flatten) :
    TgtRep ev arch st' t A ets css := by
  obtain ⟨⟨c, hrd⟩, h1, hl, hcl, hch, hs, hU⟩ := h
  have hp : ∀ i (h₃ : i < css.length) p, p ∈ css[i] → p ≠ X := fun i h₃ p hp e => hX (e ▸ mem_flatten_of h₃ hp)
  have hA := Ne.symm hXA
  refine ⟨⟨c, by rw [readArr_congr (hr A hA) (hf A hA)]; exact hrd⟩, by rw [hr A hA]; exact h1, hl, hcl,
    fun i h₁ h₂ h₃ => (hch i h₁ h₂ h₃).mono fun p hq => live_congr (hr p (hp i h₃ p hq)) (hf p (hp i h₃ p hq)), hs, hU⟩

/-- **One move step** (`moveStep` on source bucket `i`): the slot is detached (`lean_box(0)`), its
exclusive chain relinked in place into target `A` (now `src[i].foldl reinsertAux t`); counts unchanged. -/
theorem moveStep_run_bnd {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {st : HeapState} {S A : Nat} {cS : UInt64} {ses ets : List Val} {css : List (List Nat)} {t : Bkts β}
    {l : AssocList UInt64 (fun _ => β)} {cs : List Nat} {i : Nat}
    (hrd : st.readArr S = .ok (ses, cS)) (hS1 : st.getObjRefCount S = 1) (hi : i < ses.length)
    (hsm : ses.length ≤ maxSmallNat arch) (hc : ChainRep ev st l (ses[i]'hi) cs) (hD : l.length < D)
    (hU : D ≤ UInt64.size) (hT : TgtRep ev arch st t.1 A ets css) (hSA : S ≠ A)
    (hnd : (cs ++ css.flatten).Nodup) (hex : ∀ q ∈ cs ++ css.flatten, st.getObjRefCount q = 1)
    (E : VarEnv) (h39 : E 39 = some (.u64 i.toUInt64)) (h40 : E 40 = some (.tuple [.objPtr S, .objPtr A]))
    (h34 : E 34 = some (.u64 0)) :
    ∃ st' ets' css', evalCodeRt (withArrays arch rt) fuel E st moveStep (T fuel (D + 1)) =
        .ok (.tuple [.objPtr S, .objPtr A], st') ∧ st'.readArr S = .ok (ses.set i (.tuple [.u64 0]), cS) ∧
      TgtRep ev arch st' (l.foldl (Raw₀.reinsertAux hash) t).1 A ets' css' ∧
      css'.flatten.Perm (cs ++ css.flatten) ∧ st'.nextId = st.nextId ∧
      (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ x, x ∉ cs → x ≠ A → x ≠ S → st'.findHeapObj x = st.findHeapObj x) ∧
      (HeapIdsBounded st → HeapIdsBounded st') := by
  have hi64 : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (by
    have := LeanNative.Proofs.H3.Nat.maxSmallNat_le_lp64 arch; unfold UInt64.size; omega)
  have hism : i ≤ maxSmallNat arch := by omega
  generalize hv : ses[i]'hi = v at hc
  have hcS : ∀ q ∈ cs, q ≠ S := fun q hq => cell_ne_arr hrd (hc.live q hq).choose_spec.1 (hc.live q hq).choose_spec.2
  obtain ⟨hhead, hne⟩ := chainRep_head_ne hc
  let E5 := ((((E.bind bkts (.objPtr S)).bind 44 (.objPtr A)).bind idx (.u64 i.toUInt64)).bind idxB
    (.u64 (tagSmallWord i))).bind bkt v
  obtain ⟨st₀, hinc, hn₀, hf₀, hrc₀, hb₀, hdec₀⟩ := inc_dec_bucket_bnd (E := E5) (x := bkt) rfl hhead
  obtain ⟨σ, hdec, hnσ, hrcσ, hfσ, hbσ⟩ := hdec₀ st₀ (fun _ => rfl)
  have hqS := hne S fun h => hcS S h rfl
  have hrd₀ : st₀.readArr S = .ok (ses, cS) := by rw [readArr_congr (hrc₀ S hqS) (hf₀ S)]; exact hrd
  have hS₀ : st₀.getObjRefCount S = 1 := by rw [hrc₀ S hqS]; exact hS1
  have hgetD : ses.getD i .unit = v := by simp [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  let st₁ := σ.writeArr S (ses.set i (.tuple [.u64 0])) cS
  let E6 := E5.bind 45 (.tuple [.u64 0])
  have hfs : evalExprRt (withArrays arch rt) E6 st₀ (lowerArrCall .fset [bkts, idxB, 45]) (T fuel (D + 1)) =
      .ok (.objPtr S, st₁) := by
    rw [evalExprRt_lowerArrCall arch rt .fset _ st₀ _ [.objPtr S, .u64 (tagSmallWord i), .tuple [.u64 0]]
      (by simp [evalVarList, E6, E5, VarEnv.bind, bkts, idx, idxB, bkt])]
    exact fset_excl_explicit hrd₀ hS₀ (idxOf_box arch hism) hi (by rw [hgetD]; exact hdec)
  have hr₁ : ∀ y, st₁.getObjRefCount y = st.getObjRefCount y := fun y => hrcσ y
  have hf₁ : ∀ x, x ≠ S → st₁.findHeapObj x = st.findHeapObj x := fun x hx => by
    rw [writeArr_find_ne _ _ _ hx, hfσ, hf₀]
  have hc₁ : ChainRep ev st₁ l v cs := hc.mono fun q hq => live_congr (hr₁ q) (hf₁ q (hcS q hq))
  have hT₁ : TgtRep ev arch st₁ t.1 A ets css := hT.congr (fun y _ => hr₁ y) hf₁ hSA fun h => by
    obtain ⟨o, ho, ht⟩ := hT.cell h; exact cell_ne_arr hrd ho ht rfl
  have hex₁ : ∀ q ∈ cs ++ css.flatten, st₁.getObjRefCount q = 1 := fun q hq => (hr₁ q).trans (hex q hq)
  obtain ⟨st₂, ets', css', hl, hT₂, hperm, hn₂, hrc₂, hf₂, hb₂⟩ :=
    relinkLoop_run_bnd ev arch rt fuel (T fuel (D + 1))
      (((E6.bind 46 (.objPtr S)).bind 47 (.u64 l.length.toUInt64)).bind 48 (.tuple [.objPtr A, v]))
      l 0 hT₁ hc₁ hnd hex₁
  have hlen64 : l.length.toUInt64.toNat = l.length := UInt64.toNat_ofNat_of_lt' (by omega)
  have hlenc : evalExprRt (withArrays arch rt) (E6.bind 46 (.objPtr S)) st₁ (.call acLenName [bkt] .i64)
      (T fuel (D + 1)) = .ok (.u64 l.length.toUInt64, st₁) := by
    rw [evalExprRt_localCall, evalExpr_call1 (a := v) (by simp [E6, E5, VarEnv.bind, bkt]) (by decide) (T_len fuel D),
      acLen_run ev st₁ fuel l v D hc₁.toListRep hD]
  refine ⟨st₂, ets', css', ?_, ?_, hT₂, hperm, hn₂.trans (hnσ.trans hn₀), fun y => (hrc₂ y).trans (hr₁ y),
    fun x hx hxA hxS => (hf₂ x hx hxA).trans (hf₁ x hxS), fun hb => hb₂ (writeArr_heapIdsBounded (hbσ (hb₀ hb)) _ _ _)⟩
  · have e3 : evalScalarExpr ((E.bind bkts (.objPtr S)).bind 44 (.objPtr A)) (.var 39) = .ok (.u64 i.toUInt64) := by
      simp [evalScalarExpr, VarEnv.bind, h39, bkts]
    have e4 := eval_boxIdxExpr (env := (((E.bind bkts (.objPtr S)).bind 44 (.objPtr A)).bind idx
      (.u64 i.toUInt64))) (VarEnv.bind_self _ _ _)
    rw [hi64] at e4
    have e5 : evalExprRt (withArrays arch rt) ((((E.bind bkts (.objPtr S)).bind 44 (.objPtr A)).bind idx
        (.u64 i.toUInt64)).bind idxB (.u64 (tagSmallWord i))) st (lowerArrCall .fgetBorrowed [bkts, idxB])
        (T fuel (D + 1)) = .ok (v, st) := by
      rw [evalExprRt_lowerArrCall arch rt .fgetBorrowed _ st _ [.objPtr S, .u64 (tagSmallWord i)]
        (by simp [evalVarList, VarEnv.bind, bkts, idx, idxB]), rt_fgetBorrowed arch hrd (idxOf_box arch hism) hi,
        hgetD]
    have e6 : evalExprRt (withArrays arch rt) E5 st₀ (.allocCtor 0 [] []) (T fuel (D + 1)) =
        .ok (.tuple [.u64 0], st₀) := by simp [evalExprRt, evalExpr, evalVarList]
    have e8 : evalExprRt (withArrays arch rt) ((E6.bind 46 (.objPtr S)).bind 47 (.u64 l.length.toUInt64)) st₁
        (.mkTuple [44, bkt]) (T fuel (D + 1)) = .ok (.tuple [.objPtr A, v], st₁) := by
      simp only [evalExprRt]; exact evalExpr_mkTuple2 (by simp [E6, E5, VarEnv.bind, bkts, idx, idxB, bkt])
        (by simp [E6, E5, VarEnv.bind, bkt])
    rw [moveStep, evalCodeRt_proj2 h40 (by decide), evalCodeRt_letBind_ok (evalExprRt_scalar_ok e3),
      evalCodeRt_letBind_ok (evalExprRt_scalar_ok e4),
      evalCodeRt_letBind_ok e5, evalCodeRt_incRef hinc, evalCodeRt_letBind_ok e6, evalCodeRt_letBind_ok hfs,
      evalCodeRt_letBind_ok hlenc, evalCodeRt_letBind_ok e8,
      evalCodeRt_seqFor (l := 0) (h := l.length.toUInt64) (by simp [E6, E5, VarEnv.bind, bkts, idx, idxB, bkt, h34])
        (VarEnv.bind_ne _ _ _ _ rfl |>.trans (VarEnv.bind_self _ _ _)) (VarEnv.bind_self _ _ _)
        (by simp only [hlen64, UInt64.toNat_zero, Nat.sub_zero]; exact hl)]
    simp [evalCodeRt, evalExprRt, evalExpr, evalVarList, VarEnv.bind]
  · have hσS : σ.readArr S = .ok (ses, cS) := by
      rw [readArr_congr (st := st) (hrcσ S) (by rw [hfσ, hf₀])]; exact hrd
    have hle : (ses.set i (.tuple [.u64 0])).length ≤ cS.toNat := by
      obtain ⟨-, o₁, -, ho₁⟩ := readArr_inv hrd; simpa using (arr?_tag ho₁).2.2.2
    rw [readArr_congr (hrc₂ S) (hf₂ S (fun h => hcS S h rfl) hSA)]
    exact writeArr_read hσS hle

theorem expandModel_take_succ {β : Type} (src : List (AssocList UInt64 (fun _ => β))) (t : Bkts β) {i : Nat}
    (hi : i < src.length) :
    expandModel (src.take (i + 1)) t = src[i].foldl (Raw₀.reinsertAux hash) (expandModel (src.take i) t) := by
  rw [expandModel, expandModel, List.take_add_one, List.getElem?_eq_getElem hi, List.foldl_append]; rfl

/-- Bucket `i` against the detached prefix: `scs[i] ++ (take i)` is a duplicate-free part of `scs`. -/
theorem flatten_split_perm {scs : List (List Nat)} {i : Nat} (hi : i < scs.length) :
    ((scs[i] ++ (scs.take i).flatten) ++ (scs.drop (i + 1)).flatten).Perm scs.flatten := by
  have h : scs.flatten = (scs.take i).flatten ++ (scs[i] ++ (scs.drop (i + 1)).flatten) := by
    have hc : scs = scs.take i ++ scs[i] :: scs.drop (i + 1) := by simp
    conv => lhs; rw [hc]
    simp only [List.flatten_append, List.flatten_cons]
  rw [h, List.append_assoc]; exact List.perm_append_comm_assoc _ _ _

/-- Move-loop invariant after `i` source buckets: slots `< i` detached, chains `≥ i` intact, target
`A` represents `expandModel (src.take i) t0` with exactly the detached cells; counts unchanged. -/
structure MoveInv {β : Type} (ev : β → Val) (arch : TargetArch) (s0 : HeapState) (S A : Nat) (cS : UInt64)
    (src : Array (AssocList UInt64 (fun _ => β))) (ses : List Val) (scs : List (List Nat)) (t0 : Bkts β)
    (i : Nat) (st : HeapState) : Prop where
  arr : ∃ ses', st.readArr S = .ok (ses', cS) ∧ ∃ hl : ses'.length = ses.length,
    ∀ j (h : j < ses'.length), ses'[j] = if j < i then .tuple [.u64 0] else ses[j]'(hl ▸ h)
  srcRc : st.getObjRefCount S = 1
  rest : ∀ j (h₁ : j < src.size) (h₂ : j < ses.length) (h₃ : j < scs.length), i ≤ j →
    ChainRep ev st src[j] ses[j] scs[j]
  tgt : ∃ ets css, TgtRep ev arch st (expandModel (src.toList.take i) t0).1 A ets css ∧
    css.flatten.Perm (scs.take i).flatten
  nextId : st.nextId = s0.nextId
  rc : ∀ y, st.getObjRefCount y = s0.getObjRefCount y
  find : ∀ x, x ∉ scs.flatten → x ≠ A → x ≠ S → st.findHeapObj x = s0.findHeapObj x

theorem moveStep_inv_bnd {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {s0 : HeapState} {S A : Nat} {cS : UInt64} {src : Array (AssocList UInt64 (fun _ => β))} {ses : List Val}
    {scs : List (List Nat)} {t0 : Bkts β} (hl : ses.length = src.size) (hcl : scs.length = src.size)
    (hsm : src.size ≤ maxSmallNat arch) (hD : ∀ j (h : j < src.size), src[j].length < D) (hU : D ≤ UInt64.size)
    (hSA : S ≠ A) (hnd : scs.flatten.Nodup) (hex : ∀ q ∈ scs.flatten, s0.getObjRefCount q = 1)
    (E : VarEnv) (h34 : E 34 = some (.u64 0)) {i : Nat} (hi : i < src.size) {st : HeapState}
    (h : MoveInv ev arch s0 S A cS src ses scs t0 i st) :
    ∃ st', evalCodeRt (withArrays arch rt) fuel ((E.bind 39 (.u64 i.toUInt64)).bind 40
        (.tuple [.objPtr S, .objPtr A])) st moveStep (T fuel (D + 1)) = .ok (.tuple [.objPtr S, .objPtr A], st') ∧
      MoveInv ev arch s0 S A cS src ses scs t0 (i + 1) st' ∧ (HeapIdsBounded st → HeapIdsBounded st') := by
  obtain ⟨⟨ses', hrd, hl', hel⟩, hS1, hrest, ⟨ets, css, hT, hperm⟩, hn, hrc, hf⟩ := h
  have hi' : i < ses'.length := by omega
  have hic : i < scs.length := by omega
  have hsi : ses'[i] = ses[i]'(by omega) := by rw [hel i hi']; simp
  have hc : ChainRep ev st src[i] (ses'[i]'hi') scs[i] := hsi ▸ hrest i hi (by omega) hic (Nat.le_refl _)
  have hsplit := flatten_split_perm hic
  have hnd₁ : (scs[i] ++ css.flatten).Nodup :=
    ((List.perm_append_left_iff _).mpr hperm).nodup_iff.mpr (List.nodup_append.mp (hsplit.nodup_iff.mpr hnd)).1
  have hex₁ : ∀ q ∈ scs[i] ++ css.flatten, st.getObjRefCount q = 1 := fun q hq => by
    rw [hrc]
    exact hex q (hsplit.subset (List.mem_append_left _ (((List.perm_append_left_iff _).mpr hperm).subset hq)))
  obtain ⟨st', ets', css', hrun, hrd', hT', hperm', hn', hrc', hf', hb'⟩ :=
    moveStep_run_bnd ev arch rt fuel D hrd hS1 hi' (by omega) hc (hD i hi) hU hT hSA hnd₁ hex₁
      ((E.bind 39 (.u64 i.toUInt64)).bind 40 (.tuple [.objPtr S, .objPtr A]))
      (by simp [VarEnv.bind]) (VarEnv.bind_self _ _ _) (by simp [VarEnv.bind, h34])
  have hmem : ∀ {j}, (hj : j < scs.length) → i < j → ∀ q ∈ scs[j], q ∉ scs[i] := fun hj hij q hq hq' => by
    exact disjoint_of_nodup hnd hic hj (by omega) hq' hq
  refine ⟨st', hrun, ⟨⟨_, hrd', by simpa using hl', fun j hj => ?_⟩, by rw [hrc']; exact hS1,
    fun j h₁ h₂ h₃ hj => ?_, ⟨ets', css', ?_, ?_⟩, hn'.trans hn, fun y => (hrc' y).trans (hrc y), fun x hx hxA hxS => ?_⟩,
    hb'⟩
  · simp only [List.getElem_set]
    by_cases hij : i = j
    · subst hij; simp
    · rw [hel j (by simpa using hj)]; simp only [hij, ↓reduceIte]
      by_cases hji : j < i
      · simp [hji, show j < i + 1 by omega]
      · simp [hji, show ¬ j < i + 1 by omega]
  · refine (hrest j h₁ h₂ h₃ (by omega)).mono fun q hq => ?_
    obtain ⟨o, ho, ht⟩ := (hrest j h₁ h₂ h₃ (by omega)).live q hq
    obtain ⟨cA, hrdA⟩ := hT.read
    exact live_congr (hrc' q) (hf' q (hmem h₃ (by omega) q hq) (cell_ne_arr hrdA ho ht) (cell_ne_arr hrd ho ht))
  · rw [expandModel_take_succ _ _ (by simpa using hi)]; simpa using hT'
  · refine hperm'.trans ?_
    rw [List.take_add_one, List.getElem?_eq_getElem hic]
    simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ((List.perm_append_left_iff _).mpr hperm).trans List.perm_append_comm
  · have hxi : x ∉ scs[i] := fun h => hx (mem_flatten_of hic h)
    rw [hf' x hxi hxA hxS, hf x hx hxA hxS]

/-- **The move loop is `expandModel`**: on an exclusive source array `S` (exclusive, distinct chain
cells `scs`) and an exclusive all-nil target `A` representing `t0`, the `moveStep` `seqFor` over all
`src.size` buckets ends with every source slot detached and `A` representing `expandModel src t0`. -/
theorem moveLoop_run_bnd {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {st : HeapState} {S A : Nat} {cS : UInt64} {src : Array (AssocList UInt64 (fun _ => β))} {ses : List Val}
    {scs : List (List Nat)} {t0 : Bkts β} {ets : List Val}
    (hrd : st.readArr S = .ok (ses, cS)) (hS1 : st.getObjRefCount S = 1) (hl : ses.length = src.size)
    (hx : ExclRep ev st src ses scs) (hsm : src.size ≤ maxSmallNat arch)
    (hD : ∀ j (h : j < src.size), src[j].length < D) (hU : D ≤ UInt64.size) (hSA : S ≠ A)
    (hT : TgtRep ev arch st t0.1 A ets (ets.map fun _ => [])) (E : VarEnv) (h34 : E 34 = some (.u64 0)) :
    ∃ st' ets' css', evalSeqLoop src.size 0 39 40 (.tuple [.objPtr S, .objPtr A]) E st
        (fun e s => evalCodeRt (withArrays arch rt) fuel e s moveStep (T fuel (D + 1))) =
          .ok (.tuple [.objPtr S, .objPtr A], st') ∧
      st'.readArr S = .ok (List.replicate ses.length (.tuple [.u64 0]), cS) ∧ st'.getObjRefCount S = 1 ∧
      TgtRep ev arch st' (expandModel src.toList t0).1 A ets' css' ∧ css'.flatten.Perm scs.flatten ∧
      st'.nextId = st.nextId ∧ (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ x, x ∉ scs.flatten → x ≠ A → x ≠ S → st'.findHeapObj x = st.findHeapObj x) ∧
      (HeapIdsBounded st → HeapIdsBounded st') := by
  obtain ⟨hcl, hch, hnd, hex⟩ := hx
  have h0 : MoveInv ev arch st S A cS src ses scs t0 0 st :=
    ⟨⟨ses, hrd, rfl, fun j _ => by simp⟩, hS1, fun j h₁ h₂ h₃ _ => hch j h₁ h₂ h₃,
      ⟨ets, _, by simpa [expandModel] using hT, by simp⟩, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨a, st', hrun, rfl, ⟨⟨ses', hrd', hl', hel⟩, hS', -, ⟨ets', css', hT', hperm⟩, hn, hrc, hf⟩, hbd⟩ :=
    evalSeqLoop_inv (fun i a s => a = .tuple [.objPtr S, .objPtr A] ∧ MoveInv ev arch st S A cS src ses scs t0 i s ∧
        (HeapIdsBounded st → HeapIdsBounded s))
      src.size 39 40 E 0 (fun e s => evalCodeRt (withArrays arch rt) fuel e s moveStep (T fuel (D + 1)))
      (fun i a s hi ⟨ha, h, hb⟩ => by
        subst ha
        obtain ⟨st', hr, h', hb'⟩ := moveStep_inv_bnd ev arch rt fuel D hl hcl hsm hD hU hSA hnd hex E h34 hi h
        exact ⟨_, st', by simpa using hr, rfl, h', hb' ∘ hb⟩) src.size 0 _ st (by omega) ⟨rfl, h0, id⟩
  refine ⟨st', ets', css', by simpa using hrun, ?_, hS', by simpa [List.take_of_length_le] using hT', ?_, hn, hrc, hf, hbd⟩
  · have : ses' = List.replicate ses.length (.tuple [.u64 0]) := by
      apply List.ext_getElem (by simp [hl'])
      intro j h₁ _; rw [hel j h₁]; simp [show j < src.size by omega]
    rw [← this]; exact hrd'
  · simpa [List.take_of_length_le (show scs.length ≤ src.size by omega)] using hperm

/-! ### `expandThen`: fill, move, release of the old source -/

theorem evalCodeRt_decRef_ok {rt : RuntimeTable} {fuel : Nat} {env : VarEnv} {st st' : HeapState}
    {funcs : FuncTable} {x : VarId} {c : Nat} {k : LNIRCode} (h : st.evalDecRef env x c = .ok st') :
    evalCodeRt rt fuel env st (.decRef x c k) funcs = evalCodeRt rt fuel env st' k funcs := by
  rw [evalCodeRt, h]

/-- An exclusive representation survives a heap extension. -/
theorem exclRep_ext {β : Type} {ev : β → Val} {st st' : HeapState} {bs : Array (AssocList UInt64 (fun _ => β))}
    {es : List Val} {css : List (List Nat)} (h : ExclRep ev st bs es css) (hx : HeapExtends st st') :
    ExclRep ev st' bs es css := by
  refine ⟨h.clen, fun i h₁ h₂ h₃ => (h.chain i h₁ h₂ h₃).mono fun p hp => ?_, h.nodup, fun p hp => ?_⟩
  · obtain ⟨o, ho, -⟩ := (h.chain i h₁ h₂ h₃).live p hp; rw [hx.2.2 p o ho, ho]
  · rw [hx.2.1 p (by rw [h.excl p hp]; omega), h.excl p hp]

/-- The all-nil target built by `fill` represents `replicate m nil` with no cells. -/
theorem TgtRep.nil {β : Type} (ev : β → Val) {arch : TargetArch} {st : HeapState} {A m : Nat} {c : UInt64}
    (hr : st.readArr A = .ok (List.replicate m (.tuple [.u64 0]), c)) (h1 : st.getObjRefCount A = 1)
    (hs : m ≤ maxSmallNat arch) (hU : m < USize.size) :
    TgtRep ev arch st (Array.replicate m (.nil : AssocList UInt64 (fun _ => β))) A
      (List.replicate m (.tuple [.u64 0])) ((List.replicate m (Val.tuple [.u64 0])).map fun _ => []) :=
  ⟨⟨c, hr⟩, h1, by simp, by simp, fun i _ _ _ => by simp [ChainRep], by simpa using hs, by simpa using hU⟩

theorem readArr_ext {st st' : HeapState} {a : Nat} {r : List Val × UInt64} (hx : HeapExtends st st')
    (h : st.readArr a = .ok r) : st'.readArr a = .ok r := by
  obtain ⟨hrc, o, hf, ho⟩ := readArr_inv h
  obtain ⟨hrc', hf'⟩ := liveHeapObj_inv (hx.2.2 a o (liveHeapObj_of hrc hf))
  simp [HeapState.readArr, hrc', hf', ho]

/-- **`expandThen` is `expandModel`** on an exclusive source `S` bound to `12`: `fill` builds the
`2n`-nil target `A`, the move loop relinks every chain into it, and the all-nil source is freed;
`k` continues with `30 := A`. Every other pre-existing count and live object (outside the source
cells, which now belong to `A`) is kept. -/
theorem expandThen_run_bnd {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {st : HeapState} (hb : HeapIdsBounded st) {S : Nat} {cS : UInt64} {src : Array (AssocList UInt64 (fun _ => β))}
    (hpos : 0 < src.size) {ses : List Val} {scs : List (List Nat)}
    (hrd : st.readArr S = .ok (ses, cS)) (hS1 : st.getObjRefCount S = 1) (hl : ses.length = src.size)
    (hx : ExclRep ev st src ses scs) (hsm : src.size * 2 ≤ maxSmallNat arch) (h61 : src.size * 2 < 2 ^ 61)
    (hU2 : src.size * 2 < USize.size)
    (hD : ∀ j (h : j < src.size), src[j].length < D) (hU : D ≤ UInt64.size)
    (E : VarEnv) (h12 : E 12 = some (.objPtr S)) (k : LNIRCode) :
    ∃ A E' st' ets css, evalCodeRt (withArrays arch rt) fuel E st (expandThen k) (T fuel (D + 1)) =
        evalCodeRt (withArrays arch rt) fuel E' st' k (T fuel (D + 1)) ∧
      E' 30 = some (.objPtr A) ∧ (∀ x : Nat, x < 30 → E' x = E x) ∧ st.nextId < A ∧ A ≤ st'.nextId ∧
      TgtRep ev arch st' (expandModel src.toList ⟨Array.replicate (src.size * 2) .nil, by simp; omega⟩).1
        A ets css ∧ css.flatten.Perm scs.flatten ∧ st'.getObjRefCount S = 0 ∧
      (∀ y, y ≠ S → st.getObjRefCount y ≠ 0 → st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ id o, id ≠ S → id ∉ scs.flatten → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st' := by
  have hsm1 : ses.length ≤ maxSmallNat arch := by omega
  have hn64 : (src.size.toUInt64).toNat = src.size := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hw : tagSmallWord src.size >>> 1 = src.size.toUInt64 :=
    UInt64.toNat_inj.mp (by rw [unbox_tag (arch := arch) (by omega), hn64])
  have h2w : src.size.toUInt64 <<< 1 = (src.size * 2).toUInt64 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_shiftLeft, hn64, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.pow_one]; omega)
  have e31 : evalExprRt (withArrays arch rt) E st (lowerArrCall .getSize [12]) (T fuel (D + 1)) =
      .ok (.u64 (tagSmallWord src.size), st) := by
    rw [evalExprRt_lowerArrCall arch rt .getSize _ st _ [.objPtr S] (by simp [evalVarList, h12]),
      rt_getSize arch hrd hsm1, hl]
  let E1 := E.bind 31 (.u64 (tagSmallWord src.size))
  let E2 := E1.bind 32 (.u64 src.size.toUInt64)
  let E3 := E2.bind 33 (.u64 (src.size * 2).toUInt64)
  let E4 := E3.bind 34 (.u64 0)
  have e32 : evalScalarExpr E1 (.binOp .shr (.var 31) (.constU64 1)) = .ok (.u64 src.size.toUInt64) := by
    simp only [evalScalarExpr, E1, VarEnv.bind_self, bop_shr, hw]
  have e33 : evalScalarExpr E2 (.binOp .shl (.var 32) (.constU64 1)) = .ok (.u64 (src.size * 2).toUInt64) := by
    simp only [evalScalarExpr, E2, VarEnv.bind_self]; rw [← h2w]; rfl
  obtain ⟨A, cA, st₁, hfill, hrA, hA1, hAn, hb₁, hx₁⟩ := fill_then arch rt fuel (T fuel (D + 1)) (env := E4) hb h61
    (by simp [E4, E3, VarEnv.bind]) (VarEnv.bind_self _ _ _)
    (.letBind 38 .taggedPtr (.mkTuple [12, 37]) <| .seqFor 39 34 32 40 38 .taggedPtr moveStep <|
      .letBind 41 .objPtr (.projTuple 40 0) <| .letBind 30 .objPtr (.projTuple 40 1) <| .decRef 41 1 k)
  let E5 := (E4.bind 35 (.objPtr (st.allocArr [] 0).1)).bind 37 (.objPtr A)
  have hSN : S ≤ st.nextId := rc_ne_zero_le_nextId hb (by omega)
  have hSA : S ≠ A := by omega
  have e38 : evalExprRt (withArrays arch rt) E5 st₁ (.mkTuple [12, 37]) (T fuel (D + 1)) =
      .ok (.tuple [.objPtr S, .objPtr A], st₁) := by
    simp only [evalExprRt]
    exact evalExpr_mkTuple2 (by simp [E5, E4, E3, E2, E1, VarEnv.bind, h12]) (VarEnv.bind_self _ _ _)
  let E6 := E5.bind 38 (.tuple [.objPtr S, .objPtr A])
  obtain ⟨st₂, ets, css, hloop, hrS, hS2, hT, hperm, hn₂, hrc₂, hf₂, hbl⟩ :=
    moveLoop_run_bnd ev arch rt fuel D (t0 := ⟨Array.replicate (src.size * 2) .nil, by simp; omega⟩)
      (readArr_ext hx₁ hrd) (by rw [hx₁.2.1 S (by omega), hS1]) hl (exclRep_ext hx hx₁) (by omega) hD hU hSA
      (TgtRep.nil ev hrA hA1 hsm hU2) E6 (by simp [E6, E5, E4, VarEnv.bind])
  let E8 := ((E6.bind 40 (.tuple [.objPtr S, .objPtr A])).bind 41 (.objPtr S)).bind 30 (.objPtr A)
  obtain ⟨-, oS, hfS, hoS⟩ := readArr_inv hrS
  have hdec : st₂.evalDecRef E8 41 1 = .ok (st₂.setObjRc S 0) := by
    have h41 : E8 41 = some (.objPtr S) := by simp [E8, VarEnv.bind]
    simp only [HeapState.evalDecRef, h41]
    refine decRefObj_unique_leaf hS2 hfS fun u hu => ?_
    rw [(arr?_tag hoS).2.1] at hu; rw [List.eq_of_mem_replicate hu]; simp [Val.owns]
  have hAN : A ≤ st₁.nextId := rc_ne_zero_le_nextId hb₁ (by omega)
  refine ⟨A, E8, st₂.setObjRc S 0, ets, css, ?_, by simp [E8], ?_, hAn, ?_, ?_, hperm,
    rc_setObjRc_zero _ _, fun y hy h0 => ?_, fun id o hS hni ho => ?_, setObjRc_zero_heapIdsBounded (hbl hb₁) S⟩
  · rw [expandThen, evalCodeRt_letBind_ok e31, evalCodeRt_letBind_ok (evalExprRt_scalar_ok e32),
      evalCodeRt_letBind_ok (evalExprRt_scalar_ok e33), evalCodeRt_letBind_ok (evalExprRt_scalar_ok rfl), hfill,
      evalCodeRt_letBind_ok e38, evalCodeRt_seqFor (l := 0) (h := src.size.toUInt64) (by simp [E5, E4, VarEnv.bind])
        (by simp [E5, E4, E3, E2, VarEnv.bind]) (VarEnv.bind_self _ _ _)
        (by simp only [hn64, UInt64.toNat_zero, Nat.sub_zero]; exact hloop),
      evalCodeRt_proj2 (VarEnv.bind_self _ _ _) (by decide), evalCodeRt_decRef_ok hdec]
  · intro x hx30
    simp only [E8, E6, E5, E4, E3, E2, E1, VarEnv.bind]
    simp [show x ≠ 30 by omega, show x ≠ 31 by omega, show x ≠ 32 by omega, show x ≠ 33 by omega,
      show x ≠ 34 by omega, show x ≠ 35 by omega, show x ≠ 37 by omega, show x ≠ 38 by omega,
      show x ≠ 40 by omega, show x ≠ 41 by omega]
  · rw [LeanNative.Proofs.H3.StringSoundness.setObjRc_nextId, hn₂]; exact hAN
  · refine hT.congr (fun y hy => LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_ne _ 0 hy)
      (fun x hx => setObjRc_zero_find_ne _ hx) hSA fun h => ?_
    obtain ⟨o, ho, ht⟩ := hT.cell h; exact cell_ne_arr hrS ho ht rfl
  · rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_ne _ 0 hy, hrc₂, hx₁.2.1 y h0]
  · have hidA : id ≠ A := by have := LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hb ho; omega
    have h₂ : st₂.liveHeapObj id = .ok o := by rw [live_congr (hrc₂ id) (hf₂ id hni hidA hS)]; exact hx₁.2.2 _ _ ho
    exact (setObjRc_zero_preservesOther st₂ S).2.2 id o hS h₂

/-! ### Growing `insert`: commit, then `expandThen`, then `Raw.mk` -/

/-- The commit keeps an exclusive representation: the new cell `N` (count `1`) heads slot `i`. -/
theorem exclRep_cons {β : Type} {ev : β → Val} {st st' : HeapState} {bs : Array (AssocList UInt64 (fun _ => β))}
    {es : List Val} {css : List (List Nat)} (hx : ExclRep ev st bs es css) {i : Nat} (hi : i < bs.size)
    (hie : i < es.length) {k : UInt64} {b : β} {N : Nat}
    (hcell : st'.liveHeapObj N = .ok ⟨N, 1, [.u64 k, ev b, es[i]], []⟩) (hN1 : st'.getObjRefCount N = 1)
    (hN : N ∉ css.flatten)
    (hkeep : ∀ p ∈ css.flatten, st'.liveHeapObj p = st.liveHeapObj p ∧ st'.getObjRefCount p = st.getObjRefCount p) :
    ExclRep ev st' (bs.set i ((bs[i]).cons k b) hi) (es.set i (.objPtr N))
      (css.set i (N :: css[i]'(hx.clen ▸ hi))) := by
  have hic : i < css.length := hx.clen ▸ hi
  have hperm := flatten_set_cons_perm hic N
  have hmono : ∀ j (h₁ : j < bs.size) (h₂ : j < es.length) (h₃ : j < css.length),
      ChainRep ev st' bs[j] es[j] css[j] := fun j h₁ h₂ h₃ =>
    (hx.chain j h₁ h₂ h₃).mono fun p hp => (hkeep p (mem_flatten_of h₃ hp)).1
  refine ⟨by simp [hx.clen], fun j h₁ h₂ h₃ => ?_, hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hN, hx.nodup⟩),
    fun p hp => ?_⟩
  · by_cases hj : i = j
    · subst hj
      simp only [Array.getElem_set_self, List.getElem_set_self]
      exact ⟨N, _, _, _, rfl, hcell, rfl, rfl, rfl, hmono i hi hie hic⟩
    · simp only [Array.getElem_set, List.getElem_set, hj, ↓reduceIte]
      exact hmono j (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
  · rcases List.mem_cons.mp (hperm.subset hp) with rfl | hp'
    · exact hN1
    · rw [(hkeep p hp').2, hx.excl p hp']

/-! ### Handoff: consuming the returned `Raw` cell (`takeThen`) -/

theorem delState_heapIdsBounded {st : HeapState} (hb : HeapIdsBounded st) (p : Nat) :
    HeapIdsBounded (delState st p) :=
  ⟨fun i id r hm => hb.1 i id r (List.mem_filter.mp hm).1, fun o hm => hb.2 o (List.mem_filter.mp hm).1⟩

/-- **Handoff** (Layer I): on an exclusive cell `⟨s, objPtr a⟩` in `mv`, `takeThen k` runs `k` with the
fields moved into `szv` / `bkts` on the heap without the shell (`delState`: every other count and
object unchanged, in particular `a`'s count). -/
theorem takeThen_run {rt : RuntimeTable} {fuel : Nat} {funcs : FuncTable} {env : VarEnv} {st : HeapState}
    {p a : Nat} {s : UInt64} (k : LNIRCode) (hmv : env mv = some (.objPtr p))
    (ho : st.liveHeapObj p = .ok ⟨p, 0, [.u64 s, .objPtr a], []⟩) (h1 : st.getObjRefCount p = 1) :
    evalCodeRt rt fuel env st (takeThen k) funcs = evalCodeRt rt fuel ((((env.bind 60 (.bool true)).bind szv
      (.u64 s)).bind bkts (.objPtr a)).bind 61 .unit) (delState st p) k funcs := by
  have e0 : (env.bind 60 (.bool true)) mv = some (.objPtr p) := by simpa [VarEnv.bind, mv] using hmv
  have e1 : ((env.bind 60 (.bool true)).bind szv (.u64 s)) mv = some (.objPtr p) := by
    simpa [VarEnv.bind, mv, szv] using hmv
  have e2 : (((env.bind 60 (.bool true)).bind szv (.u64 s)).bind bkts (.objPtr a)) mv = some (.objPtr p) := by
    simpa [VarEnv.bind, mv, szv, bkts] using hmv
  have x0 := evalExpr_isExcl (funcs := funcs) hmv h1
  have x1 := evalExpr_ctorGetObj (funcs := funcs) (i := 0) e0 ho rfl
  have x2 := evalExpr_ctorGetObj (funcs := funcs) (i := 1) e1 ho rfl
  have x3 := evalExpr_delObj (funcs := funcs) e2 ho h1
  rw [takeThen, evalCodeRt_letBind_ok (by simpa [evalExprRt] using x0), evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  rw [evalCodeRt_letBind_ok (by simpa [evalExprRt] using x1), evalCodeRt_letBind_ok (by simpa [evalExprRt] using x2),
    evalCodeRt_letBind_ok (by simpa [evalExprRt] using x3)]

/-- Exclusive chains survive freeing a non-member object `p`. -/
theorem _root_.LeanNative.Proofs.H3.HashMapReplace.ExclRep.del {β : Type} {ev : β → Val} {st : HeapState}
    {bs : Array (AssocList UInt64 (fun _ => β))}
    {es : List Val} {css : List (List Nat)} (h : ExclRep ev st bs es css) {p : Nat} (hp : p ∉ css.flatten) :
    ExclRep ev (delState st p) bs es css :=
  ⟨h.clen, fun i h₁ h₂ h₃ => (h.chain i h₁ h₂ h₃).mono fun q hq =>
    delState_live_ne st fun e => hp (e ▸ mem_flatten_of h₃ hq), h.nodup,
    fun q hq => by rw [delState_rc_ne st fun (e : q = p) => hp (e ▸ hq)]; exact h.excl q hq⟩

/-! ### Base API (`89f88b56`): exact original statements, derived from the `_bnd` versions -/

/-- Original statement of `inc_dec_bucket` (without the `HeapIdsBounded` conjunct of `inc_dec_bucket_bnd`). -/
theorem inc_dec_bucket {st : HeapState} {E : VarEnv} {x : VarId} {v : Val} (hx : E x = some v)
    (hv : v = .tuple [.u64 0] ∨ ∃ q, v = .objPtr q ∧ st.getObjRefCount q ≠ 0) :
    ∃ st₀, st.evalIncRef E x 1 = .ok st₀ ∧ st₀.nextId = st.nextId ∧
      (∀ id, st₀.findHeapObj id = st.findHeapObj id) ∧
      (∀ y, (∀ q, v = .objPtr q → y ≠ q) → st₀.getObjRefCount y = st.getObjRefCount y) ∧
      ∀ σ : HeapState, (∀ y, σ.getObjRefCount y = st₀.getObjRefCount y) →
        ∃ σ', decRefVal σ v = .ok σ' ∧ σ'.nextId = σ.nextId ∧
          (∀ y, σ'.getObjRefCount y = st.getObjRefCount y) ∧ (∀ id, σ'.findHeapObj id = σ.findHeapObj id) := by
  obtain ⟨st₀, h₁, h₂, h₃, h₄, -, h₅⟩ := inc_dec_bucket_bnd hx hv
  exact ⟨st₀, h₁, h₂, h₃, h₄, fun σ hσ => (h₅ σ hσ).imp fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩⟩

/-- Original statement of `relinkStep_run` (without the `HeapIdsBounded` conjunct of `relinkStep_run_bnd`). -/
theorem relinkStep_run {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) {st : HeapState} {t : Bkts β} {A : Nat} {ets : List Val} {css : List (List Nat)}
    (hT : TgtRep ev arch st t.1 A ets css) {k : UInt64} {b : β} {rest : AssocList UInt64 (fun _ => β)}
    {p : Nat} {cs : List Nat} (hc : ChainRep ev st (.cons k b rest) (.objPtr p) (p :: cs))
    (hnd : (p :: cs ++ css.flatten).Nodup) (hex : ∀ q ∈ p :: cs ++ css.flatten, st.getObjRefCount q = 1)
    (E : VarEnv) (h50 : E 50 = some (.tuple [.objPtr A, .objPtr p])) :
    ∃ st' tv ets' css', evalCodeRt (withArrays arch rt) fuel E st relinkStep funcs = .ok (.tuple [.objPtr A, tv], st') ∧
      ChainRep ev st' rest tv cs ∧ TgtRep ev arch st' (Raw₀.reinsertAux hash t k b).1 A ets' css' ∧
      (cs ++ css'.flatten).Perm (p :: cs ++ css.flatten) ∧ st'.nextId = st.nextId ∧
      (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ x, x ≠ p → x ≠ A → st'.findHeapObj x = st.findHeapObj x) := by
  obtain ⟨st', tv, ets', css', h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := relinkStep_run_bnd ev arch rt fuel funcs hT hc hnd hex E h50
  exact ⟨st', tv, ets', css', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- Original statement of `relinkLoop_run` (without the `HeapIdsBounded` conjunct of `relinkLoop_run_bnd`). -/
theorem relinkLoop_run {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) (env : VarEnv) :
    ∀ (l : AssocList UInt64 (fun _ => β)) {st : HeapState} {t : Bkts β} {A : Nat} {ets : List Val}
      {css : List (List Nat)} {v : Val} {cs : List Nat} (lo : Nat), TgtRep ev arch st t.1 A ets css →
      ChainRep ev st l v cs → (cs ++ css.flatten).Nodup → (∀ q ∈ cs ++ css.flatten, st.getObjRefCount q = 1) →
      ∃ st' ets' css', evalSeqLoop l.length lo 49 50 (.tuple [.objPtr A, v]) env st
        (fun e s => evalCodeRt (withArrays arch rt) fuel e s relinkStep funcs) =
          .ok (.tuple [.objPtr A, .tuple [.u64 0]], st') ∧
        TgtRep ev arch st' (l.foldl (Raw₀.reinsertAux hash) t).1 A ets' css' ∧
        css'.flatten.Perm (cs ++ css.flatten) ∧ st'.nextId = st.nextId ∧
        (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
        (∀ x, x ∉ cs → x ≠ A → st'.findHeapObj x = st.findHeapObj x) := by
  intro l _ _ _ _ _ _ _ lo hT hc hnd hex
  obtain ⟨st', ets', css', h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := relinkLoop_run_bnd ev arch rt fuel funcs env l lo hT hc hnd hex
  exact ⟨st', ets', css', h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- Original statement of `moveStep_run` (without the `HeapIdsBounded` conjunct of `moveStep_run_bnd`). -/
theorem moveStep_run {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {st : HeapState} {S A : Nat} {cS : UInt64} {ses ets : List Val} {css : List (List Nat)} {t : Bkts β}
    {l : AssocList UInt64 (fun _ => β)} {cs : List Nat} {i : Nat}
    (hrd : st.readArr S = .ok (ses, cS)) (hS1 : st.getObjRefCount S = 1) (hi : i < ses.length)
    (hsm : ses.length ≤ maxSmallNat arch) (hc : ChainRep ev st l (ses[i]'hi) cs) (hD : l.length < D)
    (hU : D ≤ UInt64.size) (hT : TgtRep ev arch st t.1 A ets css) (hSA : S ≠ A)
    (hnd : (cs ++ css.flatten).Nodup) (hex : ∀ q ∈ cs ++ css.flatten, st.getObjRefCount q = 1)
    (E : VarEnv) (h39 : E 39 = some (.u64 i.toUInt64)) (h40 : E 40 = some (.tuple [.objPtr S, .objPtr A]))
    (h34 : E 34 = some (.u64 0)) :
    ∃ st' ets' css', evalCodeRt (withArrays arch rt) fuel E st moveStep (T fuel (D + 1)) =
        .ok (.tuple [.objPtr S, .objPtr A], st') ∧ st'.readArr S = .ok (ses.set i (.tuple [.u64 0]), cS) ∧
      TgtRep ev arch st' (l.foldl (Raw₀.reinsertAux hash) t).1 A ets' css' ∧
      css'.flatten.Perm (cs ++ css.flatten) ∧ st'.nextId = st.nextId ∧
      (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ x, x ∉ cs → x ≠ A → x ≠ S → st'.findHeapObj x = st.findHeapObj x) := by
  obtain ⟨st', ets', css', h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ :=
    moveStep_run_bnd ev arch rt fuel D hrd hS1 hi hsm hc hD hU hT hSA hnd hex E h39 h40 h34
  exact ⟨st', ets', css', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- Original statement of `moveStep_inv` (without the `HeapIdsBounded` conjunct of `moveStep_inv_bnd`). -/
theorem moveStep_inv {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {s0 : HeapState} {S A : Nat} {cS : UInt64} {src : Array (AssocList UInt64 (fun _ => β))} {ses : List Val}
    {scs : List (List Nat)} {t0 : Bkts β} (hl : ses.length = src.size) (hcl : scs.length = src.size)
    (hsm : src.size ≤ maxSmallNat arch) (hD : ∀ j (h : j < src.size), src[j].length < D) (hU : D ≤ UInt64.size)
    (hSA : S ≠ A) (hnd : scs.flatten.Nodup) (hex : ∀ q ∈ scs.flatten, s0.getObjRefCount q = 1)
    (E : VarEnv) (h34 : E 34 = some (.u64 0)) {i : Nat} (hi : i < src.size) {st : HeapState}
    (h : MoveInv ev arch s0 S A cS src ses scs t0 i st) :
    ∃ st', evalCodeRt (withArrays arch rt) fuel ((E.bind 39 (.u64 i.toUInt64)).bind 40
        (.tuple [.objPtr S, .objPtr A])) st moveStep (T fuel (D + 1)) = .ok (.tuple [.objPtr S, .objPtr A], st') ∧
      MoveInv ev arch s0 S A cS src ses scs t0 (i + 1) st' := by
  obtain ⟨st', h₁, h₂, -⟩ := moveStep_inv_bnd ev arch rt fuel D hl hcl hsm hD hU hSA hnd hex E h34 hi h
  exact ⟨st', h₁, h₂⟩

/-- Original statement of `moveLoop_run` (without the `HeapIdsBounded` conjunct of `moveLoop_run_bnd`). -/
theorem moveLoop_run {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {st : HeapState} {S A : Nat} {cS : UInt64} {src : Array (AssocList UInt64 (fun _ => β))} {ses : List Val}
    {scs : List (List Nat)} {t0 : Bkts β} {ets : List Val}
    (hrd : st.readArr S = .ok (ses, cS)) (hS1 : st.getObjRefCount S = 1) (hl : ses.length = src.size)
    (hx : ExclRep ev st src ses scs) (hsm : src.size ≤ maxSmallNat arch)
    (hD : ∀ j (h : j < src.size), src[j].length < D) (hU : D ≤ UInt64.size) (hSA : S ≠ A)
    (hT : TgtRep ev arch st t0.1 A ets (ets.map fun _ => [])) (E : VarEnv) (h34 : E 34 = some (.u64 0)) :
    ∃ st' ets' css', evalSeqLoop src.size 0 39 40 (.tuple [.objPtr S, .objPtr A]) E st
        (fun e s => evalCodeRt (withArrays arch rt) fuel e s moveStep (T fuel (D + 1))) =
          .ok (.tuple [.objPtr S, .objPtr A], st') ∧
      st'.readArr S = .ok (List.replicate ses.length (.tuple [.u64 0]), cS) ∧ st'.getObjRefCount S = 1 ∧
      TgtRep ev arch st' (expandModel src.toList t0).1 A ets' css' ∧ css'.flatten.Perm scs.flatten ∧
      st'.nextId = st.nextId ∧ (∀ y, st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ x, x ∉ scs.flatten → x ≠ A → x ≠ S → st'.findHeapObj x = st.findHeapObj x) := by
  obtain ⟨st', ets', css', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ :=
    moveLoop_run_bnd ev arch rt fuel D hrd hS1 hl hx hsm hD hU hSA hT E h34
  exact ⟨st', ets', css', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- Original statement of `expandThen_run` (without the `HeapIdsBounded` conjunct of `expandThen_run_bnd`). -/
theorem expandThen_run {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    {st : HeapState} (hb : HeapIdsBounded st) {S : Nat} {cS : UInt64} {src : Array (AssocList UInt64 (fun _ => β))}
    (hpos : 0 < src.size) {ses : List Val} {scs : List (List Nat)}
    (hrd : st.readArr S = .ok (ses, cS)) (hS1 : st.getObjRefCount S = 1) (hl : ses.length = src.size)
    (hx : ExclRep ev st src ses scs) (hsm : src.size * 2 ≤ maxSmallNat arch) (h61 : src.size * 2 < 2 ^ 61)
    (hU2 : src.size * 2 < USize.size)
    (hD : ∀ j (h : j < src.size), src[j].length < D) (hU : D ≤ UInt64.size)
    (E : VarEnv) (h12 : E 12 = some (.objPtr S)) (k : LNIRCode) :
    ∃ A E' st' ets css, evalCodeRt (withArrays arch rt) fuel E st (expandThen k) (T fuel (D + 1)) =
        evalCodeRt (withArrays arch rt) fuel E' st' k (T fuel (D + 1)) ∧
      E' 30 = some (.objPtr A) ∧ (∀ x : Nat, x < 30 → E' x = E x) ∧ st.nextId < A ∧ A ≤ st'.nextId ∧
      TgtRep ev arch st' (expandModel src.toList ⟨Array.replicate (src.size * 2) .nil, by simp; omega⟩).1
        A ets css ∧ css.flatten.Perm scs.flatten ∧ st'.getObjRefCount S = 0 ∧
      (∀ y, y ≠ S → st.getObjRefCount y ≠ 0 → st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ id o, id ≠ S → id ∉ scs.flatten → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) := by
  obtain ⟨A, E', st', ets, css, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, -⟩ :=
    expandThen_run_bnd ev arch rt fuel D hb hpos hrd hS1 hl hx hsm h61 hU2 hD hU E h12 k
  exact ⟨A, E', st', ets, css, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩

section GrowInsert
/-! Every growing-insert theorem below takes the same first-call premises (`variable` + `include`). -/

variable {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} {css : List (List Nat)} (hm : BucketsRep ev st arch m.1.buckets a D es)
    (hx : ExclRep ev st m.1.buckets es css) (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (b : β)
    (hwf : (ev b).wfField = true) (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord m.1.size)))
    (hn : m.contains k = false) (hle : m.1.size + 1 ≤ sizeCap arch)
    (hc : ¬ (m.1.size + 1) * 4 / 3 ≤ m.1.buckets.size) (hsm : m.1.buckets.size * 2 ≤ maxSmallNat arch)
    (h61 : m.1.buckets.size * 2 < 2 ^ 61) (hU2 : m.1.buckets.size * 2 < USize.size) (hU : D + 1 ≤ UInt64.size)
include hhb hm hx h1 hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU

/-- **`Raw₀.insert` refinement, resize branch** (`UInt64` keys; key absent, size below `sizeCap`,
past the `4/3` load bound): on an exclusive array whose represented cells are all exclusive
(`ExclRep`, as for replace / erase), `insertCode` returns a fresh `Raw` cell
`⟨lean_box((Raw₀.insert m k b).1.size), A⟩` whose fresh array `A` represents
`(Raw₀.insert m k b).1.buckets` (`Raw₀.expand` of the committed buckets, bucket-for-bucket). The
cells are the old ones plus the new one (count `1` each, relinked in place), the old array is
freed, every other count and every other live object is kept. -/
theorem insert_refines_grow_bnd :
    ∃ p A st' ets css', evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) =
        .ok (.objPtr p, st') ∧
      st'.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      st'.getObjRefCount p = 1 ∧ TgtRep ev arch st' (m.insert k b).1.buckets A ets css' ∧
      css'.flatten.Perm ((st.nextId + 1) :: css.flatten) ∧ st'.getObjRefCount a = 0 ∧
      (∀ y, y ≠ a → st.getObjRefCount y ≠ 0 → st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ id o, id ≠ a → id ∉ css.flatten → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st' ∧ ExclRep ev st' (m.insert k b).1.buckets ets css' := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  have hlen : es.length = bs.size := hm.len
  have hcl : css.length = bs.size := hx.clen
  have hdep : ∀ j (h : j < bs.size), bs[j].length < D := hm.depth
  have hsb : bs.size ≤ maxSmallNat arch := hm.small
  have hsmall : size ≤ maxSmallNat arch := by have := sizeCap_le_small arch; simp at hle; omega
  have hn' : (bs[(mkIdx bs.size hpos k).1.toNat]'(mkIdx bs.size hpos k).2).contains k = false := hn
  obtain ⟨i, hi_def⟩ : ∃ i, (mkIdx bs.size hpos k).1.toNat = i := ⟨_, rfl⟩
  have hi : i < bs.size := hi_def ▸ (mkIdx bs.size hpos k).2
  have hstd : (Raw₀.insert ⟨⟨size, bs⟩, hpos⟩ k b).1 = ⟨size + 1, (expandModel (bs.set i ((bs[i]'hi).cons k b) hi).toList
      ⟨Array.replicate (bs.size * 2) .nil, by simp; omega⟩).1⟩ := by
    subst hi_def; exact std_insert_grow size bs hpos k b hn' (by simpa using hc)
  have hni : (bs[i]'hi).contains k = false := by subst hi_def; exact hn'
  have hm1 : BucketsRep ev st arch bs a (D + 1) es :=
    ⟨hm.read, hm.len, hm.elem, fun j h => Nat.lt_succ_of_lt (hm.depth j h), hm.small, hm.usize⟩
  obtain ⟨E, w, hw, h13, hbkt, hidxB, hk', hv', hbk', hpre⟩ := insertWith_pre arch rt fuel (D + 1) ev bs hpos hm1
    env k b size hbk hk hv hsz hsmall (sizeCap arch).toUInt64 1 (by decide)
    (by rw [sizeCap_toNat]; exact sizeCap_le arch) i hi_def hi hni (by rw [sizeCap_toNat]; simpa using hle)
  obtain ⟨c, hrd⟩ := hm.read
  have hi' : i < es.length := by omega
  have hic : i < css.length := by omega
  have haN : a ≤ st.nextId := rc_ne_zero_le_nextId hhb (by omega)
  obtain ⟨st₃, hrun₃, hb₃, hcell, hrd₃, hrcN, hn₃, hrcx, hlive⟩ :=
    commitThen_run ev arch rt fuel (T fuel (D + 1 + 1)) hhb (l := bs[i]'hi) hbkt (hm.elem i hi hi') hk' hv' hwf
      hbk' hrd h1 hidxB hi' (by omega) rfl h13 (expandThen (rawMk 30))
  have hcells : ∀ p ∈ css.flatten, ∃ o, st.liveHeapObj p = .ok o ∧ o.tag = 1 := fun p hp => hx.cell hlen hp
  have hcN : ∀ p ∈ css.flatten, p ≤ st.nextId := fun p hp => by
    obtain ⟨o, ho, -⟩ := hcells p hp; exact LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hhb ho
  have hx₃ := exclRep_cons hx hi hi' hcell hrcN (fun h => by have := hcN _ h; omega) fun p hp => by
    obtain ⟨o, ho, ht⟩ := hcells p hp
    exact ⟨by rw [hlive p o (hcN p hp) (cell_ne_arr hrd ho ht) ho, ho], hrcx p (hcN p hp)⟩
  have hD := depth_set (hi := hi) (l := (bs[i]'hi).cons k b) (fun j h => Nat.lt_succ_of_lt (hdep j h)) (by
    have := hdep i hi; simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at this ⊢; omega)
  obtain ⟨A, E', st', ets, css', hrunE, hE30, hEx, hA1, hA2, hT, hperm, hS0, hrcF, hliveF, hbE⟩ :=
    expandThen_run_bnd ev arch rt fuel (D + 1) hb₃ (by simpa using hpos) hrd₃ (by rw [hrcx a haN, h1])
      (by simp [hlen]) hx₃ (by simpa using hsm) (by simpa using h61) (by simpa using hU2) hD hU
      (((E.bind 11 (.objPtr (st.nextId + 1))).bind 12 (.objPtr a)).bind 16 (.u64 (tagSmallWord w.toNat)))
      (by simp [VarEnv.bind]) (rawMk 30)
  have hT' : TgtRep ev arch st' (expandModel (bs.set i ((bs[i]'hi).cons k b) hi).toList
      ⟨Array.replicate (bs.size * 2) .nil, by simp; omega⟩).1 A ets css' := by simpa only [Array.size_set] using hT
  have hperm' := hperm.trans (flatten_set_cons_perm hic (st.nextId + 1))
  have hw1 : w.toNat = size + 1 := by simpa using hw
  have hvals : evalVarList E' [16, 30] = .ok [.u64 (tagSmallWord w.toNat), .objPtr A] := by
    have h16 : E' 16 = some (.u64 (tagSmallWord w.toNat)) := by rw [hEx 16 (by decide)]; simp [VarEnv.bind]
    simp [evalVarList, h16, hE30]
  have hTF : TgtRep ev arch (st'.allocHeapCtor 0 [.u64 (tagSmallWord w.toNat), .objPtr A] []).2
      (Raw₀.insert ⟨⟨size, bs⟩, hpos⟩ k b).1.buckets A ets css' := by
    rw [hstd]
    refine hT'.congr (X := st'.nextId + 1) (fun y hy => alloc_rc_ne _ _ _ _ hy) (fun x hx => alloc_find_ne _ _ _ _ hx)
      (by omega) fun h => ?_
    rcases List.mem_cons.mp (hperm'.subset h) with h' | h'
    · omega
    · have := hcN _ h'; omega
  have hex : ∀ q ∈ css'.flatten, (st'.allocHeapCtor 0 [.u64 (tagSmallWord w.toNat), .objPtr A] []).2.getObjRefCount q
      = 1 := fun q hq => by
    have hq3 := hperm.subset hq
    obtain ⟨o, ho, ht⟩ := hx₃.cell (by simp [hlen]) hq3
    have := LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hb₃ ho
    rw [alloc_rc_ne _ _ _ _ (by omega), hrcF q (cell_ne_arr hrd₃ ho ht) (by rw [hx₃.excl q hq3]; omega), hx₃.excl q hq3]
  refine ⟨st'.nextId + 1, A, (st'.allocHeapCtor 0 [.u64 (tagSmallWord w.toNat), .objPtr A] []).2, ets, css', ?_,
    ?_, ?_, hTF, hperm', ?_, fun y hy h0 => ?_, fun id o hida hni ho => ?_,
    LeanNative.Proofs.H3.Nat.allocHeapCtor_preserves_bounded hbE ..,
    ⟨by rw [hTF.clen], fun j h₁ h₂ h₃ => hTF.chain j h₁ h₂ h₃,
      hperm.nodup_iff.mpr hx₃.nodup, hex⟩⟩
  · rw [show D + 2 = D + 1 + 1 from rfl, insertCode, hpre]
    simp only [show ¬ (size + (1 : UInt64).toNat) * 4 / 3 ≤ bs.size by simpa using hc, ↓reduceIte]
    rw [resizeCode, hrun₃, hrunE, rawMk,
      evalCodeRt_letBind_ok (evalExprRt_allocCtor hvals (by simp) (by simp [Val.wfField])), alloc_fst]
    simp [evalCodeRt]
  · rw [hstd, ← hw1]
    exact alloc_live_self ..
  · exact alloc_rc_next st' 0 [.u64 (tagSmallWord w.toNat), .objPtr A] []
  · rw [alloc_rc_ne _ _ _ _ (by omega)]; exact hS0
  · have hyN := rc_ne_zero_le_nextId hhb h0
    rw [alloc_rc_ne _ _ _ _ (by omega), hrcF y hy (by rw [hrcx y hyN]; exact h0), hrcx y hyN]
  · have hidN := LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hhb ho
    rw [alloc_live_ne _ _ _ _ (by omega)]
    refine hliveF id o hida (fun h => ?_) (hlive id o hidN hida ho)
    rcases List.mem_cons.mp ((flatten_set_cons_perm hic _).subset h) with h' | h'
    · omega
    · exact hni h'

/-- Original statement of `insert_refines_grow` (without the `HeapIdsBounded` conjunct of `insert_refines_grow_bnd`). -/
theorem insert_refines_grow :
    ∃ p A st' ets css', evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) =
        .ok (.objPtr p, st') ∧
      st'.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      st'.getObjRefCount p = 1 ∧ TgtRep ev arch st' (m.insert k b).1.buckets A ets css' ∧
      css'.flatten.Perm ((st.nextId + 1) :: css.flatten) ∧ st'.getObjRefCount a = 0 ∧
      (∀ y, y ≠ a → st.getObjRefCount y ≠ 0 → st'.getObjRefCount y = st.getObjRefCount y) ∧
      (∀ id o, id ≠ a → id ∉ css.flatten → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) := by
  obtain ⟨p, A, st', ets, css', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ :=
    insert_refines_grow_bnd arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU
  exact ⟨p, A, st', ets, css', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-! ### Successive inserts on the returned heap -/

omit hc in
/-- **`Raw₀.insert` refinement, either branch** (Layer I): on an exclusive map with exclusive cells,
`insertCode` refines `Raw₀.insert` whether or not it grows (`insert_refines` or
`insert_refines_grow_bnd`, split on the load test), so no load premise is taken. Both branches meet
at table depth `D + 2`; `hcd` bounds every chain of the grown table. -/
theorem insert_refines_any
    (hcd : css.flatten.length ≤ D) :
    ∃ p A st' es', evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) =
        .ok (.objPtr p, st') ∧
      st'.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      st'.getObjRefCount p = 1 ∧ BucketsRep ev st' arch (m.insert k b).1.buckets A (D + 2) es' ∧
      st'.getObjRefCount A = 1 := by
  by_cases hc : (m.1.size + 1) * 4 / 3 ≤ m.1.buckets.size
  · obtain ⟨st', es', hrun, hraw, hrep, hA1, -, hp1, -⟩ := insert_refines arch rt fuel (D + 1) ev m hhb
      ⟨hm.read, hm.len, hm.elem, fun j h => Nat.lt_succ_of_lt (hm.depth j h), hm.small, hm.usize⟩
      h1 env k b hwf hbk hk hv hsz hn hle hc
    exact ⟨_, a, st', es', hrun, hraw, hp1, hrep, hA1⟩
  · obtain ⟨p, A, st', ets, css', hrun, hp, hp1, hT, hperm, -⟩ :=
      insert_refines_grow_bnd arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU
    have hlen : css'.flatten.length = css.flatten.length + 1 := by simpa using hperm.length_eq
    exact ⟨p, A, st', ets, hrun, hp, hp1, hT.toBuckets (by omega), hT.arrRc⟩

/-- **Successive growth on the returned heap.** The first growing insert's postcondition supplies
every ownership premise of a second one (bounded heap, `BucketsRep` at depth `|cells| + 2`,
`ExclRep`, `rc A = 1`) to code that receives the returned cell's fields (`szv`, `bkts`) as inputs;
only the second call's scalar facts are caller premises. The cell `p` is *not* consumed by the
lowering: it stays live with its fields, so `p.1 = A` names a freed array afterwards. -/
theorem insert_grow_grow
    (k₂ : UInt64) (b₂ : β) (hwf₂ : (ev b₂).wfField = true) (hn₂ : (m.insert k b).contains k₂ = false)
    (hle₂ : (m.insert k b).1.size + 1 ≤ sizeCap arch)
    (hc₂ : ¬ ((m.insert k b).1.size + 1) * 4 / 3 ≤ (m.insert k b).1.buckets.size)
    (hsm₂ : (m.insert k b).1.buckets.size * 2 ≤ maxSmallNat arch) (h61₂ : (m.insert k b).1.buckets.size * 2 < 2 ^ 61)
    (hU2₂ : (m.insert k b).1.buckets.size * 2 < USize.size) (hU₂ : css.flatten.length + 3 ≤ UInt64.size) :
    ∃ p A st₁, evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) = .ok (.objPtr p, st₁) ∧
      st₁.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      ∀ env₂, env₂ bkts = some (.objPtr A) → env₂ szv = some (.u64 (tagSmallWord (m.insert k b).1.size)) →
        env₂ key = some (.u64 k₂) → env₂ val = some (ev b₂) →
        ∃ p₂ A₂ st₂ ets₂ css₂, evalCodeRt (withArrays arch rt) fuel env₂ st₁ (insertCode arch)
            (T fuel (css.flatten.length + 2 + 2)) = .ok (.objPtr p₂, st₂) ∧
          st₂.liveHeapObj p₂ = .ok ⟨p₂, 0, [.u64 (tagSmallWord ((m.insert k b).insert k₂ b₂).1.size), .objPtr A₂], []⟩ ∧
          st₂.getObjRefCount p₂ = 1 ∧ TgtRep ev arch st₂ ((m.insert k b).insert k₂ b₂).1.buckets A₂ ets₂ css₂ ∧
          css₂.flatten.Perm ((st₁.nextId + 1) :: (st.nextId + 1) :: css.flatten) ∧ st₂.getObjRefCount A = 0 ∧
          st₂.liveHeapObj p = st₁.liveHeapObj p ∧ HeapIdsBounded st₂ ∧
          ExclRep ev st₂ ((m.insert k b).insert k₂ b₂).1.buckets ets₂ css₂ := by
  obtain ⟨p, A, st₁, ets, css', hrun, hp, hp1, hT, hperm, -, -, -, hb₁, hx₁⟩ :=
    insert_refines_grow_bnd arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU
  have hlen : css'.flatten.length = css.flatten.length + 1 := by simpa using hperm.length_eq
  refine ⟨p, A, st₁, hrun, hp, fun env₂ hbk₂ hsz₂ hk₂ hv₂ => ?_⟩
  obtain ⟨p₂, A₂, st₂, ets₂, css₂, hrun₂, hp₂, hp₂1, hT₂, hperm₂, hA0, hrcF, hliveF, hb₂, hx₂⟩ :=
    insert_refines_grow_bnd arch rt fuel (css.flatten.length + 2) ev (m.insert k b) hb₁ (hT.toBuckets (by omega)) hx₁
      hT.arrRc env₂ k₂ b₂ hwf₂ hbk₂ hk₂ hv₂ hsz₂ hn₂ hle₂ hc₂ hsm₂ h61₂ hU2₂ (by omega)
  obtain ⟨hpA, hpc⟩ := hT.not_cell hp rfl
  refine ⟨p₂, A₂, st₂, ets₂, css₂, hrun₂, hp₂, hp₂1, hT₂, hperm₂.trans (.cons _ hperm), hA0, ?_, hb₂, hx₂⟩
  rw [hliveF p _ hpA hpc hp, hp]

/-- **Reachable handoff** (Layer II): after a *growing* insert, the caller consumes the returned cell
(`takeThen`) and inserts a fresh key that fits; the result is the double `Raw₀.insert`, the array `A`
stays unique and in place, and the first cell is freed. -/
theorem insert_grow_take_insert
    (k₂ : UInt64) (b₂ : β) (hwf₂ : (ev b₂).wfField = true) (hn₂ : (m.insert k b).contains k₂ = false)
    (hle₂ : (m.insert k b).1.size + 1 ≤ sizeCap arch)
    (hc₂ : ((m.insert k b).1.size + 1) * 4 / 3 ≤ (m.insert k b).1.buckets.size) :
    ∃ p A st₁, evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) = .ok (.objPtr p, st₁) ∧
      st₁.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      ∀ env₂, env₂ mv = some (.objPtr p) → env₂ key = some (.u64 k₂) → env₂ val = some (ev b₂) →
        ∃ st₂ es₂, evalCodeRt (withArrays arch rt) fuel env₂ st₁ (takeThen (insertCode arch))
            (T fuel (css.flatten.length + 2 + 1)) = .ok (.objPtr (st₁.nextId + 2), st₂) ∧
          st₂.liveHeapObj (st₁.nextId + 2) =
            .ok ⟨st₁.nextId + 2, 0, [.u64 (tagSmallWord ((m.insert k b).insert k₂ b₂).1.size), .objPtr A], []⟩ ∧
          BucketsRep ev st₂ arch ((m.insert k b).insert k₂ b₂).1.buckets A (css.flatten.length + 2 + 1) es₂ ∧
          st₂.getObjRefCount A = 1 ∧ st₂.getObjRefCount p = 0 ∧ HeapIdsBounded (delState st₁ p) := by
  obtain ⟨p, A, st₁, ets, css', hrun, hp, hp1, hT, hperm, -, -, -, hb₁, -⟩ :=
    insert_refines_grow_bnd arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU
  have hlen : css'.flatten.length = css.flatten.length + 1 := by simpa using hperm.length_eq
  obtain ⟨hpA, hpc⟩ := hT.not_cell hp rfl
  have hT' := hT.congr (fun y hy => delState_rc_ne st₁ hy) (fun x hx => delState_find_ne st₁ hx) hpA hpc
  refine ⟨p, A, st₁, hrun, hp, fun env₂ hmv hk₂ hv₂ => ?_⟩
  obtain ⟨st₂, es₂, hrun₂, hraw, hrep, hA1, -, -, -, hrcx, -⟩ :=
    insert_refines arch rt fuel (css.flatten.length + 2) ev (m.insert k b) (delState_heapIdsBounded hb₁ p)
      (hT'.toBuckets (by omega)) hT'.arrRc
      ((((env₂.bind 60 (.bool true)).bind szv (.u64 (tagSmallWord (m.insert k b).1.size))).bind bkts
        (.objPtr A)).bind 61 .unit) k₂ b₂ hwf₂ (by simp [VarEnv.bind, bkts])
      (by simpa [VarEnv.bind, key, bkts, szv] using hk₂) (by simpa [VarEnv.bind, val, bkts, szv] using hv₂)
      (by simp [VarEnv.bind, bkts, szv]) hn₂ hle₂ hc₂
  have hple : p ≤ st₁.nextId := rc_ne_zero_le_nextId hb₁ (by omega)
  refine ⟨st₂, es₂, by rw [takeThen_run _ hmv hp hp1]; exact hrun₂.trans (by rw [delState_nextId]), hraw, hrep, hA1, ?_,
    delState_heapIdsBounded hb₁ p⟩
  rw [hrcx p hple, delState_rc_self]

/-- **Handoff, then a second growing insert.** After a growing insert, `takeThen` consumes the returned
cell `p` (freed, fields moved) and the second insert grows again from the moved array `A`, which is
released (count `0`). The result is `Std`'s double insert, with `HeapIdsBounded` and `ExclRep`. -/
theorem insert_grow_take_grow
    (k₂ : UInt64) (b₂ : β) (hwf₂ : (ev b₂).wfField = true) (hn₂ : (m.insert k b).contains k₂ = false)
    (hle₂ : (m.insert k b).1.size + 1 ≤ sizeCap arch)
    (hc₂ : ¬ ((m.insert k b).1.size + 1) * 4 / 3 ≤ (m.insert k b).1.buckets.size)
    (hsm₂ : (m.insert k b).1.buckets.size * 2 ≤ maxSmallNat arch) (h61₂ : (m.insert k b).1.buckets.size * 2 < 2 ^ 61)
    (hU2₂ : (m.insert k b).1.buckets.size * 2 < USize.size) (hU₂ : css.flatten.length + 3 ≤ UInt64.size) :
    ∃ p A st₁, evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) = .ok (.objPtr p, st₁) ∧
      st₁.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      ∀ env₂, env₂ mv = some (.objPtr p) → env₂ key = some (.u64 k₂) → env₂ val = some (ev b₂) →
        ∃ p₂ A₂ st₂ ets₂ css₂, evalCodeRt (withArrays arch rt) fuel env₂ st₁ (takeThen (insertCode arch))
            (T fuel (css.flatten.length + 2 + 2)) = .ok (.objPtr p₂, st₂) ∧
          st₂.liveHeapObj p₂ = .ok ⟨p₂, 0, [.u64 (tagSmallWord ((m.insert k b).insert k₂ b₂).1.size), .objPtr A₂], []⟩ ∧
          st₂.getObjRefCount p₂ = 1 ∧ TgtRep ev arch st₂ ((m.insert k b).insert k₂ b₂).1.buckets A₂ ets₂ css₂ ∧
          css₂.flatten.Perm ((st₁.nextId + 1) :: (st.nextId + 1) :: css.flatten) ∧ st₂.getObjRefCount A = 0 ∧
          (delState st₁ p).getObjRefCount p = 0 ∧ HeapIdsBounded st₂ ∧
          ExclRep ev st₂ ((m.insert k b).insert k₂ b₂).1.buckets ets₂ css₂ := by
  obtain ⟨p, A, st₁, ets, css', hrun, hp, hp1, hT, hperm, -, -, -, hb₁, hx₁⟩ :=
    insert_refines_grow_bnd arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU
  have hlen : css'.flatten.length = css.flatten.length + 1 := by simpa using hperm.length_eq
  obtain ⟨hpA, hpc⟩ := hT.not_cell hp rfl
  have hT' := hT.congr (fun y hy => delState_rc_ne st₁ hy) (fun x hx => delState_find_ne st₁ hx) hpA hpc
  refine ⟨p, A, st₁, hrun, hp, fun env₂ hmv hk₂ hv₂ => ?_⟩
  obtain ⟨p₂, A₂, st₂, ets₂, css₂, hrun₂, hp₂, hp₂1, hT₂, hperm₂, hA0, -, -, hb₂, hx₂⟩ :=
    insert_refines_grow_bnd arch rt fuel (css.flatten.length + 2) ev (m.insert k b) (delState_heapIdsBounded hb₁ p)
      (hT'.toBuckets (by omega)) (hx₁.del hpc) hT'.arrRc
      ((((env₂.bind 60 (.bool true)).bind szv (.u64 (tagSmallWord (m.insert k b).1.size))).bind bkts
        (.objPtr A)).bind 61 .unit) k₂ b₂ hwf₂ (by simp [VarEnv.bind, bkts])
      (by simpa [VarEnv.bind, key, bkts, szv] using hk₂) (by simpa [VarEnv.bind, val, bkts, szv] using hv₂)
      (by simp [VarEnv.bind, bkts, szv]) hn₂ hle₂ hc₂ hsm₂ h61₂ hU2₂ (by omega)
  refine ⟨p₂, A₂, st₂, ets₂, css₂, by rw [takeThen_run _ hmv hp hp1]; exact hrun₂, hp₂, hp₂1, hT₂,
    hperm₂.trans (.cons _ hperm), hA0, delState_rc_self st₁ p, hb₂, hx₂⟩

/-- **Growing insert, then any insert** (`hc₂` discharged): the second call on the returned fields
refines the double `Raw₀.insert` whether it grows again or fits (`insert_refines_any`). -/
theorem insert_grow_then
    (k₂ : UInt64) (b₂ : β) (hwf₂ : (ev b₂).wfField = true) (hn₂ : (m.insert k b).contains k₂ = false)
    (hle₂ : (m.insert k b).1.size + 1 ≤ sizeCap arch)
    (hsm₂ : (m.insert k b).1.buckets.size * 2 ≤ maxSmallNat arch) (h61₂ : (m.insert k b).1.buckets.size * 2 < 2 ^ 61)
    (hU2₂ : (m.insert k b).1.buckets.size * 2 < USize.size) (hU₂ : css.flatten.length + 3 ≤ UInt64.size) :
    ∃ p A st₁, evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) = .ok (.objPtr p, st₁) ∧
      st₁.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      ∀ env₂, env₂ bkts = some (.objPtr A) → env₂ szv = some (.u64 (tagSmallWord (m.insert k b).1.size)) →
        env₂ key = some (.u64 k₂) → env₂ val = some (ev b₂) →
        ∃ p₂ A₂ st₂ es₂, evalCodeRt (withArrays arch rt) fuel env₂ st₁ (insertCode arch)
            (T fuel (css.flatten.length + 2 + 2)) = .ok (.objPtr p₂, st₂) ∧
          st₂.liveHeapObj p₂ = .ok ⟨p₂, 0, [.u64 (tagSmallWord ((m.insert k b).insert k₂ b₂).1.size), .objPtr A₂], []⟩ ∧
          st₂.getObjRefCount p₂ = 1 ∧
          BucketsRep ev st₂ arch ((m.insert k b).insert k₂ b₂).1.buckets A₂ (css.flatten.length + 2 + 2) es₂ ∧
          st₂.getObjRefCount A₂ = 1 := by
  obtain ⟨p, A, st₁, ets, css', hrun, hp, -, hT, hperm, -, -, -, hb₁, hx₁⟩ :=
    insert_refines_grow_bnd arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU
  have hlen : css'.flatten.length = css.flatten.length + 1 := by simpa using hperm.length_eq
  exact ⟨p, A, st₁, hrun, hp, fun env₂ hbk₂ hsz₂ hk₂ hv₂ =>
    insert_refines_any arch rt fuel (css.flatten.length + 2) ev (m.insert k b) hb₁ (hT.toBuckets (by omega)) hx₁
      hT.arrRc env₂ k₂ b₂ hwf₂ hbk₂ hk₂ hv₂ hsz₂ hn₂ hle₂ hsm₂ h61₂ hU2₂ (by omega) (by omega)⟩

/-- **Handoff, then any insert** (`hc₂` discharged): after a growing insert, `takeThen` consumes the
returned cell and the second insert refines the double `Raw₀.insert` whether it grows or fits. -/
theorem insert_grow_take_then
    (k₂ : UInt64) (b₂ : β) (hwf₂ : (ev b₂).wfField = true) (hn₂ : (m.insert k b).contains k₂ = false)
    (hle₂ : (m.insert k b).1.size + 1 ≤ sizeCap arch)
    (hsm₂ : (m.insert k b).1.buckets.size * 2 ≤ maxSmallNat arch) (h61₂ : (m.insert k b).1.buckets.size * 2 < 2 ^ 61)
    (hU2₂ : (m.insert k b).1.buckets.size * 2 < USize.size) (hU₂ : css.flatten.length + 3 ≤ UInt64.size) :
    ∃ p A st₁, evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 2)) = .ok (.objPtr p, st₁) ∧
      st₁.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr A], []⟩ ∧
      ∀ env₂, env₂ mv = some (.objPtr p) → env₂ key = some (.u64 k₂) → env₂ val = some (ev b₂) →
        ∃ p₂ A₂ st₂ es₂, evalCodeRt (withArrays arch rt) fuel env₂ st₁ (takeThen (insertCode arch))
            (T fuel (css.flatten.length + 2 + 2)) = .ok (.objPtr p₂, st₂) ∧
          st₂.liveHeapObj p₂ = .ok ⟨p₂, 0, [.u64 (tagSmallWord ((m.insert k b).insert k₂ b₂).1.size), .objPtr A₂], []⟩ ∧
          st₂.getObjRefCount p₂ = 1 ∧
          BucketsRep ev st₂ arch ((m.insert k b).insert k₂ b₂).1.buckets A₂ (css.flatten.length + 2 + 2) es₂ ∧
          st₂.getObjRefCount A₂ = 1 := by
  obtain ⟨p, A, st₁, ets, css', hrun, hp, hp1, hT, hperm, -, -, -, hb₁, hx₁⟩ :=
    insert_refines_grow_bnd arch rt fuel D ev m hhb hm hx h1 env k b hwf hbk hk hv hsz hn hle hc hsm h61 hU2 hU
  have hlen : css'.flatten.length = css.flatten.length + 1 := by simpa using hperm.length_eq
  obtain ⟨hpA, hpc⟩ := hT.not_cell hp rfl
  have hT' := hT.congr (fun y hy => delState_rc_ne st₁ hy) (fun x hx => delState_find_ne st₁ hx) hpA hpc
  refine ⟨p, A, st₁, hrun, hp, fun env₂ hmv hk₂ hv₂ => ?_⟩
  rw [takeThen_run _ hmv hp hp1]
  exact insert_refines_any arch rt fuel (css.flatten.length + 2) ev (m.insert k b) (delState_heapIdsBounded hb₁ p)
    (hT'.toBuckets (by omega)) (hx₁.del hpc) hT'.arrRc
    ((((env₂.bind 60 (.bool true)).bind szv (.u64 (tagSmallWord (m.insert k b).1.size))).bind bkts
      (.objPtr A)).bind 61 .unit) k₂ b₂ hwf₂ (by simp [VarEnv.bind, bkts])
    (by simpa [VarEnv.bind, key, bkts, szv] using hk₂) (by simpa [VarEnv.bind, val, bkts, szv] using hv₂)
    (by simp [VarEnv.bind, bkts, szv]) hn₂ hle₂ hsm₂ h61₂ hU2₂ (by omega) (by omega)

end GrowInsert

end LeanNative.Proofs.H3.HashMapResize
