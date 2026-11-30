import LeanNative.Proofs.H3.HashMapErase

/-!
# H3.2-A2 slice 6c: resize (`expand`) building blocks (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

Layer I pieces of the `resizeCode` refinement (slice 6b lowering), under explicit ownership
premises only: `hm_ac_len` computes `AssocList.length` (`acLen_run`, heap unchanged), and a
generic `seqFor` invariant (`evalSeqLoop_inv`), the `fill` prefix (`fill_then`), and the exact
`Std` bridge `expand_eq_model` / `expandIfNecessary_grow` (bucket-for-bucket, not up to
permutation). Not yet covered here: the relink / move loops against `expandModel`, successive
resizes of the same returned heap, shared-map success, native / G2 and the G5 mutant.
-/

namespace LeanNative.Proofs.H3.HashMapResize

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.HashMapSoundness LeanNative.Proofs.H3.HashMapLookup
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
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hnb
  simp [evalExpr, evalVarList, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hf]

/-- **`hm_ac_len` computes `AssocList.length`** (borrowed walk, heap unchanged). -/
theorem acLen_run {β : Type} (ev : β → Val) (st : HeapState) (fuel : Nat) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (d : Nat), ListRep ev st l v → l.length < d →
      evalDeclWith fuel (T fuel d) acLenDecl [v] st = .ok (.u64 l.length.toUInt64, st)
  | .nil, v, d, hv, _ => by
    simp only [ListRep] at hv; subst hv
    rfl
  | .cons k' b t, v, d, hv, hd => by
    obtain ⟨p, o, tv, rfl, ho, htag, hf, ht⟩ := hv
    simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have ih := acLen_run ev st fuel t tv d ht (by rw [AssocList.length_eq]; omega)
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
to `37`, with every object of the input heap (counts and payloads) preserved. -/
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

`Raw₀.expand.go` and its equations are `private` in `Std` (Lean v4.35.0,
`Std/Data/DHashMap/Internal/Defs.lean`); the public `Raw₀.expand.eq_1` already mentions it and the
only public `expand` lemma (`toListModel_expand`) is up to permutation. The two `local` macros
below are the **only** references to it: they name the kernel constant
`_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go` (and its
`eq_def`), so they are **pinned to the v4.35.0 toolchain** (`lean-toolchain`); a Std change of the
private-name mangling fails `go_initial` / `go_step` at compile time, never silently. No axiom or
unchecked code is involved; the adapter theorems are `private` and every public statement uses only
public `Std` names (`Raw₀.expand`, `Raw₀.reinsertAux`, `AssocList.foldl`). -/

open Lean in
/-- Pinned (v4.35.0) kernel name of `Std`'s private `Raw₀.expand.go`, extended by `sfx`. -/
private def stdGoName (sfx : List String) : Name :=
  (["Std", "DHashMap", "Internal", "Raw₀", "expand", "go"] ++ sfx).foldl Name.mkStr
    (Name.mkNum `_private.Std.Data.DHashMap.Internal.Defs 0)

/-- `Std`'s private `Raw₀.expand.go` (pinned to v4.35.0). -/
local macro "stdExpandGo%" : term => return Lean.mkIdent (stdGoName [])

/-- The `eq_def` equation of `Std`'s private `Raw₀.expand.go` (pinned to v4.35.0). -/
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

end LeanNative.Proofs.H3.HashMapResize
