import LeanNative.Proofs.H3.HashMapSoundness
import Std.Data.DHashMap.Internal.AssocList.Lemmas

/-!
# H3.2-A2 slice 2: `contains` / `get?` refine `Std` (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

The lowered lookups `containsCode` / `getCode` (bucket selection of slice 1, then a recursive
borrowed `AssocList` walk through the module call table `recFuncTable fuel hmDecls`) compute,
for **every** `Std.DHashMap.Internal.Raw₀ UInt64 (fun _ => β)` whose bucket array is represented
on the heap (`BucketsRep`), exactly

* `Raw₀.contains m k` (`contains_refines`), heap unchanged;
* `Raw₀.Const.get? m k` (`get?_refines`), encoded by `optOut`: `none ↦ lean_box(0)`,
  `some b ↦` one `lean_inc` of `b` and a fresh `Option.some` cell.

Statements quantify over the actual `Std` definitions (not a toy map); the representation is
abstract in the element encoding `ev`. Keys are `UInt64` (`hash k = k`). `Nat` / `String` keys,
`insert` / `erase` / `size` / resize are later A2 slices (`HashMapInsert`, `HashMapErase`).
-/

namespace LeanNative.Proofs.H3.HashMapLookup

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.HashMapSoundness
open LeanNative.Proofs.H3.ArraySoundness (idxOf_box evalExprRt_lowerArrCall rt_getSize rt_fgetBorrowed)
open Std.DHashMap.Internal

theorem evalCode_letBind_ok {fuel : Nat} {env : VarEnv} {st st' : HeapState}
    {funcs : FuncTable} {d : VarId} {ty : LNIRType} {e : LNIRExpr} {k : LNIRCode} {v : Val}
    (h : evalExpr env st e funcs = .ok (v, st')) :
    evalCode fuel env st (.letBind d ty e k) funcs = evalCode fuel (env.bind d v) st' k funcs := by
  rw [evalCode, h]

theorem evalCode_ite_bool {fuel : Nat} {env : VarEnv} {st : HeapState} {funcs : FuncTable}
    {c : VarId} {t e : LNIRCode} {b : Bool} (h : env c = some (.bool b)) :
    evalCode fuel env st (.ite c t e) funcs = if b then evalCode fuel env st t funcs
      else evalCode fuel env st e funcs := by
  cases b <;> simp [evalCode, h]

theorem eq_u64 (a b : UInt64) : evalBinOp .eq (.u64 a) (.u64 b) = .ok (.bool (a == b)) := rfl

theorem evalExpr_eqVars {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x y : VarId}
    {a b : UInt64} (hx : env x = some (.u64 a)) (hy : env y = some (.u64 b)) :
    evalExpr env st (.scalar (.binOp .eq (.var x) (.var y))) funcs = .ok (.bool (a == b), st) := by
  simp only [evalExpr, evalScalarExpr, hx, hy, eq_u64]

theorem evalExpr_eqConst {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {a b : UInt64} (hx : env x = some (.u64 a)) :
    evalExpr env st (.scalar (.binOp .eq (.var x) (.constU64 b))) funcs = .ok (.bool (a == b), st) := by
  simp only [evalExpr, evalScalarExpr, hx, eq_u64]

theorem evalExpr_ctorTag_obj {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {p : Nat} {o : HeapObj} (hx : env x = some (.objPtr p)) (ho : st.liveHeapObj p = .ok o) :
    evalExpr env st (.call "lean_native_ctor_tag" [x] .i64) funcs = .ok (.u64 o.tag.toUInt64, st) := by
  simp only [evalExpr, evalVarList, hx]
  simp [ho, Except.map]

theorem evalExpr_ctorTag_box {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {t : UInt64} (hx : env x = some (.tuple [.u64 t])) :
    evalExpr env st (.call "lean_native_ctor_tag" [x] .i64) funcs = .ok (.u64 t, st) := by
  simp only [evalExpr, evalVarList, hx]
  simp


/-- `AssocList UInt64 β` encoding: `nil` is `lean_box(0)`, `cons k b t` a live tag-1 cell `[k, ev b, t]`. -/
def ListRep {β : Type} (ev : β → Val) (st : HeapState) : AssocList UInt64 (fun _ => β) → Val → Prop
  | .nil, v => v = .tuple [.u64 0]
  | .cons k b t, v => ∃ p o tv, v = .objPtr p ∧ st.liveHeapObj p = .ok o ∧ o.tag = 1 ∧
      o.objFields = [.u64 k, ev b, tv] ∧ ListRep ev st t tv

/-- The HashMap helper module call table at call depth `d`. -/
abbrev T (fuel d : Nat) : FuncTable := recFuncTable fuel hmDecls d

theorem T_contains (fuel d : Nat) :
    T fuel (d + 1) acContainsName = some (evalDeclWith fuel (T fuel d) acContainsDecl) := by
  simp [T, recFuncTable, moduleFuncTableWith, hmDecls, acContainsDecl]

theorem evalExpr_ctorGetObj {env : VarEnv} {st : HeapState} {funcs : FuncTable} {x : VarId}
    {p : Nat} {o : HeapObj} {i : Nat} {v : Val} (hx : env x = some (.objPtr p))
    (ho : st.liveHeapObj p = .ok o) (hi : o.objFields[i]? = some v) :
    evalExpr env st (.ctorGetObj x i) funcs = .ok (v, st) := by
  simp only [evalExpr, evalCtorGet, hx, ho, Except.bind, ite_true, hi]

theorem evalExpr_selfCall {env : VarEnv} {st : HeapState} {funcs : FuncTable} {f : String}
    {x y : VarId} {a b : Val} {ty : LNIRType} {F : FnSem} (hx : env x = some a)
    (hy : env y = some b) (hnb : f ∉ builtinCallNames) (hf : funcs f = some F) :
    evalExpr env st (.call f [x, y] ty) funcs = F [a, b] st := by
  simp only [builtinCallNames, List.mem_cons, not_or] at hnb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hnb
  simp [evalExpr, evalVarList, hx, hy, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hf]

/-- Peel one level of call depth off a walk on `cons k b t`. -/
theorem depth_pred {β : Type} {k : UInt64} {b : β} {t : AssocList UInt64 (fun _ => β)} {d : Nat}
    (hd : (AssocList.cons k b t).length < d) : ∃ d', d = d' + 1 ∧ t.length < d' :=
  ⟨d - 1, by simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hd; omega,
    by simp only [AssocList.length_eq, AssocList.toList_cons, List.length_cons] at hd ⊢; omega⟩

/-- Walk environment after the tag test and the key load of one cons cell. -/
abbrev acEnv (p : Nat) (k k' : UInt64) : VarEnv :=
  ((((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)).bind 2 (.u64 (1 : Nat).toUInt64)).bind 3
    (.bool false)).bind 4 (.u64 k')

/-- One cons step of the shared walk `acWalk` on a live tag-1 cell `[k', x, tv]`: a hit runs `onHit`
with the comparison slots bound; a miss loads the tail into slot `6` before the self call. -/
theorem acWalk_cons {fuel : Nat} {funcs : FuncTable} {st : HeapState} {self : String} {retTy : LNIRType}
    {onNil onHit : LNIRCode} {p : Nat} {o : HeapObj} {k k' : UInt64} {x tv : Val}
    (ho : st.liveHeapObj p = .ok o) (htag : o.tag = 1) (hf : o.objFields = [.u64 k', x, tv]) :
    evalCode fuel ((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)) st (acWalk self retTy onNil onHit) funcs =
      if k' == k then evalCode fuel (acEnv p k k' |>.bind 5 (.bool true)) st onHit funcs
      else evalCode fuel (((acEnv p k k').bind 5 (.bool false)).bind 6 tv) st
        (.letBind 7 retTy (.call self [6, kv] retTy) (.ret 7)) funcs := by
  rw [acWalk, evalCode_letBind_ok (evalExpr_ctorTag_obj rfl ho), evalCode_letBind_ok
    (evalExpr_eqConst (VarEnv.bind_self _ _ _)), evalCode_ite_bool (VarEnv.bind_self _ _ _), htag]
  rw [show ((1 : Nat).toUInt64 == 0) = false from rfl]; simp only [Bool.false_eq_true, ite_false]
  rw [evalCode_letBind_ok (evalExpr_ctorGetObj (i := 0) (v := .u64 k') rfl ho (by simp [hf])), evalCode_letBind_ok
    (evalExpr_eqVars (VarEnv.bind_self _ _ _) rfl), evalCode_ite_bool (VarEnv.bind_self _ _ _)]
  cases hkk : k' == k
  · simp only [Bool.false_eq_true, ite_false]; exact evalCode_letBind_ok (evalExpr_ctorGetObj (i := 2) (v := tv) rfl ho (by simp [hf]))
  · rfl

theorem acContains_run {β : Type} (ev : β → Val) (st : HeapState) (fuel : Nat) (k : UInt64) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (d : Nat), ListRep ev st l v → l.length < d →
      evalDeclWith fuel (T fuel d) acContainsDecl [v, .u64 k] st = .ok (.bool (l.contains k), st)
  | .nil, v, d, hv, _ => by
    simp only [ListRep] at hv; subst hv
    rfl
  | .cons k' b t, v, d, hv, hd => by
    obtain ⟨p, o, tv, rfl, ho, htag, hf, ht⟩ := hv
    obtain ⟨d, rfl, hlen⟩ := depth_pred hd
    have ih := acContains_run ev st fuel k t tv d ht hlen
    show evalCode fuel ((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)) st acContainsBody _ = _
    rw [acContainsBody, acWalk_cons ho htag hf]
    cases hkk : k' == k
    · simp only [Bool.false_eq_true, ite_false]
      rw [evalCode_letBind_ok ((evalExpr_selfCall (VarEnv.bind_self _ _ _) rfl (by decide) (T_contains fuel d)).trans ih)]
      simp [evalCode, VarEnv.bind, AssocList.contains, hkk]
    · simp [evalCode, evalExpr, evalScalarExpr, VarEnv.bind, AssocList.contains, hkk]

/-- `Option β` result of `get?`: `none` is `lean_box(0)`; `some b` is `lean_inc(v)` then a fresh
`Option.some` cell (tag `1`, one owning field), exactly the compiled hit path. -/
def optOut {β : Type} (ev : β → Val) (st : HeapState) : Option β → Except UBError (Val × HeapState)
  | none => .ok (.tuple [.u64 0], st)
  | some b => (st.evalIncRef (VarEnv.empty.bind 0 (ev b)) 0 1).bind fun st1 =>
    if (ev b).wfField then .ok (.objPtr (st1.allocHeapCtor 1 [ev b] []).1, (st1.allocHeapCtor 1 [ev b] []).2)
    else .error (.typeError "allocCtor: object field is a tuple owning an edge")

theorem evalCode_letBind_ret {fuel : Nat} {env : VarEnv} {st : HeapState} {funcs : FuncTable}
    {d : VarId} {ty : LNIRType} {e : LNIRExpr} :
    evalCode fuel env st (.letBind d ty e (.ret d)) funcs = evalExpr env st e funcs := by
  rw [evalCode]; split <;> simp_all [evalCode]

theorem T_get (fuel d : Nat) :
    T fuel (d + 1) acGetName = some (evalDeclWith fuel (T fuel d) acGetDecl) := by
  simp [T, recFuncTable, moduleFuncTableWith, hmDecls, acGetDecl, acContainsDecl,
    acContainsName, acGetName]

theorem acGet_run {β : Type} (ev : β → Val) (st : HeapState) (fuel : Nat) (k : UInt64) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val) (d : Nat), ListRep ev st l v → l.length < d →
      evalDeclWith fuel (T fuel d) acGetDecl [v, .u64 k] st = optOut ev st (l.get? k)
  | .nil, v, d, hv, _ => by
    simp only [ListRep] at hv; subst hv
    rfl
  | .cons k' b t, v, d, hv, hd => by
    obtain ⟨p, o, tv, rfl, ho, htag, hf, ht⟩ := hv
    obtain ⟨d, rfl, hlen⟩ := depth_pred hd
    have ih := acGet_run ev st fuel k t tv d ht hlen
    show evalCode fuel ((VarEnv.empty.bind lv (.objPtr p)).bind kv (.u64 k)) st acGetBody _ = _
    rw [acGetBody, acWalk_cons ho htag hf]
    by_cases hkk : (k' == k) = true
    · simp only [hkk, ite_true]
      rw [evalCode_letBind_ok (evalExpr_ctorGetObj (i := 1) (v := ev b) rfl ho (by simp [hf]))]
      simp only [AssocList.get?, hkk, Bool.cond_true, optOut]
      rw [evalCode]
      have hinc : ∀ (e₁ e₂ : VarEnv) (v : Val), e₁ 9 = some v → e₂ 0 = some v →
          st.evalIncRef e₁ 9 1 = st.evalIncRef e₂ 0 1 := by
        intro e₁ e₂ v h1 h2
        simp only [HeapState.evalIncRef, h1, h2]
        cases v <;> rfl
      rw [hinc _ (VarEnv.empty.bind 0 (ev b)) (ev b) (VarEnv.bind_self _ _ _) (VarEnv.bind_self _ _ _)]
      cases st.evalIncRef (VarEnv.empty.bind 0 (ev b)) 0 1 with
      | error e => rfl
      | ok st1 =>
        simp only [Except.bind]
        rw [evalCode_letBind_ret]
        simp only [evalExpr, evalVarList, VarEnv.bind_self]
        cases hw : (ev b).wfField <;> simp [hw]
    · simp only [Bool.not_eq_true] at hkk
      simp only [hkk, Bool.false_eq_true, ite_false, AssocList.get?, Bool.cond_false]
      rw [evalCode_letBind_ret, evalExpr_selfCall (VarEnv.bind_self _ _ _) rfl (by decide) (T_get fuel d), ih]
/-- Bucket selection, for any continuation: the bucket `es[mkIdx]` is bound to `bkt` (borrowed),
the heap is untouched and only the scratch slots `sz idx idxB bkt` are written. -/
theorem bucketThen_refines (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat) (funcs : FuncTable)
    {env : VarEnv} {st : HeapState} {a : Nat} {c h : UInt64} {es : List Val} (k : LNIRCode)
    (hpos : 0 < es.length) (hs : es.length ≤ maxSmallNat arch) (hU : es.length < USize.size)
    (hrd : st.readArr a = .ok (es, c))
    (hb : env bkts = some (.objPtr a)) (hh : env hsh = some (.u64 h)) :
    ∃ env' : VarEnv, (∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → env' x = env x) ∧
      env' bkt = some (es[(mkIdx es.length hpos h).1.toNat]'(mkIdx es.length hpos h).2) ∧
      evalCodeRt (withArrays arch rt) fuel env st (bucketThen idxExpr k) funcs =
        evalCodeRt (withArrays arch rt) fuel env' st k funcs ∧
      env' sz = some (.u64 (tagSmallWord es.length)) ∧
      env' idxB = some (.u64 (tagSmallWord (mkIdx es.length hpos h).1.toNat)) := by
  let env₁ := env.bind sz (.u64 (tagSmallWord es.length))
  have hsz : evalExprRt (withArrays arch rt) env st (lowerArrCall .getSize [bkts]) funcs =
      .ok (.u64 (tagSmallWord es.length), st) := by
    rw [evalExprRt_lowerArrCall arch rt .getSize env st [bkts] [.objPtr a] (by simp [evalVarList, hb]),
      rt_getSize arch hrd hs]
  obtain ⟨w, hw, hwn⟩ := eval_idxExpr (env := env₁) hpos hs hU (VarEnv.bind_self _ _ _)
    ((VarEnv.bind_ne _ _ _ _ rfl).trans hh)
  let env₂ := env₁.bind idx (.u64 w)
  have hi : w.toNat < es.length := hwn ▸ (mkIdx es.length hpos h).2
  have hget : evalExprRt (withArrays arch rt) (env₂.bind idxB (.u64 (tagSmallWord w.toNat))) st
      (lowerArrCall .fgetBorrowed [bkts, idxB]) funcs = .ok (es[w.toNat], st) := by
    rw [evalExprRt_lowerArrCall arch rt .fgetBorrowed _ st _ [.objPtr a, .u64 (tagSmallWord w.toNat)]
      (by have hb0 : env 0 = some (.objPtr a) := hb
          simp [evalVarList, env₂, env₁, bkts, sz, idx, idxB, hb0]),
      rt_fgetBorrowed arch hrd (idxOf_box arch (by omega)) hi]
    simp [List.getElem?_eq_getElem hi]
  refine ⟨(env₂.bind idxB (.u64 (tagSmallWord w.toNat))).bind bkt (es[w.toNat]), ?_, ?_, ?_, ?_, ?_⟩
  · intro x h1 h2 h3 h4
    simp [env₂, env₁, VarEnv.bind, h1, h2, h3, h4]
  · simp [hwn]
  · rw [bucketThen, evalCodeRt_letBind_ok hsz, evalCodeRt_letBind_ok (evalExprRt_scalar_ok hw),
      evalCodeRt_letBind_ok (evalExprRt_scalar_ok (eval_boxIdxExpr (env := env₂) (VarEnv.bind_self _ _ _))),
      evalCodeRt_letBind_ok hget]
  · rfl
  · simp [env₂, VarEnv.bind, bkt, idxB, hwn]

theorem evalExprRt_localCall {rt : RuntimeTable} {env : VarEnv} {st : HeapState} {funcs : FuncTable}
    {f : String} {args : List VarId} {ty : LNIRType} :
    evalExprRt rt env st (.call f args ty false) funcs = evalExpr env st (.call f args ty false) funcs := by
  simp [evalExprRt]

/-- The bucket array `bs` is represented by array object `a` in `st` with element list `es`:
every bucket by its `AssocList` encoding, every walk within call depth `D`. -/
structure BucketsRep {β : Type} (ev : β → Val) (st : HeapState) (arch : TargetArch)
    (bs : Array (AssocList UInt64 (fun _ => β))) (a D : Nat) (es : List Val) : Prop where
  read : ∃ cap, st.readArr a = .ok (es, cap)
  len : es.length = bs.size
  elem : ∀ i (h₁ : i < bs.size) (h₂ : i < es.length), ListRep ev st bs[i] es[i]
  depth : ∀ i (h : i < bs.size), bs[i].length < D
  small : bs.size ≤ maxSmallNat arch
  usize : bs.size < USize.size

/-- Updating one bucket by a list no longer than `D` keeps every chain under the depth bound `D`. -/
theorem depth_set {β : Type} {bs : Array (AssocList UInt64 (fun _ => β))} {D i : Nat} {hi : i < bs.size}
    {l : AssocList UInt64 (fun _ => β)} (hD : ∀ j (h : j < bs.size), bs[j].length < D) (hl : l.length < D) :
    ∀ j (h : j < (bs.set i l hi).size), (bs.set i l hi)[j].length < D := fun j hj => by
  by_cases hji : i = j
  · subst hji; simpa using hl
  · simpa [Array.getElem_set, hji] using hD j (by simpa using hj)

/-- Lowered lookup on represented buckets: the walk named `fn` is run on the `Std` bucket
`bs[mkIdx bs.size _ k]` (borrowed) — the common core of `contains` and `get?`. -/
theorem lookup_core {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    {st : HeapState} {a : Nat} {es : List Val} (hm : BucketsRep ev st arch bs a D es)
    (env : VarEnv) (k : UInt64) (hb : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (fn : String) (decl : LNIRDecl) (ty : LNIRType)
    (hT : T fuel (D + 1) fn = some (evalDeclWith fuel (T fuel D) decl)) (hnb : fn ∉ builtinCallNames)
    (r : Except UBError (Val × HeapState))
    (hwalk : ∀ v, ListRep ev st (bs[(mkIdx bs.size hpos k).1.toNat]'(mkIdx bs.size hpos k).2) v →
      evalDeclWith fuel (T fuel D) decl [v, .u64 k] st = r) :
    evalCodeRt (withArrays arch rt) fuel env st (lookupWith idxExpr fn ty) (T fuel (D + 1)) =
      r.bind fun p => .ok p := by
  obtain ⟨⟨cap, hrd⟩, hlen, hel, -, hs, hU⟩ := hm
  have hpos' : 0 < es.length := hlen ▸ hpos
  have hke : evalScalarExpr env (.var key) = .ok (.u64 k) := by simp [evalScalarExpr, hk]
  rw [lookupWith, evalCodeRt_letBind_ok (evalExprRt_scalar_ok hke)]
  obtain ⟨env', hfr, hbk, hrun, -, -⟩ := bucketThen_refines arch rt fuel (T fuel (D + 1))
    (env := env.bind hsh (.u64 k)) (h := k)
    (.letBind res ty (.call fn [bkt, key] ty) (.ret res)) hpos' (hlen ▸ hs) (hlen ▸ hU) hrd
    (by rw [VarEnv.bind_ne _ _ _ _ rfl]; exact hb) (VarEnv.bind_self _ _ _)
  rw [hrun]
  have hk' : env' key = some (.u64 k) := by
    rw [hfr key (by decide) (by decide) (by decide) (by decide), VarEnv.bind_ne _ _ _ _ rfl, hk]
  have hi := (mkIdx bs.size hpos k).2
  have hidx : (mkIdx es.length hpos' k).1.toNat = (mkIdx bs.size hpos k).1.toNat := by
    simp only [mkIdx_toNat hpos' (hlen ▸ hU), mkIdx_toNat hpos hU, hlen]
  have hi' : (mkIdx bs.size hpos k).1.toNat < es.length := by rw [hlen]; exact hi
  have hrep : ListRep ev st (bs[(mkIdx bs.size hpos k).1.toNat]'hi)
      (es[(mkIdx es.length hpos' k).1.toNat]'(mkIdx es.length hpos' k).2) := by
    have := hel _ hi hi'
    simp only [hidx]; exact this
  rw [evalCodeRt, evalExprRt_localCall, evalExpr_selfCall hbk hk' hnb hT, hwalk _ hrep]
  cases r with
  | error e => rfl
  | ok p => obtain ⟨v, st'⟩ := p; simp [Except.bind, evalCodeRt]

/-- **`Raw₀.contains` refinement** (`UInt64` keys): the lowered lookup returns exactly
`Std.DHashMap.Internal.Raw₀.contains m k` and leaves the heap unchanged. -/
theorem contains_refines {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} {a : Nat} {es : List Val}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (env : VarEnv) (k : UInt64)
    (hb : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k)) :
    evalCodeRt (withArrays arch rt) fuel env st containsCode (T fuel (D + 1)) =
      .ok (.bool (m.contains k), st) := by
  have := lookup_core arch rt fuel D ev m.1.buckets m.2 hm env k hb hk acContainsName acContainsDecl
    .i1 (T_contains fuel D) (by decide) (.ok (.bool (m.contains k), st))
    (fun v hv => acContains_run ev st fuel k _ v D hv (hm.depth _ _))
  exact this

/-- **`Raw₀.Const.get?` refinement** (`UInt64` keys): the lowered lookup returns the encoding of
`Std.DHashMap.Internal.Raw₀.Const.get? m k` — `lean_box(0)` for `none`, for `some b` a fresh
`Option.some` cell owning one new reference to `b` (the compiled `lean_inc` + `lean_alloc_ctor`). -/
theorem get?_refines {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} {a : Nat} {es : List Val}
    (hm : BucketsRep ev st arch m.1.buckets a D es) (env : VarEnv) (k : UInt64)
    (hb : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k)) :
    evalCodeRt (withArrays arch rt) fuel env st getCode (T fuel (D + 1)) =
      optOut ev st (Raw₀.Const.get? m k) := by
  have := lookup_core arch rt fuel D ev m.1.buckets m.2 hm env k hb hk acGetName acGetDecl
    .taggedPtr (T_get fuel D) (by decide) (optOut ev st (Raw₀.Const.get? m k))
    (fun v hv => acGet_run ev st fuel k _ v D hv (hm.depth _ _))
  rw [getCode, this]
  cases optOut ev st (Raw₀.Const.get? m k) <;> rfl


end LeanNative.Proofs.H3.HashMapLookup
