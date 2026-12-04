import LeanNative.IR.BoxedWrapper
import LeanNative.Proofs.H3.ClosureSoundness

/-!
# H3.2-C1b: shape of the local `F___boxed` wrappers and of the `pap F._boxed` alias

Facts about `mkBoxedWrapperDecl` and `papTargetEntry?` (`IR/BoxedWrapper.lean`):

* the wrapper is the `closureBoxedSym funId` entry, takes exactly `sig.params.size` arguments
  (erased ones included) and calls `F` once on as many unboxed values;
* it releases exactly the boxes of the heap-boxed scalar parameters and the object parameters
  `F` borrows, each once, and nothing else;
* a scalar result is boxed with its own width: `UInt64`/`USize`/`Float`/`Float32` as a heap
  object, the narrow scalars as tagged scalars;
* `pap F._boxed` resolves to `F`'s own `(funId, arity)`, the `funId` of a declaration is its index
  in the local list whatever aliases exist, and an external `._boxed` target has no entry.
-/

namespace LeanNative.Proofs.RealLCNFBridge.BoxedWrapper

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.Runtime
open LeanNative.Semantics

/-! ## Released variables -/

/-- The variables a code block releases (`decRef`), in order, along its straight-line spine. -/
def decRefVars : LNIRCode → List VarId
  | .letBind _ _ _ k => decRefVars k
  | .decRef v _ k => v :: decRefVars k
  | .incRef _ _ k => decRefVars k
  | _ => []

/-- The indices `i, i + 1, …` of the parameters satisfying `q`. -/
def idxWhere (q : WParam → Bool) : Nat → List WParam → List Nat
  | _, [] => []
  | i, p :: ps => if q p then i :: idxWhere q (i + 1) ps else idxWhere q (i + 1) ps

theorem decRefVars_wrapBorrowDec (k : LNIRCode) :
    ∀ (i : Nat) (ps : List WParam), decRefVars (wrapBorrowDec i ps k) = idxWhere WParam.decAfter i ps ++ decRefVars k
  | _, [] => rfl
  | i, p :: ps => by
    unfold wrapBorrowDec idxWhere
    cases p.decAfter <;> simp [decRefVars, decRefVars_wrapBorrowDec k (i + 1) ps]

theorem decRefVars_wrapUnbox (base : Nat) (k : LNIRCode) :
    ∀ (i : Nat) (ps : List WParam), decRefVars (wrapUnbox base i ps k) = idxWhere WParam.decBox i ps ++ decRefVars k
  | _, [] => rfl
  | i, p :: ps => by
    unfold wrapUnbox idxWhere
    cases p.decBox <;> simp [decRefVars, decRefVars_wrapUnbox base k (i + 1) ps]

/-- The wrapper releases exactly the heap boxes, then exactly the borrowed objects. -/
theorem boxedWrapperBody_decRefVars (fSym : String) (ps : List WParam) (retTy : LNIRType) :
    decRefVars (boxedWrapperBody fSym ps retTy) =
      idxWhere WParam.decBox 0 ps ++ idxWhere WParam.decAfter 0 ps := by
  simp [boxedWrapperBody, decRefVars_wrapUnbox, decRefVars, decRefVars_wrapBorrowDec]

theorem idxWhere_ge (q : WParam → Bool) : ∀ (i : Nat) (ps : List WParam), ∀ j ∈ idxWhere q i ps, i ≤ j
  | _, [] => by simp [idxWhere]
  | i, p :: ps => by
    intro j hj
    unfold idxWhere at hj
    split at hj
    · rcases List.mem_cons.mp hj with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (idxWhere_ge q (i + 1) ps j h)
    · exact Nat.le_of_succ_le (idxWhere_ge q (i + 1) ps j hj)

theorem idxWhere_nodup (q : WParam → Bool) : ∀ (i : Nat) (ps : List WParam), (idxWhere q i ps).Nodup
  | _, [] => by simp [idxWhere]
  | i, p :: ps => by
    unfold idxWhere
    split
    · refine List.nodup_cons.mpr ⟨fun h => ?_, idxWhere_nodup q (i + 1) ps⟩
      have := idxWhere_ge q (i + 1) ps i h
      omega
    · exact idxWhere_nodup q (i + 1) ps

theorem mem_idxWhere (q : WParam → Bool) :
    ∀ (i : Nat) (ps : List WParam) (j : Nat), j ∈ idxWhere q i ps ↔ ∃ h : i ≤ j ∧ j - i < ps.length, q (ps[j - i]'h.2) = true
  | _, [], j => by simp [idxWhere]
  | i, p :: ps, j => by
    unfold idxWhere
    have ih := mem_idxWhere q (i + 1) ps j
    constructor
    · intro hm
      have hm' : j = i ∧ q p = true ∨ j ∈ idxWhere q (i + 1) ps := by
        split at hm
        · rcases List.mem_cons.mp hm with h | h
          · exact .inl ⟨h, by assumption⟩
          · exact .inr h
        · exact .inr hm
      rcases hm' with ⟨rfl, hq⟩ | hm'
      · exact ⟨⟨Nat.le_refl _, by simp⟩, by simpa using hq⟩
      · rcases ih.mp hm' with ⟨⟨h1, h2⟩, hq⟩
        have hj : j - i = (j - (i + 1)) + 1 := by omega
        refine ⟨⟨by omega, by simp; omega⟩, ?_⟩
        simp only [hj, List.getElem_cons_succ]; exact hq
    · rintro ⟨⟨h1, h2⟩, hq⟩
      by_cases hji : j = i
      · subst hji
        simp only [Nat.sub_self, List.getElem_cons_zero] at hq
        simp [hq]
      · have hj : j - i = (j - (i + 1)) + 1 := by omega
        simp only [hj, List.getElem_cons_succ] at hq
        have hm := ih.mpr ⟨⟨by omega, by simp at h2; omega⟩, hq⟩
        split
        · exact List.mem_cons_of_mem _ hm
        · exact hm

/-- A parameter is never both a heap-boxed scalar and a borrowed object. -/
theorem decBox_decAfter_disjoint (p : WParam) : ¬ (p.decBox = true ∧ p.decAfter = true) := by
  rintro ⟨h1, h2⟩
  unfold WParam.decBox at h1; unfold WParam.decAfter at h2
  cases hc : p.cls <;> rw [hc] at h1 h2
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · have hne : (BoxCls.heap == BoxCls.obj) = false := by decide
    rw [hne, Bool.and_false] at h2; exact nomatch h2

/-- M2: no argument is released twice. -/
theorem boxedWrapperBody_decRef_nodup (fSym : String) (ps : List WParam) (retTy : LNIRType) :
    (decRefVars (boxedWrapperBody fSym ps retTy)).Nodup := by
  rw [boxedWrapperBody_decRefVars]
  refine List.nodup_append.mpr ⟨idxWhere_nodup _ 0 ps, idxWhere_nodup _ 0 ps, ?_⟩
  intro a ha b hb hab
  subst hab
  rcases (mem_idxWhere _ 0 ps a).mp ha with ⟨h, hq1⟩
  rcases (mem_idxWhere _ 0 ps a).mp hb with ⟨h', hq2⟩
  exact decBox_decAfter_disjoint _ ⟨hq1, hq2⟩

/-- M2: a borrowed object parameter is released after the call. -/
theorem boxedWrapperBody_decs_borrowed (fSym : String) (ps : List WParam) (retTy : LNIRType) (i : Nat)
    (hi : i < ps.length) (hb : (ps[i]'hi).borrow = true) (hobj : (ps[i]'hi).cls = .obj) :
    i ∈ decRefVars (boxedWrapperBody fSym ps retTy) := by
  rw [boxedWrapperBody_decRefVars]
  refine List.mem_append_right _ ((mem_idxWhere _ 0 ps i).mpr ⟨⟨Nat.zero_le _, by simpa using hi⟩, ?_⟩)
  simp only [Nat.sub_zero, WParam.decAfter, hb, hobj, Bool.true_and]; rfl

/-- M2: an owned object parameter is not released (`F` consumes it). -/
theorem boxedWrapperBody_owned_not_dec (fSym : String) (ps : List WParam) (retTy : LNIRType) (i : Nat)
    (hi : i < ps.length) (hb : (ps[i]'hi).borrow = false) (hobj : (ps[i]'hi).cls = .obj) :
    i ∉ decRefVars (boxedWrapperBody fSym ps retTy) := by
  rw [boxedWrapperBody_decRefVars]
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases (mem_idxWhere _ 0 ps i).mp hm with ⟨_, hq⟩
    simp only [Nat.sub_zero, WParam.decBox, hobj] at hq; exact nomatch hq
  · rcases (mem_idxWhere _ 0 ps i).mp hm with ⟨_, hq⟩
    simp only [Nat.sub_zero, WParam.decAfter, hb, Bool.false_and] at hq; exact nomatch hq

/-! ## Result boxing (M3) -/

theorem boxClsOf_i64 : boxClsOf .i64 = .heap := rfl
theorem boxClsOf_usize : boxClsOf .usize = .heap := rfl
theorem boxClsOf_f64 : boxClsOf .f64 = .heap := rfl
theorem boxClsOf_f32 : boxClsOf .f32 = .heap := rfl
theorem boxClsOf_i8 : boxClsOf .i8 = .tagged := rfl
theorem boxClsOf_i16 : boxClsOf .i16 = .tagged := rfl
theorem boxClsOf_i32 : boxClsOf .i32 = .tagged := rfl
theorem boxClsOf_i1 : boxClsOf .i1 = .tagged := rfl

/-- M3: an 8-byte or `Float` result is boxed as a heap object, never as a tagged scalar. -/
theorem wide_result_heap_boxed (ty : LNIRType) (h : ty = .i64 ∨ ty = .usize ∨ ty = .f64 ∨ ty = .f32) :
    boxedTyOf ty = .objPtr ∧ boxedTyOf ty ≠ .taggedPtr ∧ ∀ r, wrapperBoxExpr r ty = .boxScalar r ty := by
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, LNIRType.noConfusion, fun _ => rfl⟩

/-- A narrow scalar result is a tagged scalar. -/
theorem narrow_result_tagged (ty : LNIRType) (h : ty = .i1 ∨ ty = .i8 ∨ ty = .i16 ∨ ty = .i32) :
    boxedTyOf ty = .taggedPtr ∧ ∀ r, wrapperBoxExpr r ty = .boxScalar r ty := by
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun _ => rfl⟩

/-- A heap-boxed scalar parameter's box is released after unboxing it. -/
theorem wide_param_box_released (p : WParam) (h : p.ty = .i64 ∨ p.ty = .usize ∨ p.ty = .f64 ∨ p.ty = .f32) :
    p.decBox = true := by
  rcases h with h | h | h | h <;> simp only [WParam.decBox, WParam.cls, h, boxClsOf] <;> rfl

/-- A tagged scalar parameter has no box to release. -/
theorem narrow_param_no_release (p : WParam) (h : p.ty = .i1 ∨ p.ty = .i8 ∨ p.ty = .i16 ∨ p.ty = .i32) :
    p.decBox = false ∧ p.decAfter = false := by
  rcases h with h | h | h | h <;> simp only [WParam.decBox, WParam.decAfter, WParam.cls, h, boxClsOf] <;>
    exact ⟨rfl, by cases p.borrow <;> rfl⟩

/-- The wrapper's result is the boxed call result. -/
theorem boxedWrapperBody_tail (fSym : String) (ps : List WParam) (retTy : LNIRType) :
    boxedWrapperBody fSym ps retTy = wrapUnbox ps.length 0 ps
      (.letBind (2 * ps.length) retTy (.call fSym ((List.range ps.length).map (ps.length + ·)) retTy false)
        (wrapBorrowDec 0 ps
          (.letBind (2 * ps.length + 1) (boxedTyOf retTy) (wrapperBoxExpr (2 * ps.length) retTy)
            (.ret (2 * ps.length + 1))))) := rfl

/-! ## Arity and symbol (M4, M6) -/

/-- M6: the wrapper takes one argument per parameter of `F`, erased ones included. -/
theorem mkBoxedWrapperDecl_params_length (funId : Nat) (fSym : String) (ps : List WParam) (retTy : LNIRType) :
    (mkBoxedWrapperDecl funId fSym ps retTy).params.length = ps.length := by
  simp [mkBoxedWrapperDecl]

/-- M6: the wrapper calls `F` on one value per parameter, erased ones included. -/
theorem boxedWrapper_call_args_length (ps : List WParam) :
    ((List.range ps.length).map (ps.length + ·)).length = ps.length := by simp

/-- M4: the wrapper is the closure's boxed entry for `funId`. -/
theorem mkBoxedWrapperDecl_name (funId : Nat) (fSym : String) (ps : List WParam) (retTy : LNIRType) :
    (mkBoxedWrapperDecl funId fSym ps retTy).name = closureBoxedSym funId := rfl

theorem mkBoxedWrapperDecl_decode (funId : Nat) (fSym : String) (ps : List WParam) (retTy : LNIRType) :
    decodeClosureBoxedSym? (mkBoxedWrapperDecl funId fSym ps retTy).name = some funId :=
  LeanNative.Proofs.H3.Closure.decodeClosureBoxedSym?_encode funId

/-- M4: a direct call through the closure table enters the wrapper of `funId`. -/
theorem mkBoxedWrapperDecl_direct (fns : ClosureFnTable) (funId : Nat) (fSym : String) (ps : List WParam)
    (retTy : LNIRType) :
    closureDirectFuncs fns (mkBoxedWrapperDecl funId fSym ps retTy).name =
      (fns funId).map ClosureFnEntry.sem :=
  LeanNative.Proofs.H3.Closure.closureDirectFuncs_sym fns funId

/-- M4: the wrapper never enters the unboxed `F` under the boxed symbol. -/
theorem mkBoxedWrapperDecl_name_ne (funId : Nat) (fSym : String) (ps : List WParam) (retTy : LNIRType)
    (h : decodeClosureBoxedSym? fSym = none) :
    (mkBoxedWrapperDecl funId fSym ps retTy).name ≠ fSym := by
  intro he
  have := mkBoxedWrapperDecl_decode funId fSym ps retTy
  rw [he, h] at this; exact nomatch this

theorem mkBoxedWrapperDecl?_some {funId : Nat} {fSym : String} {ps : List WParam} {retTy : LNIRType}
    {d : LNIRDecl} (h : mkBoxedWrapperDecl? funId fSym ps retTy = some d) :
    d = mkBoxedWrapperDecl funId fSym ps retTy ∧ 0 < ps.length ∧ ps.length ≤ 65535 := by
  unfold mkBoxedWrapperDecl? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    injection h with h
    exact ⟨h.symm, hc.1.1.1, hc.1.1.2⟩
  · exact nomatch h

/-- A zero-arity target has no wrapper. -/
theorem mkBoxedWrapperDecl?_nil (funId : Nat) (fSym : String) (retTy : LNIRType) :
    mkBoxedWrapperDecl? funId fSym [] retTy = none := rfl

/-! ## `pap` target resolution (M4, M5, M7) -/

theorem papTargetBase?_boxed_local (localNames : List Lean.Name) (f : Lean.Name) (h : f ∈ localNames) :
    papTargetBase? localNames (.str f "_boxed") = some f := by
  simp [papTargetBase?, h]

/-- M7: an external `._boxed` target (neither it nor its base is local) has no entry. -/
theorem papTargetBase?_boxed_external (localNames : List Lean.Name) (f : Lean.Name)
    (hf : f ∉ localNames) (hb : Lean.Name.str f "_boxed" ∉ localNames) :
    papTargetBase? localNames (.str f "_boxed") = none := by
  simp [papTargetBase?, hf, hb]

theorem papTargetEntry?_boxed_external (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat)
    (f : Lean.Name) (hf : f ∉ localNames) (hb : Lean.Name.str f "_boxed" ∉ localNames) :
    papTargetEntry? localNames arityOf (.str f "_boxed") = none := by
  unfold papTargetEntry?; rw [papTargetBase?_boxed_external localNames f hf hb]

theorem papTargetEntry?_eq (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (fn base : Lean.Name)
    (hb : papTargetBase? localNames fn = some base) (arity : Nat) (ha : arityOf base = some arity)
    (hpos : 0 < arity) (hmax : arity ≤ 65535) :
    papTargetEntry? localNames arityOf fn = some (fn, localNames.idxOf base, arity) := by
  unfold papTargetEntry?
  rw [hb]
  dsimp only
  rw [ha]
  dsimp only
  simp [hpos, hmax]

/-- M4: `pap F._boxed` and `pap F` name the same closure code (`funId`) and arity. -/
theorem papTargetEntry?_boxed_alias (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat)
    (f : Lean.Name) (hf : f ∈ localNames) (hplain : papTargetBase? localNames f = some f) :
    (papTargetEntry? localNames arityOf (.str f "_boxed")).map (·.2) =
      (papTargetEntry? localNames arityOf f).map (·.2) := by
  unfold papTargetEntry?; rw [papTargetBase?_boxed_local localNames f hf, hplain]
  dsimp only
  cases arityOf f with
  | none => rfl
  | some a =>
    dsimp only
    split <;> rfl

theorem papTargetBase?_mem (localNames : List Lean.Name) (fn base : Lean.Name)
    (hb : papTargetBase? localNames fn = some base) : base ∈ localNames := by
  unfold papTargetBase? at hb
  split at hb
  · split at hb
    · injection hb with hb; subst hb; simp_all
    · split at hb
      · injection hb with hb; subst hb; simp_all
      · exact nomatch hb
  · split at hb
    · injection hb with hb; subst hb; simp_all
    · exact nomatch hb

/-- Inversion of `papTargetEntry?`. -/
theorem papTargetEntry?_inv (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (fn : Lean.Name)
    (e : Lean.Name × Nat × Nat) (h : papTargetEntry? localNames arityOf fn = some e) :
    ∃ base a, papTargetBase? localNames fn = some base ∧ arityOf base = some a ∧ 0 < a ∧ a ≤ 65535 ∧
      e = (fn, localNames.idxOf base, a) := by
  unfold papTargetEntry? at h
  cases hb : papTargetBase? localNames fn with
  | none => rw [hb] at h; exact nomatch h
  | some base =>
    rw [hb] at h; dsimp only at h
    cases ha : arityOf base with
    | none => rw [ha] at h; exact nomatch h
    | some a =>
      rw [ha] at h; dsimp only at h
      split at h
      · rename_i hc
        injection h with h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨base, a, rfl, ha, hc.1, hc.2, h.symm⟩
      · exact nomatch h

/-- M5: the `funId` of every target is the index of its base in the local list, so `._boxed`
    aliases allocate no `funId` and shift none. -/
theorem papTargetEntry?_funId (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (fn : Lean.Name)
    (e : Lean.Name × Nat × Nat) (h : papTargetEntry? localNames arityOf fn = some e) :
    ∃ base, papTargetBase? localNames fn = some base ∧ e.2.1 = localNames.idxOf base ∧ base ∈ localNames := by
  rcases papTargetEntry?_inv localNames arityOf fn e h with ⟨base, a, hb, -, -, -, rfl⟩
  exact ⟨base, hb, rfl, papTargetBase?_mem localNames fn base hb⟩

/-- M5: the `funId` is below the number of local declarations. -/
theorem papTargetEntry?_funId_lt (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (fn : Lean.Name)
    (e : Lean.Name × Nat × Nat) (h : papTargetEntry? localNames arityOf fn = some e) :
    e.2.1 < localNames.length := by
  rcases papTargetEntry?_funId localNames arityOf fn e h with ⟨base, -, he, hm⟩
  rw [he]; exact List.idxOf_lt_length_of_mem hm

/-- M1/arity: every entry's arity is in `1..65535`. -/
theorem papTargetEntry?_arity (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (fn : Lean.Name)
    (e : Lean.Name × Nat × Nat) (h : papTargetEntry? localNames arityOf fn = some e) :
    0 < e.2.2 ∧ e.2.2 ≤ 65535 ∧ e.1 = fn := by
  rcases papTargetEntry?_inv localNames arityOf fn e h with ⟨base, a, -, -, hp, hm, rfl⟩
  exact ⟨hp, hm, rfl⟩

end LeanNative.Proofs.RealLCNFBridge.BoxedWrapper
