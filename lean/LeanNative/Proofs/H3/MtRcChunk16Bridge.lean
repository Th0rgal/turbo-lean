import LeanNative.Backend.LLVM
import LeanNative.IR.RealLCNFBridge

/-!
# H3.2 Batch 2C (Slice 40A): MT Refcounts (`m_rc < 0`), Dead-Default `sharedDefaultCtor?`, `chunkArgs16`

This module proves the core invariants of Slice 40A:
1. **Hosted 64-bit MT refcounts (`Backend/LLVM.lean`)**:
   - Declares `extern_weak void @lean_inc_ref_huge_n(ptr, i64)` (`llvm_inc_ref_huge_n_decl`).
   - `@lean_native_inc`, `@lean_native_dec`, and `@lean_native_dec_obj` guard `%count == 0` / `%c == 0`
     before touching memory (`llvm_hosted_inc_zero_guard`, `llvm_hosted_dec_zero_guard`,
     `llvm_hosted_dec_obj_zero_guard`).
   - `@lean_native_inc` checks `LEAN_RC_STICKY` (`-1879048192 = 0x90000000`) and executes
     `atomicrmw sub ptr %obj, i32 %c32 monotonic` on unstuck MT objects, delegating `%count > 65536`
     to `@lean_inc_ref_huge_n` (`llvm_hosted_inc_mt_sticky_sub`, `llvm_hosted_inc_huge_delegation`).
   - `@lean_native_dec` and `@lean_native_dec_obj` check `LEAN_RC_STICKY_DROP`
     (`-1610612736 = 0xA0000000`), execute `atomicrmw add ... 1 acq_rel`, and on old `m_rc == -1`
     restore `m_rc = 1` and call `@lean_dec_ref_cold` (`llvm_hosted_dec_mt_sticky_drop_step`,
     `llvm_hosted_dec_mt_last_calls_cold`, `llvm_hosted_dec_obj_mt_loop_cold`).
   - ILP32 and freestanding targets emit zero MT refcount code (`llvm_ilp32_no_mt_rc`,
     `llvm_freestanding_no_mt_rc_decls`).
2. **Dead-default `sharedDefaultCtor?` refinement (`IR/RealLCNFBridge.lean`)**:
   - When `known? = some k` and `k ∉ excl`, `sharedDefaultCtor?` returns `none`
     (`sharedDefaultCtor_some_not_excluded`).
   - When `known? = some k` and `k ∈ excl`, `sharedDefaultCtor?` refines identically to `known? = none`
     (`sharedDefaultCtor_some_excluded_eq_none`).
   - Empty `excl` always returns `none` (`sharedDefaultCtor_nil_excl`).
3. **`chunkArgs16` staged `lean_apply_16` chaining (`IR/RealLCNFBridge.lean`)**:
   - Empty list yields `[]` (`chunkArgs16_nil`), `1 ≤ len ≤ 16` yields the singleton (`chunkArgs16_le_16`),
     and `len > 16` splits off a 16-element prefix (`chunkArgs16_gt_16`).
   - Flattening recovers the exact original argument list (`chunkArgs16_flatten`), every chunk has
     size `1 ≤ c.length ≤ 16` (never `lean_apply_0`, `chunkArgs16_bounds`), and non-empty input yields
     non-empty output (`chunkArgs16_nonempty`).
   - `lowerClosureApplyPure` rejects 0 arguments (`lowerClosureApplyPure_empty_rejected`), while
     `lowerClosureApplyChunksPure` emits a single `lean_apply_k` on a singleton chunk
     (`lowerClosureApplyChunksPure_singleton`) and chains fresh `.objPtr` intermediates on multi-chunk
     inputs (`lowerClosureApplyChunksPure_cons_cons`).
-/

namespace LeanNative.Proofs.H3.MtRcChunk16Bridge

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.Backend.LLVM

/-! ## 1. Hosted 64-bit MT refcount IR invariants -/

/-- `incRefHugeNDecl` declares `extern_weak void @lean_inc_ref_huge_n(ptr, i64)`. -/
theorem llvm_inc_ref_huge_n_decl :
    incRefHugeNDecl = "declare extern_weak void @lean_inc_ref_huge_n(ptr, i64)" := rfl

/-- Hosted 64-bit `@lean_native_inc` guards `%count == 0` in `entry`. -/
theorem llvm_hosted_inc_zero_guard (attr : String) :
    "  %c_zero = icmp eq i64 %count, 0" ∈ incFnLines attr false := by
  simp [incFnLines]

/-- Hosted 64-bit `@lean_native_inc` checks `LEAN_RC_STICKY` (`-1879048192`) and uses
    `atomicrmw sub ... monotonic` on unstuck MT objects. -/
theorem llvm_hosted_inc_mt_sticky_sub (attr : String) :
    "  %is_unstuck_mt = icmp ugt i32 %rc, -1879048192" ∈ incFnLines attr false ∧
    "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 monotonic, align 4" ∈ incFnLines attr false := by
  simp [incFnLines]

/-- Hosted 64-bit `@lean_native_inc` delegates `%count > 65536` (`LEAN_RC_INC_MAX`) to
    `@lean_inc_ref_huge_n`. -/
theorem llvm_hosted_inc_huge_delegation (attr : String) :
    "  %is_huge = icmp ugt i64 %count, 65536" ∈ incFnLines attr false ∧
    "  tail call void @lean_inc_ref_huge_n(ptr %obj, i64 %count)" ∈ incFnLines attr false := by
  simp [incFnLines]

/-- Hosted 64-bit `@lean_native_dec` guards `%count == 0` in `entry`. -/
theorem llvm_hosted_dec_zero_guard (attr : String) :
    "  %c_zero = icmp eq i64 %count, 0" ∈ decFnLines attr false := by
  simp [decFnLines]

/-- Hosted 64-bit `@lean_native_dec` checks `LEAN_RC_STICKY_DROP` (`-1610612736`) before
    executing `atomicrmw add ptr %obj, i32 1 acq_rel`. -/
theorem llvm_hosted_dec_mt_sticky_drop_step (attr : String) :
    "  %never_free = icmp ule i32 %mr, -1610612736" ∈ decFnLines attr false ∧
    "  %mold = atomicrmw add ptr %obj, i32 1 acq_rel, align 4" ∈ decFnLines attr false := by
  simp [decFnLines]

/-- Hosted 64-bit `@lean_native_dec` restores `m_rc = 1` and delegates to `@lean_dec_ref_cold`
    on the `-1 → 0` final release transition. -/
theorem llvm_hosted_dec_mt_last_calls_cold (attr : String) :
    "  %was_last = icmp eq i32 %mold, -1" ∈ decFnLines attr false ∧
    "  store i32 1, ptr %obj, align 4" ∈ decFnLines attr false ∧
    "  call void @lean_dec_ref_cold(ptr %obj)" ∈ decFnLines attr false := by
  simp [decFnLines]

/-- Hosted 64-bit `@lean_native_dec_obj` guards `%c == 0` in `entry`. -/
theorem llvm_hosted_dec_obj_zero_guard (attr : String) :
    "  %c0 = icmp eq i64 %c, 0" ∈ decObjFnLines attr false := by
  simp [decObjFnLines]

/-- Hosted 64-bit `@lean_native_dec_obj` checks `LEAN_RC_STICKY_DROP` (`-1610612736`), increments
    atomically with `acq_rel`, and routes `%mold == -1` through `%non_ctor` (`store i32 1` +
    `@lean_dec_ref_cold`). -/
theorem llvm_hosted_dec_obj_mt_loop_cold (attr : String) :
    "  %never_free = icmp ule i32 %mr, -1610612736" ∈ decObjFnLines attr false ∧
    "  %mold = atomicrmw add ptr %o, i32 1 acq_rel, align 4" ∈ decObjFnLines attr false ∧
    "  br i1 %was_last, label %non_ctor, label %mt_next" ∈ decObjFnLines attr false := by
  simp [decObjFnLines]

/-- ILP32 targets stay on the ST-only paths and emit neither MT sticky checks nor MT loops. -/
theorem llvm_ilp32_no_mt_rc (attr : String) :
    "  %is_unstuck_mt = icmp ugt i32 %rc, -1879048192" ∉ incFnLines attr true ∧
    "  %never_free = icmp ule i32 %mr, -1610612736" ∉ decFnLines attr true ∧
    "  %never_free = icmp ule i32 %mr, -1610612736" ∉ decObjFnLines attr true := by
  have hneHdr : ∀ (p s : String), s.toList[0]? = some ' ' → p.toList[0]? = some 'd' →
      s ≠ toString p ++ toString attr ++ toString " {" := by
    intro p s hs hp heq
    have hc := congrArg (fun t => t.toList[0]?) heq
    simp only [toString, String.toList_append, hs] at hc
    cases hpl : p.toList with
    | nil => simp [hpl] at hp
    | cons c cs => simp [hpl] at hp hc; subst hp; cases hc
  refine ⟨?_, ?_, ?_⟩
  · simp only [incFnLines, ↓reduceIte]
    rw [List.mem_cons, not_or]
    exact ⟨hneHdr _ _ rfl rfl, by simp⟩
  · simp only [decFnLines, ↓reduceIte]
    rw [List.mem_cons, not_or]
    exact ⟨hneHdr _ _ rfl rfl, by simp⟩
  · simp only [decObjFnLines, ↓reduceIte]
    rw [List.mem_cons, not_or]
    exact ⟨hneHdr _ _ rfl rfl, by decide⟩

/-- Freestanding embedded intrinsics emit neither `incRefHugeNDecl` nor `@lean_native_inc`/`dec`. -/
theorem llvm_freestanding_no_mt_rc_decls (attr : String) :
    incRefHugeNDecl ∉ emitFreestandingIntrinsicLines ∧
    s!"define weak_odr dso_local void @lean_native_inc(ptr %obj, i64 %count) {attr} \{" ∉
      emitFreestandingIntrinsicLines ∧
    s!"define weak_odr dso_local void @lean_native_dec(ptr %obj, i64 %count) {attr} \{" ∉
      emitFreestandingIntrinsicLines := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [emitFreestandingIntrinsicLines, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have hc := congrArg (fun s => s.toList[2]?) h <;> simp [toString] at hc
  · simp only [emitFreestandingIntrinsicLines, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have hc := congrArg (fun s => s.toList[2]?) h <;> simp [toString] at hc

/-! ## 2. `sharedDefaultCtor?` dead-default refinement -/

/-- When `known? = some k` and `k` is not in `excl`, `sharedDefaultCtor?` stays `none` so the
    known constructor `k` is never overridden. -/
theorem sharedDefaultCtor_some_not_excluded (ctx : RealBridgeCtx) (k : Lean.Name)
    (excl : List Lean.Name) (hNotMem : excl.contains k = false) :
    ctx.sharedDefaultCtor? (some k) excl = none := by
  unfold RealBridgeCtx.sharedDefaultCtor?
  dsimp only
  rw [hNotMem]
  rfl

/-- When `known? = some k` and `k` has been ruled out (`excl.contains k = true`),
    `sharedDefaultCtor?` refines identically to `known? = none`. -/
theorem sharedDefaultCtor_some_excluded_eq_none (ctx : RealBridgeCtx) (k : Lean.Name)
    (excl : List Lean.Name) (hMem : excl.contains k = true) :
    ctx.sharedDefaultCtor? (some k) excl = ctx.sharedDefaultCtor? none excl := by
  unfold RealBridgeCtx.sharedDefaultCtor?
  dsimp only
  rw [hMem]

/-- An empty exclusion list always fails closed (`none`). -/
theorem sharedDefaultCtor_nil_excl (ctx : RealBridgeCtx) (known? : Option Lean.Name) :
    ctx.sharedDefaultCtor? known? [] = none := by
  cases known? <;> simp [RealBridgeCtx.sharedDefaultCtor?]

/-! ## 3. `chunkArgs16` & staged `lean_apply_16` lowering -/

/-- `chunkArgs16` maps the empty list to `[]`. -/
theorem chunkArgs16_nil {α : Type} : chunkArgs16 ([] : List α) = [] := by
  rw [chunkArgs16.eq_def]

/-- Non-empty lists of length `≤ 16` produce the exact singleton `[xs]`. -/
theorem chunkArgs16_le_16 {α : Type} (xs : List α) (hne : xs ≠ []) (hle : xs.length ≤ 16) :
    chunkArgs16 xs = [xs] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    rw [chunkArgs16.eq_def]
    simp only [hle, ↓reduceDIte]

/-- Lists of length `> 16` split off a 16-element prefix and recurse on `xs.drop 16`. -/
theorem chunkArgs16_gt_16 {α : Type} (xs : List α) (hgt : 16 < xs.length) :
    chunkArgs16 xs = xs.take 16 :: chunkArgs16 (xs.drop 16) := by
  cases xs with
  | nil => simp at hgt
  | cons a rest =>
    rw [chunkArgs16.eq_def]
    have hnot : ¬ (a :: rest).length ≤ 16 := Nat.not_le.mpr hgt
    simp only [hnot, ↓reduceDIte]

/-- Flattening `chunkArgs16 xs` recovers the exact original argument list `xs`. -/
theorem chunkArgs16_flatten {α : Type} (xs : List α) : (chunkArgs16 xs).flatten = xs := by
  match xs with
  | [] => rw [chunkArgs16_nil]; rfl
  | a :: rest =>
    by_cases hle : (a :: rest).length ≤ 16
    · rw [chunkArgs16_le_16 (a :: rest) (List.cons_ne_nil _ _) hle]
      simp
    · have hgt : 16 < (a :: rest).length := Nat.lt_of_not_le hle
      have hdropLt : ((a :: rest).drop 16).length < (a :: rest).length := by
        simp only [List.length_drop]; omega
      rw [chunkArgs16_gt_16 (a :: rest) hgt, List.flatten_cons,
        chunkArgs16_flatten ((a :: rest).drop 16), List.take_append_drop]
termination_by xs.length

/-- Every chunk emitted by `chunkArgs16` has size `1 ≤ c.length ≤ 16` (never empty / `lean_apply_0`,
    never `> 16`). -/
theorem chunkArgs16_bounds {α : Type} (xs : List α) :
    ∀ c ∈ chunkArgs16 xs, 1 ≤ c.length ∧ c.length ≤ 16 := by
  match xs with
  | [] =>
    rw [chunkArgs16_nil]
    intro c hc
    cases hc
  | a :: rest =>
    by_cases hle : (a :: rest).length ≤ 16
    · rw [chunkArgs16_le_16 (a :: rest) (List.cons_ne_nil _ _) hle]
      intro c hc
      rcases List.mem_singleton.mp hc with rfl
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), hle⟩
    · have hgt : 16 < (a :: rest).length := Nat.lt_of_not_le hle
      have hdropLt : ((a :: rest).drop 16).length < (a :: rest).length := by
        simp only [List.length_drop]; omega
      rw [chunkArgs16_gt_16 (a :: rest) hgt]
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · simp only [List.length_take]
        omega
      · exact chunkArgs16_bounds ((a :: rest).drop 16) c hmem
termination_by xs.length

/-- Non-empty argument lists always produce at least one chunk. -/
theorem chunkArgs16_nonempty {α : Type} (xs : List α) (hne : xs ≠ []) :
    chunkArgs16 xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    by_cases hle : (a :: rest).length ≤ 16
    · rw [chunkArgs16_le_16 (a :: rest) (List.cons_ne_nil _ _) hle]
      exact List.cons_ne_nil _ _
    · rw [chunkArgs16_gt_16 (a :: rest) (Nat.lt_of_not_le hle)]
      exact List.cons_ne_nil _ _

/-- `lowerClosureApplyPure` fails closed on zero-argument calls (`lean_apply_0` is never emitted). -/
theorem lowerClosureApplyPure_empty_rejected (ctx : RealBridgeCtx) (st : RealBridgeState)
    (f x : Lean.FVarId) (ty : LNIRType) :
    lowerClosureApplyPure ctx st f [] x ty =
      .error "[lean-native] unsupported higher-order fvar call with 0 arguments" := by
  simp [lowerClosureApplyPure, Bind.bind, Except.bind, MonadExcept.throw, MonadExceptOf.throw, throwThe, throw]

/-- A singleton chunk lowers to a single `lean_apply_k` binding `fvarId : ty`. -/
theorem lowerClosureApplyChunksPure_singleton (ctx : RealBridgeCtx) (st : RealBridgeState)
    (curFn : VarId) (fvarId : Lean.FVarId) (ty : LNIRType) (chunk : List VarId) (sym : String)
    (hCallee : ctx.findLocalCallee? (closureApplyCallee chunk.length) = some sym) :
    lowerClosureApplyChunksPure ctx st curFn fvarId ty [chunk] =
      .ok (fun kCode => .letBind (st.allocFreshFVar fvarId ty).1 ty
        (.call sym (curFn :: chunk) ty false) kCode, (st.allocFreshFVar fvarId ty).2) := by
  simp [lowerClosureApplyChunksPure, hCallee, Pure.pure, Except.pure]

/-- Multi-chunk application chains `lean_apply_{c1.length}` into a fresh `.objPtr` intermediate
    and passes that intermediate to the remaining chunks. -/
theorem lowerClosureApplyChunksPure_cons_cons (ctx : RealBridgeCtx) (st st2 : RealBridgeState)
    (curFn : VarId) (fvarId : Lean.FVarId) (ty : LNIRType) (c1 c2 : List VarId)
    (rest : List (List VarId)) (sym : String) (wrapRest : LNIRCode → LNIRCode)
    (hCallee : ctx.findLocalCallee? (closureApplyCallee c1.length) = some sym)
    (hRest : lowerClosureApplyChunksPure ctx (st.freshVar .objPtr).2 (st.freshVar .objPtr).1
      fvarId ty (c2 :: rest) = .ok (wrapRest, st2)) :
    lowerClosureApplyChunksPure ctx st curFn fvarId ty (c1 :: c2 :: rest) =
      .ok (fun kCode => .letBind (st.freshVar .objPtr).1 .objPtr
        (.call sym (curFn :: c1) .objPtr false) (wrapRest kCode), st2) := by
  simp [lowerClosureApplyChunksPure, hCallee, hRest, Bind.bind, Except.bind, Pure.pure, Except.pure]

end LeanNative.Proofs.H3.MtRcChunk16Bridge
