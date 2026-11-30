import Std.Data.HashMap
import LeanNative.Runtime.HashMapLowering
import LeanNative.Proofs.H3.ArraySoundness

namespace LeanNative.Proofs.H3.HashMapSoundness

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.ArraySoundness (idxOf_box evalExprRt_lowerArrCall rt_getSize rt_fgetBorrowed)
open LeanNative.Proofs.H3.Nat (maxSmallNat_lp64 tagSmallWord_toNat)
open Std.DHashMap.Internal (mkIdx scrambleHash)

/-- `Std.DHashMap.Internal.mkIdx` as arithmetic on `Nat` (whenever `sz` fits a `USize`). -/
theorem mkIdx_toNat {n : Nat} (hn : 0 < n) (hU : n < USize.size) (h : UInt64) :
    (mkIdx n hn h).1.toNat = (scrambleHash h).toNat &&& (n - 1) := by
  unfold mkIdx
  rw [USize.toNat_and, USize.toNat_sub_of_le, USize.toNat_ofNat_of_lt' hU, UInt64.toNat_toUSize]
  · simp only [USize.toNat_one]
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
    congr 1
    rw [USize.size_eq_two_pow] at hU
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  · simp [USize.le_iff_toNat_le, USize.toNat_ofNat_of_lt' hU]; omega


/-- `lean_unbox(lean_box n) - 1` as a `UInt64`. -/
theorem unbox_sub_one {arch : TargetArch} {n : Nat} (hn : 0 < n) (hs : n ≤ maxSmallNat arch) :
    ((tagSmallWord n >>> 1) - 1).toNat = n - 1 := by
  have h63 := LeanNative.Proofs.H3.Nat.maxSmallNat_le_lp64 arch
  have hsh : (tagSmallWord n >>> 1).toNat = n := by
    rw [UInt64.toNat_shiftRight, tagSmallWord_toNat hs]
    show (2 * n + 1) >>> 1 = n
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hle : (1 : UInt64) ≤ tagSmallWord n >>> 1 := by
    rw [UInt64.le_iff_toNat_le, hsh]; exact hn
  rw [UInt64.toNat_sub_of_le _ _ hle, hsh]; rfl

/-- One `u64` binary step of `evalScalarExpr` (definitional). -/
private theorem binOp_u64 (env : VarEnv) (op : BinOp) {l r : ScalarExpr} {a b c : UInt64}
    (hl : evalScalarExpr env l = .ok (.u64 a)) (hr : evalScalarExpr env r = .ok (.u64 b))
    (ho : evalBinOp op (.u64 a) (.u64 b) = .ok (.u64 c)) :
    evalScalarExpr env (.binOp op l r) = .ok (.u64 c) := by
  simp only [evalScalarExpr, hl, hr]; exact ho

/-- `scrambleExpr` evaluates to `Std.DHashMap.Internal.scrambleHash`. -/
theorem eval_scrambleExpr {env : VarEnv} {e : ScalarExpr} {h : UInt64}
    (he : evalScalarExpr env e = .ok (.u64 h)) :
    evalScalarExpr env (scrambleExpr e) = .ok (.u64 (scrambleHash h)) :=
  have hf := binOp_u64 env .bitXor he (binOp_u64 env .shr he rfl rfl) rfl
  binOp_u64 env .bitXor hf (binOp_u64 env .shr hf rfl rfl) rfl

/-- `maskExpr e` is `e &&& (lean_unbox sz - 1)`. -/
theorem eval_maskExpr {env : VarEnv} {e : ScalarExpr} {h w : UInt64}
    (he : evalScalarExpr env e = .ok (.u64 h)) (hz : env sz = some (.u64 w)) :
    evalScalarExpr env (maskExpr e) = .ok (.u64 (h &&& ((w >>> 1) - 1))) :=
  have hv : evalScalarExpr env (.var sz) = .ok (.u64 w) := by simp [evalScalarExpr, hz]
  binOp_u64 env .bitAnd he (binOp_u64 env .sub (binOp_u64 env .shr hv rfl rfl) rfl rfl) rfl

/-- The LNIR index tree computes `Std`'s `mkIdx` bucket. -/
theorem eval_idxExpr {arch : TargetArch} {env : VarEnv} {n : Nat} {h : UInt64}
    (hn : 0 < n) (hs : n ≤ maxSmallNat arch) (hU : n < USize.size)
    (hz : env sz = some (.u64 (tagSmallWord n))) (hh : env hsh = some (.u64 h)) :
    ∃ w : UInt64, evalScalarExpr env idxExpr = .ok (.u64 w) ∧
      w.toNat = (mkIdx n hn h).1.toNat :=
  ⟨_, eval_maskExpr (eval_scrambleExpr (h := h) (by simp [evalScalarExpr, hh])) hz, by
    rw [UInt64.toNat_and, unbox_sub_one hn hs, mkIdx_toNat hn hU]⟩

/-- `lean_box` of an index re-tags it as a small `Nat`. -/
theorem eval_boxIdxExpr {env : VarEnv} {w : UInt64} (hw : env idx = some (.u64 w)) :
    evalScalarExpr env boxIdxExpr = .ok (.u64 (tagSmallWord w.toNat)) := by
  have hv : evalScalarExpr env (.var idx) = .ok (.u64 w) := by simp [evalScalarExpr, hw]
  have hw' : w.toNat.toUInt64 = w := UInt64.ofNat_toNat
  rw [tagSmallWord, hw']
  exact binOp_u64 env .bitOr (binOp_u64 env .shl hv rfl rfl) rfl rfl

/-- One `letBind` step of `evalCodeRt` (compression combinator for straight-line code). -/
theorem evalCodeRt_letBind_ok {rt : RuntimeTable} {fuel : Nat} {env : VarEnv} {st st' : HeapState}
    {funcs : FuncTable} {d : VarId} {ty : LNIRType} {e : LNIRExpr} {k : LNIRCode} {v : Val}
    (h : evalExprRt rt env st e funcs = .ok (v, st')) :
    evalCodeRt rt fuel env st (.letBind d ty e k) funcs =
      evalCodeRt rt fuel (env.bind d v) st' k funcs := by
  rw [evalCodeRt, h]

theorem evalExprRt_scalar_ok {rt : RuntimeTable} {env : VarEnv} {st : HeapState} {funcs : FuncTable}
    {se : ScalarExpr} {v : Val} (h : evalScalarExpr env se = .ok v) :
    evalExprRt rt env st (.scalar se) funcs = .ok (v, st) := by
  simp only [evalExprRt, evalExpr, h]

/-- **A2 slice: bucket selection refines `Std`.** On the A1 array table, the inlined `mkIdx`
sequence returns, borrowed and without moving any reference count, the representation of
`buckets.uget (mkIdx buckets.size _ hash)` — the exact `Std` bucket read of `contains` / `get?` /
`insert` / `erase` — for *any* element representation `enc` of the `Std` bucket array. -/
theorem bucketGet_refines {α : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) {env : VarEnv} {st : HeapState} {a : Nat} {c h : UInt64}
    (enc : α → Val) (buckets : Array α) (hpos : 0 < buckets.size)
    (hs : buckets.size ≤ maxSmallNat arch) (hU : buckets.size < USize.size)
    (hrd : st.readArr a = .ok (buckets.toList.map enc, c))
    (hb : env bkts = some (.objPtr a)) (hh : env hsh = some (.u64 h)) :
    evalCodeRt (withArrays arch rt) fuel env st bucketGetCode funcs =
      .ok (enc (buckets.uget (mkIdx buckets.size hpos h).1 (mkIdx buckets.size hpos h).2), st) := by
  have hlen : (buckets.toList.map enc).length = buckets.size := by simp
  let env₁ := env.bind sz (.u64 (tagSmallWord buckets.size))
  have hsz : evalExprRt (withArrays arch rt) env st (lowerArrCall .getSize [bkts]) funcs =
      .ok (.u64 (tagSmallWord buckets.size), st) := by
    rw [evalExprRt_lowerArrCall arch rt .getSize env st [bkts] [.objPtr a] (by simp [evalVarList, hb]),
      rt_getSize arch hrd (hlen ▸ hs), hlen]
  obtain ⟨w, hw, hwn⟩ := eval_idxExpr (env := env₁) hpos hs hU (VarEnv.bind_self _ _ _)
    ((VarEnv.bind_ne _ _ _ _ rfl).trans hh)
  let env₂ := env₁.bind idx (.u64 w)
  have hi : w.toNat < buckets.size := hwn ▸ (mkIdx buckets.size hpos h).2
  have hget : evalExprRt (withArrays arch rt) (env₂.bind idxB (.u64 (tagSmallWord w.toNat))) st
      (lowerArrCall .fgetBorrowed [bkts, idxB]) funcs = .ok (enc buckets[w.toNat], st) := by
    rw [evalExprRt_lowerArrCall arch rt .fgetBorrowed _ st _ [.objPtr a, .u64 (tagSmallWord w.toNat)]
      (by have hb0 : env 0 = some (.objPtr a) := hb
          simp [evalVarList, env₂, env₁, bkts, sz, idx, idxB, hb0]),
      rt_fgetBorrowed arch hrd (idxOf_box arch (by omega)) (by simpa using hi)]
    simp [Array.getElem?_eq_getElem hi]
  rw [bucketGetCode, bucketGetWith, bucketThen, evalCodeRt_letBind_ok hsz, evalCodeRt_letBind_ok
    (evalExprRt_scalar_ok hw), evalCodeRt_letBind_ok (evalExprRt_scalar_ok
    (eval_boxIdxExpr (env := env₂) (VarEnv.bind_self _ _ _))), evalCodeRt_letBind_ok hget, evalCodeRt]
  simp [Array.uget, hwn]

/-- **G5 must-agree mutant.** Ignoring the high hash bits (`lean_hashmap_mk_idx`,
`hash &&& (sz - 1)`) still reads *some* in-bounds bucket of the same array, borrowed and without
moving any count: the index is never out of range, so the mutant cannot be killed by a crash or an
RC fault, only (and not at all, for a map built with the same index) by a bucket mismatch. -/
theorem mutantBucketGet_inBounds {α : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) {env : VarEnv} {st : HeapState} {a : Nat} {c h : UInt64}
    (enc : α → Val) (buckets : Array α) (hpos : 0 < buckets.size)
    (hs : buckets.size ≤ maxSmallNat arch)
    (hrd : st.readArr a = .ok (buckets.toList.map enc, c))
    (hb : env bkts = some (.objPtr a)) (hh : env hsh = some (.u64 h)) :
    ∃ hi : (h &&& (buckets.size.toUInt64 - 1)).toNat < buckets.size,
      evalCodeRt (withArrays arch rt) fuel env st mutantBucketGetCode funcs =
        .ok (enc buckets[(h &&& (buckets.size.toUInt64 - 1)).toNat], st) := by
  have h63 := LeanNative.Proofs.H3.Nat.maxSmallNat_le_lp64 arch
  have hlen : (buckets.toList.map enc).length = buckets.size := by simp
  let env₁ := env.bind sz (.u64 (tagSmallWord buckets.size))
  have hsz : evalExprRt (withArrays arch rt) env st (lowerArrCall .getSize [bkts]) funcs =
      .ok (.u64 (tagSmallWord buckets.size), st) := by
    rw [evalExprRt_lowerArrCall arch rt .getSize env st [bkts] [.objPtr a] (by simp [evalVarList, hb]),
      rt_getSize arch hrd (hlen ▸ hs), hlen]
  have hv : evalScalarExpr env₁ (.var hsh) = .ok (.u64 h) := by
    have : env₁ hsh = some (.u64 h) := (VarEnv.bind_ne _ _ _ _ rfl).trans hh
    simp only [evalScalarExpr, this]
  have hw := eval_maskExpr hv (VarEnv.bind_self env sz (.u64 (tagSmallWord buckets.size)))
  have hsub : (tagSmallWord buckets.size >>> 1) - 1 = buckets.size.toUInt64 - 1 := by
    apply UInt64.toNat_inj.mp
    rw [unbox_sub_one hpos hs, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp; omega
  rw [hsub] at hw
  let w := h &&& (buckets.size.toUInt64 - 1)
  let env₂ := env₁.bind idx (.u64 w)
  have hi : w.toNat < buckets.size := by
    simp only [w]; rw [UInt64.toNat_and]
    refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp
    omega
  have hget : evalExprRt (withArrays arch rt) (env₂.bind idxB (.u64 (tagSmallWord w.toNat))) st
      (lowerArrCall .fgetBorrowed [bkts, idxB]) funcs = .ok (enc buckets[w.toNat], st) := by
    rw [evalExprRt_lowerArrCall arch rt .fgetBorrowed _ st _ [.objPtr a, .u64 (tagSmallWord w.toNat)]
      (by have hb0 : env 0 = some (.objPtr a) := hb
          simp [evalVarList, env₂, env₁, bkts, sz, idx, idxB, hb0]),
      rt_fgetBorrowed arch hrd (idxOf_box arch (by omega)) (by simpa using hi)]
    simp [Array.getElem?_eq_getElem hi]
  refine ⟨hi, ?_⟩
  rw [mutantBucketGetCode, bucketGetWith, bucketThen, evalCodeRt_letBind_ok hsz, mutantIdxExpr,
    evalCodeRt_letBind_ok (evalExprRt_scalar_ok hw), evalCodeRt_letBind_ok (evalExprRt_scalar_ok
    (eval_boxIdxExpr (env := env₂) (VarEnv.bind_self _ _ _))), evalCodeRt_letBind_ok hget, evalCodeRt]
  simp only [VarEnv.bind_self]; rfl

end LeanNative.Proofs.H3.HashMapSoundness
