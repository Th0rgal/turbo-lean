import LeanNative.Runtime.NatConvRuntime
import LeanNative.Proofs.H3.NatSoundness

/-!
# H3.2-N2 conversion soundness (`docs/H3_RUNTIME_OBJECTS.md` §3.1)

Kernel proofs that the four conversion entries compute the `Init` conversions:

* `rt_uint64_of_nat : n ↦ n % 2^64` (`Nat.toUInt64`), tagged path and `LeanMPZ` least limb;
* `rt_usize_of_nat : n ↦ n % 2^w` (`USize.ofNat` at word width `w = wordBits arch`);
* `rt_uint64_to_nat : w ↦ w.toNat` (`UInt64.toNat`), boxed past `maxSmallNat arch`;
* `rt_usize_to_nat : w ↦ w.toNat % 2^w` (`USize.toNat`);
* the two §3.1 round trips: `2^64 - 1` survives, and `2^64 + 5` comes back as `5`;
* the saturating `of_nat` mutant is refuted on `2^64 + 5`.

No `sorry`, no `native_decide`, no `sorryAx`.
-/

namespace LeanNative.Proofs.H3.NatConv

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Nat

/-! ## Width facts -/

theorem sizeMod_pos (arch : TargetArch) : 0 < sizeMod arch := by
  cases h : arch.isILP32 <;> simp [sizeMod, wordBits, h]

theorem wordToNat_lt (arch : TargetArch) (w : Word arch) : wordToNat w < sizeMod arch :=
  w.isLt

theorem wordToNat_wordOfNat (arch : TargetArch) (n : Nat) :
    wordToNat (wordOfNat arch n) = n % sizeMod arch := by
  simp [wordToNat, wordOfNat]

theorem wordOfNat_wordToNat (arch : TargetArch) (w : Word arch) :
    wordOfNat arch (wordToNat w) = w := by
  apply Fin.ext
  have hlt : wordToNat w < sizeMod arch := wordToNat_lt arch w
  show wordToNat w % sizeMod arch = wordToNat w
  exact Nat.mod_eq_of_lt hlt

theorem sizeMod_le_u64 (arch : TargetArch) : sizeMod arch ≤ 2 ^ 64 := by
  cases h : arch.isILP32 <;> simp [sizeMod, wordBits, h]

theorem wordToNat_lt_u64 (arch : TargetArch) (w : Word arch) : wordToNat w < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (wordToNat_lt arch w) (sizeMod_le_u64 arch)

theorem toNat_toUInt64_word (arch : TargetArch) (w : Word arch) :
    (wordToNat w).toUInt64.toNat = wordToNat w :=
  UInt64.toNat_ofNat_of_lt (wordToNat_lt_u64 arch w)

/-! ## `Nat.toUInt64` is `n % 2^64`, and the least GMP limb agrees -/

theorem limbsToNat_mod_limbBase :
    ∀ ls : List UInt64, limbsToNat ls % limbBase = (ls.headD 0).toNat
  | [] => by simp [limbsToNat, limbBase]
  | l :: ls => by
    have hlt : l.toNat < limbBase := l.toBitVec.isLt
    have hbase : 0 < limbBase := by decide
    simp only [limbsToNat, List.headD_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem toUInt64_eq_mod (n : Nat) : n.toUInt64.toNat = n % (2 ^ 64) :=
  UInt64.toNat_ofNat

theorem leastLimb_eq_mod (n : Nat) :
    ((natToLimbs n).headD 0).toNat = n % limbBase := by
  rw [← limbsToNat_mod_limbBase (natToLimbs n), limbsToNat_natToLimbs]

/-- The big-`Nat` path of `lean_uint64_of_big_nat` (least limb) equals `Nat.toUInt64`. -/
theorem uint64_of_big_nat_eq_toUInt64 (n : Nat) :
    ((natToLimbs n).headD 0).toNat = n.toUInt64.toNat := by
  rw [leastLimb_eq_mod, toUInt64_eq_mod, limbBase]

/-! ## Closed table -/

theorem natConvSym_mem_all (r : NatConvSym) : r ∈ NatConvSym.all := by
  cases r <;> decide

theorem natConvSym_all_sym_nodup : (NatConvSym.all.map NatConvSym.sym).Nodup := by
  decide

theorem natConvSym_ofSym?_sym (r : NatConvSym) : NatConvSym.ofSym? r.sym = some r := by
  cases r <;> decide

theorem natConvSym_ofSym?_eq_some {s : String} {r : NatConvSym}
    (h : NatConvSym.ofSym? s = some r) : r.sym = s := by
  simpa using List.find?_some h

theorem natConvSym_sym_injective {r s : NatConvSym} (h : r.sym = s.sym) : r = s :=
  Option.some.inj ((natConvSym_ofSym?_sym r).symm.trans (h ▸ natConvSym_ofSym?_sym s))

@[simp]
theorem natConvRuntimeTable_sym (arch : TargetArch) (r : NatConvSym) :
    natConvRuntimeTable arch r.sym = some (r.entry arch) := by
  simp [natConvRuntimeTable, natConvSym_ofSym?_sym]

theorem natConvRuntimeTable_closed {arch : TargetArch} {s : String} {e : RuntimeEntry}
    (h : natConvRuntimeTable arch s = some e) :
    ∃ r : NatConvSym, r.entry arch = e ∧ r.sym = s := by
  simp only [natConvRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, natConvSym_ofSym?_eq_some hr⟩

/-- Every `*_of_nat` entry borrows its `Nat`: none owns or demands exclusivity. -/
theorem natConv_of_nat_borrowed :
    NatConvSym.uint64OfNat.sig.args = [.borrowed] ∧
    NatConvSym.usizeOfNat.sig.args = [.borrowed] := by
  decide

theorem natConv_no_unique (r : NatConvSym) : .unique ∉ r.sig.args := by
  cases r <;> decide

theorem natConv_no_owned_arg (r : NatConvSym) : .owned ∉ r.sig.args := by
  cases r <;> decide

/-- The conversion symbols are disjoint from the nine H3.2-N1 `lean_nat_*` symbols, so
    `natConvRuntimeTableFull` never shadows an N1 entry. -/
theorem natConv_disjoint_nat (c : NatConvSym) (n : NatRtSym) : c.sym ≠ n.sym := by
  cases c <;> cases n <;> decide

/-- The conversion symbols are disjoint from the H3.2-0 base `RtSym` table. -/
theorem natConv_disjoint_base (c : NatConvSym) (b : RtSym) : c.sym ≠ b.sym := by
  cases c <;> cases b <;> decide

theorem natConvRuntimeTableFull_conv (arch : TargetArch) (r : NatConvSym) :
    natConvRuntimeTableFull arch r.sym = some (r.entry arch) := by
  simp [natConvRuntimeTableFull, natConvRuntimeTable_sym]

theorem stripPrefixChars_append (p rest : List Char) :
    stripPrefixChars p (p ++ rest) = some rest := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [stripPrefixChars, ih]

theorem natConv_not_bigNatLitSym (r : NatConvSym) (n : Nat) : r.sym ≠ bigNatLitSym n := by
  intro h
  have h1 := congrArg (fun s => stripPrefixChars bigNatLitPrefix.toList s.toList) h
  unfold bigNatLitSym at h1
  rw [String.toList_append, stripPrefixChars_append] at h1
  have hnone : stripPrefixChars bigNatLitPrefix.toList r.sym.toList = none := by
    cases r <;> decide
  rw [hnone] at h1
  cases h1

theorem natConvRuntimeTableFull_bigNatLitSym {arch : TargetArch} {n : Nat}
    (hbig : n > maxSmallNat arch) :
    ∃ e, natConvRuntimeTableFull arch (bigNatLitSym n) = some e ∧
      ∀ st, e.sem [] st = .ok (encodeNat arch st n) := by
  obtain ⟨e, hentry, hsem⟩ := natRuntimeTableFull_bigNatLitSym (arch := arch) hbig
  have hnone : natConvRuntimeTable arch (bigNatLitSym n) = none := by
    simp only [natConvRuntimeTable]
    cases hr : NatConvSym.ofSym? (bigNatLitSym n) with
    | none => rfl
    | some r => exact absurd (natConvSym_ofSym?_eq_some hr) (natConv_not_bigNatLitSym r n)
  refine ⟨e, ?_, hsem⟩
  simp [natConvRuntimeTableFull, hnone, hentry]

theorem natConvRuntimeTableFull_nat (arch : TargetArch) (r : NatRtSym) :
    natConvRuntimeTableFull arch r.sym = natRuntimeTableFull arch r.sym := by
  simp only [natConvRuntimeTableFull, natConvRuntimeTable]
  have h : NatConvSym.ofSym? r.sym = none := by cases r <;> decide
  simp [h]

/-! ## Per-entry soundness -/

theorem rtUInt64OfNat_sound {arch : TargetArch} {st : HeapState} {v : Val} {n : Nat}
    (hrep : ValRepresentsNat arch st v n) :
    rtUInt64OfNat arch [v] st = .ok (.u64 n.toUInt64, st) := by
  simp [rtUInt64OfNat, decodeNat_of_represents hrep, Except.map]

theorem rtUSizeOfNat_sound {arch : TargetArch} {st : HeapState} {v : Val} {n : Nat}
    (hrep : ValRepresentsNat arch st v n) :
    rtUSizeOfNat arch [v] st =
      .ok (.u64 (wordToNat (wordOfNat arch n)).toUInt64, st) := by
  simp [rtUSizeOfNat, decodeNat_of_represents hrep, Except.map]

theorem rtUInt64ToNat_sound {arch : TargetArch} {st : HeapState} (hb : HeapIdsBounded st)
    (w : UInt64) :
    ∃ v' st',
      rtUInt64ToNat arch [.u64 w] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' w.toNat ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  refine ⟨(encodeNat arch st w.toNat).1, (encodeNat arch st w.toNat).2, ?_,
          encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
  simp [rtUInt64ToNat]

theorem rtUSizeToNat_sound {arch : TargetArch} {st : HeapState} (hb : HeapIdsBounded st)
    (w : Word arch) :
    ∃ v' st',
      rtUSizeToNat arch [.u64 (wordToNat w).toUInt64] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (wordToNat w) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hnat : (wordToNat w).toUInt64.toNat = wordToNat w := toNat_toUInt64_word arch w
  have hmod : wordToNat (wordOfNat arch (wordToNat w).toUInt64.toNat) = wordToNat w := by
    rw [wordToNat_wordOfNat, hnat, Nat.mod_eq_of_lt (wordToNat_lt arch w)]
  refine ⟨(encodeNat arch st (wordToNat w)).1, (encodeNat arch st (wordToNat w)).2, ?_,
          encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
  have harg : wordToNat (wordOfNat arch (wordToNat w).toUInt64.toNat) = wordToNat w := hmod
  change Except.ok (encodeNat arch st (wordToNat (wordOfNat arch (wordToNat w).toUInt64.toNat))) =
    Except.ok (encodeNat arch st (wordToNat w))
  rw [harg]

/-! ## The two §3.1 round trips -/

/-- `2^64 - 1` round-trips through `lean_uint64_of_nat` / `lean_uint64_to_nat`. -/
theorem uint64_roundtrip_max {arch : TargetArch} {st : HeapState} {v : Val}
    (hb : HeapIdsBounded st) (hrep : ValRepresentsNat arch st v (2 ^ 64 - 1)) :
    ∃ v' st',
      (rtUInt64OfNat arch [v] st).bind (fun p => rtUInt64ToNat arch [p.1] p.2) =
        .ok (v', st') ∧
      ValRepresentsNat arch st' v' (2 ^ 64 - 1) := by
  have h1 := rtUInt64OfNat_sound (st := st) (v := v) hrep
  have hw : ((2 ^ 64 - 1).toUInt64).toNat = 2 ^ 64 - 1 :=
    UInt64.toNat_ofNat_of_lt (by decide : 2 ^ 64 - 1 < 2 ^ 64)
  obtain ⟨v', st', hrun, hrep', _, _⟩ :=
    rtUInt64ToNat_sound (arch := arch) (st := st) hb (2 ^ 64 - 1).toUInt64
  refine ⟨v', st', ?_, hw ▸ hrep'⟩
  rw [h1, Except.bind, hrun]

/-- `2^64 + 5` wraps to `5` and round-trips back. -/
theorem uint64_wrap_2_64_add_5 {arch : TargetArch} {st : HeapState} {v : Val}
    (hb : HeapIdsBounded st) (hrep : ValRepresentsNat arch st v (2 ^ 64 + 5)) :
    ∃ v' st',
      (rtUInt64OfNat arch [v] st).bind (fun p => rtUInt64ToNat arch [p.1] p.2) =
        .ok (v', st') ∧
      ValRepresentsNat arch st' v' 5 := by
  have h1 := rtUInt64OfNat_sound (st := st) (v := v) hrep
  have hw : ((2 ^ 64 + 5).toUInt64).toNat = 5 := by decide
  obtain ⟨v', st', hrun, hrep', _, _⟩ :=
    rtUInt64ToNat_sound (arch := arch) (st := st) hb (2 ^ 64 + 5).toUInt64
  refine ⟨v', st', ?_, hw ▸ hrep'⟩
  rw [h1, Except.bind, hrun]

/-- `2^64 + 5` wraps to `5` through `lean_usize_of_nat` on LP64. -/
theorem usize_wrap_2_64_add_5_lp64 {arch : TargetArch} {st : HeapState} {v : Val}
    (hilp : arch.isILP32 = false) (hrep : ValRepresentsNat arch st v (2 ^ 64 + 5)) :
    rtUSizeOfNat arch [v] st = .ok (.u64 5, st) := by
  have hw : sizeMod arch = 2 ^ 64 := by simp [sizeMod, wordBits, hilp]
  have h1 := rtUSizeOfNat_sound (st := st) (v := v) hrep
  have hmod : wordToNat (wordOfNat arch (2 ^ 64 + 5)) = 5 := by
    simp [wordToNat, wordOfNat, hw]
  have h5 : (5 : Nat).toUInt64 = 5 := by decide
  rw [h1, hmod, h5]

/-! ## The saturating mutant is killed on `2^64 + 5` -/

theorem saturating_ne_wrapping_at (n : Nat)
    (hlt : min n (2 ^ 64 - 1) < 2 ^ 64) (hne : min n (2 ^ 64 - 1) ≠ n % (2 ^ 64)) :
    (min n (2 ^ 64 - 1)).toUInt64 ≠ n.toUInt64 := by
  intro hEq
  have := congrArg UInt64.toNat hEq
  rw [toUInt64_eq_mod, toUInt64_eq_mod, Nat.mod_eq_of_lt hlt] at this
  exact hne this

theorem mutant_uint64_of_nat_saturating_killed {arch : TargetArch} {st : HeapState} {v : Val}
    (hrep : ValRepresentsNat arch st v (2 ^ 64 + 5)) :
    rtUInt64OfNatSaturating arch [v] st ≠ rtUInt64OfNat arch [v] st := by
  simp only [rtUInt64OfNatSaturating, rtUInt64OfNat, decodeNat_of_represents hrep, Except.map]
  intro hEq
  have := congrArg (Except.map Prod.fst) hEq
  simp only [Except.map] at this
  exact saturating_ne_wrapping_at (2 ^ 64 + 5) (by decide) (by decide)
    (Val.u64.inj (Except.ok.inj this))

end LeanNative.Proofs.H3.NatConv
