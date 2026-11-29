import Std.Tactic.BVDecide
import Oak.Stdlib.ProbabilisticFiltersQuotientLaws

/-!
# Oak.Stdlib.ProbabilisticFiltersQuotientInvariant — the quotient filter's invariant

Continues `ProbabilisticFiltersQuotientLaws.lean` over the same extraction
(`ProbabilisticFiltersExtracted.lean`, from
`stdlib/probabilistic/filters_quotient.oak`), subject to the
extractor/compiler correspondence of `docs/spec/95-extraction.md`.

## The invariant

The table is a ring of `n = 2 ^ qbits` slots. `Layout st n z m Q P R` reads
it from an empty slot `z`, by offset (`cell st n z o` is slot
`(z + o) % n`), where nothing wraps: the `m` stored fingerprints, in order,
have quotient offsets `Q 0 ≤ Q 1 ≤ …` (each at least 1) and, within equal
quotients, remainders `R` in non-decreasing order (runs are sorted and in
quotient order); fingerprint `i` is stored at offset `P i`, where
`P 0 = Q 0` and `P (i + 1)` is `Q (i + 1)` if that is past `P i` and
`P i + 1` otherwise (runs are contiguous and a cluster starts with a
fingerprint in its canonical slot); every `P i` is below `n`. Slot `P i`
holds `R i` above the metadata bits, `is_continuation` exactly when
fingerprint `i` has the quotient of fingerprint `i - 1`, and `is_shifted`
exactly when `P i ≠ Q i`; `is_occupied` is set at offset `o` exactly when
`o` is the quotient offset of some fingerprint; every slot that is no `P i`
is zero.

`QfRep st cfg total M` is the abstraction relation: the count cells hold
`total`, some slot is zero, and from *every* zero slot `z` the slots are a
`Layout` of `total` fingerprints whose multiset is `M`
(`M q r` is the number of stored copies of quotient slot `q`, remainder
`r`; `mult` counts them in a layout). `QfInv st cfg` says some `total` and
`M` exist. Quantifying over every empty slot is what lets an insertion that
fills one empty slot keep the others as frames.

`qfRep_empty`: a table whose slots and count cells are zero represents the
empty multiset; `quotient_reset_rep`: so does the storage after a
successful `quotient_reset`.
-/

namespace Oak.Stdlib.ProbabilisticFilters.QuotientInvariant

open Oak.Stdlib.ProbabilisticFilters

/-! ## Frames: slots read relative to an empty slot -/

/-- The cell at offset `o` from slot `z` in a ring of `n` slots. -/
def cell (st : Array UInt16) (n z o : Nat) : UInt16 := st.getD ((z + o) % n) 0

/-- The slot at offset `o` from slot `z`, as the `u32` the code computes. -/
def slotU (n z o : Nat) : UInt32 := UInt32.ofNat ((z + o) % n)

/-- A frame: a valid configuration, its slot count `n`, and a slot `z`. -/
structure Frame (cfg : Quotient) (n z : Nat) : Prop where
  hv : qfValid cfg
  hn : n = (qfSlots cfg).toNat
  hz : z < n

theorem Frame.two_le {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) : 2 ≤ n := by
  have := (qfSlots_bounds cfg F.hv).1
  rw [F.hn]; exact this

theorem Frame.le {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) : n ≤ 268435456 := by
  have := (qfSlots_bounds cfg F.hv).2
  rw [F.hn]; exact this

theorem mod_frame (a n : Nat) (h : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem slot_toNat {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) (o : Nat) :
    (slotU n z o).toNat = (z + o) % n := by
  have h1 : (z + o) % n < n := Nat.mod_lt _ (by have := F.two_le; omega)
  have h2 := F.le
  unfold slotU
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem cell_slot {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) (st : Array UInt16) (o : Nat) :
    st.getD (slotU n z o).toNat 0 = cell st n z o := by
  rw [slot_toNat F]; rfl

theorem cell_wrap (st : Array UInt16) (n z : Nat) : cell st n z n = cell st n z 0 := by
  show st.getD ((z + n) % n) 0 = st.getD ((z + 0) % n) 0
  rw [Nat.add_mod_right, Nat.add_zero]

private theorem mask_next_lt (k s : UInt32) (h2 : k ≤ 28)
    (h : s + 1 < (1 : UInt32) <<< k) :
    (s + 1) &&& (((1 : UInt32) <<< k) - 1) = s + 1 := by
  bv_decide (config := { timeout := 120 })

private theorem mask_next_eq (k s : UInt32) (h : s + 1 = (1 : UInt32) <<< k) :
    (s + 1) &&& (((1 : UInt32) <<< k) - 1) = 0 := by
  bv_decide (config := { timeout := 120 })

private theorem mask_prev (k s : UInt32) (h2 : k ≤ 28) (hs : s < (1 : UInt32) <<< k) (h : s ≠ 0) :
    (s - 1) &&& (((1 : UInt32) <<< k) - 1) = s - 1 := by
  bv_decide (config := { timeout := 120 })

private theorem mask_prev_zero (k : UInt32) :
    ((0 : UInt32) - 1) &&& (((1 : UInt32) <<< k) - 1) = ((1 : UInt32) <<< k) - 1 := by
  bv_decide (config := { timeout := 120 })

/-- `(s + 1) & mask` steps one slot right around the ring. -/
theorem next_toNat (cfg : Quotient) (hv : qfValid cfg) (s : UInt32)
    (hs : s.toNat < (qfSlots cfg).toNat) :
    ((s + 1) &&& (qfSlots cfg - 1)).toNat = (s.toNat + 1) % (qfSlots cfg).toNat := by
  have hb := qfSlots_bounds cfg hv
  have e1 : (1 : UInt32).toNat = 1 := rfl
  have hadd : (s + 1).toNat = s.toNat + 1 := by rw [UInt32.toNat_add]; omega
  by_cases hlast : s.toNat + 1 = (qfSlots cfg).toNat
  · have : s + 1 = (1 : UInt32) <<< cfg.qbits := UInt32.toNat_inj.mp (by rw [hadd]; exact hlast)
    have h0 := mask_next_eq cfg.qbits s this
    unfold qfSlots at *
    rw [h0, hlast, Nat.mod_self]; rfl
  · have : s + 1 < (1 : UInt32) <<< cfg.qbits :=
      UInt32.lt_iff_toNat_lt.mpr (by rw [hadd]; unfold qfSlots at *; omega)
    have h0 := mask_next_lt cfg.qbits s hv.2.1 this
    unfold qfSlots at *
    rw [h0, hadd, Nat.mod_eq_of_lt (by omega)]

/-- `(s - 1) & mask` steps one slot left around the ring. -/
theorem prev_toNat (cfg : Quotient) (hv : qfValid cfg) (s : UInt32)
    (hs : s.toNat < (qfSlots cfg).toNat) :
    ((s - 1) &&& (qfSlots cfg - 1)).toNat =
      (s.toNat + (qfSlots cfg).toNat - 1) % (qfSlots cfg).toNat := by
  have hb := qfSlots_bounds cfg hv
  have e1 : (1 : UInt32).toNat = 1 := rfl
  by_cases h0 : s = 0
  · subst h0
    have hm := mask_prev_zero cfg.qbits
    have hsub : (qfSlots cfg - 1).toNat = (qfSlots cfg).toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; rfl
    unfold qfSlots at *
    rw [hm, hsub]
    have : (0 : UInt32).toNat = 0 := rfl
    rw [this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · have hpos : 1 ≤ s.toNat := by
      have : s.toNat ≠ 0 := fun h => h0 (UInt32.toNat_inj.mp h)
      omega
    have hsub : (s - 1).toNat = s.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; rfl
    have hlt : s < (1 : UInt32) <<< cfg.qbits := UInt32.lt_iff_toNat_lt.mpr hs
    have hm := mask_prev cfg.qbits s hv.2.1 hlt h0
    unfold qfSlots at *
    rw [hm, hsub]
    have : s.toNat + (1 <<< cfg.qbits : UInt32).toNat - 1 =
        (s.toNat - 1) + (1 <<< cfg.qbits : UInt32).toNat := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem slot_next {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) (o : Nat) :
    (slotU n z o + 1) &&& (qfSlots cfg - 1) = slotU n z (o + 1) := by
  have hn := F.hn
  have hlt : (z + o) % n < n := Nat.mod_lt _ (by have := F.two_le; omega)
  apply UInt32.toNat_inj.mp
  rw [next_toNat cfg F.hv _ (by rw [slot_toNat F, ← hn]; exact hlt), slot_toNat F, slot_toNat F,
    ← hn, Nat.mod_add_mod, Nat.add_assoc]

theorem slot_prev {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) (o : Nat) (ho : 1 ≤ o) :
    (slotU n z o - 1) &&& (qfSlots cfg - 1) = slotU n z (o - 1) := by
  have hn := F.hn
  have h2 := F.two_le
  have hlt : (z + o) % n < n := Nat.mod_lt _ (by omega)
  apply UInt32.toNat_inj.mp
  rw [prev_toNat cfg F.hv _ (by rw [slot_toNat F, ← hn]; exact hlt), slot_toNat F, slot_toNat F,
    ← hn]
  have e : (z + o) % n + n - 1 = (z + o) % n + (n - 1) := by omega
  rw [e, Nat.mod_add_mod]
  have e2 : z + o + (n - 1) = z + (o - 1) + n := by omega
  rw [e2, Nat.add_mod_right]

/-- Distinct offsets below `n` name distinct slots. -/
theorem slot_inj {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) (o o' : Nat) (ho : o < n)
    (ho' : o' < n) (h : slotU n z o = slotU n z o') : o = o' := by
  have hz := F.hz
  have h1 := congrArg UInt32.toNat h
  rw [slot_toNat F, slot_toNat F, mod_frame _ _ (by omega), mod_frame _ _ (by omega)] at h1
  split at h1 <;> split at h1 <;> omega

/-- Offsets `1 ≤ o < o' ≤ n` name distinct slots (offset `n` is offset `0`). -/
theorem slot_ne {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) (o o' : Nat) (ho : 1 ≤ o)
    (hlt : o < o') (ho' : o' ≤ n) : slotU n z o ≠ slotU n z o' := by
  intro h
  have hz := F.hz
  have h1 := congrArg UInt32.toNat h
  rw [slot_toNat F, slot_toNat F] at h1
  by_cases hn : o' = n
  · subst hn
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hz, mod_frame _ _ (by omega)] at h1
    split at h1 <;> omega
  · rw [mod_frame _ _ (by omega), mod_frame _ _ (by omega)] at h1
    split at h1 <;> split at h1 <;> omega

/-- Every slot is at some offset below `n` from `z`. -/
theorem slot_of {cfg : Quotient} {n z : Nat} (F : Frame cfg n z) (q : UInt32) (hq : q.toNat < n) :
    ∃ j, j < n ∧ slotU n z j = q ∧ (z + j) % n = q.toNat := by
  have hz := F.hz
  refine ⟨(q.toNat + n - z) % n, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [slot_toNat F, mod_frame (q.toNat + n - z) _ (by omega)]
    split
    · rw [mod_frame _ _ (by omega)]; split <;> omega
    · rw [mod_frame _ _ (by omega)]; split <;> omega
  · rw [mod_frame (q.toNat + n - z) _ (by omega)]
    split
    · rw [mod_frame _ _ (by omega)]; split <;> omega
    · rw [mod_frame _ _ (by omega)]; split <;> omega

/-! ## The invariant -/

/-- `Layout st n z m Q P R`: read from the empty slot `z`, the `n` slots of
`st` are the canonical layout of `m` fingerprints. Fingerprint `i` has
quotient offset `Q i` and remainder `R i`; the fingerprints are sorted by
quotient, then remainder; fingerprint `i` is stored at offset `P i`, the
first offset at or after its canonical offset that is past fingerprint
`i - 1`. The metadata bits say exactly that: `is_continuation` (2) marks a
fingerprint with the quotient of its predecessor, `is_shifted` (4) one not
at its canonical offset, `is_occupied` (1) an offset that is the quotient of
some fingerprint; every other slot is zero. -/
structure Layout (st : Array UInt16) (n z m : Nat) (Q P : Nat → Nat) (R : Nat → UInt16) :
    Prop where
  zero : cell st n z 0 = 0
  qpos : ∀ i, i < m → 1 ≤ Q i
  plt : ∀ i, i < m → P i < n
  qmono : ∀ i, i + 1 < m → Q i ≤ Q (i + 1)
  rmono : ∀ i, i + 1 < m → Q i = Q (i + 1) → R i ≤ R (i + 1)
  p0 : 0 < m → P 0 = Q 0
  pstep_hi : ∀ i, i + 1 < m → Q (i + 1) ≤ P i → P (i + 1) = P i + 1
  pstep_lo : ∀ i, i + 1 < m → P i < Q (i + 1) → P (i + 1) = Q (i + 1)
  rem : ∀ i, i < m → cell st n z (P i) >>> 3 = R i
  cont : ∀ i, i < m → (cell st n z (P i) &&& 2 ≠ 0 ↔ (0 < i ∧ Q i = Q (i - 1)))
  shifted : ∀ i, i < m → (cell st n z (P i) &&& 4 ≠ 0 ↔ P i ≠ Q i)
  occ : ∀ o, o < n → (cell st n z o &&& 1 ≠ 0 ↔ ∃ i, i < m ∧ Q i = o)
  unused : ∀ o, o < n → (∀ i, i < m → P i ≠ o) → cell st n z o = 0

/-- The number of `i < m` satisfying `p`. -/
def cntP (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => cntP p m + (if p m then 1 else 0)

theorem cntP_pos (p : Nat → Bool) : ∀ m, 0 < cntP p m ↔ ∃ i, i < m ∧ p i = true := by
  intro m
  induction m with
  | zero => simp [cntP]
  | succ m ih =>
    unfold cntP
    constructor
    · intro h
      by_cases hp : p m = true
      · exact ⟨m, by omega, hp⟩
      · rw [if_neg hp] at h
        obtain ⟨i, hi, hpi⟩ := ih.mp (by omega)
        exact ⟨i, by omega, hpi⟩
    · rintro ⟨i, hi, hpi⟩
      by_cases him : i = m
      · subst him; rw [if_pos hpi]; omega
      · have := ih.mpr ⟨i, by omega, hpi⟩
        omega

/-- How many of the `m` fingerprints of a layout are `(q, r)`: quotient slot
`q` (an absolute slot index, not an offset) and remainder `r`. -/
def mult (n z m : Nat) (Q : Nat → Nat) (R : Nat → UInt16) (q : UInt32) (r : UInt16) : Nat :=
  cntP (fun i => decide ((z + Q i) % n = q.toNat ∧ R i = r)) m

/-- `QfRep st cfg total M`: the quotient filter state `st` represents the
multiset `M` of `total` fingerprints (`M q r` is the number of stored copies
of the fingerprint with quotient `q` and remainder `r`). The count cells
hold `total`, some slot is empty, and read from any empty slot the slots are
the canonical layout of `M`. -/
def QfRep (st : Array UInt16) (cfg : Quotient) (total : Nat)
    (M : UInt32 → UInt16 → Nat) : Prop :=
  (qfCount st cfg).toNat = total ∧
  (∃ z, z < (qfSlots cfg).toNat ∧ st.getD z 0 = 0) ∧
  ∀ z, z < (qfSlots cfg).toNat → st.getD z 0 = 0 →
    ∃ Q P R, Layout st (qfSlots cfg).toNat z total Q P R ∧
      ∀ q r, M q r = mult (qfSlots cfg).toNat z total Q R q r

/-- The structural invariant: the state represents some multiset. -/
def QfInv (st : Array UInt16) (cfg : Quotient) : Prop := ∃ total M, QfRep st cfg total M

theorem cell_zero_frame (st : Array UInt16) (n z : Nat) (hz : z < n) :
    cell st n z 0 = st.getD z 0 := by
  unfold cell; rw [Nat.add_zero, Nat.mod_eq_of_lt hz]

/-- A table whose slots and count cells are all zero represents the empty
multiset. -/
theorem qfRep_empty (st : Array UInt16) (cfg : Quotient) (hv : qfValid cfg)
    (hzero : ∀ j, j < (qfSlots cfg).toNat + 2 → st.getD j 0 = 0) :
    QfRep st cfg 0 (fun _ _ => 0) := by
  have hb := qfSlots_bounds cfg hv
  have e1 : (qfSlots cfg + 1).toNat = (qfSlots cfg).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
  have hcell : ∀ z o, cell st (qfSlots cfg).toNat z o = 0 := fun z o =>
    hzero _ (by have := Nat.mod_lt (z + o) (by omega : 0 < (qfSlots cfg).toNat); omega)
  refine ⟨?_, ⟨0, by omega, hzero 0 (by omega)⟩, ?_⟩
  · unfold qfCount
    rw [hzero _ (by omega), e1, hzero _ (by omega)]; rfl
  · intro z _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, fun _ _ => rfl⟩
    constructor
    · exact hcell z 0
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro h; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro o _
      rw [hcell z o]
      constructor
      · intro h; exact absurd rfl h
      · rintro ⟨i, hi, -⟩; omega
    · intro o _ _; exact hcell z o

/-- After a successful `quotient_reset` the state represents the empty
multiset. -/
theorem quotient_reset_rep (storage : Array UInt16) (cfg : Quotient) (fuel : Nat)
    (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hfuel : (qfSlots cfg).toNat + 2 < fuel) :
    ∃ out, quotient_reset storage cfg fuel = some (.Ok (qfSlots cfg + 2), out) ∧
      qfAdequate out cfg ∧ QfRep out cfg 0 (fun _ _ => 0) := by
  obtain ⟨out, h1, h2, h3, -⟩ := quotient_reset_spec storage cfg fuel hv had hfuel
  refine ⟨out, h1, ?_, qfRep_empty out cfg hv h3⟩
  unfold qfAdequate at had ⊢
  rw [h2]; exact had

end Oak.Stdlib.ProbabilisticFilters.QuotientInvariant
