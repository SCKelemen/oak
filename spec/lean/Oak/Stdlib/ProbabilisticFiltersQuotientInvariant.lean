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

## Lookup is exact

`quotient_contains_correct`: for a valid configuration, adequate storage,
`QfRep storage cfg total M` and fuel at least `2 * slots + 2`,
`quotient_contains` returns `.Ok true` exactly when
`0 < M (qfQuot cfg hash) (qfRem cfg hash)`. The proof is by induction over
the extracted loops, read in one frame: the walk left over shifted slots
ends at the cluster start (`rs_loop1`), the pairing of runs with occupied
offsets ends at the first slot of the key's run (`rs_loop3`, `rs_loop4`,
`rs_loop2`, `run_start_spec`), and the scan stops at the first remainder at
least the key's, or one past the run (`find_spec`, `lookup_layout`).
`quotient_count_rep`: `quotient_count` returns `total`.

## Not proved here

* That `quotient_add` and `quotient_remove` preserve `QfRep` (and so "an
  added key is found" and "remove deletes exactly one copy" for arbitrary
  histories). The slow path of `quotient_add`, `quotient_shift_in`,
  `quotient_shift_out` and the general `quotient_remove` have no universal
  theorem.
* That `M` is determined by the storage (two `QfRep` facts about one
  storage have the same multiset). `quotient_contains_correct` gives this
  at membership level for fingerprints of keys, and `total` is the count
  cells.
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

/-! ## Consequences of the layout -/

section LayoutFacts

variable {st : Array UInt16} {n z m : Nat} {Q P : Nat → Nat} {R : Nat → UInt16}

theorem Layout.q_le_p (L : Layout st n z m Q P R) : ∀ i, i < m → Q i ≤ P i := by
  intro i
  induction i with
  | zero => intro h; have := L.p0 h; omega
  | succ i ih =>
    intro h
    by_cases hc : Q (i + 1) ≤ P i
    · have := L.pstep_hi i h hc; omega
    · have := L.pstep_lo i h (by omega); omega

theorem Layout.p_step (L : Layout st n z m Q P R) (i : Nat) (h : i + 1 < m) :
    P i < P (i + 1) := by
  by_cases hc : Q (i + 1) ≤ P i
  · have := L.pstep_hi i h hc; omega
  · have := L.pstep_lo i h (by omega); omega

theorem Layout.p_add (L : Layout st n z m Q P R) : ∀ d i, i + d < m → P i + d ≤ P (i + d) := by
  intro d
  induction d with
  | zero => intro i _; exact Nat.le_refl _
  | succ d ih =>
    intro i h
    have h1 := ih i (by omega)
    have h2 := L.p_step (i + d) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega]; omega

theorem Layout.p_lt (L : Layout st n z m Q P R) (i i' : Nat) (h : i < i') (h' : i' < m) :
    P i < P i' := by
  have := L.p_add (i' - i) i (by omega)
  rw [show i + (i' - i) = i' by omega] at this; omega

theorem Layout.p_le (L : Layout st n z m Q P R) (i i' : Nat) (h : i ≤ i') (h' : i' < m) :
    P i ≤ P i' := by
  have := L.p_add (i' - i) i (by omega)
  rw [show i + (i' - i) = i' by omega] at this; omega

theorem Layout.q_add (L : Layout st n z m Q P R) : ∀ d i, i + d < m → Q i ≤ Q (i + d) := by
  intro d
  induction d with
  | zero => intro i _; exact Nat.le_refl _
  | succ d ih =>
    intro i h
    have h1 := ih i (by omega)
    have h2 := L.qmono (i + d) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega]; omega

theorem Layout.q_le (L : Layout st n z m Q P R) (i i' : Nat) (h : i ≤ i') (h' : i' < m) :
    Q i ≤ Q i' := by
  have := L.q_add (i' - i) i (by omega)
  rw [show i + (i' - i) = i' by omega] at this; omega

/-- There are fewer fingerprints than slots. -/
theorem Layout.m_lt (L : Layout st n z m Q P R) (hn : 0 < n) : m < n := by
  by_cases hm : m = 0
  · omega
  · have h1 := L.p_add (m - 1) 0 (by omega)
    have h2 := L.p0 (by omega)
    have h3 := L.qpos 0 (by omega)
    have h4 := L.plt (m - 1) (by omega)
    rw [Nat.zero_add] at h1
    omega

/-- The fingerprints with quotient offset below `j` are a prefix. -/
theorem Layout.split (L : Layout st n z m Q P R) (j : Nat) :
    ∃ k, k ≤ m ∧ (∀ i, i < k → Q i < j) ∧ (∀ i, k ≤ i → i < m → j ≤ Q i) := by
  suffices h : ∀ b, b ≤ m → ∃ k, k ≤ b ∧ (∀ i, i < k → Q i < j) ∧
      (∀ i, k ≤ i → i < b → j ≤ Q i) from h m (Nat.le_refl _)
  intro b
  induction b with
  | zero => intro _; exact ⟨0, Nat.le_refl _, fun i hi => by omega, fun i _ hi => by omega⟩
  | succ b ih =>
    intro hb
    obtain ⟨k, hk, hlo, hhi⟩ := ih (by omega)
    by_cases hq : Q b < j
    · refine ⟨b + 1, Nat.le_refl _, fun i hi => ?_, fun i h1 h2 => by omega⟩
      have := L.q_le i b (by omega) (by omega); omega
    · refine ⟨k, by omega, hlo, fun i h1 h2 => ?_⟩
      by_cases hib : i = b
      · subst hib; omega
      · exact hhi i h1 (by omega)

/-- Every fingerprint is in a cluster that starts with one in its canonical
slot and is contiguous from there. -/
theorem Layout.cluster_start (L : Layout st n z m Q P R) : ∀ a, a < m →
    ∃ c, c ≤ a ∧ P c = Q c ∧ ∀ i, c < i → i ≤ a → P i = P (i - 1) + 1 ∧ P i ≠ Q i := by
  intro a
  induction a with
  | zero => intro h; exact ⟨0, Nat.le_refl _, L.p0 h, fun i h1 h2 => by omega⟩
  | succ a ih =>
    intro h
    by_cases hc : P (a + 1) = Q (a + 1)
    · exact ⟨a + 1, Nat.le_refl _, hc, fun i h1 h2 => by omega⟩
    · obtain ⟨c, hca, hpc, hrest⟩ := ih (by omega)
      refine ⟨c, by omega, hpc, fun i h1 h2 => ?_⟩
      by_cases hia : i = a + 1
      · subst hia
        refine ⟨?_, hc⟩
        by_cases hq : Q (a + 1) ≤ P a
        · exact L.pstep_hi a h hq
        · exact absurd (L.pstep_lo a h (by omega)) hc
      · exact hrest i h1 (by omega)

theorem contig_add (P : Nat → Nat) (c a : Nat)
    (h : ∀ i, c < i → i ≤ a → P i = P (i - 1) + 1) : ∀ t, c + t ≤ a → P (c + t) = P c + t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h1 := h (c + (t + 1)) (by omega) ht
    rw [show c + (t + 1) - 1 = c + t by omega, ih (by omega)] at h1
    omega

/-- The first index after `x` (up to `k`) whose quotient differs from `Q x`. -/
theorem next_break (Q : Nat → Nat) (x : Nat) : ∀ d k, k = x + 1 + d →
    ∃ x', x < x' ∧ x' ≤ k ∧ (∀ i, x < i → i < x' → Q i = Q x) ∧ (x' < k → Q x' ≠ Q x) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    exact ⟨x + 1, by omega, by omega, fun i h1 h2 => by omega, fun h => by omega⟩
  | succ d ih =>
    intro k hk
    obtain ⟨x', h1, h2, h3, h4⟩ := ih (k - 1) (by omega)
    by_cases hx : x' < k - 1
    · exact ⟨x', h1, by omega, h3, fun _ => h4 hx⟩
    · by_cases hq : Q (k - 1) = Q x
      · refine ⟨k, by omega, Nat.le_refl _, fun i hi1 hi2 => ?_, fun h => by omega⟩
        by_cases hik : i < x'
        · exact h3 i hi1 hik
        · rw [show i = k - 1 by omega]; exact hq
      · exact ⟨x', h1, by omega, h3, fun _ => by rw [show x' = k - 1 by omega]; exact hq⟩

/-- The slot after the last fingerprint of a run is not a continuation. -/
theorem Layout.after_clear (L : Layout st n z m Q P R) (e : Nat) (he : e < m)
    (hend : e + 1 < m → Q (e + 1) ≠ Q e) : cell st n z (P e + 1) &&& 2 = 0 := by
  by_cases h : e + 1 < m ∧ P (e + 1) = P e + 1
  · obtain ⟨h1, h2⟩ := h
    rw [← h2]
    apply Classical.byContradiction
    intro hne
    have := ((L.cont (e + 1) h1).mp hne).2
    exact hend h1 this
  · have hz : cell st n z (P e + 1) = 0 := by
      have hlt := L.plt e he
      by_cases hn : P e + 1 = n
      · rw [hn, cell_wrap]; exact L.zero
      · apply L.unused _ (by omega)
        intro i hi heq
        by_cases hie : i ≤ e
        · have := L.p_le i e hie he; omega
        · have h1 : e + 1 < m := by omega
          have h2 := L.p_le (e + 1) i (by omega) hi
          have h3 := L.p_step e h1
          have : P (e + 1) ≠ P e + 1 := fun hh => h ⟨h1, hh⟩
          omega
    rw [hz]; rfl

end LayoutFacts

/-! ## The read-only loops -/

section Loops

variable {cfg : Quotient} {n z : Nat}

/-- The walk left over shifted slots stops at the first one not shifted. -/
theorem rs_loop1 (F : Frame cfg n z) (st : Array UInt16) :
    ∀ (d o fuel : Nat), (∀ t, t < d → cell st n z (o + t + 1) &&& 4 ≠ 0) →
      cell st n z o &&& 4 = 0 → d < fuel →
      quotient_run_start_view.loop1 st (qfSlots cfg - 1) (slotU n z (o + d)) fuel =
        some (slotU n z o) := by
  intro d
  induction d with
  | zero =>
    intro o fuel _ h0 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc : ¬ ((st.getD (slotU n z o).toNat 0 &&& QF_SHIFTED != 0) = true) := by
      rw [cell_slot F]; intro hb; exact (bne_iff_ne.mp hb) h0
    rw [Nat.add_zero, quotient_run_start_view.loop1, if_neg hc]; rfl
  | succ d ih =>
    intro o fuel hset h0 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc : (st.getD (slotU n z (o + (d + 1))).toNat 0 &&& QF_SHIFTED != 0) = true := by
      rw [cell_slot F]; exact bne_iff_ne.mpr (hset d (by omega))
    rw [quotient_run_start_view.loop1, if_pos hc]
    show quotient_run_start_view.loop1 st _ ((slotU n z (o + (d + 1)) - 1) &&& (qfSlots cfg - 1)) f
      = _
    rw [slot_prev F _ (by omega), show o + (d + 1) - 1 = o + d by omega]
    exact ih o f (fun t ht => hset t (by omega)) h0 (by omega)

/-- The walk right over continuations stops at the first slot that is not one. -/
theorem rs_loop3 (F : Frame cfg n z) (st : Array UInt16) :
    ∀ (d o fuel : Nat), (∀ t, t < d → cell st n z (o + t) &&& 2 ≠ 0) →
      cell st n z (o + d) &&& 2 = 0 → d < fuel →
      quotient_run_start_view.loop3 st (qfSlots cfg - 1) (slotU n z o) fuel =
        some (slotU n z (o + d)) := by
  intro d
  induction d with
  | zero =>
    intro o fuel _ h0 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc : ¬ ((st.getD (slotU n z o).toNat 0 &&& QF_CONTINUATION != 0) = true) := by
      rw [cell_slot F]; intro hb; exact (bne_iff_ne.mp hb) h0
    rw [quotient_run_start_view.loop3, if_neg hc]; rfl
  | succ d ih =>
    intro o fuel hset h0 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc : (st.getD (slotU n z o).toNat 0 &&& QF_CONTINUATION != 0) = true := by
      rw [cell_slot F]; exact bne_iff_ne.mpr (hset 0 (by omega))
    rw [quotient_run_start_view.loop3, if_pos hc]
    show quotient_run_start_view.loop3 st _ ((slotU n z o + 1) &&& (qfSlots cfg - 1)) f = _
    rw [slot_next F, show o + (d + 1) = o + 1 + d by omega]
    exact ih (o + 1) f
      (fun t ht => by
        have := hset (t + 1) (by omega); rwa [show o + (t + 1) = o + 1 + t by omega] at this)
      (by rwa [show o + 1 + d = o + (d + 1) by omega]) (by omega)

/-- The walk right over unoccupied slots stops at the first occupied one. -/
theorem rs_loop4 (F : Frame cfg n z) (st : Array UInt16) :
    ∀ (d o fuel : Nat), (∀ t, t < d → cell st n z (o + t) &&& 1 = 0) →
      cell st n z (o + d) &&& 1 ≠ 0 → d < fuel →
      quotient_run_start_view.loop4 st (qfSlots cfg - 1) (slotU n z o) fuel =
        some (slotU n z (o + d)) := by
  intro d
  induction d with
  | zero =>
    intro o fuel _ h0 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc : ¬ ((st.getD (slotU n z o).toNat 0 &&& QF_OCCUPIED == 0) = true) := by
      rw [cell_slot F]; intro hb; exact h0 (beq_iff_eq.mp hb)
    rw [quotient_run_start_view.loop4, if_neg hc]; rfl
  | succ d ih =>
    intro o fuel hset h0 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc : (st.getD (slotU n z o).toNat 0 &&& QF_OCCUPIED == 0) = true := by
      rw [cell_slot F]; exact beq_iff_eq.mpr (hset 0 (by omega))
    rw [quotient_run_start_view.loop4, if_pos hc]
    show quotient_run_start_view.loop4 st _ ((slotU n z o + 1) &&& (qfSlots cfg - 1)) f = _
    rw [slot_next F, show o + (d + 1) = o + 1 + d by omega]
    exact ih (o + 1) f
      (fun t ht => by
        have := hset (t + 1) (by omega); rwa [show o + (t + 1) = o + 1 + t by omega] at this)
      (by rwa [show o + 1 + d = o + (d + 1) by omega]) (by omega)

/-- The pairing loop of `quotient_run_start`, from a fingerprint `x` before
the split point `k` of offset `j`: it ends one past fingerprint `k - 1`.
The table read, `st'`, may differ from the laid-out `st` in the
`is_occupied` bit of offset `j` (which `quotient_add` sets first). -/
theorem rs_loop2 (F : Frame cfg n z) {st st' : Array UInt16} {m : Nat} {Q P : Nat → Nat}
    {R : Nat → UInt16} (L : Layout st n z m Q P R) (j k : Nat)
    (hc : ∀ o, cell st' n z o &&& 2 = cell st n z o &&& 2)
    (ho : ∀ o, o < n → o ≠ j → cell st' n z o &&& 1 = cell st n z o &&& 1)
    (hjn : j < n) (hkm : k ≤ m) (hlo : ∀ i, i < k → Q i < j)
    (hhi : ∀ i, k ≤ i → i < m → j ≤ Q i) (hj : cell st' n z j &&& 1 ≠ 0) :
    ∀ (d x fuel : Nat), k - x ≤ d → x < k → (∀ i, x < i → i < k → P i = P (i - 1) + 1) →
      n + 2 + d ≤ fuel →
      quotient_run_start_view.loop2 st' (qfSlots cfg - 1) (slotU n z j) (slotU n z (Q x))
        (slotU n z (P x)) fuel = some (slotU n z j, slotU n z (P (k - 1) + 1)) := by
  intro d
  induction d with
  | zero => intro x fuel h1 h2; omega
  | succ d ih =>
    intro x fuel hd hx hcontig hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hn0 := F.two_le
    have hmn := L.m_lt (by omega)
    have hqx := hlo x hx
    have hne : (slotU n z (Q x) != slotU n z j) = true := by
      apply bne_iff_ne.mpr
      intro h
      have := slot_inj F _ _ (by omega) hjn h
      omega
    obtain ⟨x', hx1, hx2, hsame, hdiff⟩ := next_break Q x (k - x - 1) k (by omega)
    have hsame' : ∀ i, x ≤ i → i < x' → Q i = Q x := by
      intro i h1 h2
      by_cases h0 : i = x
      · rw [h0]
      · exact hsame i (by omega) h2
    have hP : ∀ t, x + t < k → P (x + t) = P x + t := fun t ht =>
      contig_add P x (k - 1) (fun i h1 h2 => hcontig i h1 (by omega)) t (by omega)
    have hPe : P x + 1 + (x' - x - 1) = P (x' - 1) + 1 := by
      have := hP (x' - 1 - x) (by omega)
      rw [show x + (x' - 1 - x) = x' - 1 by omega] at this; omega
    have hbelow : ∀ i, i < x' → i < m → Q i ≤ Q x := by
      intro i h1 h2
      by_cases hix : i ≤ x
      · exact L.q_le i x hix (by omega)
      · rw [hsame i (by omega) h1]; exact Nat.le_refl _
    have h3 : quotient_run_start_view.loop3 st' (qfSlots cfg - 1) (slotU n z (P x + 1)) f =
        some (slotU n z (P x + 1 + (x' - x - 1))) := by
      apply rs_loop3 F st' (x' - x - 1) (P x + 1) f
      · intro t ht
        rw [hc, show P x + 1 + t = P x + (1 + t) by omega, ← hP (1 + t) (by omega)]
        apply (L.cont (x + (1 + t)) (by omega)).mpr
        refine ⟨by omega, ?_⟩
        rw [hsame' (x + (1 + t)) (by omega) (by omega),
          hsame' (x + (1 + t) - 1) (by omega) (by omega)]
      · rw [hc, hPe]
        by_cases hx' : x' < k
        · have e : P (x' - 1) + 1 = P x' := by have := hcontig x' hx1 hx'; omega
          rw [e]
          apply Classical.byContradiction
          intro hne2
          have h := ((L.cont x' (by omega)).mp hne2).2
          have := hsame' (x' - 1) (by omega) (by omega)
          exact hdiff hx' (by omega)
        · have hk : x' = k := by omega
          subst hk
          exact L.after_clear (x' - 1) (by omega) (fun h => by
            have a := hlo (x' - 1) (by omega)
            have b := hhi (x' - 1 + 1) (by omega) h
            omega)
      · omega
    by_cases hx' : x' < k
    · have hq1 := hlo x' hx'
      have hq' : Q x < Q x' := by
        have := L.q_le x x' (by omega) (by omega); have := hdiff hx'; omega
      have h4 : quotient_run_start_view.loop4 st' (qfSlots cfg - 1) (slotU n z (Q x + 1)) f =
          some (slotU n z (Q x + 1 + (Q x' - Q x - 1))) := by
        apply rs_loop4 F st' _ _ f
        · intro t ht
          rw [ho _ (by omega) (by omega)]
          apply Classical.byContradiction
          intro hne2
          obtain ⟨i, hi, hqi⟩ := (L.occ _ (by omega)).mp hne2
          by_cases hix : i < x'
          · have := hbelow i hix hi; omega
          · have := L.q_le x' i (by omega) hi; omega
        · rw [show Q x + 1 + (Q x' - Q x - 1) = Q x' by omega, ho _ (by omega) (by omega)]
          exact (L.occ _ (by omega)).mpr ⟨x', by omega, rfl⟩
        · omega
      rw [quotient_run_start_view.loop2, if_pos hne]
      simp only [slot_next F, h3, h4, Option.bind_eq_bind, Option.bind_some]
      rw [show Q x + 1 + (Q x' - Q x - 1) = Q x' by omega, hPe,
        show P (x' - 1) + 1 = P x' by have := hcontig x' hx1 hx'; omega]
      exact ih x' f (by omega) hx' (fun i h1 h2 => hcontig i (by omega) h2) (by omega)
    · have hk : x' = k := by omega
      have h4 : quotient_run_start_view.loop4 st' (qfSlots cfg - 1) (slotU n z (Q x + 1)) f =
          some (slotU n z (Q x + 1 + (j - Q x - 1))) := by
        apply rs_loop4 F st' _ _ f
        · intro t ht
          rw [ho _ (by omega) (by omega)]
          apply Classical.byContradiction
          intro hne2
          obtain ⟨i, hi, hqi⟩ := (L.occ _ (by omega)).mp hne2
          by_cases hix : i < x'
          · have := hbelow i hix hi; omega
          · have := hhi i (by omega) hi; omega
        · rw [show Q x + 1 + (j - Q x - 1) = j by omega]
          exact hj
        · omega
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [quotient_run_start_view.loop2, if_pos hne]
      simp only [slot_next F, h3, h4, Option.bind_eq_bind, Option.bind_some]
      rw [show Q x + 1 + (j - Q x - 1) = j by omega, hPe, hk, quotient_run_start_view.loop2,
        if_neg (by rw [bne_self_eq_false]; exact Bool.false_ne_true)]
      rfl

/-- The scan of a run for the first remainder at least `r`: it stops at
that fingerprint, or one past the run when every remainder is smaller. -/
theorem find_spec (F : Frame cfg n z) {st : Array UInt16} {m : Nat} {Q P : Nat → Nat}
    {R : Nat → UInt16} (L : Layout st n z m Q P R) (r : UInt16) (a e : Nat) (he : e < m)
    (hrun : ∀ i, a ≤ i → i ≤ e → Q i = Q a) (hend : e + 1 < m → Q (e + 1) ≠ Q e) :
    ∀ (d i fuel : Nat), e - i < d → a ≤ i → i ≤ e → d + 2 ≤ fuel →
      (∀ t, a ≤ t → t < i → R t < r) →
      ∃ o, quotient_find_view.loop1 st (qfSlots cfg - 1) r (slotU n z (P i)) true fuel =
          some (slotU n z o, false) ∧
        ((∃ i', i ≤ i' ∧ i' ≤ e ∧ o = P i' ∧ r ≤ R i' ∧ ∀ t, a ≤ t → t < i' → R t < r) ∨
          (o = P e + 1 ∧ ∀ t, a ≤ t → t ≤ e → R t < r)) := by
  intro d
  induction d with
  | zero => intro i fuel h; omega
  | succ d ih =>
    intro i fuel hd hai hie hf hbelow
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    by_cases hr : r ≤ R i
    · refine ⟨P i, ?_, Or.inl ⟨i, Nat.le_refl _, hie, rfl, hr, hbelow⟩⟩
      have hc : decide (st.getD (slotU n z (P i)).toNat 0 >>> 3 ≥ r) = true := by
        rw [cell_slot F, L.rem i (by omega)]; exact decide_eq_true hr
      rw [quotient_find_view.loop1]
      simp only [↓reduceIte, hc, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [quotient_find_view.loop1]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    · have hc : decide (st.getD (slotU n z (P i)).toNat 0 >>> 3 ≥ r) = false := by
        rw [cell_slot F, L.rem i (by omega)]; exact decide_eq_false hr
      have hlt : R i < r := UInt16.not_le.mp hr
      by_cases hlast : i = e
      · subst hlast
        have hb : (st.getD (slotU n z (P i + 1)).toNat 0 &&& QF_CONTINUATION != 0) = false := by
          rw [cell_slot F]
          have := L.after_clear i he hend
          show (cell st n z (P i + 1) &&& 2 != 0) = false
          rw [this]; rfl
        refine ⟨P i + 1, ?_, Or.inr ⟨rfl, fun t h1 h2 => ?_⟩⟩
        · rw [quotient_find_view.loop1]
          simp only [↓reduceIte, hc, Bool.false_eq_true, slot_next F, hb, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some]
          rw [quotient_find_view.loop1]
          simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def]
        · by_cases hti : t = i
          · rw [hti]; exact hlt
          · exact hbelow t h1 (by omega)
      · have hq : Q (i + 1) = Q i := by
          rw [hrun (i + 1) (by omega) (by omega), hrun i hai hie]
        have hp : P (i + 1) = P i + 1 :=
          L.pstep_hi i (by omega) (by rw [hq]; exact L.q_le_p i (by omega))
        have hb : (st.getD (slotU n z (P i + 1)).toNat 0 &&& QF_CONTINUATION != 0) = true := by
          rw [cell_slot F, ← hp]
          exact bne_iff_ne.mpr ((L.cont (i + 1) (by omega)).mpr ⟨by omega, hq⟩)
        obtain ⟨o, ho, hres⟩ := ih (i + 1) (f + 1) (by omega) (by omega) (by omega) (by omega)
          (fun t h1 h2 => by
            by_cases hti : t = i
            · rw [hti]; exact hlt
            · exact hbelow t h1 (by omega))
        refine ⟨o, ?_, ?_⟩
        · rw [quotient_find_view.loop1]
          simp only [↓reduceIte, hc, Bool.false_eq_true, slot_next F, hb, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some]
          rw [← hp]; exact ho
        · rcases hres with ⟨i', h1, h2, h3, h4, h5⟩ | h
          · exact Or.inl ⟨i', by omega, h2, h3, h4, h5⟩
          · exact Or.inr h

end Loops

/-! ## Lookup -/

section Lookup

variable {cfg : Quotient} {n z : Nat} {st : Array UInt16} {m : Nat} {Q P : Nat → Nat}
  {R : Nat → UInt16}

/-- Remainders are sorted within a run. -/
theorem Layout.r_add (L : Layout st n z m Q P R) : ∀ d i, i + d < m → Q (i + d) = Q i →
    R i ≤ R (i + d) := by
  intro d
  induction d with
  | zero => intro i _ _; exact UInt16.le_refl _
  | succ d ih =>
    intro i h hq
    have h1 := L.q_add d i (by omega)
    have h2 := L.qmono (i + d) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega] at hq ⊢
    exact UInt16.le_trans (ih i (by omega) (by omega)) (L.rmono (i + d) (by omega) (by omega))

/-- The run of an occupied offset `j`: the indices `k ≤ i ≤ e` are exactly
the fingerprints with quotient offset `j`, the ones before `k` have smaller
quotients, and the cluster holding the run starts at `c`. -/
theorem Layout.run_of (L : Layout st n z m Q P R) (j : Nat) (hocc : ∃ i, i < m ∧ Q i = j) :
    ∃ k e, k ≤ e ∧ e < m ∧ (∀ i, i < k → Q i < j) ∧ (∀ i, k ≤ i → i ≤ e → Q i = j) ∧
      (∀ i, e < i → i < m → j < Q i) := by
  obtain ⟨a, ha, hqa⟩ := hocc
  obtain ⟨k, hk, hlo, hhi⟩ := L.split j
  obtain ⟨k2, hk2, hlo2, hhi2⟩ := L.split (j + 1)
  have hka : k ≤ a := by
    apply Classical.byContradiction; intro h; have := hlo a (by omega); omega
  have hak2 : a < k2 := by
    apply Classical.byContradiction; intro h; have := hhi2 a (by omega) ha; omega
  refine ⟨k, k2 - 1, by omega, by omega, hlo, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · have := hhi i h1 (by omega); have := hlo2 i (by omega); omega
  · have := hhi2 i (by omega) h2; omega

/-- `quotient_run_start_view` on an occupied offset returns the slot of the
first fingerprint of its run. -/
theorem run_start_spec (F : Frame cfg n z) (L : Layout st n z m Q P R) (j k : Nat) (hk : k < m)
    (hlo : ∀ i, i < k → Q i < j) (hqk : Q k = j) (hhi : ∀ i, k ≤ i → i < m → j ≤ Q i)
    (fuel : Nat) (hf : 2 * n + 2 ≤ fuel) :
    quotient_run_start_view st (qfSlots cfg - 1) (slotU n z j) fuel = some (slotU n z (P k)) := by
  have hn0 := F.two_le
  have hmn := L.m_lt (by omega)
  have hjn : j < n := by have := L.q_le_p k hk; have := L.plt k hk; omega
  obtain ⟨c, hck, hpc, hrest⟩ := L.cluster_start k hk
  have hcontig : ∀ t, c + t ≤ k → P (c + t) = P c + t :=
    contig_add P c k (fun i h1 h2 => (hrest i h1 h2).1)
  have hqc : Q c ≤ j := by have := L.q_le c k hck hk; omega
  have hpk : P k = P c + (k - c) := by
    have := hcontig (k - c) (by omega); rwa [show c + (k - c) = k by omega] at this
  have hjpk := L.q_le_p k hk
  have h1 : quotient_run_start_view.loop1 st (qfSlots cfg - 1) (slotU n z j) fuel =
      some (slotU n z (P c)) := by
    have := rs_loop1 F st (j - P c) (P c) fuel
      (fun t ht => by
        rw [show P c + t + 1 = P c + (t + 1) by omega, ← hcontig (t + 1) (by omega)]
        exact (L.shifted _ (by omega)).mpr (hrest _ (by omega) (by omega)).2)
      (by
        apply Classical.byContradiction; intro hne
        exact (L.shifted c (by omega)).mp hne hpc)
      (by omega)
    rwa [show P c + (j - P c) = j by omega] at this
  unfold quotient_run_start_view
  simp only [h1, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  by_cases hc : c = k
  · subst hc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [hpc, hqk, quotient_run_start_view.loop2,
      if_neg (by rw [bne_self_eq_false]; exact Bool.false_ne_true)]
    rfl
  · have h2 := rs_loop2 F L j k (fun _ => rfl) (fun _ _ _ => rfl) hjn (by omega) hlo hhi
      ((L.occ j hjn).mpr ⟨k, hk, hqk⟩) (k - c) c fuel (Nat.le_refl _) (by omega)
      (fun i h1 h2 => (hrest i h1 (by omega)).1) (by omega)
    rw [← hpc] at h2
    rw [h2]
    have := (hrest k (by omega) (Nat.le_refl _)).1
    rw [← this]
    rfl

/-- What a lookup computes on an occupied offset `j`: the run's first slot,
the scan's stopping slot, and a final test that is true exactly when some
fingerprint has quotient offset `j` and remainder `r`. -/
theorem lookup_layout (F : Frame cfg n z) (L : Layout st n z m Q P R) (j : Nat) (r : UInt16)
    (hocc : ∃ i, i < m ∧ Q i = j) (fuel : Nat) (hf : 2 * n + 2 ≤ fuel) :
    ∃ start s, quotient_run_start_view st (qfSlots cfg - 1) (slotU n z j) fuel = some start ∧
      quotient_find_view st (qfSlots cfg - 1) start r fuel = some s ∧
      (((st.getD s.toNat 0 >>> 3) == r) &&
        ((s == start) || ((st.getD s.toNat 0 &&& QF_CONTINUATION) != 0))) =
        decide (∃ i, i < m ∧ Q i = j ∧ R i = r) := by
  have hn0 := F.two_le
  have hmn := L.m_lt (by omega)
  obtain ⟨k, e, hke, hem, hlo, hrun, hhi⟩ := L.run_of j hocc
  have hqk := hrun k (Nat.le_refl _) hke
  have hstart := run_start_spec F L j k (by omega) hlo hqk
    (fun i h1 h2 => by
      by_cases hie : i ≤ e
      · have := hrun i h1 hie; omega
      · have := hhi i (by omega) h2; omega) fuel hf
  obtain ⟨o, hfind, hres⟩ := find_spec F L r k e hem
    (fun i h1 h2 => by rw [hrun i h1 h2, hqk])
    (fun h => by have := hhi (e + 1) (by omega) h; have := hrun e hke (Nat.le_refl _); omega)
    (e - k + 1) k fuel (by omega) (Nat.le_refl _) hke (by omega) (fun t h1 h2 => by omega)
  refine ⟨_, slotU n z o, hstart, ?_, ?_⟩
  · unfold quotient_find_view
    simp only [hfind, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  · rw [cell_slot F]
    rcases hres with ⟨i', h1, h2, h3, h4, h5⟩ | ⟨h3, h5⟩
    · subst h3
      have hsec : ((slotU n z (P i') == slotU n z (P k)) ||
          ((cell st n z (P i') &&& QF_CONTINUATION) != 0)) = true := by
        by_cases hik : i' = k
        · rw [hik, beq_self_eq_true, Bool.true_or]
        · have : cell st n z (P i') &&& 2 ≠ 0 :=
            (L.cont i' (by omega)).mpr ⟨by omega, by
              rw [hrun i' h1 h2, hrun (i' - 1) (by omega) (by omega)]⟩
          rw [Bool.or_eq_true]; exact Or.inr (bne_iff_ne.mpr this)
      rw [hsec, Bool.and_true, L.rem i' (by omega)]
      by_cases hri : R i' = r
      · rw [hri, beq_self_eq_true]
        exact (decide_eq_true ⟨i', by omega, hrun i' h1 h2, hri⟩).symm
      · rw [beq_eq_false_iff_ne.mpr hri]
        refine (decide_eq_false ?_).symm
        rintro ⟨i, hi, hqi, hir⟩
        have hik : k ≤ i := by
          apply Classical.byContradiction; intro h; have := hlo i (by omega); omega
        have hie : i ≤ e := by
          apply Classical.byContradiction; intro h; have := hhi i (by omega) hi; omega
        by_cases hlt : i < i'
        · have := h5 i hik hlt
          rw [hir] at this
          exact UInt16.lt_irrefl _ this
        · have hle := L.r_add (i - i') i' (by omega)
            (by rw [show i' + (i - i') = i by omega, hqi, hrun i' h1 h2])
          rw [show i' + (i - i') = i by omega, hir] at hle
          exact hri (UInt16.le_antisymm hle h4)
    · subst h3
      have hpk := L.q_le_p k (by omega)
      have hqk1 := L.qpos k (by omega)
      have hple := L.p_le k e hke hem
      have hpn := L.plt e hem
      have hne : (slotU n z (P e + 1) == slotU n z (P k)) = false :=
        beq_eq_false_iff_ne.mpr
          (fun h => slot_ne F (P k) (P e + 1) (by omega) (by omega) (by omega) h.symm)
      have hcl : ((cell st n z (P e + 1) &&& QF_CONTINUATION) != 0) = false := by
        have := L.after_clear e hem (fun h => by
          have := hhi (e + 1) (by omega) h; have := hrun e hke (Nat.le_refl _); omega)
        show (cell st n z (P e + 1) &&& 2 != 0) = false
        rw [this]; rfl
      rw [hne, hcl, Bool.or_false, Bool.and_false]
      refine (decide_eq_false ?_).symm
      rintro ⟨i, hi, hqi, hir⟩
      have hik : k ≤ i := by
        apply Classical.byContradiction; intro h; have := hlo i (by omega); omega
      have hie : i ≤ e := by
        apply Classical.byContradiction; intro h; have := hhi i (by omega) hi; omega
      have := h5 i hik hie
      rw [hir] at this
      exact UInt16.lt_irrefl _ this

/-- The multiplicity of `(q, r)` is positive exactly when some fingerprint
has the offset of `q` as its quotient offset and `r` as its remainder. -/
theorem mult_pos (F : Frame cfg n z) (L : Layout st n z m Q P R) (q : UInt32) (r : UInt16)
    (j : Nat) (hj : j < n) (hq : (z + j) % n = q.toNat) :
    0 < mult n z m Q R q r ↔ ∃ i, i < m ∧ Q i = j ∧ R i = r := by
  unfold mult
  rw [cntP_pos]
  constructor
  · rintro ⟨i, hi, hp⟩
    obtain ⟨h1, h2⟩ := of_decide_eq_true hp
    refine ⟨i, hi, ?_, h2⟩
    apply slot_inj F _ _ (by have := L.q_le_p i hi; have := L.plt i hi; omega) hj
    apply UInt32.toNat_inj.mp
    rw [slot_toNat F, slot_toNat F, h1, hq]
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨i, hi, decide_eq_true ⟨by rw [h1, hq], h2⟩⟩

private theorem bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

/-- **Lookup is exact on the represented multiset.** On a state satisfying
the invariant, `quotient_contains` answers `true` exactly when the key's
fingerprint is stored. Fuel `2 * slots + 2` suffices. -/
theorem quotient_contains_correct (storage : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    quotient_contains storage cfg hash fuel =
      some (.Ok (decide (0 < M (qfQuot cfg hash) (qfRem cfg hash)))) := by
  obtain ⟨-, ⟨z, hz, hz0⟩, hall⟩ := hrep
  obtain ⟨Q, P, R, L, hM⟩ := hall z hz hz0
  have F : Frame cfg (qfSlots cfg).toNat z := ⟨hv, rfl, hz⟩
  obtain ⟨j, hj, hjq, hjn⟩ := slot_of F (qfQuot cfg hash) (qfQuot_lt cfg hash hv)
  have hcellj : cell storage (qfSlots cfg).toNat z j =
      storage.getD (qfQuot cfg hash).toNat 0 := by unfold cell; rw [hjn]
  have hiff := mult_pos F L (qfQuot cfg hash) (qfRem cfg hash) j hj hjn
  rw [hM]
  by_cases hocc : storage.getD (qfQuot cfg hash).toNat 0 &&& 1 = 0
  · rw [quotient_contains_unoccupied storage cfg hash fuel hv had hocc]
    have : ¬ (0 < mult (qfSlots cfg).toNat z total Q R (qfQuot cfg hash) (qfRem cfg hash)) := by
      rw [hiff]
      rintro ⟨i, hi, hqi, -⟩
      have := (L.occ j hj).mpr ⟨i, hi, hqi⟩
      rw [hcellj] at this
      exact this hocc
    rw [decide_eq_false this]
  · have hex : ∃ i, i < total ∧ Q i = j := by
      apply (L.occ j hj).mp; rw [hcellj]; exact hocc
    obtain ⟨start, s, hrs, hfv, hbool⟩ := lookup_layout F L j (qfRem cfg hash) hex fuel hf
    rw [hjq] at hrs
    have hg : ¬ (decide (storage.size.toUInt32 < qfSlots cfg + 2) = true) := by
      rw [decide_eq_true_eq]; exact had
    have hc : ¬ ((storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&&
        QF_OCCUPIED == 0) = true) := by
      rw [beq_iff_eq]; exact hocc
    have hrs' : quotient_run_start_view storage (qfSlots cfg - 1)
        (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))) fuel = some start := hrs
    have hfv' : quotient_find_view storage (qfSlots cfg - 1) start
        (qfRemOf cfg (qfMix (hash ^^^ cfg.seed))) fuel = some s := hfv
    unfold quotient_contains
    dsimp only
    rw [quotient_valid_true cfg fuel hv, bind_some', if_neg (by decide : ¬ ((!true) = true)),
      quotient_cells_eq, bind_some', if_neg hg, quotient_slots_eq, bind_some', quotient_mix64_eq,
      bind_some', quotient_of_eq, bind_some', remainder_of_eq, bind_some', if_neg hc, hrs',
      bind_some', hfv', bind_some']
    have hd : decide (0 < mult (qfSlots cfg).toNat z total Q R (qfQuot cfg hash)
        (qfRem cfg hash)) = decide (∃ i, i < total ∧ Q i = j ∧ R i = qfRem cfg hash) :=
      decide_eq_decide.mpr hiff
    rw [hd, ← hbool]
    rfl

/-- The count cells hold the size of the represented multiset. -/
theorem quotient_count_rep (storage : Array UInt16) (cfg : Quotient) (fuel total : Nat)
    (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hrep : QfRep storage cfg total M) :
    ∃ c, quotient_count storage cfg fuel = some (.Ok c) ∧ c.toNat = total :=
  ⟨_, quotient_count_ok storage cfg fuel hv had, hrep.1⟩

end Lookup

end Oak.Stdlib.ProbabilisticFilters.QuotientInvariant
