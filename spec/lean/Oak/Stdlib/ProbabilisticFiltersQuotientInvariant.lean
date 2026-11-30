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

## Insert preserves the invariant and adds the fingerprint

`quotient_add_correct`: for a valid configuration, adequate storage,
`QfRep storage cfg total M`, a stored count below `slots - 1` (the call is
not `.Full`) and fuel at least `2 * slots + 2`, `quotient_add` returns
`.Ok true` and the new storage is adequate and satisfies
`QfRep _ cfg (total + 1) M'`, where `M'` is `M` plus one copy of
`(qfQuot cfg hash, qfRem cfg hash)`. The failure cases are the frames of
`ProbabilisticFiltersQuotientLaws.lean` (`quotient_add_invalid`,
`quotient_add_short`, `quotient_add_full`: storage unchanged), so every
outcome of `quotient_add` on a state satisfying the invariant is covered.
Consequences, over the extraction, for every input:

* `quotient_add_then_contains` (no false negatives): after a successful
  `quotient_add`, `quotient_contains` of the same key answers `true`;
* `quotient_add_preserves_contains` (persistence): a key found before a
  successful `quotient_add` of any key is found after it.

* `quotient_add_ok`: the statement of `quotient_add_correct` with the
  outcome as the hypothesis (any call that answers `.Ok true` on a state
  satisfying the invariant returns a state satisfying it);
* `qfAddAll_contains`: after any list of successful additions (`qfAddAll`,
  the hand-written driver of the laws file) from a state satisfying the
  invariant, the invariant holds, every added key is found, and every key
  found at the start is still found. With `quotient_reset_rep` this is
  "every key added since a reset is found", whatever the order.

The proof: `add_code` reads the slow path of `quotient_add` as
straight-line code over what `quotient_run_start`, `quotient_find` and
`quotient_shift_in` return (the mutating helpers equal their read-only
twins, `run_start_eq`, `find_eq`); `run_start_norun` covers the call made
after the canonical slot of a quotient with no run has been marked
occupied; `shift_in_loop` and `add_shift` state `quotient_shift_in` cell by
cell; `layout_insert` shows the resulting cells are the layout with the
fingerprint inserted at its sorted index (`ins`, `insP`); `add_frame` puts
these together in one frame whose empty slot the insertion does not reach
(`AddOk`), for the empty-slot path and the three slow-path cases (a
quotient with no run yet, before the head of its run, after it).
`pick_frame` finds such a frame (a state with room has a second empty slot,
`Layout.second_free`), and `quotient_add_correct` then re-derives the
layout in every frame whose slot is still empty.

## Not proved here

* `quotient_remove` and `quotient_shift_out`: that a removal preserves
  `QfRep` and removes exactly one copy of the fingerprint, and that it
  answers `.NotPresent` exactly when the fingerprint is absent. The lookup
  half of `quotient_remove` is the code `run_start_spec` and `find_spec`
  already cover; the open part is a cell-by-cell statement of
  `quotient_shift_out` (with its run-owner scan) and the layout with one
  index deleted, the mirror image of `shift_in_loop` and `layout_insert`.
* That `M` is determined by the storage (two `QfRep` facts about one
  storage have the same multiset), and that a layout from one empty slot
  gives the layout from every other: both are in
  `ProbabilisticFiltersQuotientReframe.lean` (`qfRep_unique`,
  `layout_reframe_mult`, `qfRep_of_frame`).
* The canonical-layout claim as an equation between storages (two
  histories with the same multiset leave identical slots), and
  `quotient_sized` and the false-positive rate.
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

/-! ## The mutating twins and `quotient_shift_in` -/

section Mutators

variable {cfg : Quotient} {n z : Nat}

theorem rs_loop1_eq : ∀ (fuel : Nat) (t : Array UInt16) (mk b : UInt32),
    quotient_run_start.loop1 t mk b fuel = quotient_run_start_view.loop1 t mk b fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro t mk b
    simp only [quotient_run_start.loop1, quotient_run_start_view.loop1, ih]

theorem rs_loop3_eq : ∀ (fuel : Nat) (t : Array UInt16) (mk b : UInt32),
    quotient_run_start.loop3 t mk b fuel = quotient_run_start_view.loop3 t mk b fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro t mk b
    simp only [quotient_run_start.loop3, quotient_run_start_view.loop3, ih]

theorem rs_loop4_eq : ∀ (fuel : Nat) (t : Array UInt16) (mk b : UInt32),
    quotient_run_start.loop4 t mk b fuel = quotient_run_start_view.loop4 t mk b fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro t mk b
    simp only [quotient_run_start.loop4, quotient_run_start_view.loop4, ih]

theorem rs_loop2_eq : ∀ (fuel : Nat) (t : Array UInt16) (mk q b s : UInt32),
    quotient_run_start.loop2 t mk q b s fuel = quotient_run_start_view.loop2 t mk q b s fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro t mk q b s
    simp only [quotient_run_start.loop2, quotient_run_start_view.loop2, ih, rs_loop3_eq,
      rs_loop4_eq]

/-- `quotient_run_start` is `quotient_run_start_view` and leaves the table. -/
theorem run_start_eq (t : Array UInt16) (mk q : UInt32) (fuel : Nat) (s : UInt32)
    (h : quotient_run_start_view t mk q fuel = some s) :
    quotient_run_start t mk q fuel = some (s, t) := by
  unfold quotient_run_start_view at h
  dsimp only at h
  unfold quotient_run_start
  simp only [rs_loop1_eq, rs_loop2_eq]
  cases h1 : quotient_run_start_view.loop1 t mk q fuel with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some b =>
    rw [h1] at h
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h ⊢
    cases h2 : quotient_run_start_view.loop2 t mk q b b fuel with
    | none => rw [h2] at h; exact absurd h (by simp)
    | some p =>
      rw [h2] at h
      simp only [Option.bind_some, Option.some.injEq] at h ⊢
      rw [h]

theorem find_loop_eq : ∀ (fuel : Nat) (t : Array UInt16) (mk : UInt32) (r : UInt16) (s : UInt32)
    (sc : Bool),
    quotient_find.loop1 t mk r s sc fuel = quotient_find_view.loop1 t mk r s sc fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro t mk r s sc
    simp only [quotient_find.loop1, quotient_find_view.loop1, ih]

/-- `quotient_find` is `quotient_find_view` and leaves the table. -/
theorem find_eq (t : Array UInt16) (mk start : UInt32) (r : UInt16) (fuel : Nat) (s : UInt32)
    (h : quotient_find_view t mk start r fuel = some s) :
    quotient_find t mk start r fuel = some (s, t) := by
  unfold quotient_find_view at h
  dsimp only at h
  unfold quotient_find
  simp only [find_loop_eq]
  cases h1 : quotient_find_view.loop1 t mk r start true fuel with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some p =>
    rw [h1] at h
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h ⊢
    rw [h]

theorem cell_set_eq (F : Frame cfg n z) (st : Array UInt16) (o : Nat) (v : UInt16)
    (h : n ≤ st.size) : cell (st.setIfInBounds (slotU n z o).toNat v) n z o = v := by
  have hlt : (z + o) % n < n := Nat.mod_lt _ (by have := F.two_le; omega)
  unfold cell
  rw [slot_toNat F]
  simp [Array.getD_eq_getD_getElem?, (by omega : (z + o) % n < st.size)]

theorem cell_set_ne (F : Frame cfg n z) (st : Array UInt16) (o o' : Nat) (v : UInt16)
    (ho : o < n) (ho' : o' < n) (hne : o ≠ o') :
    cell (st.setIfInBounds (slotU n z o).toNat v) n z o' = cell st n z o' := by
  have hidx : (z + o) % n ≠ (z + o') % n := by
    intro h
    exact hne (slot_inj F o o' ho ho' (by unfold slotU; rw [h]))
  unfold cell
  rw [slot_toNat F]
  simp [Array.getD_eq_getD_getElem?, hidx]

theorem tail_set (F : Frame cfg n z) (st : Array UInt16) (o : Nat) (v : UInt16) (i : Nat)
    (hi : n ≤ i) : (st.setIfInBounds (slotU n z o).toNat v).getD i 0 = st.getD i 0 := by
  have hlt : (z + o) % n < n := Nat.mod_lt _ (by have := F.two_le; omega)
  have hne : (z + o) % n ≠ i := by omega
  rw [slot_toNat F]
  simp [Array.getD_eq_getD_getElem?, hne]

/-- A moved entry: `is_shifted` set, `is_occupied` left behind. -/
def sh (v : UInt16) : UInt16 := (v ||| 4) &&& 65534

private theorem sh_occ (v c : UInt16) (h : (v ||| 4) &&& 1 ≠ 0) :
    c ||| 1 = c ||| (v &&& 1) ∧ (v ||| 4) ^^^ 1 = (v ||| 4) &&& 65534 := by
  refine ⟨?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

private theorem sh_free (v c : UInt16) (h : (v ||| 4) &&& 1 = 0) :
    c = c ||| (v &&& 1) ∧ v ||| 4 = (v ||| 4) &&& 65534 := by
  refine ⟨?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

private theorem meta_zero_occ (v c : UInt16) (h : v &&& 7 = 0) : c ||| (v &&& 1) = c := by
  bv_decide (config := { timeout := 120 })

/-- `quotient_shift_in`'s loop from offset `o` with `d` non-empty slots
before the first empty one: the carried entry lands at `o`, each entry
moves one slot right as `sh`, `is_occupied` stays with its slot, and
nothing else changes. -/
theorem shift_in_loop (F : Frame cfg n z) : ∀ (d : Nat) (st : Array UInt16) (o : Nat)
    (curr : UInt16) (fuel : Nat),
    (∀ t, t < d → cell st n z (o + t) &&& 7 ≠ 0) → cell st n z (o + d) &&& 7 = 0 →
    o + d < n → n ≤ st.size → d + 2 ≤ fuel →
    ∃ st' s' c', quotient_shift_in.loop1 st (qfSlots cfg - 1) (slotU n z o) curr true fuel =
        some (st', s', c', false) ∧
      st'.size = st.size ∧
      cell st' n z o = curr ||| (cell st n z o &&& 1) ∧
      (∀ t, 1 ≤ t → t ≤ d →
        cell st' n z (o + t) = sh (cell st n z (o + t - 1)) ||| (cell st n z (o + t) &&& 1)) ∧
      (∀ o', o' < n → (o' < o ∨ o + d < o') → cell st' n z o' = cell st n z o') ∧
      (∀ i, n ≤ i → st'.getD i 0 = st.getD i 0) := by
  intro d
  induction d with
  | zero =>
    intro st o curr fuel _ h0 hon hsz hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    have hgo : (cell st n z o &&& 7 != 0) = false := by
      rw [show cell st n z o &&& 7 = 0 from h0]; rfl
    refine ⟨st.setIfInBounds (slotU n z o).toNat curr, slotU n z (o + 1), cell st n z o,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [quotient_shift_in.loop1]
      simp only [↓reduceIte, cell_slot F, QF_META, hgo, Bool.false_eq_true, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, slot_next F]
      rw [quotient_shift_in.loop1]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    · rw [Array.size_setIfInBounds]
    · rw [cell_set_eq F st o curr hsz]; exact (meta_zero_occ _ _ h0).symm
    · intro t h1 h2; omega
    · intro o' ho' hne
      exact cell_set_ne F st o o' curr (by omega) ho' (by omega)
    · intro i hi; exact tail_set F st o curr i hi
  | succ d ih =>
    intro st o curr fuel hset h0 hon hsz hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hv := hset 0 (by omega)
    have hgo : (cell st n z o &&& 7 != 0) = true := bne_iff_ne.mpr hv
    have key : ∃ st1, st1 = st.setIfInBounds (slotU n z o).toNat (curr ||| (cell st n z o &&& 1)) ∧
        quotient_shift_in.loop1 st (qfSlots cfg - 1) (slotU n z o) curr true (f + 1) =
          quotient_shift_in.loop1 st1 (qfSlots cfg - 1) (slotU n z (o + 1))
            (sh (cell st n z o)) true f := by
      refine ⟨_, rfl, ?_⟩
      rw [quotient_shift_in.loop1]
      by_cases hoc : (cell st n z o ||| 4) &&& 1 = 0
      · have hb : ((cell st n z o ||| 4) &&& 1 != 0) = false := by rw [hoc]; rfl
        obtain ⟨e1, e2⟩ := sh_free (cell st n z o) curr hoc
        simp only [↓reduceIte, cell_slot F, QF_META, QF_SHIFTED, QF_OCCUPIED, hgo, hb,
          Bool.false_eq_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some, slot_next F]
        rw [← e1, sh, ← e2]
      · have hb : ((cell st n z o ||| 4) &&& 1 != 0) = true := bne_iff_ne.mpr hoc
        obtain ⟨e1, e2⟩ := sh_occ (cell st n z o) curr hoc
        simp only [↓reduceIte, cell_slot F, QF_META, QF_SHIFTED, QF_OCCUPIED, hgo, hb,
          Option.pure_def, Option.bind_eq_bind, Option.bind_some, slot_next F]
        rw [← e1, sh, ← e2]
    obtain ⟨st1, hst1, hstep⟩ := key
    have hc1 : ∀ o', o' < n → o' ≠ o → cell st1 n z o' = cell st n z o' := fun o' h1 h2 => by
      rw [hst1]; exact cell_set_ne F st o o' _ (by omega) h1 (by omega)
    have hsz1 : st1.size = st.size := by rw [hst1, Array.size_setIfInBounds]
    obtain ⟨st', s', c', hrun, hsz', hat, hmid, hout, htail⟩ :=
      ih st1 (o + 1) (sh (cell st n z o)) f
        (fun t ht => by
          rw [hc1 _ (by omega) (by omega), show o + 1 + t = o + (t + 1) by omega]
          exact hset (t + 1) (by omega))
        (by rw [hc1 _ (by omega) (by omega), show o + 1 + d = o + (d + 1) by omega]; exact h0)
        (by omega) (by omega) (by omega)
    refine ⟨st', s', c', by rw [hstep, hrun], by omega, ?_, ?_, ?_, ?_⟩
    · rw [hout o (by omega) (Or.inl (by omega)), hst1]
      exact cell_set_eq F st o _ hsz
    · intro t h1 h2
      by_cases ht : t = 1
      · subst ht
        rw [hat, hc1 _ (by omega) (by omega)]
        rfl
      · have := hmid (t - 1) (by omega) (by omega)
        rw [show o + 1 + (t - 1) = o + t by omega, hc1 _ (by omega) (by omega),
          show o + t - 1 = o + 1 + (t - 1) - 1 by omega] at *
        rw [this, hc1 _ (by omega) (by omega)]
    · intro o' ho' hne
      rw [hout o' ho' (by omega)]
      exact hc1 o' ho' (by omega)
    · intro i hi
      rw [htail i hi, hst1]
      exact tail_set F st o _ i hi

end Mutators

/-! ## Inserting a fingerprint into a layout -/

section Insert

variable {st : Array UInt16} {n z m : Nat} {Q P : Nat → Nat} {R : Nat → UInt16}

/-- Every offset from a fingerprint's canonical offset to its slot is in use. -/
theorem Layout.used (L : Layout st n z m Q P R) : ∀ i, i < m → ∀ o, Q i ≤ o → o ≤ P i →
    ∃ i0, i0 ≤ i ∧ P i0 = o := by
  intro i
  induction i with
  | zero => intro h o h1 h2; have := L.p0 h; exact ⟨0, Nat.le_refl _, by omega⟩
  | succ i ih =>
    intro h o h1 h2
    by_cases ho : o = P (i + 1)
    · exact ⟨i + 1, Nat.le_refl _, ho.symm⟩
    · by_cases hq : Q (i + 1) ≤ P i
      · have h3 := L.pstep_hi i h hq
        have h4 := L.qmono i h
        obtain ⟨i0, h5, h6⟩ := ih (by omega) o (by omega) (by omega)
        exact ⟨i0, by omega, h6⟩
      · have := L.pstep_lo i h (by omega); omega

/-- A slot holding a fingerprint is not zero. -/
theorem Layout.used_ne (L : Layout st n z m Q P R) (i : Nat) (hi : i < m) :
    cell st n z (P i) ≠ 0 := by
  intro h
  have h1 : P i = Q i := by
    apply Classical.byContradiction; intro hne
    have := (L.shifted i hi).mpr hne
    rw [h] at this; exact this rfl
  have := (L.occ (P i) (L.plt i hi)).mpr ⟨i, hi, h1.symm⟩
  rw [h] at this; exact this rfl

/-- `f` with `v` inserted at index `k`. -/
def ins {α : Type} (f : Nat → α) (k : Nat) (v : α) (i : Nat) : α :=
  if i < k then f i else if i = k then v else f (i - 1)

theorem ins_lt {α : Type} (f : Nat → α) (k : Nat) (v : α) (i : Nat) (h : i < k) :
    ins f k v i = f i := by
  unfold ins; rw [if_pos h]

theorem ins_eq {α : Type} (f : Nat → α) (k : Nat) (v : α) : ins f k v k = v := by
  unfold ins; rw [if_neg (Nat.lt_irrefl k), if_pos rfl]

theorem ins_gt {α : Type} (f : Nat → α) (k : Nat) (v : α) (i : Nat) (h : k < i) :
    ins f k v i = f (i - 1) := by
  unfold ins; rw [if_neg (by omega), if_neg (by omega)]

theorem ins_succ {α : Type} (f : Nat → α) (k : Nat) (v : α) (i : Nat) (h : k ≤ i) :
    ins f k v (i + 1) = f i := by
  rw [ins_gt f k v (i + 1) (by omega), Nat.add_sub_cancel]

/-- The positions after inserting at index `kk`, offset `s`: the entries
`kk ≤ i < kend` move one slot right. -/
def insP (P : Nat → Nat) (kk kend s i : Nat) : Nat :=
  if i < kk then P i else if i = kk then s else if i - 1 < kend then P (i - 1) + 1 else P (i - 1)

theorem insP_lt (P : Nat → Nat) (kk kend s i : Nat) (h : i < kk) : insP P kk kend s i = P i := by
  unfold insP; rw [if_pos h]

theorem insP_eq (P : Nat → Nat) (kk kend s : Nat) : insP P kk kend s kk = s := by
  unfold insP; rw [if_neg (Nat.lt_irrefl kk), if_pos rfl]

theorem insP_mid (P : Nat → Nat) (kk kend s i : Nat) (h : kk ≤ i) (h2 : i < kend) :
    insP P kk kend s (i + 1) = P i + 1 := by
  unfold insP
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, if_pos h2]

theorem insP_hi (P : Nat → Nat) (kk kend s i : Nat) (h : kk ≤ i) (h2 : kend ≤ i) :
    insP P kk kend s (i + 1) = P i := by
  unfold insP
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, if_neg (by omega)]

private theorem b_rem_entry (e w : UInt16) : (e ||| (w &&& 1)) >>> 3 = e >>> 3 := by
  bv_decide (config := { timeout := 120 })

private theorem b_cont_entry (e w : UInt16) : (e ||| (w &&& 1)) &&& 2 = e &&& 2 := by
  bv_decide (config := { timeout := 120 })

private theorem b_sh_entry (e w : UInt16) : (e ||| (w &&& 1)) &&& 4 = e &&& 4 := by
  bv_decide (config := { timeout := 120 })

private theorem b_occ_entry (e w : UInt16) (h : e &&& 1 = 0) :
    (e ||| (w &&& 1)) &&& 1 = w &&& 1 := by
  bv_decide (config := { timeout := 120 })

private theorem b_rem_sh (v w : UInt16) : (sh v ||| (w &&& 1)) >>> 3 = v >>> 3 := by
  unfold sh; bv_decide (config := { timeout := 120 })

private theorem b_cont_sh (v w : UInt16) : (sh v ||| (w &&& 1)) &&& 2 = v &&& 2 := by
  unfold sh; bv_decide (config := { timeout := 120 })

private theorem b_sh_sh (v w : UInt16) : (sh v ||| (w &&& 1)) &&& 4 ≠ 0 := by
  unfold sh; bv_decide (config := { timeout := 120 })

private theorem b_occ_sh (v w : UInt16) : (sh v ||| (w &&& 1)) &&& 1 = w &&& 1 := by
  unfold sh; bv_decide (config := { timeout := 120 })

private theorem bits_zero (v : UInt16) (h1 : v >>> 3 = 0) (h2 : v &&& 4 = 0) (h3 : v &&& 2 = 0)
    (h4 : v &&& 1 = 0) : v = 0 := by
  bv_decide (config := { timeout := 120 })

/-- **Insertion into a layout.** `T2` is the table after `quotient_add`
marks offset `j` occupied (and, when the new fingerprint goes before the
head of its run, marks the old head a continuation); `st'` is `T2` with
`entry` written at offset `s` and the entries from `s` up to the first empty
offset `e` moved one slot right. If fingerprint `(j, r)` belongs at index
`kk` and `s` is where the layout puts it, `st'` is the layout of the
fingerprints with `(j, r)` inserted at index `kk`. -/
theorem layout_insert {st' : Array UInt16} (L : Layout st n z m Q P R) (j : Nat) (r : UInt16)
    (kk s e : Nat) (entry : UInt16) (T2 : Nat → UInt16)
    (hj1 : 1 ≤ j) (hkk : kk ≤ m)
    (hlo : ∀ i, i < kk → Q i ≤ j) (hlor : 0 < kk → Q (kk - 1) = j → R (kk - 1) ≤ r)
    (hhi : ∀ i, kk ≤ i → i < m → j ≤ Q i) (hhir : kk < m → Q kk = j → r ≤ R kk)
    (hs : s = j ∨ (0 < kk ∧ s = P (kk - 1) + 1)) (hsj : j ≤ s) (hsp : 0 < kk → P (kk - 1) < s)
    (hse : s ≤ e) (hen : e < n) (hused : ∀ o, s ≤ o → o < e → cell st n z o ≠ 0)
    (hfree : cell st n z e = 0)
    (he_rem : entry >>> 3 = r) (he_occ : entry &&& 1 = 0)
    (he_cont : entry &&& 2 ≠ 0 ↔ (0 < kk ∧ j = Q (kk - 1)))
    (he_sh : entry &&& 4 ≠ 0 ↔ s ≠ j)
    (h2rem : ∀ o, o < n → T2 o >>> 3 = cell st n z o >>> 3)
    (h2sh : ∀ o, o < n → T2 o &&& 4 = cell st n z o &&& 4)
    (h2occ : ∀ o, o < n → (T2 o &&& 1 ≠ 0 ↔ (o = j ∨ cell st n z o &&& 1 ≠ 0)))
    (h2cont : ∀ o, o < n → o ≠ s → T2 o &&& 2 = cell st n z o &&& 2)
    (h2conts : kk < m → P kk = s → (T2 s &&& 2 ≠ 0 ↔ Q kk = j))
    (hout : ∀ o, o < n → (o < s ∨ e < o) → cell st' n z o = T2 o)
    (hat : cell st' n z s = entry ||| (T2 s &&& 1))
    (hmid : ∀ o, s < o → o ≤ e → cell st' n z o = sh (T2 (o - 1)) ||| (T2 o &&& 1)) :
    Layout st' n z (m + 1) (ins Q kk j) (insP P kk (kk + (e - s)) s) (ins R kk r) := by
  have hPkk : kk < m → s ≤ P kk := by
    intro h
    have h1 := L.q_le_p kk h
    have h2 := hhi kk (Nat.le_refl _) h
    rcases hs with h3 | ⟨h3, h4⟩
    · omega
    · have := L.p_step (kk - 1) (by omega)
      rw [show kk - 1 + 1 = kk by omega] at this; omega
  have hA : ∀ i, i < kk → P i < s := by
    intro i hi
    have := L.p_le i (kk - 1) (by omega) (by omega)
    have := hsp (by omega); omega
  have hrange : ∀ o, o < n → cell st n z o ≠ 0 → ∃ i0, i0 < m ∧ P i0 = o := by
    intro o ho hu
    apply Classical.byContradiction; intro hno
    exact hu (L.unused o ho (fun i hi heq => hno ⟨i, hi, heq⟩))
  have hS1 : ∀ t, t < e - s → kk + t < m ∧ P (kk + t) = s + t := by
    intro t
    induction t with
    | zero =>
      intro ht
      obtain ⟨i0, hi0, hp0⟩ := hrange s (by omega) (hused s (Nat.le_refl _) (by omega))
      have hge : kk ≤ i0 := by
        apply Classical.byContradiction; intro h; have := hA i0 (by omega); omega
      have := hPkk (by omega)
      have := L.p_le kk i0 hge hi0
      exact ⟨by omega, by show P kk = s; omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨i0, hi0, hp0⟩ := hrange (s + (t + 1)) (by omega) (hused _ (by omega) (by omega))
      have hgt : kk + t < i0 := by
        apply Classical.byContradiction; intro h
        have := L.p_le i0 (kk + t) (by omega) h1; omega
      have h3 := L.p_step (kk + t) (by omega)
      have h4 := L.p_le (kk + t + 1) i0 (by omega) hi0
      exact ⟨by omega, by rw [show kk + (t + 1) = kk + t + 1 by omega]; omega⟩
  have hS1' : ∀ i, kk ≤ i → i < kk + (e - s) → P i = s + (i - kk) := by
    intro i h1 h2
    have := (hS1 (i - kk) (by omega)).2
    rwa [show kk + (i - kk) = i by omega] at this
  have hkend : kk + (e - s) ≤ m := by
    by_cases h : e - s = 0
    · omega
    · have := (hS1 (e - s - 1) (by omega)).1; omega
  have hS2 : ∀ i, kk + (e - s) ≤ i → i < m → e < P i := by
    intro i h1 h2
    have hmono := L.p_le (kk + (e - s)) i h1 h2
    have hne' : P (kk + (e - s)) ≠ e := fun h =>
      L.used_ne (kk + (e - s)) (by omega) (by rw [h]; exact hfree)
    by_cases h : e - s = 0
    · have h3 := hPkk (by omega)
      have h4 : kk + (e - s) = kk := by omega
      rw [h4] at hne' hmono; omega
    · have h3 := hS1' (kk + (e - s - 1)) (by omega) (by omega)
      have h4 := L.p_step (kk + (e - s - 1)) (by omega)
      rw [show kk + (e - s - 1) + 1 = kk + (e - s) by omega] at h4
      omega
  have hT2z : ∀ o, o < n → o ≠ s → o ≠ j → cell st n z o = 0 → T2 o = 0 := by
    intro o ho h1 h2 h0
    apply bits_zero
    · rw [h2rem o ho, h0]; rfl
    · rw [h2sh o ho, h0]; rfl
    · rw [h2cont o ho h1, h0]; rfl
    · apply Classical.byContradiction; intro hne
      rcases (h2occ o ho).mp hne with h | h
      · exact h2 h
      · rw [h0] at h; exact h rfl
  have hocc' : ∀ o, o < n → cell st' n z o &&& 1 = T2 o &&& 1 := by
    intro o ho
    by_cases h1 : o < s ∨ e < o
    · rw [hout o ho h1]
    · by_cases h2 : o = s
      · rw [h2, hat, b_occ_entry _ _ he_occ]
      · rw [hmid o (by omega) (by omega), b_occ_sh]
  have hqne : kk < m → e = s → Q kk ≠ j := by
    intro hkm hes hq
    have h5 := hS2 kk (by omega) hkm
    by_cases h0 : kk = 0
    · have := L.p0 (by omega); rw [h0] at h5 hq; omega
    · have h6 := hsp (by omega)
      by_cases h7 : Q kk ≤ P (kk - 1)
      · have := L.pstep_hi (kk - 1) (by omega) (by rw [show kk - 1 + 1 = kk by omega]; exact h7)
        rw [show kk - 1 + 1 = kk by omega] at this; omega
      · have := L.pstep_lo (kk - 1) (by omega) (by rw [show kk - 1 + 1 = kk by omega]; omega)
        rw [show kk - 1 + 1 = kk by omega] at this; omega
  constructor
  · rw [hout 0 (by omega) (Or.inl (by omega))]
    exact hT2z 0 (by omega) (by omega) (by omega) L.zero
  · intro i hi
    rcases Nat.lt_trichotomy i kk with h | h | h
    · rw [ins_lt Q kk j i h]; exact L.qpos i (by omega)
    · rw [h, ins_eq]; exact hj1
    · rw [ins_gt Q kk j i h]; exact L.qpos (i - 1) (by omega)
  · intro i hi
    rcases Nat.lt_trichotomy i kk with h | h | h
    · rw [insP_lt P kk _ s i h]; exact L.plt i (by omega)
    · rw [h, insP_eq]; omega
    · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
      by_cases hm : i < kk + (e - s)
      · rw [insP_mid P kk _ s i (by omega) hm]
        have := hS1' i (by omega) hm; omega
      · rw [insP_hi P kk _ s i (by omega) (by omega)]; exact L.plt i (by omega)
  · intro i hi
    by_cases h1 : i + 1 < kk
    · rw [ins_lt Q kk j i (by omega), ins_lt Q kk j (i + 1) h1]; exact L.qmono i (by omega)
    · by_cases h2 : i + 1 = kk
      · rw [ins_lt Q kk j i (by omega), h2, ins_eq]; exact hlo i (by omega)
      · by_cases h3 : i = kk
        · rw [h3, ins_eq, ins_succ Q kk j kk (Nat.le_refl _)]
          exact hhi kk (Nat.le_refl _) (by omega)
        · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
          rw [ins_succ Q kk j i (by omega), ins_succ Q kk j (i + 1) (by omega)]
          exact L.qmono i (by omega)
  · intro i hi hq
    by_cases h1 : i + 1 < kk
    · rw [ins_lt Q kk j i (by omega), ins_lt Q kk j (i + 1) h1] at hq
      rw [ins_lt R kk r i (by omega), ins_lt R kk r (i + 1) h1]
      exact L.rmono i (by omega) hq
    · by_cases h2 : i + 1 = kk
      · rw [ins_lt Q kk j i (by omega), h2, ins_eq] at hq
        rw [ins_lt R kk r i (by omega), h2, ins_eq]
        have := hlor (by omega)
        rw [show kk - 1 = i by omega] at this
        exact this hq
      · by_cases h3 : i = kk
        · rw [h3, ins_eq, ins_succ Q kk j kk (Nat.le_refl _)] at hq
          rw [h3, ins_eq, ins_succ R kk r kk (Nat.le_refl _)]
          exact hhir (by omega) hq.symm
        · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
          rw [ins_succ Q kk j i (by omega), ins_succ Q kk j (i + 1) (by omega)] at hq
          rw [ins_succ R kk r i (by omega), ins_succ R kk r (i + 1) (by omega)]
          exact L.rmono i (by omega) hq
  · intro _
    by_cases h : kk = 0
    · rw [h] at hs ⊢
      rw [insP_eq, ins_eq]
      rcases hs with h | ⟨h, _⟩
      · exact h
      · omega
    · rw [insP_lt P kk _ s 0 (by omega), ins_lt Q kk j 0 (by omega)]; exact L.p0 (by omega)
  · intro i hi hq
    by_cases h1 : i + 1 < kk
    · rw [insP_lt P kk _ s i (by omega), ins_lt Q kk j (i + 1) h1] at hq
      rw [insP_lt P kk _ s i (by omega), insP_lt P kk _ s (i + 1) h1]
      exact L.pstep_hi i (by omega) hq
    · by_cases h2 : i + 1 = kk
      · rw [insP_lt P kk _ s i (by omega), h2, ins_eq] at hq
        rw [insP_lt P kk _ s i (by omega), h2, insP_eq]
        have := hsp (by omega)
        rcases hs with h | ⟨_, h⟩
        · rw [show kk - 1 = i by omega] at this; omega
        · rw [show kk - 1 = i by omega] at h; exact h
      · by_cases h3 : i = kk
        · have hkm : kk < m := by omega
          rw [h3] at hq ⊢
          rw [insP_eq, ins_succ Q kk j kk (Nat.le_refl _)] at hq
          rw [insP_eq]
          have hq1 := L.q_le_p kk hkm
          by_cases hm : kk < kk + (e - s)
          · rw [insP_mid P kk _ s kk (Nat.le_refl _) hm]
            have := hS1' kk (Nat.le_refl _) hm; omega
          · exfalso
            have h5 := hS2 kk (by omega) hkm
            by_cases h0 : kk = 0
            · have := L.p0 (by omega); rw [h0] at h5 hq; omega
            · have h6 := hsp (by omega)
              by_cases h7 : Q kk ≤ P (kk - 1)
              · have := L.pstep_hi (kk - 1) (by omega)
                  (by rw [show kk - 1 + 1 = kk by omega]; exact h7)
                rw [show kk - 1 + 1 = kk by omega] at this; omega
              · have := L.pstep_lo (kk - 1) (by omega)
                  (by rw [show kk - 1 + 1 = kk by omega]; omega)
                rw [show kk - 1 + 1 = kk by omega] at this; omega
        · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
          rw [ins_succ Q kk j (i + 1) (by omega)] at hq
          have hq1 := L.q_le_p (i + 1) (by omega)
          by_cases hm1 : i + 1 < kk + (e - s)
          · rw [insP_mid P kk _ s i (by omega) (by omega),
              insP_mid P kk _ s (i + 1) (by omega) hm1]
            have := hS1' i (by omega) (by omega)
            have := hS1' (i + 1) (by omega) hm1; omega
          · by_cases hm : i < kk + (e - s)
            · exfalso
              rw [insP_mid P kk _ s i (by omega) hm] at hq
              have h4 := hS1' i (by omega) hm
              have h5 := hS2 (i + 1) (by omega) (by omega)
              by_cases h7 : Q (i + 1) ≤ P i
              · have := L.pstep_hi i (by omega) h7; omega
              · have := L.pstep_lo i (by omega) (by omega); omega
            · rw [insP_hi P kk _ s i (by omega) (by omega)] at hq
              rw [insP_hi P kk _ s i (by omega) (by omega),
                insP_hi P kk _ s (i + 1) (by omega) (by omega)]
              exact L.pstep_hi i (by omega) hq
  · intro i hi hq
    by_cases h1 : i + 1 < kk
    · rw [insP_lt P kk _ s i (by omega), ins_lt Q kk j (i + 1) h1] at hq
      rw [insP_lt P kk _ s (i + 1) h1, ins_lt Q kk j (i + 1) h1]
      exact L.pstep_lo i (by omega) hq
    · by_cases h2 : i + 1 = kk
      · rw [insP_lt P kk _ s i (by omega), h2, ins_eq] at hq
        rw [h2, insP_eq, ins_eq]
        rcases hs with h | ⟨_, h⟩
        · exact h
        · rw [show kk - 1 = i by omega] at h; omega
      · by_cases h3 : i = kk
        · have hkm : kk < m := by omega
          rw [h3] at hq ⊢
          rw [insP_eq, ins_succ Q kk j kk (Nat.le_refl _)] at hq
          rw [ins_succ Q kk j kk (Nat.le_refl _)]
          have hq1 := L.q_le_p kk hkm
          by_cases hm : kk < kk + (e - s)
          · rw [insP_mid P kk _ s kk (Nat.le_refl _) hm]
            have := hS1' kk (Nat.le_refl _) hm; omega
          · rw [insP_hi P kk _ s kk (Nat.le_refl _) (by omega)]
            by_cases h0 : kk = 0
            · rw [h0]; exact L.p0 (by omega)
            · have h6 := hsp (by omega)
              by_cases h7 : Q kk ≤ P (kk - 1)
              · omega
              · have := L.pstep_lo (kk - 1) (by omega)
                  (by rw [show kk - 1 + 1 = kk by omega]; omega)
                rw [show kk - 1 + 1 = kk by omega] at this; exact this
        · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
          rw [ins_succ Q kk j (i + 1) (by omega)] at hq ⊢
          have hq1 := L.q_le_p (i + 1) (by omega)
          by_cases hm1 : i + 1 < kk + (e - s)
          · rw [insP_mid P kk _ s i (by omega) (by omega)] at hq
            have := hS1' i (by omega) (by omega)
            have := hS1' (i + 1) (by omega) hm1; omega
          · rw [insP_hi P kk _ s (i + 1) (by omega) (by omega)]
            by_cases hm : i < kk + (e - s)
            · rw [insP_mid P kk _ s i (by omega) hm] at hq
              exact L.pstep_lo i (by omega) (by omega)
            · rw [insP_hi P kk _ s i (by omega) (by omega)] at hq
              exact L.pstep_lo i (by omega) hq
  · intro i hi
    rcases Nat.lt_trichotomy i kk with h | h | h
    · rw [insP_lt P kk _ s i h, ins_lt R kk r i h, hout _ (L.plt i (by omega)) (Or.inl (hA i h)),
        h2rem _ (L.plt i (by omega))]
      exact L.rem i (by omega)
    · rw [h, insP_eq, ins_eq, hat, b_rem_entry]; exact he_rem
    · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
      rw [ins_succ R kk r i (by omega)]
      by_cases hm : i < kk + (e - s)
      · have hp := hS1' i (by omega) hm
        rw [insP_mid P kk _ s i (by omega) hm, hmid _ (by omega) (by omega), Nat.add_sub_cancel,
          b_rem_sh, h2rem _ (L.plt i (by omega))]
        exact L.rem i (by omega)
      · rw [insP_hi P kk _ s i (by omega) (by omega),
          hout _ (L.plt i (by omega)) (Or.inr (hS2 i (by omega) (by omega))),
          h2rem _ (L.plt i (by omega))]
        exact L.rem i (by omega)
  · intro i hi
    rcases Nat.lt_trichotomy i kk with h | h | h
    · have hps := hA i h
      rw [insP_lt P kk _ s i h, ins_lt Q kk j i h, hout _ (L.plt i (by omega)) (Or.inl hps),
        h2cont _ (L.plt i (by omega)) (by omega)]
      have := L.cont i (by omega)
      by_cases h0 : i = 0
      · rw [this]; constructor <;> (rintro ⟨h1, _⟩; omega)
      · rw [ins_lt Q kk j (i - 1) (by omega)]; exact this
    · rw [h, insP_eq, ins_eq, hat, b_cont_entry]
      by_cases h0 : kk = 0
      · rw [he_cont]; constructor <;> (rintro ⟨h1, _⟩; omega)
      · rw [ins_lt Q kk j (kk - 1) (by omega)]; exact he_cont
    · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
      rw [ins_succ Q kk j i (by omega), Nat.add_sub_cancel]
      have hpos : 0 < i + 1 := by omega
      by_cases hm : i < kk + (e - s)
      · have hp := hS1' i (by omega) hm
        rw [insP_mid P kk _ s i (by omega) hm, hmid _ (by omega) (by omega), Nat.add_sub_cancel,
          b_cont_sh]
        by_cases hik : i = kk
        · rw [hik] at hp ⊢
          rw [ins_eq, show P kk = s by omega, h2conts (by omega) (by omega)]
          exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
        · rw [ins_gt Q kk j i (by omega), h2cont _ (L.plt i (by omega)) (by omega),
            L.cont i (by omega)]
          exact ⟨fun h => ⟨hpos, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      · have hp := hS2 i (by omega) (by omega)
        rw [insP_hi P kk _ s i (by omega) (by omega), hout _ (L.plt i (by omega)) (Or.inr hp),
          h2cont _ (L.plt i (by omega)) (by omega), L.cont i (by omega)]
        by_cases hik : i = kk
        · have hne := hqne (by omega) (by omega)
          rw [hik, ins_eq]
          constructor
          · rintro ⟨h1, h2⟩
            have := hlo (kk - 1) (by omega)
            have := hhi kk (Nat.le_refl _) (by omega); omega
          · rintro ⟨_, h2⟩; exact absurd h2 hne
        · rw [ins_gt Q kk j i (by omega)]
          exact ⟨fun h => ⟨hpos, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · intro i hi
    rcases Nat.lt_trichotomy i kk with h | h | h
    · rw [insP_lt P kk _ s i h, ins_lt Q kk j i h, hout _ (L.plt i (by omega)) (Or.inl (hA i h)),
        h2sh _ (L.plt i (by omega))]
      exact L.shifted i (by omega)
    · rw [h, insP_eq, ins_eq, hat, b_sh_entry]; exact he_sh
    · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
      rw [ins_succ Q kk j i (by omega)]
      by_cases hm : i < kk + (e - s)
      · have hp := hS1' i (by omega) hm
        rw [insP_mid P kk _ s i (by omega) hm, hmid _ (by omega) (by omega)]
        have := L.q_le_p i (by omega)
        exact ⟨fun _ => by omega, fun _ => b_sh_sh _ _⟩
      · rw [insP_hi P kk _ s i (by omega) (by omega),
          hout _ (L.plt i (by omega)) (Or.inr (hS2 i (by omega) (by omega))),
          h2sh _ (L.plt i (by omega))]
        exact L.shifted i (by omega)
  · intro o ho
    rw [hocc' o ho, h2occ o ho, L.occ o ho]
    constructor
    · rintro (h | ⟨i, hi, hq⟩)
      · exact ⟨kk, by omega, by rw [ins_eq]; exact h.symm⟩
      · by_cases hik : i < kk
        · exact ⟨i, by omega, by rw [ins_lt Q kk j i hik]; exact hq⟩
        · exact ⟨i + 1, by omega, by rw [ins_succ Q kk j i (by omega)]; exact hq⟩
    · rintro ⟨i, hi, hq⟩
      rcases Nat.lt_trichotomy i kk with h | h | h
      · rw [ins_lt Q kk j i h] at hq; exact Or.inr ⟨i, by omega, hq⟩
      · rw [h, ins_eq] at hq; exact Or.inl hq.symm
      · rw [ins_gt Q kk j i h] at hq; exact Or.inr ⟨i - 1, by omega, hq⟩
  · intro o ho hno
    have h1 : o < s ∨ e < o := by
      apply Classical.byContradiction; intro hc
      by_cases h2 : o = s
      · exact hno kk (by omega) (by rw [insP_eq]; exact h2.symm)
      · have hi : kk + (o - s - 1) < kk + (e - s) := by omega
        have := hS1' (kk + (o - s - 1)) (by omega) hi
        exact hno (kk + (o - s - 1) + 1) (by omega)
          (by rw [insP_mid P kk _ s _ (by omega) hi]; omega)
    have hold : ∀ i, i < m → P i ≠ o := by
      intro i hi heq
      by_cases hik : i < kk
      · exact hno i (by omega) (by rw [insP_lt P kk _ s i hik]; exact heq)
      · by_cases hm : i < kk + (e - s)
        · have := hS1' i (by omega) hm; omega
        · exact hno (i + 1) (by omega)
            (by rw [insP_hi P kk _ s i (by omega) (by omega)]; exact heq)
    rw [hout o ho h1]
    apply hT2z o ho (by omega) ?_ (L.unused o ho hold)
    intro hoj
    rcases hs with h | ⟨hk0, h⟩
    · omega
    · have := hlo (kk - 1) (by omega)
      obtain ⟨i0, hi0, hp0⟩ := L.used (kk - 1) (by omega) o (by omega) (by omega)
      exact hold i0 (by omega) hp0

end Insert

/-! ## `quotient_add` -/

section Add

/-- The storage `quotient_add` returns on its slow path, from the table
`st3` that `quotient_shift_in` leaves. -/
def addOut (storage st3 : Array UInt16) (cfg : Quotient) : Array UInt16 :=
  (st3.setIfInBounds (qfSlots cfg).toNat (((qfCount storage cfg + 1) &&& 65535).toUInt16)).setIfInBounds
    (qfSlots cfg + 1).toNat (((qfCount storage cfg + 1) >>> 16).toUInt16)

/-- The slow path of `quotient_add` as straight-line code: given what
`quotient_run_start`, `quotient_find` and `quotient_shift_in` return, the
call returns `.Ok true` and `addOut`. The three cases are a quotient with no
run yet, a fingerprint that goes before the head of its run, and one that
goes after it. -/
theorem add_code (storage : Array UInt16) (cfg : Quotient) (hash : UInt64) (fuel : Nat)
    (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hroom : qfCount storage cfg < qfSlots cfg - 1)
    (hmeta : storage.getD (qfQuot cfg hash).toNat 0 &&& 7 ≠ 0)
    (start s : UInt32) (st1 st2 st3 : Array UInt16) (entry : UInt16)
    (hst1 : st1 = storage.setIfInBounds (qfQuot cfg hash).toNat
      (storage.getD (qfQuot cfg hash).toNat 0 ||| 1))
    (hrs : quotient_run_start_view st1 (qfSlots cfg - 1) (qfQuot cfg hash) fuel = some start)
    (hbr : (storage.getD (qfQuot cfg hash).toNat 0 &&& 1 = 0 ∧ s = start ∧ st2 = st1 ∧
          entry = qfRem cfg hash <<< 3) ∨
        (storage.getD (qfQuot cfg hash).toNat 0 &&& 1 ≠ 0 ∧
          quotient_find_view st1 (qfSlots cfg - 1) start (qfRem cfg hash) fuel = some s ∧
          s = start ∧
          st2 = st1.setIfInBounds start.toNat (st1.getD start.toNat 0 ||| 2) ∧
          entry = qfRem cfg hash <<< 3) ∨
        (storage.getD (qfQuot cfg hash).toNat 0 &&& 1 ≠ 0 ∧
          quotient_find_view st1 (qfSlots cfg - 1) start (qfRem cfg hash) fuel = some s ∧
          s ≠ start ∧ st2 = st1 ∧ entry = (qfRem cfg hash <<< 3) ||| 2))
    (hsh : quotient_shift_in st2 (qfSlots cfg - 1) s
      (if s = qfQuot cfg hash then entry else entry ||| 4) fuel = some ((), st3)) :
    quotient_add storage cfg hash fuel = some (.Ok true, addOut storage st3 cfg) := by
  have hg : ¬ (decide (storage.size.toUInt32 < qfSlots cfg + 2) = true) := by
    rw [decide_eq_true_eq]; exact had
  have hroom' : ¬ (decide (qfCount storage cfg ≥ qfSlots cfg - 1) = true) := by
    rw [decide_eq_true_eq]; exact UInt32.not_le.mpr hroom
  have hc : ¬ ((storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&& QF_META
      == 0) = true) := by
    rw [beq_iff_eq]; exact hmeta
  subst hst1
  have hrs' := run_start_eq _ _ _ _ _ hrs
  obtain ⟨entry', hsh', hq⟩ : ∃ entry', quotient_shift_in st2 (qfSlots cfg - 1) s entry' fuel =
      some ((), st3) ∧ (((s != qfQuot cfg hash) = false ∧ entry' = entry) ∨
        ((s != qfQuot cfg hash) = true ∧ entry' = entry ||| 4)) := by
    by_cases hsq : s = qfQuot cfg hash
    · rw [if_pos hsq] at hsh
      exact ⟨_, hsh, Or.inl ⟨by rw [hsq]; exact bne_self_eq_false _, rfl⟩⟩
    · rw [if_neg hsq] at hsh
      exact ⟨_, hsh, Or.inr ⟨bne_iff_ne.mpr hsq, rfl⟩⟩
  clear hsh
  unfold quotient_add
  dsimp only
  rw [quotient_valid_true cfg fuel hv, bind_some', if_neg (by decide : ¬ ((!true) = true)),
    quotient_cells_eq, bind_some', if_neg hg, quotient_slots_eq, bind_some',
    quotient_load_eq, bind_some', if_neg hroom', quotient_mix64_eq, bind_some', quotient_of_eq,
    bind_some', remainder_of_eq, bind_some', if_neg hc]
  dsimp only [QF_OCCUPIED, QF_CONTINUATION, QF_SHIFTED, qfQuot, qfRem] at hrs' hbr hsh' hq ⊢
  rcases hbr with ⟨hocc, rfl, rfl, rfl⟩ | ⟨hocc, hfind, rfl, rfl, rfl⟩ | ⟨hocc, hfind, hne, rfl, rfl⟩
  · have hb : (storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&& 1 != 0) =
        false := by rw [hocc]; rfl
    rcases hq with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
    · simp only [hrs', hb, hq, hsh', Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hrs', hb, hq, hsh', Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Bool.false_eq_true, ↓reduceIte]
      rfl
  · have hb : (storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&& 1 != 0) =
        true := bne_iff_ne.mpr hocc
    have hfind' := find_eq _ _ _ _ _ _ hfind
    rcases hq with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
    · simp only [hrs', hb, hq, hsh', hfind', beq_self_eq_true, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hrs', hb, hq, hsh', hfind', beq_self_eq_true, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
      rfl
  · have hb : (storage.getD (qfQuotOf cfg (qfMix (hash ^^^ cfg.seed))).toNat 0 &&& 1 != 0) =
        true := bne_iff_ne.mpr hocc
    have hfind' := find_eq _ _ _ _ _ _ hfind
    have hss : (s == start) = false := beq_eq_false_iff_ne.mpr hne
    rcases hq with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
    · simp only [hrs', hb, hq, hsh', hfind', hss, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hrs', hb, hq, hsh', hfind', hss, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem b7_1 (v : UInt16) (h : v &&& 7 = 0) : v &&& 1 = 0 := by
  bv_decide (config := { timeout := 120 })

private theorem b7_4 (v : UInt16) (h : v &&& 7 = 0) : v &&& 4 = 0 := by
  bv_decide (config := { timeout := 120 })

private theorem or_zero_left (a w : UInt16) (h : a ||| w = 0) : a = 0 := by
  bv_decide (config := { timeout := 120 })

private theorem or_zero_right (a w : UInt16) (h : a ||| w = 0) : w = 0 := by
  bv_decide (config := { timeout := 120 })

private theorem count_join (x : UInt32) :
    (x &&& 65535).toUInt16.toUInt32 ||| ((x >>> 16).toUInt16.toUInt32 <<< 16) = x := by
  bv_decide (config := { timeout := 120 })

variable {st : Array UInt16} {n z m : Nat} {Q P : Nat → Nat} {R : Nat → UInt16}

/-- A slot with no metadata bit is zero. -/
theorem Layout.meta_zero (L : Layout st n z m Q P R) (o : Nat) (ho : o < n)
    (h : cell st n z o &&& 7 = 0) : cell st n z o = 0 := by
  apply L.unused o ho
  intro i hi heq
  by_cases hpq : P i = Q i
  · have := (L.occ o ho).mpr ⟨i, hi, by omega⟩
    exact this (b7_1 _ h)
  · have := (L.shifted i hi).mpr hpq
    rw [heq] at this
    exact this (b7_4 _ h)

/-- The first offset at or after `s` with no metadata bit. -/
theorem first_free (f : Nat → UInt16) : ∀ d s, f (s + d) &&& 7 = 0 →
    ∃ e, s ≤ e ∧ e ≤ s + d ∧ f e &&& 7 = 0 ∧ ∀ o, s ≤ o → o < e → f o &&& 7 ≠ 0 := by
  intro d
  induction d with
  | zero => intro s h; exact ⟨s, Nat.le_refl _, Nat.le_refl _, h, fun o h1 h2 => by omega⟩
  | succ d ih =>
    intro s h
    by_cases h0 : f s &&& 7 = 0
    · exact ⟨s, Nat.le_refl _, by omega, h0, fun o h1 h2 => by omega⟩
    · obtain ⟨e, h1, h2, h3, h4⟩ := ih (s + 1) (by rwa [show s + 1 + d = s + (d + 1) by omega])
      refine ⟨e, by omega, by omega, h3, fun o ho1 ho2 => ?_⟩
      by_cases hos : o = s
      · rw [hos]; exact h0
      · exact h4 o (by omega) ho2

private theorem getD_set_eq' (a : Array UInt16) (i : Nat) (v : UInt16) (h : i < a.size) :
    (a.setIfInBounds i v).getD i 0 = v := by
  simp [Array.getD_eq_getD_getElem?, h]

private theorem getD_set_ne' (a : Array UInt16) (i k : Nat) (v : UInt16) (h : i ≠ k) :
    (a.setIfInBounds i v).getD k 0 = a.getD k 0 := by
  simp [Array.getD_eq_getD_getElem?, h]

private theorem slots_succ (cfg : Quotient) (hv : qfValid cfg) :
    (qfSlots cfg + 1).toNat = (qfSlots cfg).toNat + 1 := by
  have hb := qfSlots_bounds cfg hv
  have : (1 : UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_add]; omega

/-- Writing a count into the two count cells stores it. -/
theorem count_store (a : Array UInt16) (cfg : Quotient) (c : UInt32) (hv : qfValid cfg)
    (hsz : (qfSlots cfg).toNat + 2 ≤ a.size) :
    qfCount ((a.setIfInBounds (qfSlots cfg).toNat ((c &&& 65535).toUInt16)).setIfInBounds
      (qfSlots cfg + 1).toNat ((c >>> 16).toUInt16)) cfg = c := by
  unfold qfCount
  rw [slots_succ cfg hv, getD_set_ne' _ _ _ _ (by omega), getD_set_eq' _ _ _ (by omega),
    getD_set_eq' _ _ _ (by rw [Array.size_setIfInBounds]; omega)]
  exact count_join c

theorem addOut_cell (storage st3 : Array UInt16) (cfg : Quotient) (hv : qfValid cfg) (z o : Nat) :
    cell (addOut storage st3 cfg) (qfSlots cfg).toNat z o = cell st3 (qfSlots cfg).toNat z o := by
  have hb := qfSlots_bounds cfg hv
  have hlt : (z + o) % (qfSlots cfg).toNat < (qfSlots cfg).toNat := Nat.mod_lt _ (by omega)
  unfold cell addOut
  rw [slots_succ cfg hv, getD_set_ne' _ _ _ _ (by omega), getD_set_ne' _ _ _ _ (by omega)]

theorem cntP_congr (p p' : Nat → Bool) : ∀ m, (∀ i, i < m → p i = p' i) →
    cntP p m = cntP p' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    show cntP p m + (if p m then 1 else 0) = cntP p' m + (if p' m then 1 else 0)
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem cntP_ins (p : Nat → Bool) (k : Nat) (b : Bool) : ∀ d,
    cntP (ins p k b) (k + d + 1) = cntP p (k + d) + (if b then 1 else 0) := by
  intro d
  induction d with
  | zero =>
    show cntP (ins p k b) k + (if ins p k b k then 1 else 0) = cntP p k + (if b then 1 else 0)
    rw [ins_eq, cntP_congr (ins p k b) p k (fun i hi => ins_lt p k b i hi)]
  | succ d ih =>
    show cntP (ins p k b) (k + d + 1) + (if ins p k b (k + d + 1) then 1 else 0) =
      cntP p (k + d) + (if p (k + d) then 1 else 0) + (if b then 1 else 0)
    rw [ih, ins_succ p k b (k + d) (by omega)]
    exact Nat.add_right_comm _ _ _

/-- Inserting a fingerprint adds one to its multiplicity and to no other. -/
theorem mult_ins (n z m : Nat) (Q : Nat → Nat) (R : Nat → UInt16) (kk j : Nat) (r : UInt16)
    (hkk : kk ≤ m) (q' : UInt32) (r' : UInt16) :
    mult n z (m + 1) (ins Q kk j) (ins R kk r) q' r' =
      mult n z m Q R q' r' + (if decide ((z + j) % n = q'.toNat ∧ r = r') then 1 else 0) := by
  unfold mult
  have hfun : ∀ i, i < m + 1 →
      decide ((z + ins Q kk j i) % n = q'.toNat ∧ ins R kk r i = r') =
        ins (fun i => decide ((z + Q i) % n = q'.toNat ∧ R i = r')) kk
          (decide ((z + j) % n = q'.toNat ∧ r = r')) i := by
    intro i _
    rcases Nat.lt_trichotomy i kk with h | h | h
    · rw [ins_lt Q kk j i h, ins_lt R kk r i h, ins_lt _ kk _ i h]
    · rw [h, ins_eq, ins_eq, ins_eq]
    · rw [ins_gt Q kk j i h, ins_gt R kk r i h, ins_gt _ kk _ i h]
  rw [cntP_congr _ _ (m + 1) hfun]
  have := cntP_ins (fun i => decide ((z + Q i) % n = q'.toNat ∧ R i = r')) kk
    (decide ((z + j) % n = q'.toNat ∧ r = r')) (m - kk)
  rw [show kk + (m - kk) = m by omega] at this
  exact this

/-- The table after `quotient_add` marks offset `j` occupied and, when `b`,
marks offset `s` a continuation. -/
def t2 (st : Array UInt16) (n z j s : Nat) (b : Bool) (o : Nat) : UInt16 :=
  (cell st n z o ||| (if o = j then 1 else 0)) ||| (if o = s ∧ b = true then 2 else 0)

private theorem t2_bits (v a c : UInt16) (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 2) :
    (v ||| a ||| c) >>> 3 = v >>> 3 ∧ (v ||| a ||| c) &&& 4 = v &&& 4 ∧
    ((v ||| a ||| c) &&& 1 ≠ 0 ↔ (a = 1 ∨ v &&& 1 ≠ 0)) ∧
    (c = 0 → (v ||| a ||| c) &&& 2 = v &&& 2) ∧ (c = 2 → (v ||| a ||| c) &&& 2 ≠ 0) ∧
    (v ||| a ||| c = 0 → v = 0) := by
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
    refine ⟨?_, ?_, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    bv_decide (config := { timeout := 120 })

theorem t2_facts (st : Array UInt16) (n z j s : Nat) (b : Bool) (o : Nat) :
    t2 st n z j s b o >>> 3 = cell st n z o >>> 3 ∧
    t2 st n z j s b o &&& 4 = cell st n z o &&& 4 ∧
    (t2 st n z j s b o &&& 1 ≠ 0 ↔ (o = j ∨ cell st n z o &&& 1 ≠ 0)) ∧
    (¬ (o = s ∧ b = true) → t2 st n z j s b o &&& 2 = cell st n z o &&& 2) ∧
    ((o = s ∧ b = true) → t2 st n z j s b o &&& 2 ≠ 0) ∧
    (t2 st n z j s b o = 0 → cell st n z o = 0) := by
  have ha : (if o = j then (1 : UInt16) else 0) = 0 ∨ (if o = j then (1 : UInt16) else 0) = 1 := by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hc : (if o = s ∧ b = true then (2 : UInt16) else 0) = 0 ∨
      (if o = s ∧ b = true then (2 : UInt16) else 0) = 2 := by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t2_bits (cell st n z o) _ _ ha hc
  refine ⟨h1, h2, ?_, fun hn => h4 (if_neg hn), fun hp => h5 (if_pos hp), h6⟩
  rw [show t2 st n z j s b o = cell st n z o ||| (if o = j then 1 else 0) |||
    (if o = s ∧ b = true then 2 else 0) from rfl, h3]
  by_cases hoj : o = j
  · rw [if_pos hoj]; exact ⟨fun _ => Or.inl hoj, fun _ => Or.inl rfl⟩
  · rw [if_neg hoj]
    exact ⟨fun h => h.elim (fun h => absurd h (by decide)) Or.inr, fun h => h.elim (fun h => absurd h hoj) Or.inr⟩

/-- The entry `quotient_add` hands to `quotient_shift_in`. -/
def mkEntry (r : UInt16) (c sft : Bool) : UInt16 :=
  (if sft then ((if c then (r <<< 3) ||| 2 else r <<< 3) ||| 4)
    else (if c then (r <<< 3) ||| 2 else r <<< 3))

theorem mkEntry_facts (r : UInt16) (c sft : Bool) (hr : (r <<< 3) >>> 3 = r) :
    mkEntry r c sft >>> 3 = r ∧ mkEntry r c sft &&& 1 = 0 ∧
    (mkEntry r c sft &&& 2 ≠ 0 ↔ c = true) ∧ (mkEntry r c sft &&& 4 ≠ 0 ↔ sft = true) := by
  cases c <;> cases sft <;>
    simp only [mkEntry, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨?_, ?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    first
      | rfl
      | exact absurd h (by decide)
      | bv_decide (config := { timeout := 120 })

/-- **The table `quotient_add` leaves is the layout with the fingerprint
inserted**, in one frame. `k1` and `k2` delimit the run of offset `j`, `kk`
is the insertion index, `s` the insertion offset, `e` the first empty
offset from `s`, and `b` says the fingerprint goes before the head of an
existing run. Also: no slot becomes zero, and the slots from `j` to `e` are
non-zero afterwards. -/
theorem insert_frame {st' : Array UInt16} (L : Layout st n z m Q P R) (j : Nat) (r : UInt16)
    (hr : (r <<< 3) >>> 3 = r) (hj1 : 1 ≤ j)
    (k1 k2 kk s e : Nat) (b : Bool)
    (hk1 : ∀ i, i < k1 → Q i < j) (hk12 : ∀ i, k1 ≤ i → i < k2 → Q i = j)
    (hk2 : ∀ i, k2 ≤ i → i < m → j < Q i) (hk : k1 ≤ kk) (hkk2 : kk ≤ k2) (hk2m : k2 ≤ m)
    (hrlo : ∀ i, k1 ≤ i → i < kk → R i < r) (hrhi : kk < k2 → r ≤ R kk)
    (hb : b = true ↔ (kk = k1 ∧ k1 < k2))
    (hs : s = j ∨ (0 < kk ∧ s = P (kk - 1) + 1)) (hsj : j ≤ s) (hsp : 0 < kk → P (kk - 1) < s)
    (hse : s ≤ e) (hen : e < n) (hused : ∀ o, s ≤ o → o < e → cell st n z o ≠ 0)
    (hfree : cell st n z e = 0)
    (hout : ∀ o, o < n → (o < s ∨ e < o) → cell st' n z o = t2 st n z j s b o)
    (hat : cell st' n z s =
      mkEntry r (decide (kk ≠ k1)) (decide (s ≠ j)) ||| (t2 st n z j s b s &&& 1))
    (hmid : ∀ o, s < o → o ≤ e →
      cell st' n z o = sh (t2 st n z j s b (o - 1)) ||| (t2 st n z j s b o &&& 1)) :
    Layout st' n z (m + 1) (ins Q kk j) (insP P kk (kk + (e - s)) s) (ins R kk r) ∧
    (∀ o, o < n → cell st' n z o = 0 → cell st n z o = 0) ∧
    (∀ o, j ≤ o → o ≤ e → cell st' n z o ≠ 0) := by
  obtain ⟨he1, he2, he3, he4⟩ := mkEntry_facts r (decide (kk ≠ k1)) (decide (s ≠ j)) hr
  have hlo : ∀ i, i < kk → Q i ≤ j := by
    intro i hi
    by_cases h : i < k1
    · have := hk1 i h; omega
    · have := hk12 i (by omega) (by omega); omega
  have hhi : ∀ i, kk ≤ i → i < m → j ≤ Q i := by
    intro i h1 h2
    by_cases h : i < k2
    · have := hk12 i (by omega) h; omega
    · have := hk2 i (by omega) h2; omega
  have hin : ∀ o, s ≤ o → o ≤ e → cell st' n z o ≠ 0 := by
    intro o h1 h2 h0
    by_cases hos : o = s
    · rw [hos, hat] at h0
      by_cases hsj' : s = j
      · have := (t2_facts st n z j s b s).2.2.1.mpr (Or.inl hsj')
        exact this (or_zero_right _ _ h0)
      · have := he4.mpr (decide_eq_true hsj')
        rw [or_zero_left _ _ h0] at this
        exact this rfl
    · rw [hmid o (by omega) h2] at h0
      have := b_sh_sh (t2 st n z j s b (o - 1)) (t2 st n z j s b o)
      rw [h0] at this
      exact this rfl
  refine ⟨?_, ?_, ?_⟩
  · apply layout_insert L j r kk s e (mkEntry r (decide (kk ≠ k1)) (decide (s ≠ j)))
      (t2 st n z j s b) hj1 (by omega) hlo ?_ hhi ?_ hs hsj hsp hse hen hused hfree he1 he2 ?_ ?_
      (fun o _ => (t2_facts st n z j s b o).1) (fun o _ => (t2_facts st n z j s b o).2.1)
      (fun o _ => (t2_facts st n z j s b o).2.2.1)
      (fun o _ hos => (t2_facts st n z j s b o).2.2.2.1 (fun h => hos h.1)) ?_ hout hat hmid
    · intro h0 hq
      have : k1 ≤ kk - 1 := by
        apply Classical.byContradiction; intro h; have := hk1 (kk - 1) (by omega); omega
      exact UInt16.le_of_lt (hrlo (kk - 1) this (by omega))
    · intro hkm hq
      have : kk < k2 := by
        apply Classical.byContradiction; intro h; have := hk2 kk (by omega) hkm; omega
      exact hrhi this
    · rw [he3, decide_eq_true_eq]
      constructor
      · intro hne
        exact ⟨by omega, (hk12 (kk - 1) (by omega) (by omega)).symm⟩
      · rintro ⟨h0, hq⟩ heq
        have := hk1 (kk - 1) (by omega); omega
    · rw [he4, decide_eq_true_eq]
    · intro hkm hps
      by_cases hbt : b = true
      · obtain ⟨hb1, hb2⟩ := hb.mp hbt
        have := (t2_facts st n z j s b s).2.2.2.2.1 ⟨rfl, hbt⟩
        exact ⟨fun _ => hk12 kk (by omega) (by omega), fun _ => this⟩
      · rw [(t2_facts st n z j s b s).2.2.2.1 (fun h => hbt h.2), ← hps, L.cont kk hkm]
        constructor
        · rintro ⟨h0, hq⟩
          have := hlo (kk - 1) (by omega); have := hhi kk (Nat.le_refl _) hkm; omega
        · intro hq
          have hk2' : kk < k2 := by
            apply Classical.byContradiction; intro h; have := hk2 kk (by omega) hkm; omega
          have hne : kk ≠ k1 := fun h => hbt (hb.mpr ⟨h, by omega⟩)
          have := hk12 (kk - 1) (by omega) (by omega)
          exact ⟨by omega, by omega⟩
  · intro o ho h0
    by_cases h1 : o < s ∨ e < o
    · rw [hout o ho h1] at h0
      exact (t2_facts st n z j s b o).2.2.2.2.2 h0
    · exact absurd h0 (hin o (by omega) (by omega))
  · intro o h1 h2
    by_cases hos : s ≤ o
    · exact hin o hos h2
    · intro h0
      rw [hout o (by omega) (Or.inl (by omega))] at h0
      have hz := (t2_facts st n z j s b o).2.2.2.2.2 h0
      rcases hs with h | ⟨hk0, h⟩
      · omega
      · have := hlo (kk - 1) (by omega)
        obtain ⟨i0, hi0, hp0⟩ := L.used (kk - 1) (by omega) o (by omega) (by omega)
        have := L.used_ne i0 (by omega)
        rw [hp0] at this
        exact this hz

/-- `quotient_shift_in` from offset `s` on a table whose cells are `T`, with
an empty offset at or after `s`: the result, by cell. -/
theorem add_shift {cfg : Quotient} (F : Frame cfg n z) (st2 : Array UInt16) (T : Nat → UInt16)
    (hc2 : ∀ o, o < n → cell st2 n z o = T o) (hsz : n ≤ st2.size) (s e0 : Nat) (hse0 : s ≤ e0)
    (he0 : e0 < n) (hfree : T e0 &&& 7 = 0) (entry : UInt16) (fuel : Nat) (hf : n + 2 ≤ fuel) :
    ∃ st3 e, quotient_shift_in st2 (qfSlots cfg - 1) (slotU n z s) entry fuel = some ((), st3) ∧
      st3.size = st2.size ∧ s ≤ e ∧ e ≤ e0 ∧ T e &&& 7 = 0 ∧
      (∀ o, s ≤ o → o < e → T o &&& 7 ≠ 0) ∧
      (∀ o, o < n → (o < s ∨ e < o) → cell st3 n z o = T o) ∧
      cell st3 n z s = entry ||| (T s &&& 1) ∧
      (∀ o, s < o → o ≤ e → cell st3 n z o = sh (T (o - 1)) ||| (T o &&& 1)) ∧
      (∀ i, n ≤ i → st3.getD i 0 = st2.getD i 0) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := first_free T (e0 - s) s
    (by rw [show s + (e0 - s) = e0 by omega]; exact hfree)
  obtain ⟨st3, s', c', hrun, hsz3, hat, hmid, hout, htail⟩ :=
    shift_in_loop F (e - s) st2 s entry fuel
      (fun t ht => by rw [hc2 _ (by omega)]; exact h4 _ (by omega) (by omega))
      (by rw [hc2 _ (by omega), show s + (e - s) = e by omega]; exact h3)
      (by omega) hsz (by omega)
  refine ⟨st3, e, ?_, hsz3, h1, by omega, h3, h4, ?_, ?_, ?_, htail⟩
  · unfold quotient_shift_in
    simp only [hrun, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  · intro o ho hne
    rw [hout o ho (by omega), hc2 o ho]
  · rw [hat, hc2 s (by omega)]
  · intro o ho1 ho2
    have := hmid (o - s) (by omega) (by omega)
    rw [show s + (o - s) = o by omega] at this
    rw [this, hc2 _ (by omega), hc2 _ (by omega)]

private theorem or1_self (v : UInt16) (h : v &&& 1 ≠ 0) : v ||| 1 = v := by
  bv_decide (config := { timeout := 120 })

private theorem or1_bits (v : UInt16) :
    (v ||| 1) &&& 2 = v &&& 2 ∧ (v ||| 1) &&& 4 = v &&& 4 ∧ (v ||| 1) &&& 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

private theorem b_join (v : UInt16) (h4 : v &&& 4 = 0) (h2 : v &&& 2 = 0) (h1 : v &&& 1 = 0) :
    v &&& 7 = 0 := by
  bv_decide (config := { timeout := 120 })

private theorem b7_2 (v : UInt16) (h : v &&& 7 = 0) : v &&& 2 = 0 := by
  bv_decide (config := { timeout := 120 })

theorem t2_other (st : Array UInt16) (n z j s : Nat) (b : Bool) (o : Nat) (hj : o ≠ j)
    (hs : ¬ (o = s ∧ b = true)) : t2 st n z j s b o = cell st n z o := by
  unfold t2
  rw [if_neg hj, if_neg hs, UInt16.or_zero, UInt16.or_zero]

theorem t2_run (st : Array UInt16) (n z j s : Nat) (b : Bool) (o : Nat)
    (hocc : cell st n z j &&& 1 ≠ 0) :
    t2 st n z j s b o = if o = s ∧ b = true then cell st n z o ||| 2 else cell st n z o := by
  unfold t2
  have h1 : cell st n z o ||| (if o = j then 1 else 0) = cell st n z o := by
    by_cases hoj : o = j
    · rw [if_pos hoj, hoj]; exact or1_self _ hocc
    · rw [if_neg hoj, UInt16.or_zero]
  rw [h1]
  split
  · rfl
  · rw [UInt16.or_zero]

theorem t2_norun (st : Array UInt16) (n z j s : Nat) (o : Nat) :
    t2 st n z j s false o = if o = j then cell st n z o ||| 1 else cell st n z o := by
  have hb : ¬ (o = s ∧ false = true) := fun h => absurd h.2 (by decide)
  unfold t2
  rw [if_neg hb, UInt16.or_zero]
  split
  · rfl
  · rw [UInt16.or_zero]

theorem t2_free (L : Layout st n z m Q P R) (j s : Nat) (b : Bool) (o : Nat) (ho : o < n)
    (h : t2 st n z j s b o &&& 7 = 0) : cell st n z o = 0 := by
  obtain ⟨-, h4, h1, h2, h2', -⟩ := t2_facts st n z j s b o
  apply L.meta_zero o ho
  have hnb : ¬ (o = s ∧ b = true) := fun hb => h2' hb (b7_2 _ h)
  apply b_join
  · rw [← h4]; exact b7_4 _ h
  · rw [← h2 hnb]; exact b7_2 _ h
  · apply Classical.byContradiction
    intro hne
    exact h1.mpr (Or.inr hne) (b7_1 _ h)

theorem t2_used (st : Array UInt16) (n z j s : Nat) (b : Bool) (hcj : cell st n z j ≠ 0)
    (hbs : b = true → cell st n z s ≠ 0) (o : Nat) (h : t2 st n z j s b o &&& 7 ≠ 0) :
    cell st n z o ≠ 0 := by
  intro h0
  apply h
  by_cases hb : o = s ∧ b = true
  · exact absurd (hb.1 ▸ h0) (hbs hb.2)
  · rw [t2_other st n z j s b o (fun hoj => hcj (hoj ▸ h0)) hb, h0]; rfl

theorem frame_idx_ne {cfg : Quotient} (F : Frame cfg n z) (o o' : Nat) (ho : o < n) (ho' : o' < n)
    (hne : o ≠ o') : (z + o) % n ≠ (z + o') % n := by
  intro h
  exact hne (slot_inj F o o' ho ho' (by unfold slotU; rw [h]))

theorem addOut_size (storage st3 : Array UInt16) (cfg : Quotient) :
    (addOut storage st3 cfg).size = st3.size := by
  unfold addOut
  rw [Array.size_setIfInBounds, Array.size_setIfInBounds]

/-- Marking an occupied slot occupied changes nothing. -/
theorem set_or_self (a : Array UInt16) (i : Nat) (h : a.getD i 0 &&& 1 ≠ 0) :
    a.setIfInBounds i (a.getD i 0 ||| 1) = a := by
  rw [or1_self _ h]
  apply Array.ext_getElem?
  intro k
  rw [Array.getElem?_setIfInBounds]
  split
  · rename_i hik
    subst hik
    split
    · rename_i hi
      simp [hi]
    · rename_i hi
      simp [hi]
  · rfl

/-- `quotient_run_start_view` after `quotient_add` marks an unoccupied but
used offset `j` occupied: it returns the slot after the last fingerprint
with a smaller quotient. -/
theorem run_start_norun {cfg : Quotient} (F : Frame cfg n z) (L : Layout st n z m Q P R)
    (st1 : Array UInt16) (j k c' : Nat)
    (hc : ∀ o, cell st1 n z o &&& 2 = cell st n z o &&& 2)
    (h4 : ∀ o, cell st1 n z o &&& 4 = cell st n z o &&& 4)
    (ho : ∀ o, o < n → o ≠ j → cell st1 n z o &&& 1 = cell st n z o &&& 1)
    (hj : cell st1 n z j &&& 1 ≠ 0) (hjn : j < n) (hk : k ≤ m)
    (hlo : ∀ i, i < k → Q i < j) (hhi : ∀ i, k ≤ i → i < m → j ≤ Q i)
    (hc' : c' < k) (hpc' : P c' = j) (fuel : Nat) (hf : 2 * n + 2 ≤ fuel) :
    quotient_run_start_view st1 (qfSlots cfg - 1) (slotU n z j) fuel =
      some (slotU n z (P (k - 1) + 1)) := by
  have hn0 := F.two_le
  have hmn := L.m_lt (by omega)
  obtain ⟨c, hcc, hpc, hrest⟩ := L.cluster_start c' (by omega)
  have hcontig : ∀ t, c + t ≤ c' → P (c + t) = P c + t :=
    contig_add P c c' (fun i h1 h2 => (hrest i h1 h2).1)
  have hpk : P c' = P c + (c' - c) := by
    have := hcontig (c' - c) (by omega); rwa [show c + (c' - c) = c' by omega] at this
  have h1 : quotient_run_start_view.loop1 st1 (qfSlots cfg - 1) (slotU n z j) fuel =
      some (slotU n z (P c)) := by
    have := rs_loop1 F st1 (j - P c) (P c) fuel
      (fun t ht => by
        rw [h4, show P c + t + 1 = P c + (t + 1) by omega, ← hcontig (t + 1) (by omega)]
        exact (L.shifted _ (by omega)).mpr (hrest _ (by omega) (by omega)).2)
      (by
        rw [h4]
        apply Classical.byContradiction; intro hne
        exact (L.shifted c (by omega)).mp hne hpc)
      (by omega)
    rwa [show P c + (j - P c) = j by omega] at this
  have h2 := rs_loop2 F L j k hc ho hjn hk hlo hhi hj (k - c) c fuel (Nat.le_refl _) (by omega)
    (fun i hi1 hi2 => by
      by_cases hic : i ≤ c'
      · exact (hrest i hi1 hic).1
      · have hq := hlo i hi2
        have hp := L.p_le c' (i - 1) (by omega) (by omega)
        have := L.pstep_hi (i - 1) (by omega) (by rw [show i - 1 + 1 = i by omega]; omega)
        rwa [show i - 1 + 1 = i by omega] at this)
    (by omega)
  unfold quotient_run_start_view
  simp only [h1, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [← hpc] at h2
  rw [h2]
  rfl

theorem mkEntry_false (r : UInt16) (s j : Nat) :
    mkEntry r false (decide (s ≠ j)) = if s = j then r <<< 3 else r <<< 3 ||| 4 := by
  by_cases h : s = j <;> simp [mkEntry, h]

theorem mkEntry_true (r : UInt16) (s j : Nat) :
    mkEntry r true (decide (s ≠ j)) = if s = j then r <<< 3 ||| 2 else r <<< 3 ||| 2 ||| 4 := by
  by_cases h : s = j <;> simp [mkEntry, h]

theorem entry_conv {cfg : Quotient} (F : Frame cfg n z) (hash : UInt64) (j s : Nat) (hjn : j < n)
    (hsn : s < n) (hjq : slotU n z j = qfQuot cfg hash) (base : UInt16) :
    (if slotU n z s = qfQuot cfg hash then base else base ||| 4) =
      if s = j then base else base ||| 4 := by
  by_cases h : s = j
  · rw [if_pos h, if_pos (by rw [h]; exact hjq)]
  · rw [if_neg h, if_neg (fun hh => h (slot_inj F s j hsn hjn (hh.trans hjq.symm)))]

/-- What a successful `quotient_add` establishes in the frame of an empty
slot `z` that stays empty: the new storage is the layout with the
fingerprint added, the count is one more, no slot became zero, and the
slots from the key's canonical offset `j` to an offset `e` that was empty
are now all non-zero. -/
def AddOk (st : Array UInt16) (cfg : Quotient) (hash : UInt64) (fuel n z m : Nat)
    (Q : Nat → Nat) (R : Nat → UInt16) (j : Nat) : Prop :=
  ∃ st' Q' P' R' e, quotient_add st cfg hash fuel = some (.Ok true, st') ∧
    st'.size = st.size ∧ Layout st' n z (m + 1) Q' P' R' ∧
    qfCount st' cfg = qfCount st cfg + 1 ∧
    (∀ q' r', mult n z (m + 1) Q' R' q' r' = mult n z m Q R q' r' +
      (if decide ((z + j) % n = q'.toNat ∧ qfRem cfg hash = r') then 1 else 0)) ∧
    (∀ o, o < n → cell st' n z o = 0 → cell st n z o = 0) ∧
    j ≤ e ∧ e < n ∧ cell st n z e = 0 ∧ (∀ o, j ≤ o → o ≤ e → cell st' n z o ≠ 0)

theorem add_finish (L : Layout st n z m Q P R) (cfg : Quotient) (hash : UInt64) (fuel j : Nat)
    (hr : (qfRem cfg hash <<< 3) >>> 3 = qfRem cfg hash) (hj1 : 1 ≤ j) (k1 k2 : Nat)
    (hk1 : ∀ i, i < k1 → Q i < j) (hk12 : ∀ i, k1 ≤ i → i < k2 → Q i = j)
    (hk2 : ∀ i, k2 ≤ i → i < m → j < Q i) (hk2m : k2 ≤ m)
    (st' : Array UInt16) (kk s e : Nat) (b : Bool)
    (hcode : quotient_add st cfg hash fuel = some (.Ok true, st')) (hsize : st'.size = st.size)
    (hcount : qfCount st' cfg = qfCount st cfg + 1) (hk : k1 ≤ kk) (hkk2 : kk ≤ k2)
    (hrlo : ∀ i, k1 ≤ i → i < kk → R i < qfRem cfg hash) (hrhi : kk < k2 → qfRem cfg hash ≤ R kk)
    (hb : b = true ↔ (kk = k1 ∧ k1 < k2))
    (hs : s = j ∨ (0 < kk ∧ s = P (kk - 1) + 1)) (hsj : j ≤ s) (hsp : 0 < kk → P (kk - 1) < s)
    (hse : s ≤ e) (hen : e < n) (hused : ∀ o, s ≤ o → o < e → cell st n z o ≠ 0)
    (hfree : cell st n z e = 0)
    (hout : ∀ o, o < n → (o < s ∨ e < o) → cell st' n z o = t2 st n z j s b o)
    (hat : cell st' n z s = mkEntry (qfRem cfg hash) (decide (kk ≠ k1)) (decide (s ≠ j)) |||
      (t2 st n z j s b s &&& 1))
    (hmid : ∀ o, s < o → o ≤ e →
      cell st' n z o = sh (t2 st n z j s b (o - 1)) ||| (t2 st n z j s b o &&& 1)) :
    AddOk st cfg hash fuel n z m Q R j := by
  obtain ⟨hL, hX1, hX2⟩ := insert_frame L j (qfRem cfg hash) hr hj1 k1 k2 kk s e b hk1 hk12 hk2
    hk hkk2 hk2m hrlo hrhi hb hs hsj hsp hse hen hused hfree hout hat hmid
  exact ⟨st', _, _, _, e, hcode, hsize, hL, hcount,
    fun q' r' => mult_ins n z m Q R kk j _ (by omega) q' r', hX1, by omega, hen, hfree, hX2⟩

theorem add_slow {cfg : Quotient} (F : Frame cfg n z) (L : Layout st n z m Q P R) (hash : UInt64)
    (fuel : Nat) (had : qfAdequate st cfg) (j : Nat)
    (hr : (qfRem cfg hash <<< 3) >>> 3 = qfRem cfg hash) (hj1 : 1 ≤ j) (k1 k2 : Nat)
    (hk1 : ∀ i, i < k1 → Q i < j) (hk12 : ∀ i, k1 ≤ i → i < k2 → Q i = j)
    (hk2 : ∀ i, k2 ≤ i → i < m → j < Q i) (hk2m : k2 ≤ m)
    (hcj : cell st n z j ≠ 0) (e0 : Nat) (he0n : e0 < n) (he0 : cell st n z e0 = 0)
    (st2 : Array UInt16) (kk s : Nat) (b : Bool)
    (hc2 : ∀ o, o < n → cell st2 n z o = t2 st n z j s b o) (hsz2 : st2.size = st.size)
    (hse0 : s ≤ e0) (hbs : b = true → cell st n z s ≠ 0) (hk : k1 ≤ kk) (hkk2 : kk ≤ k2)
    (hrlo : ∀ i, k1 ≤ i → i < kk → R i < qfRem cfg hash) (hrhi : kk < k2 → qfRem cfg hash ≤ R kk)
    (hb : b = true ↔ (kk = k1 ∧ k1 < k2))
    (hs : s = j ∨ (0 < kk ∧ s = P (kk - 1) + 1)) (hsj : j ≤ s) (hsp : 0 < kk → P (kk - 1) < s)
    (hcode : ∀ st3, quotient_shift_in st2 (qfSlots cfg - 1) (slotU n z s)
        (mkEntry (qfRem cfg hash) (decide (kk ≠ k1)) (decide (s ≠ j))) fuel = some ((), st3) →
      quotient_add st cfg hash fuel = some (.Ok true, addOut st st3 cfg))
    (hf : n + 2 ≤ fuel) : AddOk st cfg hash fuel n z m Q R j := by
  have hv := F.hv
  have hn := F.hn
  obtain ⟨hsz', -, -⟩ := qf_layout st cfg hv had
  have hsz : n + 2 ≤ st.size := by rw [hn]; exact hsz'
  have hT0 : t2 st n z j s b e0 &&& 7 = 0 := by
    rw [t2_other st n z j s b e0 (fun h => hcj (by rw [← h]; exact he0))
      (fun h => hbs h.2 (by rw [← h.1]; exact he0)), he0]
    rfl
  obtain ⟨st3, e, hsh, hsz3, hse, hee0, hTe, hTu, hout, hat, hmid, -⟩ :=
    add_shift F st2 (t2 st n z j s b) hc2 (by omega) s e0 hse0 he0n hT0
      (mkEntry (qfRem cfg hash) (decide (kk ≠ k1)) (decide (s ≠ j))) fuel hf
  have hao : ∀ o, cell (addOut st st3 cfg) n z o = cell st3 n z o := by
    intro o; rw [hn]; exact addOut_cell st st3 cfg hv z o
  exact add_finish L cfg hash fuel j hr hj1 k1 k2 hk1 hk12 hk2 hk2m (addOut st st3 cfg) kk s e b
    (hcode st3 hsh) (by rw [addOut_size, hsz3, hsz2])
    (count_store st3 cfg _ hv (by rw [hsz3, hsz2]; exact hsz')) hk hkk2 hrlo hrhi hb hs hsj hsp
    hse (by omega) (fun o h1 h2 => t2_used st n z j s b hcj hbs o (hTu o h1 h2))
    (t2_free L j s b e (by omega) hTe) (fun o ho hne => by rw [hao]; exact hout o ho hne)
    (by rw [hao]; exact hat) (fun o h1 h2 => by rw [hao]; exact hmid o h1 h2)

/-- **`quotient_add` in one frame.** If the slot `z` is empty, the key's
canonical slot is at offset `j ≥ 1` from it, and some offset from `j` up to
the end of the frame is empty (so the insertion does not reach `z`), then
with room left and fuel `2 * slots + 2` the call returns `.Ok true` and
`AddOk` holds. -/
theorem add_frame {cfg : Quotient} (F : Frame cfg n z) (L : Layout st n z m Q P R)
    (hash : UInt64) (fuel : Nat) (had : qfAdequate st cfg)
    (hroom : qfCount st cfg < qfSlots cfg - 1)
    (j : Nat) (hj1 : 1 ≤ j) (hjn : j < n) (hjq : slotU n z j = qfQuot cfg hash)
    (e0 : Nat) (he0j : j ≤ e0) (he0n : e0 < n) (he0 : cell st n z e0 = 0)
    (hf : 2 * n + 2 ≤ fuel) : AddOk st cfg hash fuel n z m Q R j := by
  have hv := F.hv
  have hn := F.hn
  obtain ⟨hsz', -, -⟩ := qf_layout st cfg hv had
  have hsz : n + 2 ≤ st.size := by rw [hn]; exact hsz'
  have hn0 := F.two_le
  have hmn := L.m_lt (by omega)
  have hr : (qfRem cfg hash <<< 3) >>> 3 = qfRem cfg hash := (qfRemOf_entry cfg _ hv).1
  have hqn : (qfQuot cfg hash).toNat = (z + j) % n := by rw [← hjq, slot_toNat F]
  have hhome : st.getD (qfQuot cfg hash).toNat 0 = cell st n z j := by rw [hqn]; rfl
  obtain ⟨k1, hk1m, hk1, hk1hi⟩ := L.split j
  obtain ⟨k2, hk2m, hk2lo, hk2hi⟩ := L.split (j + 1)
  have hk12le : k1 ≤ k2 := by
    apply Classical.byContradiction; intro h
    have := hk1 k2 (by omega); have := hk2hi k2 (Nat.le_refl _) (by omega); omega
  have hk12 : ∀ i, k1 ≤ i → i < k2 → Q i = j := by
    intro i h1 h2; have := hk1hi i h1 (by omega); have := hk2lo i h2; omega
  have hk2 : ∀ i, k2 ≤ i → i < m → j < Q i := by
    intro i h1 h2; have := hk2hi i h1 h2; omega
  by_cases hmeta : st.getD (qfQuot cfg hash).toNat 0 &&& 7 = 0
  · have hcell0 : cell st n z j = 0 := L.meta_zero j hjn (by rw [← hhome]; exact hmeta)
    have hkeq : k1 = k2 := by
      apply Classical.byContradiction; intro h
      have := (L.occ j hjn).mpr ⟨k1, by omega, hk12 k1 (Nat.le_refl _) (by omega)⟩
      rw [hcell0] at this; exact this rfl
    have hcA : ∀ o, o < n → o ≠ j → cell (qfAddEmpty st cfg hash) n z o = cell st n z o := by
      intro o ho hne
      have hlt : (z + o) % n < n := Nat.mod_lt _ (by omega)
      unfold cell
      exact qfAddEmpty_other st cfg hash hv had _
        (by rw [hqn]; exact frame_idx_ne F o j ho hjn hne) (by rw [← hn]; omega)
        (by rw [← hn]; omega)
    apply add_finish L cfg hash fuel j hr hj1 k1 k2 hk1 hk12 hk2 hk2m (qfAddEmpty st cfg hash)
      k1 j j false (quotient_add_empty_home st cfg hash fuel hv had hroom hmeta)
      (qfAddEmpty_size st cfg hash) (qfAddEmpty_count st cfg hash hv had) (Nat.le_refl _) hk12le
      (fun i h1 h2 => by omega) (fun h => by omega)
      ⟨fun h => absurd h (by decide), fun h => by omega⟩ (Or.inl rfl) (Nat.le_refl _) ?_
      (Nat.le_refl _) hjn (fun o h1 h2 => by omega) hcell0 ?_ ?_ (fun o h1 h2 => by omega)
    · intro h0
      apply Classical.byContradiction; intro hge
      have := hk1 (k1 - 1) (by omega)
      obtain ⟨i0, hi0, hp0⟩ := L.used (k1 - 1) (by omega) j (by omega) (by omega)
      have := L.used_ne i0 (by omega)
      rw [hp0, hcell0] at this; exact this rfl
    · intro o ho hne
      rw [hcA o ho (by omega),
        t2_other st n z j j false o (by omega) (fun h => absurd h.2 (by decide))]
    · have hh : cell (qfAddEmpty st cfg hash) n z j = (qfRem cfg hash <<< 3) ||| 1 := by
        unfold cell; rw [← hqn]; exact qfAddEmpty_home st cfg hash hv had
      have hd1 : decide (k1 ≠ k1) = false := decide_eq_false (fun h => h rfl)
      have hd2 : decide (j ≠ j) = false := decide_eq_false (fun h => h rfl)
      have h1 : ((0 : UInt16) ||| 1) &&& 1 = 1 := by decide
      rw [hh, t2_norun, if_pos rfl, hcell0, hd1, hd2, h1]
      rfl
  · have hcj : cell st n z j ≠ 0 := by
      intro h0; apply hmeta; rw [hhome, h0]; rfl
    obtain ⟨st1, hst1⟩ : ∃ st1, st1 = st.setIfInBounds (qfQuot cfg hash).toNat
        (st.getD (qfQuot cfg hash).toNat 0 ||| 1) := ⟨_, rfl⟩
    by_cases hocc : st.getD (qfQuot cfg hash).toNat 0 &&& 1 = 0
    · have hoccj : cell st n z j &&& 1 = 0 := by rw [← hhome]; exact hocc
      have hkeq : k1 = k2 := by
        apply Classical.byContradiction; intro h
        exact (L.occ j hjn).mpr ⟨k1, by omega, hk12 k1 (Nat.le_refl _) (by omega)⟩ hoccj
      obtain ⟨c', hc'm, hpc'⟩ : ∃ c', c' < m ∧ P c' = j := by
        apply Classical.byContradiction; intro hno
        exact hcj (L.unused j hjn (fun i hi heq => hno ⟨i, hi, heq⟩))
      have hqc' : Q c' < j := by
        have h1 := L.q_le_p c' hc'm
        have h2 : Q c' ≠ j := fun h => (L.occ j hjn).mpr ⟨c', hc'm, h⟩ hoccj
        omega
      have hc'k : c' < k1 := by
        apply Classical.byContradiction; intro h; have := hk1hi c' (by omega) hc'm; omega
      have hqlt : (z + j) % n < n := Nat.mod_lt _ (by omega)
      have hidx : ∀ x, st1.getD x 0 =
          if x = (qfQuot cfg hash).toNat then st.getD x 0 ||| 1 else st.getD x 0 := by
        intro x
        rw [hst1]
        by_cases hx : x = (qfQuot cfg hash).toNat
        · rw [if_pos hx, hx]; exact getD_set_eq' st _ _ (by rw [hqn]; omega)
        · rw [if_neg hx]; exact getD_set_ne' st _ _ _ (fun h => hx h.symm)
      have hcell1 : ∀ o, cell st1 n z o =
          if (z + o) % n = (qfQuot cfg hash).toNat then cell st n z o ||| 1
          else cell st n z o := fun o => hidx _
      have hb2 : ∀ o, cell st1 n z o &&& 2 = cell st n z o &&& 2 := by
        intro o; rw [hcell1]; split
        · exact (or1_bits _).1
        · rfl
      have hb4 : ∀ o, cell st1 n z o &&& 4 = cell st n z o &&& 4 := by
        intro o; rw [hcell1]; split
        · exact (or1_bits _).2.1
        · rfl
      have hb1 : ∀ o, o < n → o ≠ j → cell st1 n z o &&& 1 = cell st n z o &&& 1 := by
        intro o ho hne
        rw [hcell1, if_neg (by rw [hqn]; exact frame_idx_ne F o j ho hjn hne)]
      have hbj : cell st1 n z j &&& 1 ≠ 0 := by
        rw [hcell1, if_pos hqn.symm]; exact (or1_bits _).2.2
      have hrs := run_start_norun F L st1 j k1 c' hb2 hb4 hb1 hbj hjn hk1m hk1 hk1hi hc'k hpc'
        fuel hf
      rw [hjq] at hrs
      have hpk := L.p_le c' (k1 - 1) (by omega) (by omega)
      have hse0 : P (k1 - 1) + 1 ≤ e0 := by
        apply Classical.byContradiction; intro h
        have := hk1 (k1 - 1) (by omega)
        obtain ⟨i0, hi0, hp0⟩ := L.used (k1 - 1) (by omega) e0 (by omega) (by omega)
        have := L.used_ne i0 (by omega)
        rw [hp0] at this; exact this he0
      have hc2 : ∀ o, o < n → cell st1 n z o = t2 st n z j (P (k1 - 1) + 1) false o := by
        intro o ho
        rw [hcell1, t2_norun]
        by_cases hoj : o = j
        · rw [if_pos (by rw [hoj]; exact hqn.symm), if_pos hoj]
        · rw [if_neg (by rw [hqn]; exact frame_idx_ne F o j ho hjn hoj), if_neg hoj]
      apply add_slow F L hash fuel had j hr hj1 k1 k2 hk1 hk12 hk2 hk2m hcj e0 he0n he0 st1 k1
        (P (k1 - 1) + 1) false hc2 (by rw [hst1, Array.size_setIfInBounds]) hse0
        (fun h => absurd h (by decide)) (Nat.le_refl _) hk12le (fun i h1 h2 => by omega)
        (fun h => by omega) ⟨fun h => absurd h (by decide), fun h => by omega⟩
        (Or.inr ⟨by omega, rfl⟩) (by omega) (fun _ => by omega) ?_ (by omega)
      intro st3 hsh
      have hd1 : decide (k1 ≠ k1) = false := decide_eq_false (fun h => h rfl)
      rw [hd1, mkEntry_false,
        ← entry_conv F hash j (P (k1 - 1) + 1) hjn (by omega) hjq] at hsh
      exact add_code st cfg hash fuel hv had hroom hmeta _ _ st1 st1 st3 _ hst1 hrs
        (Or.inl ⟨hocc, rfl, rfl, rfl⟩) hsh
    · have hst1' : st1 = st := by rw [hst1]; exact set_or_self st _ hocc
      have hoccj : cell st n z j &&& 1 ≠ 0 := by rw [← hhome]; exact hocc
      have hk12lt : k1 < k2 := by
        obtain ⟨a, ha, hqa⟩ := (L.occ j hjn).mp hoccj
        have : k1 ≤ a := by
          apply Classical.byContradiction; intro h; have := hk1 a (by omega); omega
        have : a < k2 := by
          apply Classical.byContradiction; intro h; have := hk2 a (by omega) ha; omega
        omega
      have hqk1 := hk12 k1 (Nat.le_refl _) hk12lt
      have hrs := run_start_spec F L j k1 (by omega) hk1 hqk1 hk1hi fuel hf
      rw [hjq, ← hst1'] at hrs
      obtain ⟨o, hfl, hres⟩ := find_spec F L (qfRem cfg hash) k1 (k2 - 1) (by omega)
        (fun i h1 h2 => by rw [hk12 i h1 (by omega), hqk1])
        (fun h => by
          have := hk2 (k2 - 1 + 1) (by omega) h
          have := hk12 (k2 - 1) (by omega) (by omega); omega)
        (k2 - 1 - k1 + 1) k1 fuel (by omega) (Nat.le_refl _) (by omega) (by omega)
        (fun t h1 h2 => by omega)
      have hfind : quotient_find_view st1 (qfSlots cfg - 1) (slotU n z (P k1)) (qfRem cfg hash)
          fuel = some (slotU n z o) := by
        rw [hst1']; unfold quotient_find_view
        simp only [hfl, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      have hused_run : ∀ i, k1 ≤ i → i < k2 → P i < e0 := by
        intro i h1 h2
        apply Classical.byContradiction; intro h
        obtain ⟨i0, hi0, hp0⟩ := L.used i (by omega) e0 (by rw [hk12 i h1 h2]; exact he0j)
          (by omega)
        have := L.used_ne i0 (by omega)
        rw [hp0] at this; exact this he0
      have hcf : ∀ s o', o' < n → cell st1 n z o' = t2 st n z j s false o' := by
        intro s o' _
        rw [t2_run st n z j s false o' hoccj, if_neg (fun h => absurd h.2 (by decide)), hst1']
      rcases hres with ⟨kk, h1, h2, h3, h4, h5⟩ | ⟨h3, h5⟩
      · subst h3
        have hkk2 : kk < k2 := by omega
        have hpe := hused_run kk h1 hkk2
        have hqkk := hk12 kk h1 hkk2
        have hsj : j ≤ P kk := by have := L.q_le_p kk (by omega); omega
        have hs : P kk = j ∨ (0 < kk ∧ P kk = P (kk - 1) + 1) := by
          by_cases h0 : kk = 0
          · left; have := L.p0 (by omega); rw [h0] at hqkk ⊢; omega
          · by_cases hq : Q kk ≤ P (kk - 1)
            · right
              have := L.pstep_hi (kk - 1) (by omega)
                (by rw [show kk - 1 + 1 = kk by omega]; exact hq)
              rw [show kk - 1 + 1 = kk by omega] at this
              exact ⟨by omega, this⟩
            · left
              have := L.pstep_lo (kk - 1) (by omega)
                (by rw [show kk - 1 + 1 = kk by omega]; omega)
              rw [show kk - 1 + 1 = kk by omega] at this; omega
        have hsp : 0 < kk → P (kk - 1) < P kk := by
          intro h0
          have := L.p_step (kk - 1) (by omega)
          rwa [show kk - 1 + 1 = kk by omega] at this
        by_cases hkk1 : kk = k1
        · rw [hkk1] at h4 hpe hs hsj hsp hfind
          apply add_slow F L hash fuel had j hr hj1 k1 k2 hk1 hk12 hk2 hk2m hcj e0 he0n he0
            (st1.setIfInBounds (slotU n z (P k1)).toNat
              (st1.getD (slotU n z (P k1)).toNat 0 ||| 2)) k1 (P k1) true ?_
            (by rw [Array.size_setIfInBounds, hst1']) (by omega)
            (fun _ => L.used_ne k1 (by omega)) (Nat.le_refl _) (by omega)
            (fun i a b => by omega) (fun _ => h4) ⟨fun _ => ⟨rfl, hk12lt⟩, fun _ => rfl⟩ hs hsj hsp
            ?_ (by omega)
          · intro o' ho'
            rw [t2_run st n z j (P k1) true o' hoccj]
            by_cases hos : o' = P k1
            · rw [if_pos ⟨hos, rfl⟩, hos, cell_set_eq F st1 (P k1) _ (by rw [hst1']; omega),
                cell_slot F, hst1']
            · rw [if_neg (fun h => hos h.1),
                cell_set_ne F st1 (P k1) o' _ (L.plt k1 (by omega)) ho' (fun h => hos h.symm),
                hst1']
          · intro st3 hsh
            have hd1 : decide (k1 ≠ k1) = false := decide_eq_false (fun h => h rfl)
            rw [hd1, mkEntry_false,
              ← entry_conv F hash j (P k1) hjn (L.plt k1 (by omega)) hjq] at hsh
            exact add_code st cfg hash fuel hv had hroom hmeta (slotU n z (P k1))
              (slotU n z (P k1)) st1 _ st3 (qfRem cfg hash <<< 3) hst1 hrs
              (Or.inr (Or.inl ⟨hocc, hfind, rfl, rfl, rfl⟩)) hsh
        · apply add_slow F L hash fuel had j hr hj1 k1 k2 hk1 hk12 hk2 hk2m hcj e0 he0n he0 st1 kk
            (P kk) false (hcf (P kk)) (by rw [hst1']) (by omega) (fun h => absurd h (by decide))
            h1 (by omega) h5 (fun _ => h4)
            ⟨fun h => absurd h (by decide), fun h => absurd h.1 hkk1⟩ hs hsj hsp ?_ (by omega)
          intro st3 hsh
          have hd1 : decide (kk ≠ k1) = true := decide_eq_true hkk1
          rw [hd1, mkEntry_true,
            ← entry_conv F hash j (P kk) hjn (L.plt kk (by omega)) hjq] at hsh
          have hne : slotU n z (P kk) ≠ slotU n z (P k1) := fun h => by
            have := slot_inj F _ _ (L.plt kk (by omega)) (L.plt k1 (by omega)) h
            have := L.p_lt k1 kk (by omega) (by omega); omega
          exact add_code st cfg hash fuel hv had hroom hmeta (slotU n z (P k1))
            (slotU n z (P kk)) st1 st1 st3 ((qfRem cfg hash <<< 3) ||| 2) hst1 hrs
            (Or.inr (Or.inr ⟨hocc, hfind, hne, rfl, rfl⟩)) hsh
      · subst h3
        have hpe := hused_run (k2 - 1) (by omega) (by omega)
        have hqe := hk12 (k2 - 1) (by omega) (by omega)
        have hqpe := L.q_le_p (k2 - 1) (by omega)
        apply add_slow F L hash fuel had j hr hj1 k1 k2 hk1 hk12 hk2 hk2m hcj e0 he0n he0 st1 k2
          (P (k2 - 1) + 1) false (hcf (P (k2 - 1) + 1)) (by rw [hst1']) (by omega)
          (fun h => absurd h (by decide)) (by omega) (Nat.le_refl _)
          (fun i a b => h5 i a (by omega)) (fun h => by omega)
          ⟨fun h => absurd h (by decide), fun h => by omega⟩ (Or.inr ⟨by omega, rfl⟩) (by omega)
          (fun _ => by omega) ?_ (by omega)
        intro st3 hsh
        have hd1 : decide (k2 ≠ k1) = true := decide_eq_true (by omega)
        rw [hd1, mkEntry_true,
          ← entry_conv F hash j (P (k2 - 1) + 1) hjn (by omega) hjq] at hsh
        have hp1 := L.q_le_p k1 (by omega)
        have hp2 := L.qpos k1 (by omega)
        have hp3 := L.p_le k1 (k2 - 1) (by omega) (by omega)
        have hne : slotU n z (P (k2 - 1) + 1) ≠ slotU n z (P k1) := fun h =>
          slot_ne F (P k1) (P (k2 - 1) + 1) (by omega) (by omega) (by omega) h.symm
        exact add_code st cfg hash fuel hv had hroom hmeta (slotU n z (P k1))
          (slotU n z (P (k2 - 1) + 1)) st1 st1 st3 ((qfRem cfg hash <<< 3) ||| 2) hst1 hrs
          (Or.inr (Or.inr ⟨hocc, hfind, hne, rfl, rfl⟩)) hsh

/-! ### Every frame at once -/

theorem offset_of (n z x : Nat) (hz : z < n) (hx : x < n) : ∃ o, o < n ∧ (z + o) % n = x := by
  refine ⟨(x + n - z) % n, Nat.mod_lt _ (by omega), ?_⟩
  rw [mod_frame (x + n - z) _ (by omega)]
  split
  · rw [mod_frame _ _ (by omega)]; split <;> omega
  · rw [mod_frame _ _ (by omega)]; split <;> omega

theorem reframe (n z d x : Nat) : ((z + d) % n + x) % n = (z + (d + x)) % n := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- With at least two slots to spare there is a second empty slot. -/
theorem Layout.second_free (L : Layout st n z m Q P R) (hm : m + 1 < n) :
    ∃ d, 1 ≤ d ∧ d < n ∧ cell st n z d = 0 := by
  apply Classical.byContradiction
  intro hno
  have hnz : ∀ o, 1 ≤ o → o < n → ∃ i, i < m ∧ P i = o := by
    intro o h1 h2
    apply Classical.byContradiction; intro hni
    exact hno ⟨o, h1, h2, L.unused o h2 (fun i hi heq => hni ⟨i, hi, heq⟩)⟩
  have hge : ∀ i, i < m → i + 1 ≤ P i := by
    intro i hi
    have h1 := L.p_add i 0 (by omega)
    have h2 := L.p0 (by omega)
    have h3 := L.qpos 0 (by omega)
    rw [Nat.zero_add] at h1; omega
  have hall : ∀ t, t + 1 < n → t < m ∧ P t = t + 1 := by
    intro t
    induction t with
    | zero =>
      intro h
      obtain ⟨i, hi, hp⟩ := hnz 1 (Nat.le_refl _) (by omega)
      have := hge i hi
      have hi0 : i = 0 := by omega
      rw [hi0] at hp hi
      exact ⟨hi, hp⟩
    | succ t ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨i, hi, hp⟩ := hnz (t + 2) (by omega) (by omega)
      have := hge i hi
      have hit : t < i := by
        apply Classical.byContradiction; intro hh
        have := L.p_le i t (by omega) h1; omega
      have hi1 : i = t + 1 := by omega
      rw [hi1] at hp hi
      exact ⟨hi, hp⟩
  have := (hall (n - 2) (by omega)).1
  omega

/-- With room for one more fingerprint there is an empty slot `z1` from
which the canonical slot of `q` is at an offset `j1 ≥ 1` and another empty
slot is at or after it: a frame the insertion does not wrap around. -/
theorem pick_frame {cfg : Quotient} (F : Frame cfg n z) (L : Layout st n z m Q P R)
    (hm : m + 1 < n) (q : UInt32) (hq : q.toNat < n) :
    ∃ z1 j1 e1, z1 < n ∧ st.getD z1 0 = 0 ∧ 1 ≤ j1 ∧ j1 ≤ e1 ∧ e1 < n ∧
      (z1 + j1) % n = q.toNat ∧ cell st n z1 e1 = 0 := by
  have hz := F.hz
  obtain ⟨d, hd1, hdn, hd0⟩ := L.second_free hm
  obtain ⟨jq, hjq, hjqe⟩ := offset_of n z q.toNat hz hq
  have hB : (z + d) % n < n := Nat.mod_lt _ (by omega)
  have hz0 : st.getD z 0 = 0 := by have := L.zero; rwa [cell_zero_frame st n z hz] at this
  have hback : cell st n ((z + d) % n) (n - d) = 0 := by
    unfold cell
    rw [reframe, show d + (n - d) = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    exact hz0
  by_cases h1 : 1 ≤ jq ∧ jq ≤ d
  · exact ⟨z, jq, d, hz, hz0, h1.1, h1.2, hdn, hjqe, hd0⟩
  · by_cases h0 : jq = 0
    · refine ⟨(z + d) % n, n - d, n - d, hB, hd0, by omega, Nat.le_refl _, by omega, ?_, hback⟩
      rw [reframe, show d + (n - d) = n by omega, Nat.add_mod_right, ← hjqe, h0, Nat.add_zero]
    · refine ⟨(z + d) % n, jq - d, n - d, hB, hd0, by omega, by omega, by omega, ?_, hback⟩
      rw [reframe, show d + (jq - d) = jq by omega]; exact hjqe

private theorem delta_eq (q q' : UInt32) (r r' : UInt16) (x : Nat) (hx : x = q.toNat) :
    (if decide (x = q'.toNat ∧ r = r') then 1 else 0) =
      (if q' = q ∧ r' = r then (1 : Nat) else 0) := by
  by_cases h : q' = q ∧ r' = r
  · rw [if_pos h, if_pos (decide_eq_true ⟨by rw [hx, h.1], h.2.symm⟩)]
  · rw [if_neg h, if_neg]
    intro hd
    obtain ⟨a, b⟩ := of_decide_eq_true hd
    exact h ⟨UInt32.toNat_inj.mp (a.symm.trans hx), b.symm⟩

/-- **Insert preserves the invariant and adds the fingerprint.** On a state
representing the multiset `M` of `total` fingerprints, with a valid
configuration, adequate storage, a stored count below `slots - 1` (so the
call is not `.Full`) and fuel at least `2 * slots + 2`, `quotient_add`
returns `.Ok true` and the new storage represents `M` plus one copy of the
key's fingerprint. -/
theorem quotient_add_correct (storage : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hroom : qfCount storage cfg < qfSlots cfg - 1)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    ∃ st', quotient_add storage cfg hash fuel = some (.Ok true, st') ∧ qfAdequate st' cfg ∧
      QfRep st' cfg (total + 1)
        (fun q r => M q r + if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) := by
  obtain ⟨hcount, ⟨z0, hz0, hz0e⟩, hall⟩ := hrep
  have hb := qfSlots_bounds cfg hv
  have e1' : (1 : UInt32).toNat = 1 := rfl
  have hmn : total + 1 < (qfSlots cfg).toNat := by
    have h1 := UInt32.lt_iff_toNat_lt.mp hroom
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), hcount] at h1
    omega
  have hqlt := qfQuot_lt cfg hash hv
  obtain ⟨Q0, P0, R0, L0, -⟩ := hall z0 hz0 hz0e
  obtain ⟨z1, j1, e1, hz1, hz1e, hj1, hje1, he1n, hjq1, he1⟩ :=
    pick_frame ⟨hv, rfl, hz0⟩ L0 hmn (qfQuot cfg hash) hqlt
  have F1 : Frame cfg (qfSlots cfg).toNat z1 := ⟨hv, rfl, hz1⟩
  obtain ⟨Q1, P1, R1, L1, -⟩ := hall z1 hz1 hz1e
  have hslot1 : slotU (qfSlots cfg).toNat z1 j1 = qfQuot cfg hash :=
    UInt32.toNat_inj.mp (by rw [slot_toNat F1]; exact hjq1)
  obtain ⟨st', Q', P', R', e, hadd, hsize, hL', hcount', -, hX1, hje, hen, hfree, hX2⟩ :=
    add_frame F1 L1 hash fuel had hroom j1 hj1 (by omega) hslot1 e1 hje1 he1n he1 hf
  refine ⟨st', hadd, ?_, ?_, ⟨z1, hz1, ?_⟩, ?_⟩
  · unfold qfAdequate at had ⊢; rw [hsize]; exact had
  · rw [hcount', UInt32.toNat_add, hcount, e1']; exact Nat.mod_eq_of_lt (by omega)
  · have := hL'.zero; rwa [cell_zero_frame st' _ z1 hz1] at this
  · intro z' hz' hz'e
    obtain ⟨o', ho', hoz⟩ := offset_of _ z1 z' hz1 hz'
    have hc' : cell st' (qfSlots cfg).toNat z1 o' = 0 := by unfold cell; rw [hoz]; exact hz'e
    have hold : storage.getD z' 0 = 0 := by
      have := hX1 o' ho' hc'
      unfold cell at this; rwa [hoz] at this
    have hnot : ¬ (j1 ≤ o' ∧ o' ≤ e) := fun h => hX2 o' h.1 h.2 hc'
    have F' : Frame cfg (qfSlots cfg).toNat z' := ⟨hv, rfl, hz'⟩
    obtain ⟨Q2, P2, R2, L2, hM2⟩ := hall z' hz' hold
    obtain ⟨j', e', hj'1, hj'e', he'n, hj'q, he'0⟩ : ∃ j' e', 1 ≤ j' ∧ j' ≤ e' ∧
        e' < (qfSlots cfg).toNat ∧ (z' + j') % (qfSlots cfg).toNat = (qfQuot cfg hash).toNat ∧
        cell storage (qfSlots cfg).toNat z' e' = 0 := by
      by_cases hlt : o' < j1
      · refine ⟨j1 - o', e - o', by omega, by omega, by omega, ?_, ?_⟩
        · rw [← hoz, reframe, show o' + (j1 - o') = j1 by omega]; exact hjq1
        · unfold cell
          rw [← hoz, reframe, show o' + (e - o') = e by omega]; exact hfree
      · refine ⟨j1 + (qfSlots cfg).toNat - o', e + (qfSlots cfg).toNat - o', by omega, by omega,
          by omega, ?_, ?_⟩
        · rw [← hoz, reframe,
            show o' + (j1 + (qfSlots cfg).toNat - o') = j1 + (qfSlots cfg).toNat by omega,
            ← Nat.add_assoc, Nat.add_mod_right]
          exact hjq1
        · unfold cell
          rw [← hoz, reframe,
            show o' + (e + (qfSlots cfg).toNat - o') = e + (qfSlots cfg).toNat by omega,
            ← Nat.add_assoc, Nat.add_mod_right]
          exact hfree
    have hslot' : slotU (qfSlots cfg).toNat z' j' = qfQuot cfg hash :=
      UInt32.toNat_inj.mp (by rw [slot_toNat F']; exact hj'q)
    obtain ⟨st'', Q'', P'', R'', -, hadd', -, hL'', -, hmult'', -⟩ :=
      add_frame F' L2 hash fuel had hroom j' hj'1 (by omega) hslot' e' hj'e' he'n he'0 hf
    have hst : st'' = st' := (Prod.mk.inj (Option.some.inj (hadd'.symm.trans hadd))).2
    rw [hst] at hL''
    refine ⟨Q'', P'', R'', hL'', fun q r => ?_⟩
    rw [hmult'' q r, ← hM2 q r, delta_eq (qfQuot cfg hash) q (qfRem cfg hash) r _ hj'q]

/-- **No false negatives.** After a successful `quotient_add` on a state
satisfying the invariant, `quotient_contains` of the same key answers
`true`. -/
theorem quotient_add_then_contains (storage : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hroom : qfCount storage cfg < qfSlots cfg - 1)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    ∃ st', quotient_add storage cfg hash fuel = some (.Ok true, st') ∧
      quotient_contains st' cfg hash fuel = some (.Ok true) := by
  obtain ⟨st', hadd, had', hrep'⟩ :=
    quotient_add_correct storage cfg hash fuel total M hv had hrep hroom hf
  refine ⟨st', hadd, ?_⟩
  rw [quotient_contains_correct st' cfg hash fuel _ _ hv had' hrep' hf, if_pos ⟨rfl, rfl⟩]
  exact congrArg (fun b => some (Result_Bool_Error.Ok b)) (decide_eq_true (by omega))

/-- **Persistence.** A key that `quotient_contains` finds before a
successful `quotient_add` of any key is still found after it. -/
theorem quotient_add_preserves_contains (storage : Array UInt16) (cfg : Quotient)
    (hash other : UInt64) (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hroom : qfCount storage cfg < qfSlots cfg - 1)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hfound : quotient_contains storage cfg other fuel = some (.Ok true)) :
    ∃ st', quotient_add storage cfg hash fuel = some (.Ok true, st') ∧
      quotient_contains st' cfg other fuel = some (.Ok true) := by
  obtain ⟨st', hadd, had', hrep'⟩ :=
    quotient_add_correct storage cfg hash fuel total M hv had hrep hroom hf
  refine ⟨st', hadd, ?_⟩
  rw [quotient_contains_correct storage cfg other fuel _ _ hv had hrep hf] at hfound
  have hpos : 0 < M (qfQuot cfg other) (qfRem cfg other) := by
    have := Option.some.inj hfound
    exact of_decide_eq_true (Result_Bool_Error.Ok.inj this)
  rw [quotient_contains_correct st' cfg other fuel _ _ hv had' hrep' hf]
  exact congrArg (fun b => some (Result_Bool_Error.Ok b)) (decide_eq_true (by omega))

/-- **Every `.Ok true` insert preserves the invariant.** The same statement
as `quotient_add_correct` with the outcome as the hypothesis: if
`quotient_add` answers `.Ok true` on a state representing `M`, the storage
it returns represents `M` plus the key's fingerprint. -/
theorem quotient_add_ok (storage st' : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hadd : quotient_add storage cfg hash fuel = some (.Ok true, st')) :
    qfAdequate st' cfg ∧ QfRep st' cfg (total + 1)
      (fun q r => M q r + if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) := by
  by_cases hroom : qfCount storage cfg < qfSlots cfg - 1
  · obtain ⟨st'', hadd', had', hrep'⟩ :=
      quotient_add_correct storage cfg hash fuel total M hv had hrep hroom hf
    have hst : st'' = st' := (Prod.mk.inj (Option.some.inj (hadd'.symm.trans hadd))).2
    rw [hst] at had' hrep'
    exact ⟨had', hrep'⟩
  · have hfull := quotient_add_full storage cfg hash fuel hv had (UInt32.not_lt.mp hroom)
    have := (Prod.mk.inj (Option.some.inj (hfull.symm.trans hadd))).1
    exact absurd this (by simp)

/-- **Histories of additions.** `qfAddAll` (the hand-written driver of
`ProbabilisticFiltersQuotientLaws.lean`: `quotient_add` for each key in
turn, defined only when every call answers `.Ok true`) from a state
satisfying the invariant: the final state satisfies the invariant, every
added key is found in it, and so is every key found at the start. -/
theorem qfAddAll_contains (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    ∀ (keys : List UInt64) (st st' : Array UInt16) (total : Nat) (M : UInt32 → UInt16 → Nat),
      qfAdequate st cfg → QfRep st cfg total M → qfAddAll cfg fuel keys st = some st' →
      qfAdequate st' cfg ∧ QfInv st' cfg ∧
      (∀ k, k ∈ keys → quotient_contains st' cfg k fuel = some (.Ok true)) ∧
      (∀ k, quotient_contains st cfg k fuel = some (.Ok true) →
        quotient_contains st' cfg k fuel = some (.Ok true)) := by
  intro keys
  induction keys with
  | nil =>
    intro st st' total M had hrep hall
    have hst : st = st' := Option.some.inj hall
    rw [← hst]
    exact ⟨had, ⟨total, M, hrep⟩, fun k hk => absurd hk (by simp), fun k h => h⟩
  | cons key keys ih =>
    intro st st' total M had hrep hall
    obtain ⟨t', hadd, hrest⟩ : ∃ t', quotient_add st cfg key fuel = some (.Ok true, t') ∧
        qfAddAll cfg fuel keys t' = some st' := by
      unfold qfAddAll at hall
      split at hall
      · rename_i t' heq; exact ⟨t', heq, hall⟩
      · exact absurd hall (by simp)
    obtain ⟨had', hrep'⟩ := quotient_add_ok st t' cfg key fuel total M hv had hrep hf hadd
    obtain ⟨hadq, hinv, hkeys, hpers⟩ := ih t' st' _ _ had' hrep' hrest
    have hroom : qfCount st cfg < qfSlots cfg - 1 := by
      apply Classical.byContradiction; intro hno
      have hfull := quotient_add_full st cfg key fuel hv had (UInt32.not_lt.mp hno)
      have := (Prod.mk.inj (Option.some.inj (hfull.symm.trans hadd))).1
      exact absurd this (by simp)
    refine ⟨hadq, hinv, fun k hk => ?_, fun k hfound => ?_⟩
    · rcases List.mem_cons.mp hk with h | hk'
      · obtain ⟨t'', hadd', hc⟩ :=
          quotient_add_then_contains st cfg key fuel total M hv had hrep hroom hf
        have hst : t'' = t' := (Prod.mk.inj (Option.some.inj (hadd'.symm.trans hadd))).2
        rw [hst] at hc
        rw [h]
        exact hpers key hc
      · exact hkeys k hk'
    · obtain ⟨t'', hadd', hc⟩ :=
        quotient_add_preserves_contains st cfg key k fuel total M hv had hrep hroom hf hfound
      have hst : t'' = t' := (Prod.mk.inj (Option.some.inj (hadd'.symm.trans hadd))).2
      rw [hst] at hc
      exact hpers k hc

end Add

end Oak.Stdlib.ProbabilisticFilters.QuotientInvariant
