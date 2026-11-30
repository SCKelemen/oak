import Std.Tactic.BVDecide
import Oak.Stdlib.ProbabilisticFiltersQuotientRemove

/-!
# Oak.Stdlib.ProbabilisticFiltersQuotientCanonical — one storage per multiset

Continues `ProbabilisticFiltersQuotientInvariant.lean`,
`ProbabilisticFiltersQuotientReframe.lean` and
`ProbabilisticFiltersQuotientRemove.lean` over the same extraction
(`ProbabilisticFiltersExtracted.lean`, from
`stdlib/probabilistic/filters_quotient.oak`), subject to the
extractor/compiler correspondence of `docs/spec/95-extraction.md`.

`qfRep_unique` (in the re-framing file) says a storage represents at most
one multiset of fingerprints. This file proves the converse direction: a
multiset is represented by at most one storage.

## The canonical layout

`qfRep_canonical`: if `QfRep st1 cfg t1 M1`, `QfRep st2 cfg t2 M2` and
`M1 q r = M2 q r` for every quotient slot `q` and remainder `r`, then
`t1 = t2` and `st1.getD i 0 = st2.getD i 0` for every `i < slots + 2`: the
`slots = 2 ^ qbits` slot cells and the two count cells. No hypothesis on the
totals is needed (the multiset determines its size) and none on the
configuration.

What is covered and what is not: the conclusion is about cells
`0 … slots + 1`. Cells from `slots + 2` on and the array length are
unconstrained, and cannot be constrained: `qfRep_congr` shows `QfRep` reads
only the first `slots + 2` cells (a storage that agrees with a represented
one there represents the same multiset, whatever its length and later
cells; `qfRep_tail_unconstrained` is a kernel-checked instance of two
different arrays representing one multiset). `qfRep_canonical_array`: when
both arrays have length exactly `slots + 2` they are equal as arrays.

`qfRep_storage_iff`: for two states satisfying the invariant, the first
`slots + 2` cells agree exactly when the multisets agree. Storage (up to
those cells) and multiset are in bijection on states satisfying the
invariant.

The proof has three steps.

1. *A common empty slot* (`common_empty`). Two storages need not share an
   empty slot a priori. Take `st1` read from its empty slot `z1` and `st2`
   read from its empty slot `z2`, with `d` the offset of `z2` from `z1`. No
   fingerprint of `st1` has quotient offset `d` (the multiset has none with
   quotient slot `z2`). Rotating the sequence of `st1` at `d` (`rotN`,
   `rotR`, as plain sequences: `rot_sorted`, `rot_bounds`) gives a sorted
   sequence with the multiplicities of `st2`'s (`mult_reframe`), hence the
   same sequence (`sorted_eq`). The fingerprints of `st1` with quotient
   offset below `d` are then the last ones of `st2`, whose positions are
   below `n`; since a position is the larger of the quotient offset and one
   past the previous position, each position in `st1` is at least `n - d`
   below the one in `st2`, so below `d`. The remaining fingerprints sit
   above `d`. So offset `d` holds no fingerprint in `st1`: slot `z2` is
   empty in both.
2. *Equal sequences* (`sorted_eq`). Two sequences sorted by quotient offset,
   then remainder, with the same number of copies of every pair, have the
   same length and are equal index by index: the last elements are both the
   maximum, and the prefixes have equal counts again.
3. *Equal cells* (`layouts_cells_eq`). In a common frame, positions are a
   function of the quotient offsets (`p0`, `pstep_hi`, `pstep_lo`); a used
   cell is determined by its remainder and three metadata bits, each fixed
   by the sequence (`u16_ext`); unused cells are zero. The count cells are
   the two halves of the total (`count_split`).

## Consequences over the extracted code

All over `quotient_add` / `quotient_remove` as extracted, for a valid
configuration, adequate storage and fuel at least `2 * slots + 2`; `qfRun`
and `qfAddAll` are the hand-written drivers of the earlier files.

* `qfRun_canonical` (history independence, general form): two histories of
  successful additions and removals, from two states satisfying the
  invariant, that leave the same multiset leave the same first `slots + 2`
  cells.
* `qfRun_reset_history_independent`: from a reset filter, two successful
  histories leave the same first `slots + 2` cells exactly when every
  fingerprint has the same net count (additions minus removals) in both.
* `qfRun_reset_history_independent_exact`: with storage of exactly
  `slots + 2` cells the two histories return the same array under the same
  condition (`quotient_add_size`, `quotient_remove_size`, `qfRun_size`:
  successful calls keep the array length).
* `qfRun_perm`, `qfAddAll_perm` (order does not matter): two successful
  histories that are permutations of each other, from one state satisfying
  the invariant, leave the same cells; in particular any two insertion
  orders of the same keys.
* `quotient_add_remove_restores`: after a successful `quotient_add` of a
  key, `quotient_remove` of that key answers `.Ok true` and the first
  `slots + 2` cells are those before the addition.
* `quotient_remove_add_restores`: after a successful `quotient_remove`,
  `quotient_add` of that key answers `.Ok true` and restores the cells.

## Not proved here

* Equality of the whole arrays after a history when the storage is longer
  than `slots + 2` cells: the length is kept (`qfRun_size`), but that the
  cells from `slots + 2` on are left alone by `quotient_add` and
  `quotient_remove` is not stated as a theorem here or in the earlier
  files.
* The false-positive rate.
-/

namespace Oak.Stdlib.ProbabilisticFilters.QuotientCanonical

open Oak.Stdlib.ProbabilisticFilters
open Oak.Stdlib.ProbabilisticFilters.QuotientInvariant
open Oak.Stdlib.ProbabilisticFilters.QuotientReframe
open Oak.Stdlib.ProbabilisticFilters.QuotientRemove

/-! ## Sorted sequences with equal counts are equal -/

/-- `(Q i, R i)` for `i < m` is sorted by `Q`, then `R` (stepwise form, as
in `Layout`). -/
structure Sorted (m : Nat) (Q : Nat → Nat) (R : Nat → UInt16) : Prop where
  qmono : ∀ i, i + 1 < m → Q i ≤ Q (i + 1)
  rmono : ∀ i, i + 1 < m → Q i = Q (i + 1) → R i ≤ R (i + 1)

section SortedFacts

variable {m : Nat} {Q : Nat → Nat} {R : Nat → UInt16}

theorem Sorted.q_add (S : Sorted m Q R) : ∀ d i, i + d < m → Q i ≤ Q (i + d) := by
  intro d
  induction d with
  | zero => intro i _; exact Nat.le_refl _
  | succ d ih =>
    intro i h
    have h1 := ih i (by omega)
    have h2 := S.qmono (i + d) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega]; omega

theorem Sorted.q_le (S : Sorted m Q R) (i j : Nat) (h : i ≤ j) (hj : j < m) : Q i ≤ Q j := by
  have := S.q_add (j - i) i (by omega)
  rw [show i + (j - i) = j by omega] at this; exact this

theorem Sorted.r_add (S : Sorted m Q R) : ∀ d i, i + d < m → Q (i + d) = Q i →
    (R i).toNat ≤ (R (i + d)).toNat := by
  intro d
  induction d with
  | zero => intro i _ _; exact Nat.le_refl _
  | succ d ih =>
    intro i h hq
    rw [show i + (d + 1) = i + d + 1 by omega] at hq ⊢
    have h1 := S.q_add d i (by omega)
    have h2 := S.qmono (i + d) (by omega)
    have h3 := ih i (by omega) (by omega)
    have h4 := UInt16.le_iff_toNat_le.mp (S.rmono (i + d) (by omega) (by omega))
    omega

theorem Sorted.r_le (S : Sorted m Q R) (i j : Nat) (h : i ≤ j) (hj : j < m) (hq : Q j = Q i) :
    (R i).toNat ≤ (R j).toNat := by
  have := S.r_add (j - i) i (by omega)
  rw [show i + (j - i) = j by omega] at this; exact this hq

end SortedFacts

/-- **Sorted sequences with equal counts are equal.** Two sequences sorted
by `(Q, R)`, with quotient offsets below `n` and the same number of copies
of every pair, have the same length and agree at every index. -/
theorem sorted_eq (n : Nat) (Qa Qb : Nat → Nat) (Ra Rb : Nat → UInt16) :
    ∀ ma mb, Sorted ma Qa Ra → Sorted mb Qb Rb →
      (∀ i, i < ma → Qa i < n) → (∀ i, i < mb → Qb i < n) →
      (∀ o, o < n → ∀ r, cntP (fun i => decide (Qa i = o ∧ Ra i = r)) ma =
        cntP (fun i => decide (Qb i = o ∧ Rb i = r)) mb) →
      ma = mb ∧ ∀ i, i < ma → Qa i = Qb i ∧ Ra i = Rb i := by
  intro ma
  induction ma with
  | zero =>
    intro mb _ _ _ hb hc
    cases mb with
    | zero => exact ⟨rfl, fun i hi => by omega⟩
    | succ mb =>
      exfalso
      have h := hc (Qb mb) (hb mb (by omega)) (Rb mb)
      have hpos := (cntP_pos (fun i => decide (Qb i = Qb mb ∧ Rb i = Rb mb)) (mb + 1)).mpr
        ⟨mb, by omega, decide_eq_true ⟨rfl, rfl⟩⟩
      rw [← h] at hpos
      exact Nat.lt_irrefl 0 hpos
  | succ ma ih =>
    intro mb Sa Sb ha hb hc
    have hposa := (cntP_pos (fun i => decide (Qa i = Qa ma ∧ Ra i = Ra ma)) (ma + 1)).mpr
      ⟨ma, by omega, decide_eq_true ⟨rfl, rfl⟩⟩
    rw [hc (Qa ma) (ha ma (by omega)) (Ra ma)] at hposa
    cases mb with
    | zero => exact absurd hposa (Nat.lt_irrefl 0)
    | succ mb =>
      obtain ⟨j, hj, hjd⟩ := (cntP_pos _ _).mp hposa
      obtain ⟨hjq, hjr⟩ := of_decide_eq_true hjd
      have hposb := (cntP_pos (fun i => decide (Qb i = Qb mb ∧ Rb i = Rb mb)) (mb + 1)).mpr
        ⟨mb, by omega, decide_eq_true ⟨rfl, rfl⟩⟩
      rw [← hc (Qb mb) (hb mb (by omega)) (Rb mb)] at hposb
      obtain ⟨j', hj', hjd'⟩ := (cntP_pos _ _).mp hposb
      obtain ⟨hjq', hjr'⟩ := of_decide_eq_true hjd'
      have q1 := Sb.q_le j mb (by omega) (by omega)
      have q2 := Sa.q_le j' ma (by omega) (by omega)
      have hQ : Qa ma = Qb mb := by omega
      have r1 := Sb.r_le j mb (by omega) (by omega) (by omega)
      have r2 := Sa.r_le j' ma (by omega) (by omega) (by omega)
      rw [hjr] at r1
      rw [hjr'] at r2
      have hR : Ra ma = Rb mb := UInt16.toNat_inj.mp (by omega)
      have hc' : ∀ o, o < n → ∀ r, cntP (fun i => decide (Qa i = o ∧ Ra i = r)) ma =
          cntP (fun i => decide (Qb i = o ∧ Rb i = r)) mb := by
        intro o ho r
        have h : cntP (fun i => decide (Qa i = o ∧ Ra i = r)) ma +
              (if decide (Qa ma = o ∧ Ra ma = r) = true then 1 else 0) =
            cntP (fun i => decide (Qb i = o ∧ Rb i = r)) mb +
              (if decide (Qb mb = o ∧ Rb mb = r) = true then 1 else 0) := hc o ho r
        rw [hQ, hR] at h
        exact Nat.add_right_cancel h
      obtain ⟨hm, hpt⟩ := ih mb
        ⟨fun i h => Sa.qmono i (by omega), fun i h => Sa.rmono i (by omega)⟩
        ⟨fun i h => Sb.qmono i (by omega), fun i h => Sb.rmono i (by omega)⟩
        (fun i h => ha i (by omega)) (fun i h => hb i (by omega)) hc'
      subst hm
      refine ⟨rfl, fun i hi => ?_⟩
      by_cases him : i = ma
      · rw [him]; exact ⟨hQ, hR⟩
      · exact hpt i (by omega)

/-! ## Multiplicities as counts by offset -/

/-- In a frame, the multiplicity of the quotient slot at offset `o` counts
the fingerprints with quotient offset `o`. -/
theorem mult_offset (n z m : Nat) (Q : Nat → Nat) (R : Nat → UInt16) (hn : n ≤ 4294967296)
    (hz : z < n) (hQ : ∀ i, i < m → Q i < n) (o : Nat) (ho : o < n) (r : UInt16) :
    mult n z m Q R (UInt32.ofNat ((z + o) % n)) r =
      cntP (fun i => decide (Q i = o ∧ R i = r)) m := by
  have hq : (UInt32.ofNat ((z + o) % n)).toNat = (z + o) % n := by
    have := Nat.mod_lt (z + o) (by omega : 0 < n)
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  unfold mult
  apply cntP_congr
  intro i hi
  have hi' := hQ i hi
  show decide ((z + Q i) % n = (UInt32.ofNat ((z + o) % n)).toNat ∧ R i = r) =
    decide (Q i = o ∧ R i = r)
  rw [hq]
  apply decide_eq_decide.mpr
  rw [mod_frame (z + Q i) n (by omega), mod_frame (z + o) n (by omega)]
  constructor
  · rintro ⟨h, hr⟩
    refine ⟨?_, hr⟩
    split at h <;> split at h <;> omega
  · rintro ⟨h, hr⟩
    rw [h]; exact ⟨rfl, hr⟩

/-! ## Rotating a sorted sequence -/

/-- The sequence of a layout rotated at an offset `d` that is no quotient
offset is sorted in the frame moved by `d`. -/
theorem rot_sorted {m : Nat} {Q : Nat → Nat} {R : Nat → UInt16} (S : Sorted m Q R) (n d k : Nat)
    (hlo : ∀ i, i < k → Q i < d) (hhi : ∀ i, k ≤ i → i < m → d < Q i)
    (hQn : ∀ i, i < m → Q i < n) (hdn : d < n) :
    Sorted m (rotN Q k m n d) (rotR R k m) := by
  constructor
  · intro i hi
    by_cases h1 : i + 1 < m - k
    · rw [rotN_lo _ _ _ _ _ i (by omega), rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega]
      have := S.qmono (k + i) (by omega); omega
    · by_cases h2 : i < m - k
      · rw [rotN_lo _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1]
        have b := hQn (k + i) (by omega)
        omega
      · rw [rotN_hi _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega]
        have := S.qmono (i - (m - k)) (by omega); omega
  · intro i hi hq
    by_cases h1 : i + 1 < m - k
    · rw [rotN_lo _ _ _ _ _ i (by omega), rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega] at hq
      rw [rotR_lo _ _ _ i (by omega), rotR_lo _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega]
      have a := hhi (k + i) (by omega) (by omega)
      have b := hhi (k + i + 1) (by omega) (by omega)
      exact S.rmono (k + i) (by omega) (by omega)
    · by_cases h2 : i < m - k
      · exfalso
        rw [rotN_lo _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1] at hq
        have b := hQn (k + i) (by omega)
        have c := hhi (k + i) (by omega) (by omega)
        omega
      · rw [rotN_hi _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega] at hq
        rw [rotR_hi _ _ _ i h2, rotR_hi _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega]
        have a := hlo (i - (m - k)) (by omega)
        have b := hlo (i - (m - k) + 1) (by omega)
        exact S.rmono (i - (m - k)) (by omega) (by omega)

/-- The rotated quotient offsets are between 1 and `n - 1`. -/
theorem rot_bounds (Q : Nat → Nat) (m n d k : Nat) (hk : k ≤ m)
    (hlo : ∀ i, i < k → Q i < d) (hhi : ∀ i, k ≤ i → i < m → d < Q i)
    (hQn : ∀ i, i < m → Q i < n) (hdn : d < n) :
    ∀ i, i < m → 1 ≤ rotN Q k m n d i ∧ rotN Q k m n d i < n := by
  intro i hi
  by_cases h : i < m - k
  · rw [rotN_lo _ _ _ _ _ _ h]
    have a := hhi (k + i) (by omega) (by omega)
    have b := hQn (k + i) (by omega)
    omega
  · rw [rotN_hi _ _ _ _ _ _ h]
    have a := hlo (i - (m - k)) (by omega)
    omega

/-! ## Step 1: a common empty slot -/

/-- **A common empty slot.** If two storages hold layouts with the same
multiplicities, read from their own empty slots `z1` and `z2`, then `z2` is
empty in the first storage too. -/
theorem common_empty {st1 st2 : Array UInt16} {n z1 z2 m1 m2 : Nat} {Q1 P1 Q2 P2 : Nat → Nat}
    {R1 R2 : Nat → UInt16} (hn : n ≤ 4294967296) (hz1 : z1 < n) (hz2 : z2 < n)
    (L1 : Layout st1 n z1 m1 Q1 P1 R1) (L2 : Layout st2 n z2 m2 Q2 P2 R2)
    (hM : ∀ q r, mult n z1 m1 Q1 R1 q r = mult n z2 m2 Q2 R2 q r) : st1.getD z2 0 = 0 := by
  obtain ⟨d, hd, hdz⟩ := offset_of n z1 z2 hz1 hz2
  by_cases hd0 : d = 0
  · have hzz : z2 = z1 := by rw [← hdz, hd0, Nat.add_zero, Nat.mod_eq_of_lt hz1]
    rw [hzz, ← cell_zero_frame st1 n z1 hz1]; exact L1.zero
  have hQ1n : ∀ i, i < m1 → Q1 i < n := fun i hi => by
    have := L1.q_le_p i hi; have := L1.plt i hi; omega
  have hQ2n : ∀ i, i < m2 → Q2 i < n := fun i hi => by
    have := L2.q_le_p i hi; have := L2.plt i hi; omega
  -- No fingerprint of the first storage has its quotient at `z2`.
  have hne : ∀ i, i < m1 → Q1 i ≠ d := by
    intro i hi heq
    have h1 := mult_offset n z1 m1 Q1 R1 hn hz1 hQ1n d hd (R1 i)
    have h2 := mult_offset n z2 m2 Q2 R2 hn hz2 hQ2n 0 (by omega) (R1 i)
    rw [hdz] at h1
    rw [Nat.add_zero, Nat.mod_eq_of_lt hz2] at h2
    have hpos := (cntP_pos (fun i' => decide (Q1 i' = d ∧ R1 i' = R1 i)) m1).mpr
      ⟨i, hi, decide_eq_true ⟨heq, rfl⟩⟩
    rw [← h1, hM, h2] at hpos
    obtain ⟨j, hj, hjd⟩ := (cntP_pos _ _).mp hpos
    have hq0 := (of_decide_eq_true hjd).1
    have := L2.qpos j hj
    omega
  obtain ⟨k, hkm, hlo, hhi0⟩ := L1.split d
  have hhi : ∀ i, k ≤ i → i < m1 → d < Q1 i := fun i h1 h2 => by
    have := hhi0 i h1 h2; have := hne i h2; omega
  have S1 : Sorted m1 Q1 R1 := ⟨L1.qmono, L1.rmono⟩
  have S2 : Sorted m2 Q2 R2 := ⟨L2.qmono, L2.rmono⟩
  have Sa := rot_sorted S1 n d k hlo hhi hQ1n hd
  have hQa := rot_bounds Q1 m1 n d k hkm hlo hhi hQ1n hd
  -- The rotated sequence of the first storage is the sequence of the second.
  have hcnt : ∀ o, o < n → ∀ r,
      cntP (fun i => decide (rotN Q1 k m1 n d i = o ∧ rotR R1 k m1 i = r)) m1 =
        cntP (fun i => decide (Q2 i = o ∧ R2 i = r)) m2 := by
    intro o ho r
    have h1 := mult_offset n z2 m1 (rotN Q1 k m1 n d) (rotR R1 k m1) hn hz2
      (fun i hi => (hQa i hi).2) o ho r
    have h2 := mult_offset n z2 m2 Q2 R2 hn hz2 hQ2n o ho r
    have h3 := mult_reframe n z1 m1 k d Q1 R1 hkm hlo hhi hd (UInt32.ofNat ((z2 + o) % n)) r
    rw [hdz] at h3
    rw [← h1, ← h2, h3, hM]
  obtain ⟨hm, hpt⟩ := sorted_eq n _ _ _ _ m1 m2 Sa S2 (fun i hi => (hQa i hi).2) hQ2n hcnt
  subst hm
  have hQ2 : ∀ i j, i < k → j = i + (m1 - k) → Q2 j = Q1 i + n - d := by
    intro i j hi hj
    rw [← (hpt j (by omega)).1, rotN_hi _ _ _ _ _ _ (by omega), show j - (m1 - k) = i by omega]
  -- Positions in the first storage are dominated by those in the second.
  have hdom : ∀ i, i < k → ∀ j, j = i + (m1 - k) → P1 i + (n - d) ≤ P2 j := by
    intro i
    induction i with
    | zero =>
      intro hi j hj
      have a := L1.p0 (by omega)
      have b := L2.q_le_p j (by omega)
      have c := hQ2 0 j hi hj
      have e := hlo 0 hi
      omega
    | succ i ih =>
      intro hi j hj
      have a := ih (by omega) (j - 1) (by omega)
      have b := L2.p_step (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at b
      have c := L2.q_le_p j (by omega)
      have e := hQ2 (i + 1) j hi hj
      have f := hlo (i + 1) hi
      by_cases hc : Q1 (i + 1) ≤ P1 i
      · have := L1.pstep_hi i (by omega) hc; omega
      · have := L1.pstep_lo i (by omega) (by omega); omega
  have hfree : ∀ i, i < m1 → P1 i ≠ d := by
    intro i hi heq
    by_cases hik : i < k
    · have a := hdom i hik (i + (m1 - k)) rfl
      have b := L2.plt (i + (m1 - k)) (by omega)
      omega
    · have a := hhi i (by omega) hi
      have b := L1.q_le_p i hi
      omega
  have := L1.unused d hd hfree
  unfold cell at this
  rwa [hdz] at this

/-! ## Steps 2 and 3: equal sequences, equal cells -/

private theorem u16_ext (a b : UInt16) (h3 : a >>> 3 = b >>> 3)
    (h2 : a &&& 2 ≠ 0 ↔ b &&& 2 ≠ 0) (h4 : a &&& 4 ≠ 0 ↔ b &&& 4 ≠ 0)
    (h1 : a &&& 1 ≠ 0 ↔ b &&& 1 ≠ 0) : a = b := by
  bv_decide (config := { timeout := 120 })

/-- **One frame, one multiset, one table.** Two storages whose slots, read
from the same slot `z`, are layouts with the same multiplicities hold the
same number of fingerprints and the same cell at every offset. -/
theorem layouts_cells_eq {st1 st2 : Array UInt16} {n z m1 m2 : Nat} {Q1 P1 Q2 P2 : Nat → Nat}
    {R1 R2 : Nat → UInt16} (hn : n ≤ 4294967296) (hz : z < n)
    (L1 : Layout st1 n z m1 Q1 P1 R1) (L2 : Layout st2 n z m2 Q2 P2 R2)
    (hM : ∀ q r, mult n z m1 Q1 R1 q r = mult n z m2 Q2 R2 q r) :
    m1 = m2 ∧ ∀ o, o < n → cell st1 n z o = cell st2 n z o := by
  have hQ1n : ∀ i, i < m1 → Q1 i < n := fun i hi => by
    have := L1.q_le_p i hi; have := L1.plt i hi; omega
  have hQ2n : ∀ i, i < m2 → Q2 i < n := fun i hi => by
    have := L2.q_le_p i hi; have := L2.plt i hi; omega
  have hcnt : ∀ o, o < n → ∀ r, cntP (fun i => decide (Q1 i = o ∧ R1 i = r)) m1 =
      cntP (fun i => decide (Q2 i = o ∧ R2 i = r)) m2 := by
    intro o ho r
    rw [← mult_offset n z m1 Q1 R1 hn hz hQ1n o ho r, ← mult_offset n z m2 Q2 R2 hn hz hQ2n o ho r]
    exact hM _ _
  obtain ⟨hm, hpt⟩ := sorted_eq n Q1 Q2 R1 R2 m1 m2 ⟨L1.qmono, L1.rmono⟩ ⟨L2.qmono, L2.rmono⟩
    hQ1n hQ2n hcnt
  subst hm
  have hQ : ∀ i, i < m1 → Q1 i = Q2 i := fun i hi => (hpt i hi).1
  have hR : ∀ i, i < m1 → R1 i = R2 i := fun i hi => (hpt i hi).2
  have hP : ∀ i, i < m1 → P1 i = P2 i := by
    intro i
    induction i with
    | zero => intro hi; rw [L1.p0 hi, L2.p0 hi]; exact hQ 0 hi
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      have b := hQ (i + 1) hi
      by_cases hc : Q1 (i + 1) ≤ P1 i
      · rw [L1.pstep_hi i hi hc, L2.pstep_hi i hi (by omega), a]
      · rw [L1.pstep_lo i hi (by omega), L2.pstep_lo i hi (by omega), b]
  refine ⟨rfl, fun o ho => ?_⟩
  by_cases hex : ∃ i, i < m1 ∧ P1 i = o
  · obtain ⟨i, hi, hpo⟩ := hex
    have hpo2 : P2 i = o := by rw [← hP i hi]; exact hpo
    apply u16_ext
    · have a := L1.rem i hi
      have b := L2.rem i hi
      rw [hpo] at a; rw [hpo2] at b
      rw [a, b]; exact hR i hi
    · have a := L1.cont i hi
      have b := L2.cont i hi
      rw [hpo] at a; rw [hpo2] at b
      rw [a, b]
      constructor
      · rintro ⟨h0, hq⟩
        exact ⟨h0, by rw [← hQ i hi, ← hQ (i - 1) (by omega)]; exact hq⟩
      · rintro ⟨h0, hq⟩
        exact ⟨h0, by rw [hQ i hi, hQ (i - 1) (by omega)]; exact hq⟩
    · have a := L1.shifted i hi
      have b := L2.shifted i hi
      rw [hpo] at a; rw [hpo2] at b
      rw [a, b, hQ i hi]
    · rw [L1.occ o ho, L2.occ o ho]
      constructor
      · rintro ⟨j, hj, hq⟩; exact ⟨j, hj, by rw [← hQ j hj]; exact hq⟩
      · rintro ⟨j, hj, hq⟩; exact ⟨j, hj, by rw [hQ j hj]; exact hq⟩
  · rw [L1.unused o ho (fun i hi h => hex ⟨i, hi, h⟩),
      L2.unused o ho (fun i hi h => hex ⟨i, hi, by rw [hP i hi]; exact h⟩)]

/-! ## The count cells -/

private theorem count_split (a b a' b' : UInt16)
    (h : a.toUInt32 ||| (b.toUInt32 <<< 16) = a'.toUInt32 ||| (b'.toUInt32 <<< 16)) :
    a = a' ∧ b = b' := by
  bv_decide (config := { timeout := 120 })

private theorem shl_one_le (k : UInt32) : (1 : UInt32) <<< k ≤ 2147483648 := by
  bv_decide (config := { timeout := 120 })

/-- The slot count is at most `2 ^ 31`, for any configuration (the shift
count is taken modulo 32). -/
theorem qfSlots_le (cfg : Quotient) : (qfSlots cfg).toNat ≤ 2147483648 :=
  UInt32.le_iff_toNat_le.mp (shl_one_le cfg.qbits)

/-- The index of the second count cell does not wrap, for any
configuration. -/
theorem qfSlots_succ (cfg : Quotient) :
    (qfSlots cfg + 1).toNat = (qfSlots cfg).toNat + 1 := by
  have hb := qfSlots_le cfg
  have : (1 : UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_add]; omega

/-! ## One storage per multiset -/

/-- **The canonical layout: one storage per multiset.** Two states that
satisfy the invariant with the same multiplicity for every quotient slot
and remainder hold the same number of fingerprints and agree on every cell
the filter uses: the `slots` slot cells and the two count cells, indices
`0 … slots + 1`. Cells beyond those are not constrained (`qfRep_congr`). -/
theorem qfRep_canonical (st1 st2 : Array UInt16) (cfg : Quotient) (t1 t2 : Nat)
    (M1 M2 : UInt32 → UInt16 → Nat) (h1 : QfRep st1 cfg t1 M1) (h2 : QfRep st2 cfg t2 M2)
    (hM : ∀ q r, M1 q r = M2 q r) :
    t1 = t2 ∧ ∀ i, i < (qfSlots cfg).toNat + 2 → st1.getD i 0 = st2.getD i 0 := by
  obtain ⟨hc1, ⟨z1, hz1, hz10⟩, hall1⟩ := h1
  obtain ⟨hc2, ⟨z2, hz2, hz20⟩, hall2⟩ := h2
  have hn : (qfSlots cfg).toNat ≤ 4294967296 := by have := qfSlots_le cfg; omega
  obtain ⟨Q1, P1, R1, L1, hM1⟩ := hall1 z1 hz1 hz10
  obtain ⟨Q2, P2, R2, L2, hM2⟩ := hall2 z2 hz2 hz20
  have hz21 : st1.getD z2 0 = 0 :=
    common_empty hn hz1 hz2 L1 L2 (fun q r => by rw [← hM1, ← hM2, hM])
  obtain ⟨Q1', P1', R1', L1', hM1'⟩ := hall1 z2 hz2 hz21
  obtain ⟨ht, hcells⟩ :=
    layouts_cells_eq hn hz2 L1' L2 (fun q r => by rw [← hM1', ← hM2, hM])
  subst ht
  refine ⟨rfl, fun i hi => ?_⟩
  by_cases hin : i < (qfSlots cfg).toNat
  · obtain ⟨o, ho, hoz⟩ := offset_of _ z2 i hz2 hin
    have := hcells o ho
    unfold cell at this
    rwa [hoz] at this
  · have hq : qfCount st1 cfg = qfCount st2 cfg := UInt32.toNat_inj.mp (by rw [hc1, hc2])
    unfold qfCount at hq
    obtain ⟨ha, hb⟩ := count_split _ _ _ _ hq
    rw [qfSlots_succ] at hb
    by_cases hi0 : i = (qfSlots cfg).toNat
    · rw [hi0]; exact ha
    · rw [show i = (qfSlots cfg).toNat + 1 by omega]; exact hb

/-- A layout is a statement about the cells read from the frame. -/
theorem layout_congr {st st' : Array UInt16} {n z m : Nat} {Q P : Nat → Nat} {R : Nat → UInt16}
    (hc : ∀ o, cell st' n z o = cell st n z o) (L : Layout st n z m Q P R) :
    Layout st' n z m Q P R :=
  ⟨by rw [hc]; exact L.zero, L.qpos, L.plt, L.qmono, L.rmono, L.p0, L.pstep_hi, L.pstep_lo,
    fun i hi => by rw [hc]; exact L.rem i hi, fun i hi => by rw [hc]; exact L.cont i hi,
    fun i hi => by rw [hc]; exact L.shifted i hi, fun o ho => by rw [hc]; exact L.occ o ho,
    fun o ho h => by rw [hc]; exact L.unused o ho h⟩

/-- **The invariant reads only the first `slots + 2` cells.** A storage that
agrees with a represented one on the slot cells and the two count cells
represents the same multiset, whatever its length and its later cells. So
`qfRep_canonical` cannot say anything about cells from `slots + 2` on. -/
theorem qfRep_congr (st st' : Array UInt16) (cfg : Quotient) (t : Nat)
    (M : UInt32 → UInt16 → Nat)
    (heq : ∀ i, i < (qfSlots cfg).toNat + 2 → st'.getD i 0 = st.getD i 0)
    (h : QfRep st cfg t M) : QfRep st' cfg t M := by
  obtain ⟨hc, ⟨z, hz, hz0⟩, hall⟩ := h
  refine ⟨?_, ⟨z, hz, by rw [heq z (by omega)]; exact hz0⟩, fun z' hz' hz'0 => ?_⟩
  · rw [← hc]
    unfold qfCount
    rw [qfSlots_succ, heq _ (by omega), heq _ (by omega)]
  · obtain ⟨Q, P, R, L, hM⟩ := hall z' hz' (by rw [← heq z' (by omega)]; exact hz'0)
    refine ⟨Q, P, R, layout_congr (fun o => ?_) L, hM⟩
    have := Nat.mod_lt (z' + o) (by omega : 0 < (qfSlots cfg).toNat)
    exact heq _ (by omega)

/-- **Storage and multiset are in bijection.** For two states satisfying
the invariant, the cells the filter uses agree exactly when the multisets
agree (`qfRep_canonical` one way, `qfRep_unique` the other). -/
theorem qfRep_storage_iff (st1 st2 : Array UInt16) (cfg : Quotient) (t1 t2 : Nat)
    (M1 M2 : UInt32 → UInt16 → Nat) (h1 : QfRep st1 cfg t1 M1) (h2 : QfRep st2 cfg t2 M2) :
    (∀ i, i < (qfSlots cfg).toNat + 2 → st1.getD i 0 = st2.getD i 0) ↔
      ∀ q r, M1 q r = M2 q r := by
  constructor
  · intro heq
    exact (qfRep_unique st2 cfg t1 t2 M1 M2
      (qfRep_congr st1 st2 cfg t1 M1 (fun i hi => (heq i hi).symm) h1) h2).2
  · intro hM
    exact (qfRep_canonical st1 st2 cfg t1 t2 M1 M2 h1 h2 hM).2

/-- With storage of exactly `slots + 2` cells, the arrays are equal. -/
theorem qfRep_canonical_array (st1 st2 : Array UInt16) (cfg : Quotient) (t1 t2 : Nat)
    (M1 M2 : UInt32 → UInt16 → Nat) (h1 : QfRep st1 cfg t1 M1) (h2 : QfRep st2 cfg t2 M2)
    (hM : ∀ q r, M1 q r = M2 q r) (hs1 : st1.size = (qfSlots cfg).toNat + 2)
    (hs2 : st2.size = (qfSlots cfg).toNat + 2) : st1 = st2 := by
  have h := (qfRep_canonical st1 st2 cfg t1 t2 M1 M2 h1 h2 hM).2
  apply Array.ext (by omega)
  intro i hi1 hi2
  have := h i (by omega)
  simpa [Array.getD_eq_getD_getElem?, hi1, hi2] using this

/-- **The arrays need not be equal** (kernel-checked instance): for `qfDemo`
(8 slots, so 10 cells in use) the all-zero storage of 10 cells and the same
storage with an eleventh cell holding 5 both represent the empty multiset,
and differ. Equality on the first `slots + 2` cells is all that holds
without a hypothesis on the lengths. -/
theorem qfRep_tail_unconstrained :
    QfRep qfDemo0 qfDemo 0 (fun _ _ => 0) ∧ QfRep (qfDemo0.push 5) qfDemo 0 (fun _ _ => 0) ∧
      qfDemo0 ≠ qfDemo0.push 5 := by
  have hv : qfValid qfDemo := by unfold qfValid; decide
  have h0 : QfRep qfDemo0 qfDemo 0 (fun _ _ => 0) := qfRep_empty _ _ hv (by decide)
  refine ⟨h0, qfRep_congr _ _ _ _ _ (by decide) h0, by decide⟩

/-! ## Consequences over the extracted code -/

/-- **History independence.** Two histories of successful additions and
removals, from two states satisfying the invariant, that leave the same
multiset of fingerprints (fingerprint by fingerprint: start plus additions
minus removals) leave the same slot cells and count cells. -/
theorem qfRun_canonical (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (ops1 ops2 : List QfOp)
    (sa sb st1 st2 : Array UInt16) (ta tb : Nat) (Ma Mb : UInt32 → UInt16 → Nat)
    (hada : qfAdequate sa cfg) (hrepa : QfRep sa cfg ta Ma)
    (hadb : qfAdequate sb cfg) (hrepb : QfRep sb cfg tb Mb)
    (hrun1 : qfRun cfg fuel ops1 sa = some st1) (hrun2 : qfRun cfg fuel ops2 sb = some st2)
    (hbal : ∀ q r, Ma q r + qfAdds cfg q r ops1 + qfRemoves cfg q r ops2 =
      Mb q r + qfAdds cfg q r ops2 + qfRemoves cfg q r ops1) :
    ∀ i, i < (qfSlots cfg).toNat + 2 → st1.getD i 0 = st2.getD i 0 := by
  obtain ⟨-, t1, M1, hrep1, -, hM1⟩ :=
    qfRun_rep cfg fuel hv hf ops1 sa st1 ta Ma hada hrepa hrun1
  obtain ⟨-, t2, M2, hrep2, -, hM2⟩ :=
    qfRun_rep cfg fuel hv hf ops2 sb st2 tb Mb hadb hrepb hrun2
  exact (qfRep_canonical st1 st2 cfg t1 t2 M1 M2 hrep1 hrep2 (fun q r => by
    have := hM1 q r; have := hM2 q r; have := hbal q r; omega)).2

/-- **History independence from a reset filter.** After `quotient_reset`,
two histories of successful additions and removals leave the same slot
cells and count cells exactly when every fingerprint was added, net of
removals, equally often in both. -/
theorem qfRun_reset_history_independent (storage : Array UInt16) (cfg : Quotient) (fuel : Nat)
    (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    ∃ out, quotient_reset storage cfg fuel = some (.Ok (qfSlots cfg + 2), out) ∧
      ∀ ops1 ops2 st1 st2, qfRun cfg fuel ops1 out = some st1 →
        qfRun cfg fuel ops2 out = some st2 →
        ((∀ i, i < (qfSlots cfg).toNat + 2 → st1.getD i 0 = st2.getD i 0) ↔
          ∀ q r, qfAdds cfg q r ops1 + qfRemoves cfg q r ops2 =
            qfAdds cfg q r ops2 + qfRemoves cfg q r ops1) := by
  have hb := qfSlots_bounds cfg hv
  obtain ⟨out, hreset, hado, hrepo⟩ := quotient_reset_rep storage cfg fuel hv had (by omega)
  refine ⟨out, hreset, fun ops1 ops2 st1 st2 hrun1 hrun2 => ?_⟩
  obtain ⟨-, t1, M1, hrep1, -, hM1⟩ :=
    qfRun_rep cfg fuel hv hf ops1 out st1 0 _ hado hrepo hrun1
  obtain ⟨-, t2, M2, hrep2, -, hM2⟩ :=
    qfRun_rep cfg fuel hv hf ops2 out st2 0 _ hado hrepo hrun2
  rw [qfRep_storage_iff st1 st2 cfg t1 t2 M1 M2 hrep1 hrep2]
  constructor
  · intro h q r
    have a : M1 q r + qfRemoves cfg q r ops1 = 0 + qfAdds cfg q r ops1 := hM1 q r
    have b : M2 q r + qfRemoves cfg q r ops2 = 0 + qfAdds cfg q r ops2 := hM2 q r
    have := h q r
    omega
  · intro h q r
    have a : M1 q r + qfRemoves cfg q r ops1 = 0 + qfAdds cfg q r ops1 := hM1 q r
    have b : M2 q r + qfRemoves cfg q r ops2 = 0 + qfAdds cfg q r ops2 := hM2 q r
    have := h q r
    omega

/-- A successful `quotient_add` on a state satisfying the invariant keeps
the array length. -/
theorem quotient_add_size (storage st' : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hadd : quotient_add storage cfg hash fuel = some (.Ok true, st')) :
    st'.size = storage.size := by
  by_cases hroom : qfCount storage cfg < qfSlots cfg - 1
  · obtain ⟨hcount, ⟨z0, hz0, hz0e⟩, hall⟩ := hrep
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
    obtain ⟨st'', Q', P', R', e, hadd', hsize, -⟩ :=
      add_frame F1 L1 hash fuel had hroom j1 hj1 (by omega) hslot1 e1 hje1 he1n he1 hf
    have hst : st'' = st' := (Prod.mk.inj (Option.some.inj (hadd'.symm.trans hadd))).2
    rw [← hst]; exact hsize
  · have hfull := quotient_add_full storage cfg hash fuel hv had (UInt32.not_lt.mp hroom)
    have := (Prod.mk.inj (Option.some.inj (hfull.symm.trans hadd))).1
    exact absurd this (by simp)

/-- A successful `quotient_remove` on a state satisfying the invariant keeps
the array length. -/
theorem quotient_remove_size (storage st' : Array UInt16) (cfg : Quotient) (hash : UInt64)
    (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hrem : quotient_remove storage cfg hash fuel = some (.Ok true, st')) :
    st'.size = storage.size := by
  obtain ⟨hpos, -, -⟩ := quotient_remove_ok storage st' cfg hash fuel total M hv had hrep hf hrem
  obtain ⟨hcount, ⟨z, hz, hz0⟩, hall⟩ := hrep
  obtain ⟨Q, P, R, L, hM⟩ := hall z hz hz0
  have F : Frame cfg (qfSlots cfg).toNat z := ⟨hv, rfl, hz⟩
  obtain ⟨j, hj, hjq, hjn⟩ := slot_of F (qfQuot cfg hash) (qfQuot_lt cfg hash hv)
  have hiff := mult_pos F L (qfQuot cfg hash) (qfRem cfg hash) j hj hjn
  have hex := hiff.mp (by rw [← hM]; exact hpos)
  obtain ⟨m, rfl⟩ : ∃ m, total = m + 1 :=
    ⟨total - 1, by obtain ⟨i, hi, -⟩ := hex; omega⟩
  obtain ⟨st'', kk, kend, hrem', hsize, -⟩ :=
    remove_frame F L hash fuel had hcount j hj hjq hex hf
  have hst : st'' = st' := (Prod.mk.inj (Option.some.inj (hrem'.symm.trans hrem))).2
  rw [← hst]; exact hsize

/-- A history of successful additions and removals keeps the array length. -/
theorem qfRun_size (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    ∀ (ops : List QfOp) (st st' : Array UInt16) (total : Nat) (M : UInt32 → UInt16 → Nat),
      qfAdequate st cfg → QfRep st cfg total M → qfRun cfg fuel ops st = some st' →
      st'.size = st.size := by
  intro ops
  induction ops with
  | nil =>
    intro st st' total M _ _ hrun
    have hst : st = st' := Option.some.inj hrun
    rw [hst]
  | cons op ops ih =>
    intro st st' total M had hrep hrun
    cases op with
    | add key =>
      obtain ⟨t', hadd, hrest⟩ : ∃ t', quotient_add st cfg key fuel = some (.Ok true, t') ∧
          qfRun cfg fuel ops t' = some st' := by
        unfold qfRun at hrun
        split at hrun
        · rename_i t' heq; exact ⟨t', heq, hrun⟩
        · exact absurd hrun (by simp)
      obtain ⟨had', hrep'⟩ := quotient_add_ok st t' cfg key fuel total M hv had hrep hf hadd
      rw [ih t' st' _ _ had' hrep' hrest,
        quotient_add_size st t' cfg key fuel total M hv had hrep hf hadd]
    | remove key =>
      obtain ⟨t', hrem, hrest⟩ : ∃ t', quotient_remove st cfg key fuel = some (.Ok true, t') ∧
          qfRun cfg fuel ops t' = some st' := by
        unfold qfRun at hrun
        split at hrun
        · rename_i t' heq; exact ⟨t', heq, hrun⟩
        · exact absurd hrun (by simp)
      obtain ⟨-, had', hrep'⟩ :=
        quotient_remove_ok st t' cfg key fuel total M hv had hrep hf hrem
      rw [ih t' st' _ _ had' hrep' hrest,
        quotient_remove_size st t' cfg key fuel total M hv had hrep hf hrem]

/-- **History independence, as an equation between arrays.** With storage
of exactly `slots + 2` cells, two histories of successful additions and
removals from a reset filter return the same array exactly when every
fingerprint was added, net of removals, equally often in both. -/
theorem qfRun_reset_history_independent_exact (storage : Array UInt16) (cfg : Quotient)
    (fuel : Nat) (hv : qfValid cfg) (had : qfAdequate storage cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hsize : storage.size = (qfSlots cfg).toNat + 2) :
    ∃ out, quotient_reset storage cfg fuel = some (.Ok (qfSlots cfg + 2), out) ∧
      ∀ ops1 ops2 st1 st2, qfRun cfg fuel ops1 out = some st1 →
        qfRun cfg fuel ops2 out = some st2 →
        (st1 = st2 ↔ ∀ q r, qfAdds cfg q r ops1 + qfRemoves cfg q r ops2 =
          qfAdds cfg q r ops2 + qfRemoves cfg q r ops1) := by
  have hb := qfSlots_bounds cfg hv
  obtain ⟨out, hreset, hsz, hzero, -⟩ := quotient_reset_spec storage cfg fuel hv had (by omega)
  have hado : qfAdequate out cfg := by unfold qfAdequate at had ⊢; rw [hsz]; exact had
  have hrepo := qfRep_empty out cfg hv hzero
  refine ⟨out, hreset, fun ops1 ops2 st1 st2 hrun1 hrun2 => ?_⟩
  obtain ⟨-, t1, M1, hrep1, -, hM1⟩ :=
    qfRun_rep cfg fuel hv hf ops1 out st1 0 _ hado hrepo hrun1
  obtain ⟨-, t2, M2, hrep2, -, hM2⟩ :=
    qfRun_rep cfg fuel hv hf ops2 out st2 0 _ hado hrepo hrun2
  have hs1 := qfRun_size cfg fuel hv hf ops1 out st1 0 _ hado hrepo hrun1
  have hs2 := qfRun_size cfg fuel hv hf ops2 out st2 0 _ hado hrepo hrun2
  have hMiff : (∀ q r, M1 q r = M2 q r) ↔ ∀ q r, qfAdds cfg q r ops1 + qfRemoves cfg q r ops2 =
      qfAdds cfg q r ops2 + qfRemoves cfg q r ops1 := by
    constructor
    · intro h q r
      have a : M1 q r + qfRemoves cfg q r ops1 = 0 + qfAdds cfg q r ops1 := hM1 q r
      have b : M2 q r + qfRemoves cfg q r ops2 = 0 + qfAdds cfg q r ops2 := hM2 q r
      have := h q r
      omega
    · intro h q r
      have a : M1 q r + qfRemoves cfg q r ops1 = 0 + qfAdds cfg q r ops1 := hM1 q r
      have b : M2 q r + qfRemoves cfg q r ops2 = 0 + qfAdds cfg q r ops2 := hM2 q r
      have := h q r
      omega
  rw [← hMiff]
  constructor
  · intro heq
    rw [heq] at hrep1
    exact (qfRep_unique st2 cfg t1 t2 M1 M2 hrep1 hrep2).2
  · intro hM
    exact qfRep_canonical_array st1 st2 cfg t1 t2 M1 M2 hrep1 hrep2 hM (by omega) (by omega)

theorem qfAdds_perm (cfg : Quotient) (q : UInt32) (r : UInt16) {l1 l2 : List QfOp}
    (h : l1.Perm l2) : qfAdds cfg q r l1 = qfAdds cfg q r l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases x <;> simp only [qfAdds, ih]
  | swap x y l => cases x <;> cases y <;> simp only [qfAdds] <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem qfRemoves_perm (cfg : Quotient) (q : UInt32) (r : UInt16) {l1 l2 : List QfOp}
    (h : l1.Perm l2) : qfRemoves cfg q r l1 = qfRemoves cfg q r l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases x <;> simp only [qfRemoves, ih]
  | swap x y l => cases x <;> cases y <;> simp only [qfRemoves] <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Order does not matter.** Two successful histories that are
permutations of each other, from one state satisfying the invariant, leave
the same slot cells and count cells. -/
theorem qfRun_perm (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (ops1 ops2 : List QfOp) (hp : ops1.Perm ops2)
    (st st1 st2 : Array UInt16) (total : Nat) (M : UInt32 → UInt16 → Nat)
    (had : qfAdequate st cfg) (hrep : QfRep st cfg total M)
    (hrun1 : qfRun cfg fuel ops1 st = some st1) (hrun2 : qfRun cfg fuel ops2 st = some st2) :
    ∀ i, i < (qfSlots cfg).toNat + 2 → st1.getD i 0 = st2.getD i 0 :=
  qfRun_canonical cfg fuel hv hf ops1 ops2 st st st1 st2 total total M M had hrep had hrep
    hrun1 hrun2 (fun q r => by rw [qfAdds_perm cfg q r hp, qfRemoves_perm cfg q r hp])

/-- `qfAddAll` is `qfRun` on a history of additions. -/
theorem qfAddAll_eq_run (cfg : Quotient) (fuel : Nat) : ∀ (keys : List UInt64)
    (st : Array UInt16), qfAddAll cfg fuel keys st = qfRun cfg fuel (keys.map QfOp.add) st := by
  intro keys
  induction keys with
  | nil => intro st; rfl
  | cons k ks ih =>
    intro st
    show (match quotient_add st cfg k fuel with
        | some (.Ok true, t') => qfAddAll cfg fuel ks t'
        | _ => none) =
      (match quotient_add st cfg k fuel with
        | some (.Ok true, t') => qfRun cfg fuel (ks.map QfOp.add) t'
        | _ => none)
    split
    · exact ih _
    · rfl

/-- **Insertion order does not matter.** Two successful insertion orders of
the same keys, from one state satisfying the invariant, leave the same slot
cells and count cells. -/
theorem qfAddAll_perm (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (keys1 keys2 : List UInt64)
    (hp : keys1.Perm keys2) (st st1 st2 : Array UInt16) (total : Nat)
    (M : UInt32 → UInt16 → Nat) (had : qfAdequate st cfg) (hrep : QfRep st cfg total M)
    (hrun1 : qfAddAll cfg fuel keys1 st = some st1)
    (hrun2 : qfAddAll cfg fuel keys2 st = some st2) :
    ∀ i, i < (qfSlots cfg).toNat + 2 → st1.getD i 0 = st2.getD i 0 := by
  rw [qfAddAll_eq_run] at hrun1 hrun2
  exact qfRun_perm cfg fuel hv hf _ _ (hp.map QfOp.add) st st1 st2 total M had hrep hrun1 hrun2

/-- **Add then remove restores the storage.** After a successful
`quotient_add` of a key on a state satisfying the invariant,
`quotient_remove` of the same key answers `.Ok true` and the slot cells and
count cells are those before the addition. -/
theorem quotient_add_remove_restores (storage st' : Array UInt16) (cfg : Quotient)
    (hash : UInt64) (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hadd : quotient_add storage cfg hash fuel = some (.Ok true, st')) :
    ∃ st'', quotient_remove st' cfg hash fuel = some (.Ok true, st'') ∧
      ∀ i, i < (qfSlots cfg).toNat + 2 → st''.getD i 0 = storage.getD i 0 := by
  obtain ⟨had', hrep'⟩ := quotient_add_ok storage st' cfg hash fuel total M hv had hrep hf hadd
  obtain ⟨st'', hrem, -, hrep''⟩ :=
    quotient_remove_present st' cfg hash fuel _ _ hv had' hrep' hf (by
      show 0 < M (qfQuot cfg hash) (qfRem cfg hash) +
        (if qfQuot cfg hash = qfQuot cfg hash ∧ qfRem cfg hash = qfRem cfg hash then 1 else 0)
      rw [if_pos ⟨rfl, rfl⟩]; omega)
  refine ⟨st'', hrem, (qfRep_canonical st'' storage cfg _ _ _ _ hrep'' hrep (fun q r => ?_)).2⟩
  show M q r + (if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) -
    (if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) = M q r
  omega

/-- **Remove then add restores the storage.** After a successful
`quotient_remove` of a key on a state satisfying the invariant,
`quotient_add` of the same key answers `.Ok true` and the slot cells and
count cells are those before the removal. -/
theorem quotient_remove_add_restores (storage st' : Array UInt16) (cfg : Quotient)
    (hash : UInt64) (fuel total : Nat) (M : UInt32 → UInt16 → Nat) (hv : qfValid cfg)
    (had : qfAdequate storage cfg) (hrep : QfRep storage cfg total M)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel)
    (hrem : quotient_remove storage cfg hash fuel = some (.Ok true, st')) :
    ∃ st'', quotient_add st' cfg hash fuel = some (.Ok true, st'') ∧
      ∀ i, i < (qfSlots cfg).toNat + 2 → st''.getD i 0 = storage.getD i 0 := by
  obtain ⟨hpos, had', hrep'⟩ :=
    quotient_remove_ok storage st' cfg hash fuel total M hv had hrep hf hrem
  have hb := qfSlots_bounds cfg hv
  have htotal := qfRep_pos storage cfg total M hrep _ _ hpos
  have hlt : total < (qfSlots cfg).toNat := by
    obtain ⟨-, ⟨z, hz, hz0⟩, hall⟩ := hrep
    obtain ⟨Q, P, R, L, -⟩ := hall z hz hz0
    exact L.m_lt (by omega)
  have hroom : qfCount st' cfg < qfSlots cfg - 1 := by
    apply UInt32.lt_iff_toNat_lt.mpr
    have e1 : (1 : UInt32).toNat = 1 := rfl
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), hrep'.1]
    omega
  obtain ⟨st'', hadd, -, hrep''⟩ :=
    quotient_add_correct st' cfg hash fuel _ _ hv had' hrep' hroom hf
  refine ⟨st'', hadd, (qfRep_canonical st'' storage cfg _ _ _ _ hrep'' hrep (fun q r => ?_)).2⟩
  show M q r - (if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) +
    (if q = qfQuot cfg hash ∧ r = qfRem cfg hash then 1 else 0) = M q r
  by_cases hc : q = qfQuot cfg hash ∧ r = qfRem cfg hash
  · rw [if_pos hc]
    have : 0 < M q r := by rw [hc.1, hc.2]; exact hpos
    omega
  · rw [if_neg hc]; omega

end Oak.Stdlib.ProbabilisticFilters.QuotientCanonical
