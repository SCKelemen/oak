import Oak.Stdlib.ProbabilisticFiltersQuotientInvariant

/-!
# Oak.Stdlib.ProbabilisticFiltersQuotientReframe — one frame is enough

Continues `ProbabilisticFiltersQuotientInvariant.lean`. That file reads the
quotient filter's slots from an empty slot `z` (`Layout st n z m Q P R`) and
has `QfRep` ask for a layout from *every* empty slot. This file shows the
choice of empty slot does not matter and that the abstraction is a function
of the storage.

## Re-framing

`layout_reframe`: from `Layout st n z m Q P R` and an empty slot at offset
`d` (`1 ≤ d < n`, `cell st n z d = 0`), the slots read from slot
`(z + d) % n` are a layout of the same `m` fingerprints. With `k` the number
of fingerprints whose quotient offset is below `d`, the new order is the old
indices `k, …, m - 1` (offsets lowered by `d`) followed by `0, …, k - 1`
(offsets raised by `n - d`): `rotN Q k m n d`, `rotN P k m n d`,
`rotR R k m`. `mult_reframe`: the rotated layout has the same multiplicity
for every quotient slot and remainder (`cntP_rot`). `layout_reframe_mult`
packages the two.

## One frame gives the invariant

`qfRep_of_frame`: if the count cells hold `total` and from *one* slot `z`
the slots are a `Layout` of `total` fingerprints with multiset `M`, then
`QfRep st cfg total M`: the layout from every other empty slot follows by
re-framing.

## The abstraction is unique

`layout_P_eq`, `layout_Q_eq`, `layout_R_eq`: two layouts of one storage in
one frame, of the same number of fingerprints, have the same positions,
quotient offsets and remainders at every index. Positions are the
increasing enumeration of the non-zero offsets; remainders are read from the
cells; a quotient offset is that of the previous fingerprint when the cell
is a continuation, and otherwise the least occupied offset above it.

`qfRep_unique`: if `QfRep st cfg t1 M1` and `QfRep st cfg t2 M2` then
`t1 = t2` and `M1 q r = M2 q r` for every `q` and `r`.
-/

namespace Oak.Stdlib.ProbabilisticFilters.QuotientReframe

open Oak.Stdlib.ProbabilisticFilters
open Oak.Stdlib.ProbabilisticFilters.QuotientInvariant

/-! ## Rotations -/

/-- Offsets after moving the frame by `d`: the indices from `k` on come
first, lowered by `d`; the indices below `k` follow, raised by `n - d`. -/
def rotN (f : Nat → Nat) (k m n d i : Nat) : Nat :=
  if i < m - k then f (k + i) - d else f (i - (m - k)) + n - d

/-- A sequence of `m` values rotated left by `k`. -/
def rotR {α : Type} (f : Nat → α) (k m i : Nat) : α :=
  if i < m - k then f (k + i) else f (i - (m - k))

theorem rotN_lo (f : Nat → Nat) (k m n d i : Nat) (h : i < m - k) :
    rotN f k m n d i = f (k + i) - d := by
  unfold rotN; rw [if_pos h]

theorem rotN_hi (f : Nat → Nat) (k m n d i : Nat) (h : ¬ i < m - k) :
    rotN f k m n d i = f (i - (m - k)) + n - d := by
  unfold rotN; rw [if_neg h]

theorem rotR_lo {α : Type} (f : Nat → α) (k m i : Nat) (h : i < m - k) :
    rotR f k m i = f (k + i) := by
  unfold rotR; rw [if_pos h]

theorem rotR_hi {α : Type} (f : Nat → α) (k m i : Nat) (h : ¬ i < m - k) :
    rotR f k m i = f (i - (m - k)) := by
  unfold rotR; rw [if_neg h]

theorem cntP_add (p : Nat → Bool) (a : Nat) : ∀ b,
    cntP p (a + b) = cntP p a + cntP (fun i => p (a + i)) b := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    show cntP p (a + b) + (if p (a + b) then 1 else 0) =
      cntP p a + (cntP (fun i => p (a + i)) b + (if p (a + b) then 1 else 0))
    rw [ih]; omega

/-- Rotating a sequence does not change how many entries satisfy `p`. -/
theorem cntP_rot (p : Nat → Bool) (k m : Nat) (hk : k ≤ m) :
    cntP (rotR p k m) m = cntP p m := by
  have h1 := cntP_add (rotR p k m) (m - k) k
  have h2 := cntP_add p k (m - k)
  rw [show m - k + k = m by omega] at h1
  rw [show k + (m - k) = m by omega] at h2
  rw [h1, h2, cntP_congr (rotR p k m) (fun i => p (k + i)) (m - k)
      (fun i hi => rotR_lo p k m i hi),
    cntP_congr (fun i => rotR p k m (m - k + i)) p k (fun i hi => by
      show rotR p k m (m - k + i) = p i
      rw [rotR_hi p k m _ (by omega), show m - k + i - (m - k) = i by omega])]
  exact Nat.add_comm _ _

/-! ## Re-framing a layout -/

section Reframe

variable {st : Array UInt16} {n z m : Nat} {Q P : Nat → Nat} {R : Nat → UInt16}

/-- **Re-framing.** A layout read from the empty slot `z`, with another
empty slot at offset `d`, is a layout read from that slot: the fingerprints
with quotient offset above `d` come first, then the ones below. -/
theorem layout_reframe (L : Layout st n z m Q P R) (d : Nat) (hd1 : 1 ≤ d) (hdn : d < n)
    (hd0 : cell st n z d = 0) :
    ∃ k, k ≤ m ∧ (∀ i, i < k → Q i < d) ∧ (∀ i, k ≤ i → i < m → d < Q i) ∧
      Layout st n ((z + d) % n) m (rotN Q k m n d) (rotN P k m n d) (rotR R k m) := by
  obtain ⟨k, hkm, hlo, hhi0⟩ := L.split d
  have hhi : ∀ i, k ≤ i → i < m → d < Q i := by
    intro i h1 h2
    have h3 := hhi0 i h1 h2
    have : Q i ≠ d := fun h => by
      have := (L.occ d hdn).mpr ⟨i, h2, h⟩
      rw [hd0] at this; exact this rfl
    omega
  have hplo : ∀ i, i < k → P i < d := by
    intro i hi
    apply Classical.byContradiction; intro hge
    obtain ⟨i0, h1, h2⟩ := L.used i (by omega) d (by have := hlo i hi; omega) (by omega)
    exact L.used_ne i0 (by omega) (by rw [h2]; exact hd0)
  have hqp : ∀ i, i < m → Q i ≤ P i := L.q_le_p
  have hphi : ∀ i, k ≤ i → i < m → d < P i := fun i h1 h2 => by
    have := hhi i h1 h2; have := hqp i h2; omega
  have hpn : ∀ i, i < m → P i < n := L.plt
  have hcell : ∀ x, cell st n ((z + d) % n) x = cell st n z (d + x) := fun x => by
    unfold cell; rw [reframe]
  have hwrap : ∀ y, cell st n z (y + n) = cell st n z y := fun y => by
    unfold cell; rw [← Nat.add_assoc, Nat.add_mod_right]
  have hcP : ∀ i, i < m - k →
      cell st n ((z + d) % n) (rotN P k m n d i) = cell st n z (P (k + i)) := by
    intro i hi
    have := hphi (k + i) (by omega) (by omega)
    rw [rotN_lo _ _ _ _ _ _ hi, hcell, show d + (P (k + i) - d) = P (k + i) by omega]
  have hcP2 : ∀ i, ¬ i < m - k → i < m →
      cell st n ((z + d) % n) (rotN P k m n d i) = cell st n z (P (i - (m - k))) := by
    intro i hi him
    have := hplo (i - (m - k)) (by omega)
    rw [rotN_hi _ _ _ _ _ _ hi, hcell,
      show d + (P (i - (m - k)) + n - d) = P (i - (m - k)) + n by omega, hwrap]
  have hPk : k < m → P k = Q k := by
    intro hk
    by_cases hk0 : k = 0
    · rw [hk0]; exact L.p0 (by omega)
    · have a := hplo (k - 1) (by omega)
      have b := hhi k (Nat.le_refl _) hk
      have := L.pstep_lo (k - 1) (by omega) (by rw [show k - 1 + 1 = k by omega]; omega)
      rwa [show k - 1 + 1 = k by omega] at this
  refine ⟨k, hkm, hlo, hhi, ?_⟩
  constructor
  · rw [hcell, Nat.add_zero]; exact hd0
  · intro i hi
    by_cases h : i < m - k
    · rw [rotN_lo _ _ _ _ _ _ h]
      have := hhi (k + i) (by omega) (by omega); omega
    · rw [rotN_hi _ _ _ _ _ _ h]; omega
  · intro i hi
    by_cases h : i < m - k
    · rw [rotN_lo _ _ _ _ _ _ h]
      have := hpn (k + i) (by omega); omega
    · rw [rotN_hi _ _ _ _ _ _ h]
      have := hplo (i - (m - k)) (by omega); omega
  · intro i hi
    by_cases h1 : i + 1 < m - k
    · rw [rotN_lo _ _ _ _ _ i (by omega), rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega]
      have := L.qmono (k + i) (by omega); omega
    · by_cases h2 : i < m - k
      · rw [rotN_lo _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1]
        have a := hqp (k + i) (by omega)
        have b := hpn (k + i) (by omega)
        omega
      · rw [rotN_hi _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega]
        have := L.qmono (i - (m - k)) (by omega); omega
  · intro i hi hq
    by_cases h1 : i + 1 < m - k
    · rw [rotN_lo _ _ _ _ _ i (by omega), rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega] at hq
      rw [rotR_lo _ _ _ i (by omega), rotR_lo _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega]
      have a := hhi (k + i) (by omega) (by omega)
      have b := hhi (k + i + 1) (by omega) (by omega)
      exact L.rmono (k + i) (by omega) (by omega)
    · by_cases h2 : i < m - k
      · exfalso
        rw [rotN_lo _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1] at hq
        have a := hqp (k + i) (by omega)
        have b := hpn (k + i) (by omega)
        have c := hhi (k + i) (by omega) (by omega)
        omega
      · rw [rotN_hi _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega] at hq
        rw [rotR_hi _ _ _ i h2, rotR_hi _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega]
        exact L.rmono (i - (m - k)) (by omega) (by omega)
  · intro hm
    by_cases h : 0 < m - k
    · rw [rotN_lo _ _ _ _ _ 0 h, rotN_lo _ _ _ _ _ 0 h, Nat.add_zero, hPk (by omega)]
    · rw [rotN_hi _ _ _ _ _ 0 h, rotN_hi _ _ _ _ _ 0 h, Nat.zero_sub, L.p0 hm]
  · intro i hi hq
    by_cases h1 : i + 1 < m - k
    · rw [rotN_lo _ _ _ _ _ i (by omega), rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega] at hq
      rw [rotN_lo _ _ _ _ _ i (by omega), rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega]
      have a := hphi (k + i) (by omega) (by omega)
      have b := hhi (k + i + 1) (by omega) (by omega)
      have := L.pstep_hi (k + i) (by omega) (by omega)
      omega
    · by_cases h2 : i < m - k
      · exfalso
        rw [rotN_lo _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1] at hq
        have b := hpn (k + i) (by omega)
        omega
      · rw [rotN_hi _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega] at hq
        rw [rotN_hi _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega]
        have := L.pstep_hi (i - (m - k)) (by omega) (by omega)
        omega
  · intro i hi hq
    by_cases h1 : i + 1 < m - k
    · rw [rotN_lo _ _ _ _ _ i (by omega), rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega] at hq
      rw [rotN_lo _ _ _ _ _ (i + 1) h1, rotN_lo _ _ _ _ _ (i + 1) h1,
        show k + (i + 1) = k + i + 1 by omega]
      have a := hphi (k + i) (by omega) (by omega)
      have b := hhi (k + i + 1) (by omega) (by omega)
      have := L.pstep_lo (k + i) (by omega) (by omega)
      omega
    · rw [rotN_hi _ _ _ _ _ (i + 1) h1, rotN_hi _ _ _ _ _ (i + 1) h1]
      by_cases h2 : i < m - k
      · rw [show i + 1 - (m - k) = 0 by omega, L.p0 (by omega)]
      · rw [rotN_hi _ _ _ _ _ i h2, rotN_hi _ _ _ _ _ (i + 1) h1,
          show i + 1 - (m - k) = i - (m - k) + 1 by omega] at hq
        rw [show i + 1 - (m - k) = i - (m - k) + 1 by omega]
        have := L.pstep_lo (i - (m - k)) (by omega) (by omega)
        omega
  · intro i hi
    by_cases h : i < m - k
    · rw [hcP i h, rotR_lo _ _ _ _ h]; exact L.rem (k + i) (by omega)
    · rw [hcP2 i h hi, rotR_hi _ _ _ _ h]; exact L.rem _ (by omega)
  · intro i hi
    by_cases h : i < m - k
    · rw [hcP i h, L.cont (k + i) (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        constructor
        · rintro ⟨hk0, hq⟩
          exfalso
          rw [Nat.add_zero] at hq
          have := hlo (k - 1) (by omega)
          have := hhi k (Nat.le_refl _) (by omega)
          omega
        · rintro ⟨h0, _⟩; omega
      · rw [rotN_lo _ _ _ _ _ i h, rotN_lo _ _ _ _ _ (i - 1) (by omega),
          show k + (i - 1) = k + i - 1 by omega]
        have a := hhi (k + i) (by omega) (by omega)
        have b := hhi (k + i - 1) (by omega) (by omega)
        constructor
        · rintro ⟨_, hq⟩; exact ⟨by omega, by omega⟩
        · rintro ⟨_, hq⟩; exact ⟨by omega, by omega⟩
    · rw [hcP2 i h hi, L.cont _ (by omega)]
      by_cases hi0 : i - (m - k) = 0
      · constructor
        · rintro ⟨h0, _⟩; omega
        · rintro ⟨h0, hq⟩
          exfalso
          rw [rotN_hi _ _ _ _ _ i h, rotN_lo _ _ _ _ _ (i - 1) (by omega)] at hq
          have := hqp (k + (i - 1)) (by omega)
          have := hpn (k + (i - 1)) (by omega)
          omega
      · rw [rotN_hi _ _ _ _ _ i h, rotN_hi _ _ _ _ _ (i - 1) (by omega),
          show i - 1 - (m - k) = i - (m - k) - 1 by omega]
        constructor
        · rintro ⟨_, hq⟩; exact ⟨by omega, by omega⟩
        · rintro ⟨_, hq⟩; exact ⟨by omega, by omega⟩
  · intro i hi
    by_cases h : i < m - k
    · rw [hcP i h, L.shifted (k + i) (by omega), rotN_lo _ _ _ _ _ _ h, rotN_lo _ _ _ _ _ _ h]
      have a := hphi (k + i) (by omega) (by omega)
      have b := hhi (k + i) (by omega) (by omega)
      constructor <;> intro hne <;> omega
    · rw [hcP2 i h hi, L.shifted _ (by omega), rotN_hi _ _ _ _ _ _ h, rotN_hi _ _ _ _ _ _ h]
      constructor <;> intro hne <;> omega
  · intro o ho
    rw [hcell]
    by_cases h : d + o < n
    · rw [L.occ (d + o) h]
      constructor
      · rintro ⟨i, hi, hq⟩
        have hik : k ≤ i := by
          apply Classical.byContradiction; intro hc; have := hlo i (by omega); omega
        exact ⟨i - k, by omega, by
          rw [rotN_lo _ _ _ _ _ _ (by omega), show k + (i - k) = i by omega]; omega⟩
      · rintro ⟨i, hi, hq⟩
        by_cases hl : i < m - k
        · rw [rotN_lo _ _ _ _ _ _ hl] at hq
          have := hhi (k + i) (by omega) (by omega)
          exact ⟨k + i, by omega, by omega⟩
        · rw [rotN_hi _ _ _ _ _ _ hl] at hq
          exfalso; omega
    · rw [show d + o = (d + o - n) + n by omega, hwrap, L.occ (d + o - n) (by omega)]
      constructor
      · rintro ⟨i, hi, hq⟩
        have hik : i < k := by
          apply Classical.byContradiction; intro hc; have := hhi i (by omega) hi; omega
        exact ⟨i + (m - k), by omega, by
          rw [rotN_hi _ _ _ _ _ _ (by omega), show i + (m - k) - (m - k) = i by omega]; omega⟩
      · rintro ⟨i, hi, hq⟩
        by_cases hl : i < m - k
        · rw [rotN_lo _ _ _ _ _ _ hl] at hq
          exfalso
          have := hqp (k + i) (by omega)
          have := hpn (k + i) (by omega)
          omega
        · rw [rotN_hi _ _ _ _ _ _ hl] at hq
          exact ⟨i - (m - k), by omega, by omega⟩
  · intro o ho hno
    rw [hcell]
    by_cases h : d + o < n
    · apply L.unused (d + o) h
      intro i hi heq
      by_cases hik : k ≤ i
      · exact hno (i - k) (by omega) (by
          rw [rotN_lo _ _ _ _ _ _ (by omega), show k + (i - k) = i by omega]; omega)
      · have := hplo i (by omega); omega
    · rw [show d + o = (d + o - n) + n by omega, hwrap]
      apply L.unused _ (by omega)
      intro i hi heq
      by_cases hik : k ≤ i
      · have := hphi i hik hi; omega
      · exact hno (i + (m - k)) (by omega) (by
          rw [rotN_hi _ _ _ _ _ _ (by omega), show i + (m - k) - (m - k) = i by omega]; omega)

/-- The rotated layout counts every fingerprint as often as the original. -/
theorem mult_reframe (n z m k d : Nat) (Q : Nat → Nat) (R : Nat → UInt16) (hk : k ≤ m)
    (hlo : ∀ i, i < k → Q i < d) (hhi : ∀ i, k ≤ i → i < m → d < Q i) (hdn : d < n)
    (q : UInt32) (r : UInt16) :
    mult n ((z + d) % n) m (rotN Q k m n d) (rotR R k m) q r = mult n z m Q R q r := by
  unfold mult
  rw [← cntP_rot (fun i => decide ((z + Q i) % n = q.toNat ∧ R i = r)) k m hk]
  apply cntP_congr
  intro i hi
  by_cases h : i < m - k
  · have := hhi (k + i) (by omega) (by omega)
    rw [rotN_lo _ _ _ _ _ _ h, rotR_lo R _ _ _ h, rotR_lo _ _ _ _ h, reframe,
      show d + (Q (k + i) - d) = Q (k + i) by omega]
  · have := hlo (i - (m - k)) (by omega)
    rw [rotN_hi _ _ _ _ _ _ h, rotR_hi R _ _ _ h, rotR_hi _ _ _ _ h, reframe,
      show d + (Q (i - (m - k)) + n - d) = Q (i - (m - k)) + n by omega, ← Nat.add_assoc,
      Nat.add_mod_right]

/-- **Re-framing keeps the multiset.** From a layout at one empty slot, a
layout at any other empty slot with the same multiplicities. -/
theorem layout_reframe_mult (L : Layout st n z m Q P R) (d : Nat) (hd1 : 1 ≤ d) (hdn : d < n)
    (hd0 : cell st n z d = 0) :
    ∃ Q' P' R', Layout st n ((z + d) % n) m Q' P' R' ∧
      ∀ q r, mult n ((z + d) % n) m Q' R' q r = mult n z m Q R q r := by
  obtain ⟨k, hk, hlo, hhi, L'⟩ := layout_reframe L d hd1 hdn hd0
  exact ⟨_, _, _, L', fun q r => mult_reframe n z m k d Q R hk hlo hhi hdn q r⟩

end Reframe

/-- **One frame is enough.** If the count cells hold `total` and, read from
one slot `z`, the slots are a layout of `total` fingerprints with multiset
`M`, the state represents `M`: the layout from every other empty slot is the
re-framed one. -/
theorem qfRep_of_frame (st : Array UInt16) (cfg : Quotient) (total : Nat)
    (M : UInt32 → UInt16 → Nat) (hcount : (qfCount st cfg).toNat = total) (z : Nat)
    (hz : z < (qfSlots cfg).toNat) (Q P : Nat → Nat) (R : Nat → UInt16)
    (L : Layout st (qfSlots cfg).toNat z total Q P R)
    (hM : ∀ q r, M q r = mult (qfSlots cfg).toNat z total Q R q r) : QfRep st cfg total M := by
  have hz0 : st.getD z 0 = 0 := by
    have := L.zero; rwa [cell_zero_frame st _ z hz] at this
  refine ⟨hcount, ⟨z, hz, hz0⟩, ?_⟩
  intro z' hz' hz'0
  obtain ⟨d, hd, hdz⟩ := offset_of _ z z' hz hz'
  by_cases hd0 : d = 0
  · have hzz : z' = z := by rw [← hdz, hd0, Nat.add_zero, Nat.mod_eq_of_lt hz]
    rw [hzz]; exact ⟨Q, P, R, L, hM⟩
  · have hc : cell st (qfSlots cfg).toNat z d = 0 := by unfold cell; rw [hdz]; exact hz'0
    obtain ⟨Q', P', R', L', hM'⟩ := layout_reframe_mult L d (by omega) hd hc
    rw [hdz] at L' hM'
    exact ⟨Q', P', R', L', fun q r => by rw [hM q r, hM' q r]⟩

/-! ## The abstraction is a function of the storage -/

section Unique

variable {st : Array UInt16} {n z m : Nat}

theorem layout_P_le {Qa Pa Qb Pb : Nat → Nat} {Ra Rb : Nat → UInt16}
    (La : Layout st n z m Qa Pa Ra) (Lb : Layout st n z m Qb Pb Rb) (i : Nat) (hi : i < m)
    (hprev : ∀ i', i' < i → Pa i' = Pb i') : Pb i ≤ Pa i := by
  apply Classical.byContradiction; intro hlt
  have hne := La.used_ne i hi
  have hex : ∃ i2, i2 < m ∧ Pb i2 = Pa i := by
    apply Classical.byContradiction; intro hno
    exact hne (Lb.unused (Pa i) (La.plt i hi) (fun i2 h2 heq => hno ⟨i2, h2, heq⟩))
  obtain ⟨i2, h2, heq⟩ := hex
  have hi2 : i2 < i := by
    apply Classical.byContradiction; intro hge
    have := Lb.p_le i i2 (by omega) h2; omega
  have := hprev i2 hi2
  have := La.p_lt i2 i hi2 hi
  omega

/-- Two layouts of one storage in one frame store fingerprint `i` at the
same offset. -/
theorem layout_P_eq {Q1 P1 Q2 P2 : Nat → Nat} {R1 R2 : Nat → UInt16}
    (L1 : Layout st n z m Q1 P1 R1) (L2 : Layout st n z m Q2 P2 R2) :
    ∀ i, i < m → P1 i = P2 i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have a := layout_P_le L1 L2 i hi (fun i' h => ih i' h (by omega))
    have b := layout_P_le L2 L1 i hi (fun i' h => (ih i' h (by omega)).symm)
    omega

/-- … with the same remainder. -/
theorem layout_R_eq {Q1 P1 Q2 P2 : Nat → Nat} {R1 R2 : Nat → UInt16}
    (L1 : Layout st n z m Q1 P1 R1) (L2 : Layout st n z m Q2 P2 R2) :
    ∀ i, i < m → R1 i = R2 i := by
  intro i hi
  rw [← L1.rem i hi, ← L2.rem i hi, layout_P_eq L1 L2 i hi]

theorem layout_Q_least {Qa Pa Qb Pb : Nat → Nat} {Ra Rb : Nat → UInt16}
    (La : Layout st n z m Qa Pa Ra) (Lb : Layout st n z m Qb Pb Rb) (i : Nat) (hi : i + 1 < m)
    (heq : Qa i = Qb i) (hlt : Qb i < Qb (i + 1)) : Qa (i + 1) ≤ Qb (i + 1) := by
  have hn : Qb (i + 1) < n := by
    have := Lb.q_le_p (i + 1) hi; have := Lb.plt (i + 1) hi; omega
  obtain ⟨i2, h2, hq⟩ := (La.occ _ hn).mp ((Lb.occ _ hn).mpr ⟨i + 1, hi, rfl⟩)
  have hi2 : i < i2 := by
    apply Classical.byContradiction; intro hge
    have := La.q_le i2 i (by omega) (by omega); omega
  have := La.q_le (i + 1) i2 (by omega) h2
  omega

/-- … and with the same quotient offset. -/
theorem layout_Q_eq {Q1 P1 Q2 P2 : Nat → Nat} {R1 R2 : Nat → UInt16}
    (L1 : Layout st n z m Q1 P1 R1) (L2 : Layout st n z m Q2 P2 R2) :
    ∀ i, i < m → Q1 i = Q2 i := by
  have hP := layout_P_eq L1 L2
  intro i
  induction i with
  | zero => intro hi; rw [← L1.p0 hi, ← L2.p0 hi]; exact hP 0 hi
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    by_cases hc : cell st n z (P1 (i + 1)) &&& 2 ≠ 0
    · have a := ((L1.cont (i + 1) hi).mp hc).2
      have b := ((L2.cont (i + 1) hi).mp (by rw [← hP (i + 1) hi]; exact hc)).2
      rw [Nat.add_sub_cancel] at a b
      omega
    · have a : Q1 i < Q1 (i + 1) := by
        have h1 := L1.qmono i hi
        have h2 : Q1 (i + 1) ≠ Q1 i := fun h =>
          hc ((L1.cont (i + 1) hi).mpr ⟨by omega, by rw [Nat.add_sub_cancel]; exact h⟩)
        omega
      have b : Q2 i < Q2 (i + 1) := by
        have h1 := L2.qmono i hi
        have h2 : Q2 (i + 1) ≠ Q2 i := fun h =>
          hc (by
            rw [hP (i + 1) hi]
            exact (L2.cont (i + 1) hi).mpr ⟨by omega, by rw [Nat.add_sub_cancel]; exact h⟩)
        omega
      have c := layout_Q_least L1 L2 i hi ih' b
      have d := layout_Q_least L2 L1 i hi ih'.symm a
      omega

end Unique

/-- **The abstraction is unique.** A storage represents at most one multiset:
two `QfRep` facts about one storage have the same size and the same
multiplicity for every quotient slot and remainder. -/
theorem qfRep_unique (st : Array UInt16) (cfg : Quotient) (t1 t2 : Nat)
    (M1 M2 : UInt32 → UInt16 → Nat) (h1 : QfRep st cfg t1 M1) (h2 : QfRep st cfg t2 M2) :
    t1 = t2 ∧ ∀ q r, M1 q r = M2 q r := by
  obtain ⟨hc1, ⟨z, hz, hz0⟩, hall1⟩ := h1
  obtain ⟨hc2, -, hall2⟩ := h2
  have ht : t1 = t2 := by rw [← hc1, ← hc2]
  subst ht
  obtain ⟨Q1, P1, R1, L1, hM1⟩ := hall1 z hz hz0
  obtain ⟨Q2, P2, R2, L2, hM2⟩ := hall2 z hz hz0
  refine ⟨rfl, fun q r => ?_⟩
  rw [hM1, hM2]
  unfold mult
  apply cntP_congr
  intro i hi
  rw [layout_Q_eq L1 L2 i hi, layout_R_eq L1 L2 i hi]

end Oak.Stdlib.ProbabilisticFilters.QuotientReframe
