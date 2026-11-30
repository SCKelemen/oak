import Oak.Stdlib.ProbabilisticFiltersLaws
import Oak.Stdlib.ProbabilisticFiltersQuotientInvariant
import Oak.Stdlib.ProbabilisticFiltersCuckooLaws
import Oak.Stdlib.ProbabilisticFiltersXorLaws
import Oak.Stdlib.ProbabilisticFiltersFuseLaws

/-!
# Oak.Stdlib.ProbabilisticFiltersSizingLaws — the sizing helpers

Laws of the extracted sizing functions of `probabilistic/filters`
(`log2_q16`, `bloom_sized`, `blocked_sized`, `counting_sized`,
`cuckoo_sized`, `quotient_sized`, `xor_sized`, `fuse_sized`), for every
`u32` input and every fuel above a stated constant.

Oak integer arithmetic wraps, and the extraction keeps it wrapping
(`UInt32`, `UInt64`). "No overflow" is stated here as an equation: the
value the wrapping code returns is the value of the same formula over the
natural numbers, where nothing wraps. Each `_spec` theorem gives that
formula; each `_ok` theorem says a configuration returned as `.Ok` is one
the insert and build theorems accept (`ProbeValid`, `BlockedValid`,
`CuckooValid`, `qfValid`, `XorValid`, `FuseValid`), and where a capacity
is promised, that it holds.

* `log2_q16_spec`: the function returns for fuel 33, the integer part of
  the result is exact (`2 ^ whole ≤ x < 2 ^ (whole + 1)`) and the fraction
  is below `2 ^ 16`. Nothing is proved about the accuracy of the fraction.
* `quotient_sized_spec`, `quotient_sized_ok`, `quotient_sized_ok_iff`,
  `quotient_sized_no_full`: the smallest `qbits` whose 75% load holds
  `keys`; `.Ok` exactly for `1 ≤ rbits ≤ 13` and `keys ≤ 201326592`; and
  from a reset filter of that configuration any `keys` insertions all
  answer `.Ok true` (none is `.Full`: the two-empty-slot requirement of
  `quotient_add_correct` holds throughout).
* `cuckoo_sized_spec`, `cuckoo_sized_ok`, `cuckoo_sized_ok_iff`: the
  smallest power-of-two bucket count whose 243/256 load holds `keys`;
  `.Ok` exactly for `keys ≤ 4076863488`.
* `xor_sized_spec`, `xor_sized_ok`, `xor_sized_ok_iff`: `.Ok` exactly for
  `keys ≤ 3491843303`, with at least `keys + 32` cells.
* `bloom_sized_spec`, `bloom_sized_ok`, `blocked_sized_spec`,
  `blocked_sized_ok`, `counting_sized_ok`: the word and block counts are
  the documented formulas over the naturals in the value `log2_q16`
  returned, and the table read of `blocked_sized` is in bounds.
* `fuse_sized_spec`, `fuse_sized_ok`: the segment length and count are
  the documented formulas over the naturals; an `.Ok` geometry is valid
  and has at least `keys` cells; `fuse_sized_no_div_zero`: the divisor `l`
  is nonzero whenever it is used.
* `fuse_sized_large` (a finding): for `keys ≥ 2 ^ 31`, `fuse_sized` answers
  `.Ok` exactly when `keys ≤ 3817515691`, so the upper 477451604 values of
  a `u32` key count are `.InvalidConfig`. `fuse_sized_last_ok`,
  `fuse_sized_first_err` and `fuse_sized_max_u32` are kernel-checked
  instances. That every `keys < 2 ^ 31` is `.Ok` is not proved.

Not proved: that a sized filter meets its false-positive target (the
rates are cited and measured), that `log2_q16`'s fraction is the floor of
the true logarithm, and that an xor or fuse build with a sized geometry
succeeds (peeling is probabilistic).
-/

set_option autoImplicit false

namespace Oak.Stdlib.ProbabilisticFilters
namespace Sizing

open Oak.Stdlib.ProbabilisticFilters.QuotientInvariant

instance (cfg : Quotient) : Decidable (qfValid cfg) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## `log2_q16` -/

theorem u32_shr1 (v : UInt32) : (v >>> (1 : UInt32)).toNat = v.toNat / 2 := by
  simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem u32_succ (w : UInt32) (h : w.toNat + 1 < 2 ^ 32) : (w + 1).toNat = w.toNat + 1 := by
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

/-- The integer-part loop: it halves `v` `k` times, stops at `v ≤ 1`, and
adds `k` to `whole`. -/
theorem log2_loop1 : ∀ (n fuel : Nat) (whole v : UInt32),
    v.toNat < 2 ^ (n + 1) → n < fuel → whole.toNat + n < 2 ^ 32 →
    ∃ w' v', log2_q16.loop1 whole v fuel = some (w', v') ∧
      ∃ k, k ≤ n ∧ w'.toNat = whole.toNat + k ∧ v.toNat / 2 ^ k ≤ 1 ∧
        (k = 0 ∨ 2 ^ k ≤ v.toNat) := by
  intro n
  induction n with
  | zero =>
    intro fuel whole v hv hf hw
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hnot : ¬ v > (1 : UInt32) := by
      intro h
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [show (1 : UInt32).toNat = 1 from rfl] at this
      omega
    refine ⟨whole, v, ?_, 0, Nat.le_refl 0, rfl, ?_, Or.inl rfl⟩
    · unfold log2_q16.loop1
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    · simp only [Nat.pow_zero, Nat.div_one]; omega
  | succ n ih =>
    intro fuel whole v hv hf hw
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    by_cases hgt : v > (1 : UInt32)
    · have hgt' : 1 < v.toNat := by
        have := UInt32.lt_iff_toNat_lt.mp hgt
        rwa [show (1 : UInt32).toNat = 1 from rfl] at this
      have hp : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := Nat.pow_succ'
      obtain ⟨w', v', hrun, k, hk, hwk, hdiv, hlow⟩ := ih fuel (whole + 1) (v >>> 1)
        (by rw [u32_shr1]; omega) (by omega) (by rw [u32_succ _ (by omega)]; omega)
      refine ⟨w', v', ?_, k + 1, by omega, ?_, ?_, Or.inr ?_⟩
      · unfold log2_q16.loop1
        simp only [hgt, decide_true, ↓reduceIte]
        exact hrun
      · rw [hwk, u32_succ _ (by omega)]; omega
      · rw [u32_shr1] at hdiv
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        exact hdiv
      · rw [u32_shr1] at hlow
        have hp' : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        rcases hlow with h0 | h1
        · subst h0; simp only [Nat.zero_add, Nat.pow_one]; omega
        · omega
    · refine ⟨whole, v, ?_, 0, Nat.zero_le _, rfl, ?_, Or.inl rfl⟩
      · unfold log2_q16.loop1
        simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      · have : ¬ 1 < v.toNat := by
          intro h
          exact hgt (UInt32.lt_iff_toNat_lt.mpr (by rwa [show (1 : UInt32).toNat = 1 from rfl]))
        simp only [Nat.pow_zero, Nat.div_one]; omega

theorem frac_step (f : UInt32) : (f <<< (1 : UInt32) ||| (1 : UInt32)) = (f <<< (1 : UInt32)) + 1 := by
  bv_decide (config := { timeout := 120 })

theorem u32_shl1 (f : UInt32) (h : f.toNat < 2 ^ 31) : (f <<< (1 : UInt32)).toNat = 2 * f.toNat := by
  simp (disch := omega) [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  omega

/-- The fraction loop returns after sixteen iterations with a fraction
below `2 ^ 16`. -/
theorem log2_loop2 : ∀ (n fuel : Nat) (m : UInt64) (frac i : UInt32),
    i.toNat + n = 16 → n < fuel → frac.toNat < 2 ^ i.toNat →
    ∃ m' frac' i', log2_q16.loop2 m frac i fuel = some (m', frac', i') ∧
      frac'.toNat < 2 ^ 16 := by
  intro n
  induction n with
  | zero =>
    intro fuel m frac i hi hf hfr
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hnot : ¬ i < (16 : UInt32) := by
      intro h
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [show (16 : UInt32).toNat = 16 from rfl] at this
      omega
    refine ⟨m, frac, i, ?_, ?_⟩
    · unfold log2_q16.loop2
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    · have : i.toNat = 16 := by omega
      rwa [this] at hfr
  | succ n ih =>
    intro fuel m frac i hi hf hfr
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hlt : i < (16 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt, show (16 : UInt32).toNat = 16 from rfl]; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := u32_succ _ (by omega)
    have hpow : 2 ^ i.toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 2 ^ (i.toNat + 1) = 2 * 2 ^ i.toNat := Nat.pow_succ'
    have hs := u32_shl1 frac (by omega)
    have hs1 : (frac <<< (1 : UInt32) ||| (1 : UInt32)).toNat = 2 * frac.toNat + 1 := by
      rw [frac_step, UInt32.toNat_add, hs, show (1 : UInt32).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    unfold log2_q16.loop2
    simp only [hlt, decide_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
    by_cases hc : ((m * m) >>> (31 : UInt64)) ≥ (4294967296 : UInt64)
    · simp only [hc, decide_true, ↓reduceIte, Option.bind_some]
      exact ih fuel _ _ _ (by omega) (by omega) (by rw [hi1, hs1]; omega)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      exact ih fuel _ _ _ (by omega) (by omega) (by rw [hi1, hs]; omega)

theorem whole_frac (w f : UInt32) (hw : w ≤ 31) (hf : f < 65536) :
    (w <<< (16 : UInt32) ||| f) = w * 65536 + f := by
  bv_decide (config := { timeout := 120 })

/-- `log2_q16` returns for every input with fuel 33; the integer part of
the result is the position of the leading bit of `x` and the fraction is
below `2 ^ 16`. -/
theorem log2_q16_spec (x : UInt32) (fuel : Nat) (hf : 33 ≤ fuel) :
    ∃ (r : UInt32) (whole frac : Nat), log2_q16 x fuel = some r ∧
      r.toNat = whole * 65536 + frac ∧ frac < 65536 ∧ whole ≤ 31 ∧
      x.toNat / 2 ^ whole ≤ 1 ∧ (whole = 0 ∨ 2 ^ whole ≤ x.toNat) := by
  obtain ⟨w, v, h1, k, hk, hwk, hdiv, hlow⟩ := log2_loop1 31 fuel 0 x
    (UInt32.toNat_lt x) (by omega) (by decide)
  rw [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_add] at hwk
  obtain ⟨m', frac, i', h2, hfr⟩ := log2_loop2 16 fuel
    ((x.toUInt64) <<< (((31 : UInt32) - w).toUInt64)) 0 0 (by decide) (by omega) (by decide)
  refine ⟨(w <<< (16 : UInt32)) ||| frac, k, frac.toNat, ?_, ?_, hfr, hk, hdiv, hlow⟩
  · unfold log2_q16
    simp only [h1, h2, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  · have hw : w ≤ 31 := by
      rw [UInt32.le_iff_toNat_le, show (31 : UInt32).toNat = 31 from rfl]; omega
    have hf' : frac < 65536 := by
      rw [UInt32.lt_iff_toNat_lt, show (65536 : UInt32).toNat = 65536 from rfl]; exact hfr
    rw [whole_frac w frac hw hf', UInt32.toNat_add, UInt32.toNat_mul, hwk,
      show (65536 : UInt32).toNat = 65536 from rfl]
    have h216 : (2 : Nat) ^ 16 = 65536 := by decide
    omega

/-- Consequences used by the sizing functions: the result is below
`2 ^ 21`, at least `2 ^ 16` for `x ≥ 2`, and its integer part is at most
`24` for `x ≤ 2 ^ 24`. -/
theorem log2_q16_bounds (x : UInt32) (fuel : Nat) (hf : 33 ≤ fuel) :
    ∃ r : UInt32, log2_q16 x fuel = some r ∧ r.toNat < 2097152 ∧
      (2 ≤ x.toNat → 65536 ≤ r.toNat) ∧ (x.toNat ≤ 16777216 → r.toNat / 65536 ≤ 24) := by
  obtain ⟨r, whole, frac, h, hr, hfrac, hw, hdiv, hlow⟩ := log2_q16_spec x fuel hf
  refine ⟨r, h, by omega, ?_, ?_⟩
  · intro hx
    have : whole ≠ 0 := by
      intro h0; subst h0
      simp only [Nat.pow_zero, Nat.div_one] at hdiv
      omega
    omega
  · intro hx
    have hle : whole ≤ 24 := by
      apply Classical.byContradiction
      intro hn
      have h25 : 2 ^ 25 ≤ 2 ^ whole := Nat.pow_le_pow_right (by decide) (by omega)
      have h225 : (2 : Nat) ^ 25 = 33554432 := by decide
      rcases hlow with h0 | h1
      · omega
      · omega
    omega

/-! ## `quotient_sized` -/

/-- The 75% load of a table of `2 ^ q` slots, as the code computes it. -/
def qcap (q : Nat) : Nat := 3 * 2 ^ q / 4

theorem qcap_u64 (q : UInt32) (h : q.toNat ≤ 28) :
    (((3 : UInt64) <<< q.toUInt64) >>> (2 : UInt64)).toNat = qcap q.toNat := by
  have hp : 2 ^ q.toNat ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) h
  unfold qcap
  simp (disch := omega) [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]

theorem qcap_mono {a b : Nat} (h : a ≤ b) : qcap a ≤ qcap b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) h))

theorem qcap_28 : qcap 28 = 201326592 := by decide

theorem quotient_sized_loop (keys : UInt32) : ∀ (n fuel : Nat) (q : UInt32),
    1 ≤ q.toNat → q.toNat + n = 28 → n < fuel →
    (q.toNat = 1 ∨ qcap (q.toNat - 1) < keys.toNat) →
    ∃ q', quotient_sized.loop1 keys q fuel = some q' ∧ 1 ≤ q'.toNat ∧ q'.toNat ≤ 28 ∧
      (q'.toNat < 28 → keys.toNat ≤ qcap q'.toNat) ∧
      (q'.toNat = 1 ∨ qcap (q'.toNat - 1) < keys.toNat) := by
  intro n
  induction n with
  | zero =>
    intro fuel q h1 hq hf hmin
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hnot : ¬ q < QUOTIENT_MAX_QBITS := by
      intro h
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [show QUOTIENT_MAX_QBITS.toNat = 28 from rfl] at this
      omega
    refine ⟨q, ?_, h1, by omega, by omega, hmin⟩
    unfold quotient_sized.loop1
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
  | succ n ih =>
    intro fuel q h1 hq hf hmin
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hlt : q < QUOTIENT_MAX_QBITS := by
      rw [UInt32.lt_iff_toNat_lt, show QUOTIENT_MAX_QBITS.toNat = 28 from rfl]; omega
    have hcap := qcap_u64 q (by omega)
    by_cases hc : (((3 : UInt64) <<< q.toUInt64) >>> (2 : UInt64)) < keys.toUInt64
    · have hc' : qcap q.toNat < keys.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hc
        rwa [hcap, UInt32.toNat_toUInt64] at this
      have hs := u32_succ q (by omega)
      obtain ⟨q', hrun, hr⟩ := ih fuel (q + 1) (by omega) (by omega) (by omega)
        (Or.inr (by rw [hs, Nat.add_sub_cancel]; exact hc'))
      refine ⟨q', ?_, hr⟩
      unfold quotient_sized.loop1
      simp only [hlt, hc, decide_true, Bool.and_self, ↓reduceIte]
      exact hrun
    · have hc' : keys.toNat ≤ qcap q.toNat := by
        have : ¬ (((3 : UInt64) <<< q.toUInt64) >>> (2 : UInt64)).toNat < keys.toUInt64.toNat :=
          fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
        rw [hcap, UInt32.toNat_toUInt64] at this
        omega
      refine ⟨q, ?_, h1, by omega, fun _ => hc', hmin⟩
      unfold quotient_sized.loop1
      simp only [hlt, hc, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Option.pure_def]

/-- `quotient_sized` for every input: `qbits` is the smallest value in
`1 ..= 28` whose 75% load holds `keys` (or 28 when none does), and the
answer is `.Ok` exactly when `rbits` is in `1 ..= 13` and that load holds
`keys`. No intermediate value wraps: `qcap` is over the naturals. -/
theorem quotient_sized_spec (keys rbits : UInt32) (seed : UInt64) (fuel : Nat) (hf : 28 ≤ fuel) :
    ∃ q : UInt32, 1 ≤ q.toNat ∧ q.toNat ≤ 28 ∧
      (q.toNat < 28 → keys.toNat ≤ qcap q.toNat) ∧
      (q.toNat = 1 ∨ qcap (q.toNat - 1) < keys.toNat) ∧
      quotient_sized keys rbits seed fuel = some
        (if qfValid { qbits := q, rbits := rbits, seed := seed } ∧ keys.toNat ≤ qcap q.toNat
         then .Ok { qbits := q, rbits := rbits, seed := seed }
         else .Err .InvalidConfig) := by
  obtain ⟨q, hrun, h1, h28, hfit, hmin⟩ := quotient_sized_loop keys 27 fuel 1 (by decide)
    (by decide) (by omega) (Or.inl rfl)
  refine ⟨q, h1, h28, hfit, hmin, ?_⟩
  have hcap := qcap_u64 q h28
  unfold quotient_sized
  simp only [hrun, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  by_cases hv : qfValid { qbits := q, rbits := rbits, seed := seed }
  · rw [quotient_valid_true _ fuel hv]
    simp only [Option.bind_some, Bool.not_true, Bool.false_or]
    by_cases hc : (((3 : UInt64) <<< q.toUInt64) >>> (2 : UInt64)) < keys.toUInt64
    · have hc' : ¬ keys.toNat ≤ qcap q.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hc
        rw [hcap, UInt32.toNat_toUInt64] at this
        omega
      simp only [hc, decide_true, ↓reduceIte, hc', and_false]
    · have hc' : keys.toNat ≤ qcap q.toNat := by
        have : ¬ (((3 : UInt64) <<< q.toUInt64) >>> (2 : UInt64)).toNat < keys.toUInt64.toNat :=
          fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
        rw [hcap, UInt32.toNat_toUInt64] at this
        omega
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, hv, hc', and_self]
  · rw [quotient_valid_false _ fuel hv]
    simp only [Option.bind_some, Bool.not_false, Bool.true_or, ↓reduceIte, hv, false_and]

/-- A configuration `quotient_sized` returns is valid, carries the
requested `rbits` and `seed`, holds `keys` at 75% load, has more slots
than `keys`, and is the smallest such table. -/
theorem quotient_sized_ok (keys rbits : UInt32) (seed : UInt64) (fuel : Nat) (hf : 28 ≤ fuel)
    (cfg : Quotient) (h : quotient_sized keys rbits seed fuel = some (.Ok cfg)) :
    qfValid cfg ∧ cfg.rbits = rbits ∧ cfg.seed = seed ∧
      keys.toNat ≤ 3 * (qfSlots cfg).toNat / 4 ∧ keys.toNat < (qfSlots cfg).toNat ∧
      (cfg.qbits.toNat = 1 ∨ 3 * 2 ^ (cfg.qbits.toNat - 1) / 4 < keys.toNat) := by
  obtain ⟨q, h1, h28, -, hmin, hs⟩ := quotient_sized_spec keys rbits seed fuel hf
  rw [hs] at h
  split at h
  · rename_i hc
    obtain ⟨hv, hk⟩ := hc
    injection h with h
    injection h with h
    subst h
    have hsl := qfSlots_toNat _ hv
    have hb := qfSlots_bounds _ hv
    unfold qcap at hk hmin
    refine ⟨hv, rfl, rfl, ?_, ?_, hmin⟩
    · rw [hsl]; exact hk
    · rw [hsl] at hb ⊢
      show keys.toNat < 2 ^ q.toNat
      have : (({ qbits := q, rbits := rbits, seed := seed } : Quotient).qbits).toNat = q.toNat := rfl
      rw [this] at hb
      omega
  · injection h with h
    cases h

/-- `quotient_sized` answers `.Ok` exactly when `rbits` is in `1 ..= 13`
and `keys` is at most `201326592` (75% of `2 ^ 28` slots). -/
theorem quotient_sized_ok_iff (keys rbits : UInt32) (seed : UInt64) (fuel : Nat) (hf : 28 ≤ fuel) :
    (∃ cfg, quotient_sized keys rbits seed fuel = some (.Ok cfg)) ↔
      (1 ≤ rbits.toNat ∧ rbits.toNat ≤ 13 ∧ keys.toNat ≤ 201326592) := by
  obtain ⟨q, h1, h28, hfit, hmin, hs⟩ := quotient_sized_spec keys rbits seed fuel hf
  have hmono := qcap_mono h28
  rw [qcap_28] at hmono
  have hq1 : (1 : UInt32) ≤ q := by
    rw [UInt32.le_iff_toNat_le, show (1 : UInt32).toNat = 1 from rfl]; exact h1
  have hq28 : q ≤ (28 : UInt32) := by
    rw [UInt32.le_iff_toNat_le, show (28 : UInt32).toNat = 28 from rfl]; exact h28
  rw [hs]
  constructor
  · rintro ⟨cfg, h⟩
    split at h
    · rename_i hc
      obtain ⟨⟨-, -, hr1, hr13⟩, hk⟩ := hc
      have a := UInt32.le_iff_toNat_le.mp hr1
      have b := UInt32.le_iff_toNat_le.mp hr13
      rw [show (1 : UInt32).toNat = 1 from rfl] at a
      rw [show (13 : UInt32).toNat = 13 from rfl] at b
      exact ⟨a, b, by omega⟩
    · injection h with h
      cases h
  · rintro ⟨a, b, hk⟩
    have hv : qfValid { qbits := q, rbits := rbits, seed := seed } :=
      ⟨hq1, hq28,
        by rw [UInt32.le_iff_toNat_le, show (1 : UInt32).toNat = 1 from rfl]; exact a,
        by rw [UInt32.le_iff_toNat_le, show (13 : UInt32).toNat = 13 from rfl]; exact b⟩
    have hk' : keys.toNat ≤ qcap q.toNat := by
      by_cases hq : q.toNat < 28
      · exact hfit hq
      · have : q.toNat = 28 := by omega
        rw [this, qcap_28]; exact hk
    exact ⟨_, by rw [if_pos ⟨hv, hk'⟩]⟩

/-- Insertions into a state that represents `total` fingerprints never
answer `.Full` while the total stays below `slots - 1`. -/
theorem qfAddAll_no_full (cfg : Quotient) (fuel : Nat) (hv : qfValid cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) :
    ∀ (ks : List UInt64) (st : Array UInt16) (total : Nat) (M : UInt32 → UInt16 → Nat),
      qfAdequate st cfg → QfRep st cfg total M → total + ks.length < (qfSlots cfg).toNat →
      ∃ st', qfAddAll cfg fuel ks st = some st' := by
  intro ks
  induction ks with
  | nil => intro st total M _ _ _; exact ⟨st, rfl⟩
  | cons k ks ih =>
    intro st total M had hrep hlen
    rw [List.length_cons] at hlen
    have hb := qfSlots_bounds cfg hv
    have hroom : qfCount st cfg < qfSlots cfg - 1 := by
      rw [UInt32.lt_iff_toNat_lt, hrep.1, UInt32.toNat_sub_of_le _ _
        (by rw [UInt32.le_iff_toNat_le, show (1 : UInt32).toNat = 1 from rfl]; omega),
        show (1 : UInt32).toNat = 1 from rfl]
      omega
    obtain ⟨st1, hadd, had1, hrep1⟩ :=
      quotient_add_correct st cfg k fuel total M hv had hrep hroom hf
    obtain ⟨st', hst'⟩ := ih st1 (total + 1) _ had1 hrep1 (by omega)
    refine ⟨st', ?_⟩
    unfold qfAddAll
    rw [hadd]
    exact hst'

/-- The sized table is large enough. From a reset filter with the
configuration `quotient_sized keys` returns, any list of at most `keys`
insertions runs to the end with every call answering `.Ok true` (`qfAddAll`
is `none` on any other answer, so no call is `.Full`), and every inserted
key is then found. -/
theorem quotient_sized_no_full (keys rbits : UInt32) (seed : UInt64) (fuel0 fuel : Nat)
    (hf0 : 28 ≤ fuel0) (cfg : Quotient)
    (hs : quotient_sized keys rbits seed fuel0 = some (.Ok cfg))
    (storage : Array UInt16) (had : qfAdequate storage cfg)
    (hf : 2 * (qfSlots cfg).toNat + 2 ≤ fuel) (ks : List UInt64)
    (hlen : ks.length ≤ keys.toNat) :
    ∃ out st', quotient_reset storage cfg fuel = some (.Ok (qfSlots cfg + 2), out) ∧
      qfAddAll cfg fuel ks out = some st' ∧
      ∀ k, k ∈ ks → quotient_contains st' cfg k fuel = some (.Ok true) := by
  obtain ⟨hv, -, -, -, hlt, -⟩ := quotient_sized_ok keys rbits seed fuel0 hf0 cfg hs
  obtain ⟨out, hreset, hado, hrep⟩ := quotient_reset_rep storage cfg fuel hv had (by omega)
  obtain ⟨st', hall⟩ := qfAddAll_no_full cfg fuel hv hf ks out 0 _ hado hrep (by omega)
  exact ⟨out, st', hreset, hall,
    (qfAddAll_contains cfg fuel hv hf ks out st' 0 _ hado hrep hall).2.2.1⟩

/-! ## `cuckoo_sized` -/

/-- The 243/256 load of `2 ^ k` four-lane buckets, as the code computes it. -/
def ccap (k : Nat) : Nat := 2 ^ k * 4 * 243 / 256

theorem ccap_mono {a b : Nat} (h : a ≤ b) : ccap a ≤ ccap b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right 243
    (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by decide) h)))

theorem ccap_30 : ccap 30 = 4076863488 := by decide
theorem ccap_31 : ccap 31 = 8153726976 := by decide

theorem ccap_u64 (b : UInt64) (k : Nat) (hb : b.toNat = 2 ^ k) (hk : k ≤ 31) :
    (((b * (4 : UInt64)) * (243 : UInt64)) >>> (8 : UInt64)).toNat = ccap k := by
  have hp : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  have h31 : (2 : Nat) ^ 31 = 2147483648 := by decide
  unfold ccap
  simp (disch := omega) [UInt64.toNat_mul, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt, hb]

theorem shl1_pow (b : UInt64) (k : Nat) (hb : b.toNat = 2 ^ k) (hk : k ≤ 31) :
    (b <<< (1 : UInt64)).toNat = 2 ^ (k + 1) := by
  have hp : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  have h31 : (2 : Nat) ^ 31 = 2147483648 := by decide
  have hs : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq, hb,
    Nat.pow_one, hs]
  exact Nat.mod_eq_of_lt (by omega)

theorem cuckoo_sized_loop (keys : UInt32) : ∀ (n fuel : Nat) (b : UInt64) (k : Nat),
    b.toNat = 2 ^ k → k + n = 31 → n < fuel → (k = 0 ∨ ccap (k - 1) < keys.toNat) →
    ∃ b' k', cuckoo_sized.loop1 keys b fuel = some b' ∧ b'.toNat = 2 ^ k' ∧ k' ≤ 31 ∧
      keys.toNat ≤ ccap k' ∧ (k' = 0 ∨ ccap (k' - 1) < keys.toNat) := by
  intro n
  induction n with
  | zero =>
    intro fuel b k hb hk hf hmin
    obtain ⟨fuel, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
    have hk31 : k = 31 := by omega
    subst hk31
    have hcap := ccap_u64 b 31 hb (Nat.le_refl _)
    have hkeys := UInt32.toNat_lt keys
    have hle : keys.toNat ≤ ccap 31 := by rw [ccap_31]; omega
    have hc : ¬ (((b * (4 : UInt64)) * (243 : UInt64)) >>> (8 : UInt64)) < keys.toUInt64 := by
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [hcap, UInt32.toNat_toUInt64] at this
      omega
    refine ⟨b, 31, ?_, hb, Nat.le_refl _, hle, hmin⟩
    unfold cuckoo_sized.loop1
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
  | succ n ih =>
    intro fuel b k hb hk hf hmin
    obtain ⟨fuel, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
    have hcap := ccap_u64 b k hb (by omega)
    by_cases hc : (((b * (4 : UInt64)) * (243 : UInt64)) >>> (8 : UInt64)) < keys.toUInt64
    · have hc' : ccap k < keys.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hc
        rwa [hcap, UInt32.toNat_toUInt64] at this
      obtain ⟨b', k', hrun, hr⟩ := ih fuel (b <<< (1 : UInt64)) (k + 1)
        (shl1_pow b k hb (by omega)) (by omega) (by omega)
        (Or.inr (by rw [Nat.add_sub_cancel]; exact hc'))
      refine ⟨b', k', ?_, hr⟩
      unfold cuckoo_sized.loop1
      simp only [hc, decide_true, ↓reduceIte]
      exact hrun
    · have hc' : keys.toNat ≤ ccap k := by
        have : ¬ (((b * (4 : UInt64)) * (243 : UInt64)) >>> (8 : UInt64)).toNat <
            keys.toUInt64.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
        rw [hcap, UInt32.toNat_toUInt64] at this
        omega
      refine ⟨b, k, ?_, hb, by omega, hc', hmin⟩
      unfold cuckoo_sized.loop1
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]

/-- `cuckoo_sized` for every input: the bucket count is `2 ^ k` for the
smallest `k` whose 243/256 load holds `keys`, `k ≤ 31`, and the answer is
`.Ok` exactly when `k ≤ 30`. No intermediate value wraps. -/
theorem cuckoo_sized_spec (keys : UInt32) (seed : UInt64) (fuel : Nat) (hf : 32 ≤ fuel) :
    ∃ (b : UInt64) (k : Nat), b.toNat = 2 ^ k ∧ k ≤ 31 ∧ keys.toNat ≤ ccap k ∧
      (k = 0 ∨ ccap (k - 1) < keys.toNat) ∧
      cuckoo_sized keys seed fuel = some
        (if k ≤ 30 then .Ok { buckets := b.toUInt32, kicks := CUCKOO_DEFAULT_KICKS, seed := seed }
         else .Err .InvalidConfig) := by
  obtain ⟨b, k, hrun, hb, hk, hle, hmin⟩ := cuckoo_sized_loop keys 31 fuel 1 0 (by decide)
    (by decide) (by omega) (Or.inl rfl)
  refine ⟨b, k, hb, hk, hle, hmin, ?_⟩
  have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
  have h31 : (2 : Nat) ^ 31 = 2147483648 := by decide
  unfold cuckoo_sized
  simp only [hrun, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  by_cases hk30 : k ≤ 30
  · have hp : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
    have hc : ¬ b > CUCKOO_MAX_BUCKETS.toUInt64 := by
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [hb, show CUCKOO_MAX_BUCKETS.toUInt64.toNat = 1073741824 from rfl] at this
      omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, hk30]
  · have hk31 : k = 31 := by omega
    have hc : b > CUCKOO_MAX_BUCKETS.toUInt64 := by
      show CUCKOO_MAX_BUCKETS.toUInt64 < b
      rw [UInt64.lt_iff_toNat_lt, hb, hk31,
        show CUCKOO_MAX_BUCKETS.toUInt64.toNat = 1073741824 from rfl]
      omega
    simp only [hc, decide_true, ↓reduceIte, hk30]

theorem pow2_u32_valid : ∀ k, k < 31 →
    (0 < UInt32.ofNat (2 ^ k) ∧ UInt32.ofNat (2 ^ k) ≤ CUCKOO_MAX_BUCKETS) ∧
      UInt32.ofNat (2 ^ k) &&& (UInt32.ofNat (2 ^ k) - 1) = 0 := by decide

/-- A configuration `cuckoo_sized` returns is valid, has the default kick
budget and the requested seed, a power-of-two bucket count whose 243/256
load holds `keys`, and is the smallest such. -/
theorem cuckoo_sized_ok (keys : UInt32) (seed : UInt64) (fuel : Nat) (hf : 32 ≤ fuel)
    (cfg : Cuckoo) (h : cuckoo_sized keys seed fuel = some (.Ok cfg)) :
    CuckooValid cfg ∧ cfg.kicks = CUCKOO_DEFAULT_KICKS ∧ cfg.seed = seed ∧
      ∃ k, k ≤ 30 ∧ cfg.buckets.toNat = 2 ^ k ∧
        keys.toNat ≤ cfg.buckets.toNat * 4 * 243 / 256 ∧
        (k = 0 ∨ 2 ^ (k - 1) * 4 * 243 / 256 < keys.toNat) := by
  obtain ⟨b, k, hb, hk, hle, hmin, hs⟩ := cuckoo_sized_spec keys seed fuel hf
  rw [hs] at h
  split at h
  · rename_i hk30
    injection h with h
    injection h with h
    subst h
    have hp : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
    have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
    have hbu : b.toUInt32 = UInt32.ofNat (2 ^ k) := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, hb, UInt32.toNat_ofNat']
    have hbn : b.toUInt32.toNat = 2 ^ k := by
      rw [UInt64.toNat_toUInt32, hb]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨?_, (by decide : CUCKOO_DEFAULT_KICKS ≤ 65535)⟩, rfl, rfl, k, hk30, hbn, ?_, hmin⟩
    · show (0 < b.toUInt32 ∧ b.toUInt32 ≤ CUCKOO_MAX_BUCKETS) ∧ b.toUInt32 &&& (b.toUInt32 - 1) = 0
      rw [hbu]
      exact pow2_u32_valid k (by omega)
    · show keys.toNat ≤ b.toUInt32.toNat * 4 * 243 / 256
      rw [hbn]; exact hle
  · injection h with h
    cases h

/-- `cuckoo_sized` answers `.Ok` exactly when `keys` is at most
`4076863488` (243/256 of the four lanes of `2 ^ 30` buckets). -/
theorem cuckoo_sized_ok_iff (keys : UInt32) (seed : UInt64) (fuel : Nat) (hf : 32 ≤ fuel) :
    (∃ cfg, cuckoo_sized keys seed fuel = some (.Ok cfg)) ↔ keys.toNat ≤ 4076863488 := by
  obtain ⟨b, k, hb, hk, hle, hmin, hs⟩ := cuckoo_sized_spec keys seed fuel hf
  rw [hs]
  constructor
  · rintro ⟨cfg, h⟩
    split at h
    · rename_i hk30
      have := ccap_mono hk30
      rw [ccap_30] at this
      omega
    · injection h with h
      cases h
  · intro hkeys
    have hk30 : k ≤ 30 := by
      apply Classical.byContradiction
      intro hn
      have hk31 : k = 31 := by omega
      subst hk31
      rcases hmin with h0 | h1
      · omega
      · rw [show 31 - 1 = 30 from rfl, ccap_30] at h1
        omega
    exact ⟨_, by rw [if_pos hk30]⟩

/-! ## `xor_sized` -/

/-- The block length of `xor_sized` over the naturals: a third, rounded up,
of `32 + ceil(1.23 keys)` cells. -/
def xorBlock (keys : Nat) : Nat := (32 + (keys * 123 + 99) / 100 + 2) / 3

theorem xorBlock_u64 (keys : UInt32) :
    ((((32 : UInt64) + ((((keys.toUInt64) * (123 : UInt64)) + (99 : UInt64)) / (100 : UInt64))) +
      (2 : UInt64)) / (3 : UInt64)).toNat = xorBlock keys.toNat := by
  have hk := UInt32.toNat_lt keys
  unfold xorBlock
  simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt32.toNat_toUInt64, Nat.mod_eq_of_lt]

/-- `xor_sized` for every input and every fuel: the block length is
`xorBlock keys` over the naturals (nothing wraps), and the answer is `.Ok`
exactly when it is at most `XOR_MAX_BLOCK`. -/
theorem xor_sized_spec (keys : UInt32) (seed : UInt64) (fuel : Nat) :
    (xorBlock keys.toNat ≤ 1431655765 →
      ∃ cfg, xor_sized keys seed fuel = some (.Ok cfg) ∧
        cfg.block.toNat = xorBlock keys.toNat ∧ cfg.seed = seed) ∧
    (1431655765 < xorBlock keys.toNat →
      xor_sized keys seed fuel = some (.Err .InvalidConfig)) := by
  have hB := xorBlock_u64 keys
  unfold xor_sized
  simp only [Option.pure_def]
  generalize ((((32 : UInt64) + ((((keys.toUInt64) * (123 : UInt64)) + (99 : UInt64)) /
    (100 : UInt64))) + (2 : UInt64)) / (3 : UInt64)) = B at hB ⊢
  constructor
  · intro hle
    have hc : ¬ B > XOR_MAX_BLOCK.toUInt64 := by
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [hB, show XOR_MAX_BLOCK.toUInt64.toNat = 1431655765 from rfl] at this
      omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, rfl⟩
    show B.toUInt32.toNat = _
    rw [UInt64.toNat_toUInt32, hB]
    exact Nat.mod_eq_of_lt (by omega)
  · intro hgt
    have hc : B > XOR_MAX_BLOCK.toUInt64 := by
      show XOR_MAX_BLOCK.toUInt64 < B
      rw [UInt64.lt_iff_toNat_lt, hB, show XOR_MAX_BLOCK.toUInt64.toNat = 1431655765 from rfl]
      exact hgt
    simp only [hc, decide_true, ↓reduceIte]

/-- A configuration `xor_sized` returns is valid, carries the seed, and
its three blocks hold at least `keys + 32` cells, with `3 * block` not
wrapping in `u32`. -/
theorem xor_sized_ok (keys : UInt32) (seed : UInt64) (fuel : Nat) (cfg : Xor)
    (h : xor_sized keys seed fuel = some (.Ok cfg)) :
    XorValid cfg ∧ cfg.seed = seed ∧ cfg.block.toNat = xorBlock keys.toNat ∧
      keys.toNat + 32 ≤ 3 * cfg.block.toNat ∧ 3 * cfg.block.toNat < 2 ^ 32 := by
  obtain ⟨hok, herr⟩ := xor_sized_spec keys seed fuel
  by_cases hle : xorBlock keys.toNat ≤ 1431655765
  · obtain ⟨cfg', hc, hblock, hseed⟩ := hok hle
    rw [hc] at h
    injection h with h
    injection h with h
    subst h
    have hx : xorBlock keys.toNat = (32 + (keys.toNat * 123 + 99) / 100 + 2) / 3 := rfl
    refine ⟨⟨?_, ?_⟩, hseed, hblock, by omega, by omega⟩
    · rw [UInt32.lt_iff_toNat_lt, hblock, show (0 : UInt32).toNat = 0 from rfl]; omega
    · rw [UInt32.le_iff_toNat_le, hblock, show XOR_MAX_BLOCK.toNat = 1431655765 from rfl]
      exact hle
  · rw [herr (by omega)] at h
    injection h with h
    cases h

/-- `xor_sized` answers `.Ok` exactly when `keys` is at most `3491843303`. -/
theorem xor_sized_ok_iff (keys : UInt32) (seed : UInt64) (fuel : Nat) :
    (∃ cfg, xor_sized keys seed fuel = some (.Ok cfg)) ↔ keys.toNat ≤ 3491843303 := by
  obtain ⟨hok, herr⟩ := xor_sized_spec keys seed fuel
  have hx : xorBlock keys.toNat = (32 + (keys.toNat * 123 + 99) / 100 + 2) / 3 := rfl
  constructor
  · rintro ⟨cfg, h⟩
    apply Classical.byContradiction
    intro hn
    rw [herr (by omega)] at h
    injection h with h
    cases h
  · intro hk
    obtain ⟨cfg, hc, -⟩ := hok (by omega)
    exact ⟨cfg, hc⟩

/-! ## `bloom_sized`, `counting_sized` -/

/-- The word count of `bloom_sized` over the naturals, in the value `l`
that `log2_q16 one_in` returned: `l * 94549 / 65536 + 1` bits per key in
Q16, rounded up to bits and then to 64-bit words. -/
def bloomWords (keys l : Nat) : Nat :=
  ((keys * (l * 94549 / 65536 + 1) + 65535) / 65536 + 63) / 64

/-- The probe count of `bloom_sized` over the naturals: `l / 65536`
rounded to nearest, clamped to `1 ..= 32`. -/
def bloomProbes (l : Nat) : Nat :=
  if (l + 32768) / 65536 < 1 then 1 else if 32 < (l + 32768) / 65536 then 32
  else (l + 32768) / 65536

theorem bloomWords_u64 (keys l : UInt32) (hl : l.toNat < 2097152) :
    ((((((keys.toUInt64) * (((l.toUInt64 * (94549 : UInt64)) >>> (16 : UInt64)) + (1 : UInt64))) +
      (65535 : UInt64)) >>> (16 : UInt64)) + (63 : UInt64)) >>> (6 : UInt64)).toNat =
      bloomWords keys.toNat l.toNat := by
  have hk := UInt32.toNat_lt keys
  have hp : keys.toNat * (l.toNat * 94549 / 65536 + 1) ≤ 4294967295 * 3030000 :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold bloomWords
  simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight,
    UInt32.toNat_toUInt64, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]

theorem rounded_u32 (l : UInt32) (hl : l.toNat < 2097152) :
    (((l.toUInt64 + (32768 : UInt64)) >>> (16 : UInt64)).toUInt32).toNat =
      (l.toNat + 32768) / 65536 := by
  simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt, UInt64.toNat_toUInt32]

theorem probes_toNat (R : UInt32) (n : Nat) (hR : R.toNat = n) :
    (if decide (R < (1 : UInt32)) then (1 : UInt32)
      else (if decide (R > BLOOM_MAX_PROBES) then BLOOM_MAX_PROBES else R)).toNat =
      if n < 1 then 1 else if 32 < n then 32 else n := by
  by_cases h1 : R < (1 : UInt32)
  · have h1' : n < 1 := by
      have := UInt32.lt_iff_toNat_lt.mp h1
      rwa [hR] at this
    simp only [h1, decide_true, ↓reduceIte, h1']
    rfl
  · have h1' : ¬ n < 1 := by
      intro h
      exact h1 (UInt32.lt_iff_toNat_lt.mpr (by rw [hR]; exact h))
    by_cases h2 : R > BLOOM_MAX_PROBES
    · have h2' : 32 < n := by
        have := UInt32.lt_iff_toNat_lt.mp h2
        rwa [hR] at this
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, h1', h2']
      rfl
    · have h2' : ¬ 32 < n := by
        intro h
        exact h2 (UInt32.lt_iff_toNat_lt.mpr (by rw [hR]; exact h))
      simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, h1', h2']
      exact hR

theorem words_toNat (W : UInt64) (n : Nat) (hW : W.toNat = n) (hle : n ≤ 4294967295) :
    (if decide (W < (1 : UInt64)) then (1 : UInt32) else W.toUInt32).toNat =
      if n < 1 then 1 else n := by
  by_cases h1 : W < (1 : UInt64)
  · have h1' : n < 1 := by
      have := UInt64.lt_iff_toNat_lt.mp h1
      rwa [hW] at this
    simp only [h1, decide_true, ↓reduceIte, h1']
    rfl
  · have h1' : ¬ n < 1 := by
      intro h
      exact h1 (UInt64.lt_iff_toNat_lt.mpr (by rw [hW]; exact h))
    simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, h1']
    rw [UInt64.toNat_toUInt32, hW]
    exact Nat.mod_eq_of_lt (by omega)

/-- `bloom_sized` for every input, with fuel 33: in the value `l` that
`log2_q16 one_in` returns, the answer is `.InvalidConfig` for
`one_in < 2` or more than `2 ^ 32 - 1` words, and otherwise `.Ok` with
`max 1 (bloomWords keys l)` words and `bloomProbes l` probes. The formulas
are over the naturals: no intermediate value wraps. -/
theorem bloom_sized_spec (keys one_in : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel) :
    ∃ l : UInt32, log2_q16 one_in fuel = some l ∧ l.toNat < 2097152 ∧
      (one_in.toNat < 2 → bloom_sized keys one_in seed fuel = some (.Err .InvalidConfig)) ∧
      (2 ≤ one_in.toNat → 4294967295 < bloomWords keys.toNat l.toNat →
        bloom_sized keys one_in seed fuel = some (.Err .InvalidConfig)) ∧
      (2 ≤ one_in.toNat → bloomWords keys.toNat l.toNat ≤ 4294967295 →
        ∃ cfg, bloom_sized keys one_in seed fuel = some (.Ok cfg) ∧
          cfg.words.toNat = (if bloomWords keys.toNat l.toNat < 1 then 1
            else bloomWords keys.toNat l.toNat) ∧
          cfg.probes.toNat = bloomProbes l.toNat ∧ cfg.seed = seed) := by
  obtain ⟨l, hlog, hl, -, -⟩ := log2_q16_bounds one_in fuel hf
  have hW := bloomWords_u64 keys l hl
  have hR := rounded_u32 l hl
  refine ⟨l, hlog, hl, ?_, ?_, ?_⟩
  · intro h2
    have hlt : one_in < (2 : UInt32) := UInt32.lt_iff_toNat_lt.mpr h2
    unfold bloom_sized
    simp only [hlt, decide_true, ↓reduceIte, Option.pure_def]
  · intro h2 hgt
    have hlt : ¬ one_in < (2 : UInt32) := fun h => by
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [show (2 : UInt32).toNat = 2 from rfl] at this
      omega
    unfold bloom_sized
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hlog, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]
    generalize ((((((keys.toUInt64) * (((l.toUInt64 * (94549 : UInt64)) >>> (16 : UInt64)) +
      (1 : UInt64))) + (65535 : UInt64)) >>> (16 : UInt64)) + (63 : UInt64)) >>>
      (6 : UInt64)) = W at hW ⊢
    have hc : W > (4294967295 : UInt64) := by
      show (4294967295 : UInt64) < W
      rw [UInt64.lt_iff_toNat_lt, hW]
      exact hgt
    simp only [hc, decide_true, ↓reduceIte]
  · intro h2 hle
    have hlt : ¬ one_in < (2 : UInt32) := fun h => by
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [show (2 : UInt32).toNat = 2 from rfl] at this
      omega
    unfold bloom_sized
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hlog, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]
    generalize ((((((keys.toUInt64) * (((l.toUInt64 * (94549 : UInt64)) >>> (16 : UInt64)) +
      (1 : UInt64))) + (65535 : UInt64)) >>> (16 : UInt64)) + (63 : UInt64)) >>>
      (6 : UInt64)) = W at hW ⊢
    have hc : ¬ W > (4294967295 : UInt64) := by
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [hW, show (4294967295 : UInt64).toNat = 4294967295 from rfl] at this
      omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, words_toNat W _ hW hle, probes_toNat _ _ hR, rfl⟩

/-- A configuration `bloom_sized` returns is one `bloom_add` and
`bloom_contains` accept (`ProbeValid`), carries the seed, and has at least
the requested bits: `64 * words` bits cover `keys` keys at the per-key
budget `l * 94549 / 65536 + 1` (Q16). -/
theorem bloom_sized_ok (keys one_in : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel)
    (cfg : Bloom) (h : bloom_sized keys one_in seed fuel = some (.Ok cfg)) :
    ProbeValid cfg.words cfg.probes ∧ cfg.seed = seed ∧
      ∃ l : UInt32, log2_q16 one_in fuel = some l ∧
        keys.toNat * (l.toNat * 94549 / 65536 + 1) ≤ 64 * cfg.words.toNat * 65536 := by
  obtain ⟨l, hlog, hl, he1, he2, hok⟩ := bloom_sized_spec keys one_in seed fuel hf
  by_cases h2 : one_in.toNat < 2
  · rw [he1 h2] at h
    injection h with h
    cases h
  · by_cases hle : bloomWords keys.toNat l.toNat ≤ 4294967295
    · obtain ⟨cfg', hc, hw, hp, hseed⟩ := hok (by omega) hle
      rw [hc] at h
      injection h with h
      injection h with h
      subst h
      have hp' : 1 ≤ cfg'.probes.toNat ∧ cfg'.probes.toNat ≤ 32 := by
        rw [hp]; unfold bloomProbes
        split
        · omega
        · split <;> omega
      have hw' : 1 ≤ cfg'.words.toNat ∧ bloomWords keys.toNat l.toNat ≤ cfg'.words.toNat := by
        rw [hw]; split <;> omega
      refine ⟨⟨?_, ?_, hp'.2⟩, hseed, l, hlog, ?_⟩
      · intro h0
        rw [h0, show (0 : UInt32).toNat = 0 from rfl] at hw'
        omega
      · intro h0
        rw [h0, show (0 : UInt32).toNat = 0 from rfl] at hp'
        omega
      · have hb : bloomWords keys.toNat l.toNat =
            ((keys.toNat * (l.toNat * 94549 / 65536 + 1) + 65535) / 65536 + 63) / 64 := rfl
        omega
    · rw [he2 (by omega) (by omega)] at h
      injection h with h
      cases h

/-- `counting_sized` returns `bloom_sized`'s configuration with four
times the words (one four-bit counter per filter bit), with no wrap, and
it is one `counting_add` accepts. -/
theorem counting_sized_ok (keys one_in : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel)
    (cfg : Counting) (h : counting_sized keys one_in seed fuel = some (.Ok cfg)) :
    ProbeValid cfg.words cfg.probes ∧ cfg.seed = seed ∧
      ∃ b, bloom_sized keys one_in seed fuel = some (.Ok b) ∧
        cfg.words.toNat = 4 * b.words.toNat ∧ cfg.probes = b.probes := by
  unfold counting_sized at h
  cases hb : bloom_sized keys one_in seed fuel with
  | none => rw [hb] at h; cases h
  | some r =>
    rw [hb] at h
    cases r with
    | Err e =>
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      injection h with h
      cases h
    | Ok b =>
      obtain ⟨⟨hw0, hp0, hp32⟩, -, -⟩ := bloom_sized_ok keys one_in seed fuel hf b hb
      have hbw := UInt32.toNat_lt b.words
      have hsh : ((b.words.toUInt64) <<< (2 : UInt64)).toNat = 4 * b.words.toNat := by
        simp (disch := omega) [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt]
        omega
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      generalize ((b.words.toUInt64) <<< (2 : UInt64)) = W at hsh h
      by_cases hc : W > (4294967295 : UInt64)
      · simp only [hc, decide_true, ↓reduceIte] at h
        injection h with h
        cases h
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        injection h with h
        injection h with h
        subst h
        have hcn : ¬ (4294967295 : UInt64).toNat < W.toNat :=
          fun hh => hc (UInt64.lt_iff_toNat_lt.mpr hh)
        rw [hsh, show (4294967295 : UInt64).toNat = 4294967295 from rfl] at hcn
        have hwn : W.toUInt32.toNat = 4 * b.words.toNat := by
          rw [UInt64.toNat_toUInt32, hsh]
          exact Nat.mod_eq_of_lt (by omega)
        have hb0 : b.words.toNat ≠ 0 := by
          intro h0
          exact hw0 (UInt32.toNat_inj.mp (by rw [h0]; rfl))
        refine ⟨⟨?_, hp0, hp32⟩, rfl, b, rfl, hwn, rfl⟩
        intro h0
        have : W.toUInt32.toNat = 0 := by
          show ({ words := W.toUInt32, probes := b.probes, seed := seed } : Counting).words.toNat = 0
          rw [h0]; rfl
        omega

/-! ## `blocked_sized` -/

theorem blocked_table_mono : ∀ t, t < 24 →
    (BLOCKED_BITS_Q8.getD t 0).toNat ≤ (BLOCKED_BITS_Q8.getD (t + 1) 0).toNat := by decide

theorem blocked_table_le : ∀ t, t < 25 → (BLOCKED_BITS_Q8.getD t 0).toNat ≤ 21837 := by decide

/-- Bits per key (Q8) of `blocked_sized` over the naturals: the table
entry at `t = l / 65536`, interpolated linearly to the next entry by the
fraction `l % 65536`. -/
def blockedPerKey (l : Nat) : Nat :=
  (BLOCKED_BITS_Q8.getD (l / 65536) 0).toNat +
    (((if 24 ≤ l / 65536 then (BLOCKED_BITS_Q8.getD (l / 65536) 0).toNat
        else (BLOCKED_BITS_Q8.getD (l / 65536 + 1) 0).toNat) -
      (BLOCKED_BITS_Q8.getD (l / 65536) 0).toNat) * (l % 65536) + 65535) / 65536

/-- The block count of `blocked_sized` over the naturals. -/
def blockedBlocks (keys l : Nat) : Nat := ((keys * blockedPerKey l + 255) / 256 + 511) / 512

theorem blocked_tail (keys : UInt32) (low high frac : UInt64) (a b f : Nat)
    (hlow : low.toNat = a) (hhigh : high.toNat = b) (hfrac : frac.toNat = f)
    (hab : a ≤ b) (hb : b ≤ 21837) (hf : f < 65536) :
    ((((((keys.toUInt64) * (low + ((((high - low) * frac) + (65535 : UInt64)) >>>
      (16 : UInt64)))) + (255 : UInt64)) >>> (8 : UInt64)) + (511 : UInt64)) >>>
      (9 : UInt64)).toNat =
      ((keys.toNat * (a + ((b - a) * f + 65535) / 65536) + 255) / 256 + 511) / 512 := by
  have hk := UInt32.toNat_lt keys
  have hsub : (high - low).toNat = b - a := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hhigh, hlow]
  generalize high - low = d at hsub
  have h1 : (b - a) * f ≤ 21837 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : keys.toNat * (a + ((b - a) * f + 65535) / 65536) ≤ 4294967295 * 43675 :=
    Nat.mul_le_mul (by omega) (by omega)
  simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight,
    UInt32.toNat_toUInt64, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt, hlow, hsub, hfrac]

/-- `blocked_sized` for every input, with fuel 33: `.InvalidConfig`
outside `2 ≤ one_in ≤ 2 ^ 24`; inside, the table index `l / 65536` is at
most 24 (both table reads are in bounds), and the answer is `.Ok` with
`max 1 (blockedBlocks keys l)` blocks unless that exceeds
`BLOCKED_MAX_BLOCKS`. The formulas are over the naturals: no intermediate
value wraps, and `high - low` is never negative (`blocked_table_mono`). -/
theorem blocked_sized_spec (keys one_in : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel) :
    ∃ l : UInt32, log2_q16 one_in fuel = some l ∧
      ((one_in.toNat < 2 ∨ 16777216 < one_in.toNat) →
        blocked_sized keys one_in seed fuel = some (.Err .InvalidConfig)) ∧
      (2 ≤ one_in.toNat → one_in.toNat ≤ 16777216 →
        l.toNat / 65536 ≤ 24 ∧
        (536870911 < blockedBlocks keys.toNat l.toNat →
          blocked_sized keys one_in seed fuel = some (.Err .InvalidConfig)) ∧
        (blockedBlocks keys.toNat l.toNat ≤ 536870911 →
          ∃ cfg, blocked_sized keys one_in seed fuel = some (.Ok cfg) ∧
            cfg.blocks.toNat = (if blockedBlocks keys.toNat l.toNat < 1 then 1
              else blockedBlocks keys.toNat l.toNat) ∧ cfg.seed = seed)) := by
  obtain ⟨l, hlog, hl, -, h24⟩ := log2_q16_bounds one_in fuel hf
  refine ⟨l, hlog, ?_, ?_⟩
  · intro hout
    have hc : (one_in < (2 : UInt32)) ∨ (one_in > (16777216 : UInt32)) := by
      rcases hout with h | h
      · exact Or.inl (UInt32.lt_iff_toNat_lt.mpr h)
      · exact Or.inr (UInt32.lt_iff_toNat_lt.mpr h)
    unfold blocked_sized
    rcases hc with h | h
    · simp only [h, decide_true, Bool.true_or, ↓reduceIte, Option.pure_def]
    · simp only [h, decide_true, Bool.or_true, ↓reduceIte, Option.pure_def]
  · intro h2 h16
    have ht24 := h24 h16
    have hn1 : ¬ one_in < (2 : UInt32) := fun h => by
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [show (2 : UInt32).toNat = 2 from rfl] at this
      omega
    have hn2 : ¬ one_in > (16777216 : UInt32) := fun h => by
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [show (16777216 : UInt32).toNat = 16777216 from rfl] at this
      omega
    have ht : (l >>> (16 : UInt32)).toNat = l.toNat / 65536 := by
      simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have ht1 : ((l >>> (16 : UInt32)) + (1 : UInt32)).toNat = l.toNat / 65536 + 1 := by
      rw [u32_succ _ (by rw [ht]; omega), ht]
    have hfrac : ((l &&& (65535 : UInt32)).toUInt64).toNat = l.toNat % 65536 := by
      rw [UInt32.toNat_toUInt64, UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod l.toNat 16
    have hlow : ((BLOCKED_BITS_Q8.getD (l >>> (16 : UInt32)).toNat (0 : UInt32)).toUInt64).toNat =
        (BLOCKED_BITS_Q8.getD (l.toNat / 65536) 0).toNat := by
      rw [UInt32.toNat_toUInt64, ht]
    have hhigh : (if decide ((l >>> (16 : UInt32)) >= (24 : UInt32))
          then ((BLOCKED_BITS_Q8.getD (l >>> (16 : UInt32)).toNat (0 : UInt32)).toUInt64)
          else ((BLOCKED_BITS_Q8.getD ((l >>> (16 : UInt32)) + (1 : UInt32)).toNat
            (0 : UInt32)).toUInt64)).toNat =
        (if 24 ≤ l.toNat / 65536 then (BLOCKED_BITS_Q8.getD (l.toNat / 65536) 0).toNat
          else (BLOCKED_BITS_Q8.getD (l.toNat / 65536 + 1) 0).toNat) := by
      by_cases hge : (l >>> (16 : UInt32)) >= (24 : UInt32)
      · have hge' : 24 ≤ l.toNat / 65536 := by
          have := UInt32.le_iff_toNat_le.mp hge
          rwa [ht] at this
        simp only [hge, decide_true, ↓reduceIte, hge', hlow]
      · have hge' : ¬ 24 ≤ l.toNat / 65536 := by
          intro h
          exact hge (UInt32.le_iff_toNat_le.mpr (by rw [ht]; exact h))
        simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, hge',
          UInt32.toNat_toUInt64, ht1]
    have hab : (BLOCKED_BITS_Q8.getD (l.toNat / 65536) 0).toNat ≤
        (if 24 ≤ l.toNat / 65536 then (BLOCKED_BITS_Q8.getD (l.toNat / 65536) 0).toNat
          else (BLOCKED_BITS_Q8.getD (l.toNat / 65536 + 1) 0).toNat) := by
      split
      · exact Nat.le_refl _
      · exact blocked_table_mono _ (by omega)
    have hbb : (if 24 ≤ l.toNat / 65536 then (BLOCKED_BITS_Q8.getD (l.toNat / 65536) 0).toNat
          else (BLOCKED_BITS_Q8.getD (l.toNat / 65536 + 1) 0).toNat) ≤ 21837 := by
      split
      · exact blocked_table_le _ (by omega)
      · exact blocked_table_le _ (by omega)
    have hB0 := blocked_tail keys _ _ _ _ _ _ hlow hhigh hfrac hab hbb (Nat.mod_lt _ (by decide))
    have hB : _ = blockedBlocks keys.toNat l.toNat := hB0
    refine ⟨ht24, ?_, ?_⟩
    · intro hgt
      unfold blocked_sized
      simp only [hn1, hn2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hlog,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      generalize hBg : ((((((keys.toUInt64) * (_ + _)) + (255 : UInt64)) >>> (8 : UInt64)) +
        (511 : UInt64)) >>> (9 : UInt64)) = B at hB ⊢
      have hc : B > BLOCKED_MAX_BLOCKS.toUInt64 := by
        show BLOCKED_MAX_BLOCKS.toUInt64 < B
        rw [UInt64.lt_iff_toNat_lt, hB,
          show BLOCKED_MAX_BLOCKS.toUInt64.toNat = 536870911 from rfl]
        exact hgt
      simp only [hc, decide_true, ↓reduceIte]
    · intro hle
      unfold blocked_sized
      simp only [hn1, hn2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hlog,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      generalize hBg : ((((((keys.toUInt64) * (_ + _)) + (255 : UInt64)) >>> (8 : UInt64)) +
        (511 : UInt64)) >>> (9 : UInt64)) = B at hB ⊢
      have hc : ¬ B > BLOCKED_MAX_BLOCKS.toUInt64 := by
        intro h
        have := UInt64.lt_iff_toNat_lt.mp h
        rw [hB, show BLOCKED_MAX_BLOCKS.toUInt64.toNat = 536870911 from rfl] at this
        exact absurd hle (by omega)
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, words_toNat B _ hB (by omega), rfl⟩

/-- A configuration `blocked_sized` returns is one `blocked_add` and
`blocked_contains` accept, carries the seed, and has at least the
requested bits: `512 * blocks` bits cover `keys` keys at
`blockedPerKey l / 256` bits per key. -/
theorem blocked_sized_ok (keys one_in : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel)
    (cfg : Blocked) (h : blocked_sized keys one_in seed fuel = some (.Ok cfg)) :
    BlockedValid cfg ∧ cfg.seed = seed ∧
      ∃ l : UInt32, log2_q16 one_in fuel = some l ∧
        keys.toNat * blockedPerKey l.toNat ≤ 512 * cfg.blocks.toNat * 256 := by
  obtain ⟨l, hlog, herr, hin⟩ := blocked_sized_spec keys one_in seed fuel hf
  by_cases hr : 2 ≤ one_in.toNat ∧ one_in.toNat ≤ 16777216
  · obtain ⟨-, he2, hok⟩ := hin hr.1 hr.2
    by_cases hle : blockedBlocks keys.toNat l.toNat ≤ 536870911
    · obtain ⟨cfg', hc, hblocks, hseed⟩ := hok hle
      rw [hc] at h
      injection h with h
      injection h with h
      subst h
      have hbd : blockedBlocks keys.toNat l.toNat =
          ((keys.toNat * blockedPerKey l.toNat + 255) / 256 + 511) / 512 := rfl
      have hb' : 1 ≤ cfg'.blocks.toNat ∧ cfg'.blocks.toNat ≤ 536870911 ∧
          blockedBlocks keys.toNat l.toNat ≤ cfg'.blocks.toNat := by
        rw [hblocks]; split <;> omega
      refine ⟨⟨?_, hb'.2.1⟩, hseed, l, hlog, by omega⟩
      intro h0
      rw [h0, show (0 : UInt32).toNat = 0 from rfl] at hb'
      omega
    · rw [he2 (by omega)] at h
      injection h with h
      cases h
  · rw [herr (by omega)] at h
    injection h with h
    cases h

/-! ## `fuse_sized` -/

/-- The segment-length exponent of `fuse_sized` over the naturals, in the
value `l` that `log2_q16 keys` returned. -/
def fuseExp (keys l : Nat) : Nat :=
  if keys = 0 then 2 else (l * 4294967296 / 7454010993 + 147456) / 65536

/-- The segment length: `2 ^ fuseExp`, capped at `2 ^ 18`. -/
def fuseLen (keys l : Nat) : Nat := if 18 ≤ fuseExp keys l then 262144 else 2 ^ fuseExp keys l

/-- The Q32 ratio `0.25 log2(10^6) / log2 n` (used only for `keys ≥ 2`). -/
def fuseRatio (l : Nat) : Nat := 1402559449726976 / l

/-- The varying size factor times `keys`, in Q16. -/
def fuseVarying (keys l : Nat) : Nat :=
  keys * 57344 + keys * (fuseRatio l / 65536) + keys * (fuseRatio l % 65536) / 65536

/-- The requested cell count: `keys * max(1.125, 0.875 + ratio)`, rounded. -/
def fuseCapacity (keys l : Nat) : Nat :=
  if keys ≤ 1 then 0
  else ((if fuseVarying keys l < keys * 73728 then keys * 73728 else fuseVarying keys l) +
    32768) / 65536

/-- The segment count: the capacity in whole segments, less two, at least one. -/
def fuseCount (keys l : Nat) : Nat :=
  if (fuseCapacity keys l + fuseLen keys l - 1) / fuseLen keys l ≤ 2 then 1
  else (fuseCapacity keys l + fuseLen keys l - 1) / fuseLen keys l - 2

theorem fuseExp_u64 (keys l : UInt32) (hl : l.toNat < 2097152) :
    (if (keys == (0 : UInt32)) then (2 : UInt64)
      else ((((l.toUInt64 <<< (32 : UInt64)) / (7454010993 : UInt64)) + (147456 : UInt64)) >>>
        (16 : UInt64))).toNat = fuseExp keys.toNat l.toNat := by
  unfold fuseExp
  by_cases h0 : keys = 0
  · subst h0
    have hb : ((0 : UInt32) == (0 : UInt32)) = true := rfl
    rw [hb, if_pos (show true = true from rfl), if_pos (show UInt32.toNat 0 = 0 from rfl)]
    rfl
  · have hn : keys.toNat ≠ 0 := fun h => h0 (UInt32.toNat_inj.mp h)
    have hbeq : (keys == (0 : UInt32)) = false := by simp [h0]
    rw [hbeq, if_neg hn]
    simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_shiftLeft,
      UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt]

theorem fuseLen_u64 (E : UInt64) (e : Nat) (hE : E.toNat = e) :
    (if decide (E >= (18 : UInt64)) then (262144 : UInt64) else ((1 : UInt64) <<< E)).toNat =
      if 18 ≤ e then 262144 else 2 ^ e := by
  by_cases h : E >= (18 : UInt64)
  · have h' : 18 ≤ e := by
      have := UInt64.le_iff_toNat_le.mp h
      rwa [hE] at this
    simp only [h, decide_true, ↓reduceIte, h']
    rfl
  · have h' : ¬ 18 ≤ e := by
      intro hh
      exact h (UInt64.le_iff_toNat_le.mpr (by rw [hE]; exact hh))
    have hp : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, h']
    rw [UInt64.toNat_shiftLeft, hE, Nat.mod_eq_of_lt (by omega : e < 64), Nat.shiftLeft_eq,
      show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt hp

theorem fuseRatio_le (l : Nat) (hl : 65536 ≤ l) : fuseRatio l ≤ 21401358791 := by
  unfold fuseRatio
  have h := Nat.div_le_div_left (a := 1402559449726976) hl (by decide : 0 < 65536)
  omega

theorem fuse_cap_tail (keys : UInt32) (R : UInt64) (r : Nat) (hR : R.toNat = r)
    (hr : r ≤ 21401358791) :
    (((if decide ((((keys.toUInt64 * (57344 : UInt64)) + (keys.toUInt64 * (R >>> (16 : UInt64)))) +
          ((keys.toUInt64 * (R &&& (65535 : UInt64))) >>> (16 : UInt64))) <
          (keys.toUInt64 * (73728 : UInt64)))
        then (keys.toUInt64 * (73728 : UInt64))
        else (((keys.toUInt64 * (57344 : UInt64)) + (keys.toUInt64 * (R >>> (16 : UInt64)))) +
          ((keys.toUInt64 * (R &&& (65535 : UInt64))) >>> (16 : UInt64)))) + (32768 : UInt64)) >>>
        (16 : UInt64)).toNat =
      ((if keys.toNat * 57344 + keys.toNat * (r / 65536) + keys.toNat * (r % 65536) / 65536 <
          keys.toNat * 73728 then keys.toNat * 73728
        else keys.toNat * 57344 + keys.toNat * (r / 65536) + keys.toNat * (r % 65536) / 65536) +
        32768) / 65536 := by
  have hk := UInt32.toNat_lt keys
  have hand : (R &&& (65535 : UInt64)).toNat = r % 65536 := by
    rw [UInt64.toNat_and, hR]
    exact Nat.and_two_pow_sub_one_eq_mod r 16
  generalize R &&& (65535 : UInt64) = A at hand ⊢
  have p1 : keys.toNat * (r / 65536) ≤ 4294967295 * 326560 :=
    Nat.mul_le_mul (by omega) (by omega)
  have p2 : keys.toNat * (r % 65536) ≤ 4294967295 * 65535 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hV : (((keys.toUInt64 * (57344 : UInt64)) + (keys.toUInt64 * (R >>> (16 : UInt64)))) +
      ((keys.toUInt64 * A) >>> (16 : UInt64))).toNat =
      keys.toNat * 57344 + keys.toNat * (r / 65536) + keys.toNat * (r % 65536) / 65536 := by
    simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight,
      UInt32.toNat_toUInt64, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt, hR, hand]
  have hF : (keys.toUInt64 * (73728 : UInt64)).toNat = keys.toNat * 73728 := by
    simp (disch := omega) [UInt64.toNat_mul, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt]
  generalize (((keys.toUInt64 * (57344 : UInt64)) + (keys.toUInt64 * (R >>> (16 : UInt64)))) +
      ((keys.toUInt64 * A) >>> (16 : UInt64))) = V at hV ⊢
  generalize (keys.toUInt64 * (73728 : UInt64)) = F at hF ⊢
  have hv : keys.toNat * 57344 + keys.toNat * (r / 65536) + keys.toNat * (r % 65536) / 65536 ≤
      1648859419386975 := by omega
  generalize keys.toNat * 57344 + keys.toNat * (r / 65536) + keys.toNat * (r % 65536) / 65536 = v
    at hV hv ⊢
  by_cases hc : V < F
  · have hc' : v < keys.toNat * 73728 := by
      have := UInt64.lt_iff_toNat_lt.mp hc
      rwa [hV, hF] at this
    simp only [hc, decide_true, ↓reduceIte, hc']
    simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt, hF]
  · have hc' : ¬ v < keys.toNat * 73728 := by
      intro h
      exact hc (UInt64.lt_iff_toNat_lt.mpr (by rw [hV, hF]; exact h))
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, hc']
    simp (disch := omega) [UInt64.toNat_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt, hV]

theorem fuseCapacity_u64 (keys l : UInt32) (hl2 : 2 ≤ keys.toNat → 65536 ≤ l.toNat) :
    (if decide (keys <= (1 : UInt32)) then (0 : UInt64)
      else ((((if decide ((((keys.toUInt64 * (57344 : UInt64)) + (keys.toUInt64 *
          ((if decide (keys <= (1 : UInt32)) then (0 : UInt64)
            else (((21401358791 : UInt64) <<< (16 : UInt64)) / l.toUInt64)) >>> (16 : UInt64)))) +
          ((keys.toUInt64 * ((if decide (keys <= (1 : UInt32)) then (0 : UInt64)
            else (((21401358791 : UInt64) <<< (16 : UInt64)) / l.toUInt64)) &&&
              (65535 : UInt64))) >>> (16 : UInt64))) < (keys.toUInt64 * (73728 : UInt64)))
        then (keys.toUInt64 * (73728 : UInt64))
        else (((keys.toUInt64 * (57344 : UInt64)) + (keys.toUInt64 *
          ((if decide (keys <= (1 : UInt32)) then (0 : UInt64)
            else (((21401358791 : UInt64) <<< (16 : UInt64)) / l.toUInt64)) >>> (16 : UInt64)))) +
          ((keys.toUInt64 * ((if decide (keys <= (1 : UInt32)) then (0 : UInt64)
            else (((21401358791 : UInt64) <<< (16 : UInt64)) / l.toUInt64)) &&&
              (65535 : UInt64))) >>> (16 : UInt64)))) + (32768 : UInt64)) >>>
        (16 : UInt64)))).toNat = fuseCapacity keys.toNat l.toNat := by
  unfold fuseCapacity
  by_cases hk : keys <= (1 : UInt32)
  · have hk' : keys.toNat ≤ 1 := UInt32.le_iff_toNat_le.mp hk
    simp only [hk, decide_true, ↓reduceIte, hk']
    rfl
  · have hk' : ¬ keys.toNat ≤ 1 := fun h => hk (UInt32.le_iff_toNat_le.mpr h)
    have hR : ((((21401358791 : UInt64) <<< (16 : UInt64)) / l.toUInt64)).toNat =
        fuseRatio l.toNat := by
      unfold fuseRatio
      rw [UInt64.toNat_div, UInt32.toNat_toUInt64,
        show ((21401358791 : UInt64) <<< (16 : UInt64)).toNat = 1402559449726976 from by decide]
    simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, hk']
    exact fuse_cap_tail keys _ _ hR (fuseRatio_le _ (hl2 (by omega)))

theorem fuse_count_tail (Cap Len : UInt64) (c len : Nat) (hC : Cap.toNat = c)
    (hL : Len.toNat = len) (hlen : 1 ≤ len) (hlen' : len ≤ 262144)
    (hc : c < 1125899906842624) :
    (if decide ((((Cap + Len) - (1 : UInt64)) / Len) <= (2 : UInt64)) then (1 : UInt64)
      else ((((Cap + Len) - (1 : UInt64)) / Len) - (2 : UInt64))).toNat =
      if (c + len - 1) / len ≤ 2 then 1 else (c + len - 1) / len - 2 := by
  have hadd : (Cap + Len).toNat = c + len := by
    rw [UInt64.toNat_add, hC, hL]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub : ((Cap + Len) - (1 : UInt64)).toNat = c + len - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by rw [hadd, show (1 : UInt64).toNat = 1 from rfl]; omega)), hadd]
    rfl
  have hS : (((Cap + Len) - (1 : UInt64)) / Len).toNat = (c + len - 1) / len := by
    rw [UInt64.toNat_div, hsub, hL]
  generalize (((Cap + Len) - (1 : UInt64)) / Len) = S at hS ⊢
  generalize (c + len - 1) / len = s at hS ⊢
  by_cases h : S <= (2 : UInt64)
  · have h' : s ≤ 2 := by
      have := UInt64.le_iff_toNat_le.mp h
      rwa [hS] at this
    simp only [h, decide_true, ↓reduceIte, h']
    rfl
  · have h' : ¬ s ≤ 2 := by
      intro hh
      exact h (UInt64.le_iff_toNat_le.mpr (by rw [hS]; exact hh))
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, h']
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by rw [hS, show (2 : UInt64).toNat = 2 from rfl]; omega)), hS]
    rfl

/-- The segment length is `2 ^ e` for some `2 ≤ e ≤ 18`. -/
theorem fuseLen_pow (keys l : Nat) : ∃ e, 2 ≤ e ∧ e ≤ 18 ∧ fuseLen keys l = 2 ^ e := by
  have h2 : 2 ≤ fuseExp keys l := by
    unfold fuseExp
    split <;> omega
  unfold fuseLen
  by_cases h : 18 ≤ fuseExp keys l
  · exact ⟨18, by decide, by decide, by rw [if_pos h]⟩
  · exact ⟨fuseExp keys l, h2, by omega, by rw [if_neg h]⟩

theorem fuseLen_bounds (keys l : Nat) : 4 ≤ fuseLen keys l ∧ fuseLen keys l ≤ 262144 := by
  obtain ⟨e, h2, h18, he⟩ := fuseLen_pow keys l
  have a : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) h2
  have b : 2 ^ e ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) h18
  have c : (2 : Nat) ^ 2 = 4 := by decide
  have d : (2 : Nat) ^ 18 = 262144 := by decide
  rw [he]; omega

/-- The requested capacity is at least `keys` (for `keys ≥ 2`) and far
below `2 ^ 64`. -/
theorem fuseCapacity_bounds (keys l : Nat) (hk : keys < 4294967296)
    (hl : 2 ≤ keys → 65536 ≤ l) :
    fuseCapacity keys l < 1125899906842624 ∧ (2 ≤ keys → keys ≤ fuseCapacity keys l) := by
  unfold fuseCapacity
  by_cases h1 : keys ≤ 1
  · rw [if_pos h1]; exact ⟨by omega, by omega⟩
  · rw [if_neg h1]
    have hr := fuseRatio_le l (hl (by omega))
    have p1 : keys * (fuseRatio l / 65536) ≤ 4294967295 * 326560 :=
      Nat.mul_le_mul (by omega) (by omega)
    have p2 : keys * (fuseRatio l % 65536) ≤ 4294967295 * 65535 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold fuseVarying
    split <;> exact ⟨by omega, by omega⟩

/-- `fuse_sized` for every input, with fuel 33: in the value `l` that
`log2_q16 keys` returns, the answer is `.Ok` with segment length `fuseLen`
and segment count `fuseCount` unless the count exceeds `FUSE_MAX_SEGMENTS`,
and then `.InvalidConfig`. The formulas are over the naturals: no
intermediate value wraps. The divisor `l` is at least `2 ^ 16` whenever
`keys ≥ 2`, which is when it is used. -/
theorem fuse_sized_spec (keys : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel) :
    ∃ l : UInt32, log2_q16 keys fuel = some l ∧ l.toNat < 2097152 ∧
      (2 ≤ keys.toNat → 65536 ≤ l.toNat) ∧
      (16381 < fuseCount keys.toNat l.toNat →
        fuse_sized keys seed fuel = some (.Err .InvalidConfig)) ∧
      (fuseCount keys.toNat l.toNat ≤ 16381 →
        ∃ cfg, fuse_sized keys seed fuel = some (.Ok cfg) ∧
          cfg.segment_length.toNat = fuseLen keys.toNat l.toNat ∧
          cfg.segment_count.toNat = fuseCount keys.toNat l.toNat ∧ cfg.seed = seed) := by
  obtain ⟨l, hlog, hl, hl2, -⟩ := log2_q16_bounds keys fuel hf
  have hE := fuseExp_u64 keys l hl
  have hLen0 := fuseLen_u64 _ _ hE
  have hLen : _ = fuseLen keys.toNat l.toNat := hLen0
  have hCap := fuseCapacity_u64 keys l hl2
  have hlb := fuseLen_bounds keys.toNat l.toNat
  have hcb := fuseCapacity_bounds keys.toNat l.toNat (UInt32.toNat_lt keys) hl2
  have hCount0 := fuse_count_tail _ _ _ _ hCap hLen (by omega) hlb.2 hcb.1
  have hCount : _ = fuseCount keys.toNat l.toNat := hCount0
  refine ⟨l, hlog, hl, hl2, ?_, ?_⟩
  · intro hgt
    unfold fuse_sized
    simp only [hlog, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    generalize hg : (if decide (_ <= (2 : UInt64)) then (1 : UInt64) else _ - (2 : UInt64)) = Cn
      at hCount ⊢
    have hc : Cn > FUSE_MAX_SEGMENTS.toUInt64 := by
      show FUSE_MAX_SEGMENTS.toUInt64 < Cn
      rw [UInt64.lt_iff_toNat_lt, hCount, show FUSE_MAX_SEGMENTS.toUInt64.toNat = 16381 from rfl]
      exact hgt
    simp only [hc, decide_true, ↓reduceIte]
  · intro hle
    unfold fuse_sized
    simp only [hlog, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    generalize hg : (if decide (_ <= (2 : UInt64)) then (1 : UInt64) else _ - (2 : UInt64)) = Cn
      at hCount ⊢
    have hc : ¬ Cn > FUSE_MAX_SEGMENTS.toUInt64 := by
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [hCount, show FUSE_MAX_SEGMENTS.toUInt64.toNat = 16381 from rfl] at this
      omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_, rfl⟩
    · show (UInt64.toUInt32 _).toNat = _
      rw [UInt64.toNat_toUInt32, hLen]
      exact Nat.mod_eq_of_lt (by omega)
    · show (UInt64.toUInt32 _).toNat = _
      rw [UInt64.toNat_toUInt32, hCount]
      exact Nat.mod_eq_of_lt (by omega)

theorem seg_mul (c len : Nat) (h : 1 ≤ len) : c ≤ (c + len - 1) / len * len := by
  have h1 := Nat.div_add_mod (c + len - 1) len
  have h2 := Nat.mod_lt (c + len - 1) (by omega : len > 0)
  rw [Nat.mul_comm]
  omega

theorem pow2_u32_fuse : ∀ e, e < 19 → 2 ≤ e →
    4 ≤ UInt32.ofNat (2 ^ e) ∧ UInt32.ofNat (2 ^ e) ≤ FUSE_MAX_SEGMENT ∧
      UInt32.ofNat (2 ^ e) &&& (UInt32.ofNat (2 ^ e) - 1) = 0 := by decide

/-- A geometry `fuse_sized` returns is one the build and the queries
accept (`FuseValid`), carries the seed, has a power-of-two segment length,
and has at least `keys` cells, counted over the naturals (so `fuse_cells`
does not wrap). -/
theorem fuse_sized_ok (keys : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel)
    (cfg : Fuse) (h : fuse_sized keys seed fuel = some (.Ok cfg)) :
    FuseValid cfg ∧ cfg.seed = seed ∧
      (∃ e, 2 ≤ e ∧ e ≤ 18 ∧ cfg.segment_length.toNat = 2 ^ e) ∧
      keys.toNat ≤ (cfg.segment_count.toNat + 2) * cfg.segment_length.toNat ∧
      (cfg.segment_count.toNat + 2) * cfg.segment_length.toNat < 2 ^ 32 := by
  obtain ⟨l, hlog, hl, hl2, herr, hok⟩ := fuse_sized_spec keys seed fuel hf
  by_cases hle : fuseCount keys.toNat l.toNat ≤ 16381
  · obtain ⟨cfg', hc, hlen, hcount, hseed⟩ := hok hle
    rw [hc] at h
    injection h with h
    injection h with h
    subst h
    obtain ⟨e, he2, he18, hpow⟩ := fuseLen_pow keys.toNat l.toNat
    have hlb := fuseLen_bounds keys.toNat l.toNat
    have hcb := fuseCapacity_bounds keys.toNat l.toNat (UInt32.toNat_lt keys) hl2
    have hcount1 : 1 ≤ fuseCount keys.toNat l.toNat := by
      unfold fuseCount; split <;> omega
    have hseg : (fuseCapacity keys.toNat l.toNat + fuseLen keys.toNat l.toNat - 1) /
        fuseLen keys.toNat l.toNat ≤ fuseCount keys.toNat l.toNat + 2 := by
      unfold fuseCount; split <;> omega
    have hcells : fuseCapacity keys.toNat l.toNat ≤
        (fuseCount keys.toNat l.toNat + 2) * fuseLen keys.toNat l.toNat :=
      Nat.le_trans (seg_mul _ _ (by omega)) (Nat.mul_le_mul_right _ hseg)
    have hmul : (fuseCount keys.toNat l.toNat + 2) * fuseLen keys.toNat l.toNat ≤
        16383 * 262144 := Nat.mul_le_mul (by omega) hlb.2
    have hmul12 : 3 * 4 ≤ (fuseCount keys.toNat l.toNat + 2) * fuseLen keys.toNat l.toNat :=
      Nat.mul_le_mul (by omega) hlb.1
    have hsl : cfg'.segment_length = UInt32.ofNat (2 ^ e) := by
      apply UInt32.toNat_inj.mp
      rw [hlen, hpow, UInt32.toNat_ofNat']
      rw [hpow] at hlb
      exact (Nat.mod_eq_of_lt (by omega)).symm
    obtain ⟨v1, v2, v3⟩ := pow2_u32_fuse e (by omega) he2
    refine ⟨⟨by rw [hsl]; exact v1, by rw [hsl]; exact v2, by rw [hsl]; exact v3, ?_, ?_⟩,
      hseed, ⟨e, he2, he18, by rw [hlen, hpow]⟩, ?_, ?_⟩
    · rw [UInt32.le_iff_toNat_le, hcount, show (1 : UInt32).toNat = 1 from rfl]; exact hcount1
    · rw [UInt32.le_iff_toNat_le, hcount, show FUSE_MAX_SEGMENTS.toNat = 16381 from rfl]
      exact hle
    · rw [hcount, hlen]
      by_cases hk : 2 ≤ keys.toNat
      · exact Nat.le_trans (hcb.2 hk) hcells
      · omega
    · rw [hcount, hlen]
      omega
  · rw [herr (by omega)] at h
    injection h with h
    cases h

/-- The division by `l` in `fuse_sized` never has a zero divisor: the
ratio is computed only for `keys ≥ 2`, and then `log2_q16 keys ≥ 2 ^ 16`. -/
theorem fuse_sized_no_div_zero (keys : UInt32) (fuel : Nat) (hf : 33 ≤ fuel)
    (hk : 2 ≤ keys.toNat) : ∃ l : UInt32, log2_q16 keys fuel = some l ∧ l ≠ 0 := by
  obtain ⟨l, hlog, -, hl2, -⟩ := log2_q16_bounds keys fuel hf
  refine ⟨l, hlog, ?_⟩
  intro h0
  have := hl2 hk
  rw [h0, show (0 : UInt32).toNat = 0 from rfl] at this
  omega

/-- For `x ≥ 2 ^ 31` the integer part of `log2_q16 x` is 31. -/
theorem log2_q16_top (x : UInt32) (fuel : Nat) (hf : 33 ≤ fuel) (hx : 2147483648 ≤ x.toNat) :
    ∃ r : UInt32, log2_q16 x fuel = some r ∧ 2031616 ≤ r.toNat ∧ r.toNat < 2097152 := by
  obtain ⟨r, whole, frac, h, hr, hfrac, hw, hdiv, -⟩ := log2_q16_spec x fuel hf
  refine ⟨r, h, ?_, by omega⟩
  have h31 : whole = 31 := by
    apply Classical.byContradiction
    intro hn
    have hp : 2 ^ whole ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2 ^ whole := Nat.pow_pos (by decide)
    have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
    have hd := Nat.div_le_div_left (a := x.toNat) hp hpos
    omega
  omega

/-- Finding, for every fuel. For `keys ≥ 2 ^ 31`, `fuse_sized` answers
`.Ok` exactly when `keys ≤ 3817515691`: every larger `u32` key count is
`.InvalidConfig`, because its geometry needs more than
`FUSE_MAX_SEGMENTS = 16381` segments of `2 ^ 18` cells. -/
theorem fuse_sized_large (keys : UInt32) (seed : UInt64) (fuel : Nat) (hf : 33 ≤ fuel)
    (hk : 2147483648 ≤ keys.toNat) :
    (keys.toNat ≤ 3817515691 → ∃ cfg, fuse_sized keys seed fuel = some (.Ok cfg)) ∧
      (3817515691 < keys.toNat → fuse_sized keys seed fuel = some (.Err .InvalidConfig)) := by
  obtain ⟨l, hlog, -, -, herr, hok⟩ := fuse_sized_spec keys seed fuel hf
  obtain ⟨r, hlog', hlo, hhi⟩ := log2_q16_top keys fuel hf hk
  have hlr : l = r := Option.some.inj (hlog.symm.trans hlog')
  subst hlr
  have hkl := UInt32.toNat_lt keys
  have hE : 18 ≤ fuseExp keys.toNat l.toNat := by
    unfold fuseExp
    rw [if_neg (by omega)]
    omega
  have hL : fuseLen keys.toNat l.toNat = 262144 := by
    unfold fuseLen
    rw [if_pos hE]
  have hr : fuseRatio l.toNat ≤ 690366413 := by
    unfold fuseRatio
    have := Nat.div_le_div_left (a := 1402559449726976) hlo (by decide : 0 < 2031616)
    omega
  have q1 : keys.toNat * (fuseRatio l.toNat / 65536) ≤ keys.toNat * 10535 :=
    Nat.mul_le_mul_left _ (by omega)
  have q2 : keys.toNat * (fuseRatio l.toNat % 65536) ≤ keys.toNat * 65535 :=
    Nat.mul_le_mul_left _ (by omega)
  have hV : fuseVarying keys.toNat l.toNat < keys.toNat * 73728 := by
    unfold fuseVarying
    omega
  have hC : fuseCapacity keys.toNat l.toNat = (keys.toNat * 73728 + 32768) / 65536 := by
    unfold fuseCapacity
    rw [if_neg (by omega), if_pos hV]
  have hN : fuseCount keys.toNat l.toNat =
      if ((keys.toNat * 73728 + 32768) / 65536 + 262144 - 1) / 262144 ≤ 2 then 1
      else ((keys.toNat * 73728 + 32768) / 65536 + 262144 - 1) / 262144 - 2 := by
    unfold fuseCount
    rw [hC, hL]
  constructor
  · intro hle
    obtain ⟨cfg, hc, -⟩ := hok (by rw [hN]; split <;> omega)
    exact ⟨cfg, hc⟩
  · intro hgt
    exact herr (by rw [hN]; split <;> omega)

/-- Kernel-checked instances of `fuse_sized_large` at fuel 40: `keys =
3817515691` gets 16381 segments of `2 ^ 18` cells; `keys = 3817515692`
and `keys = 2 ^ 32 - 1` are `.InvalidConfig`. -/
theorem fuse_sized_last_ok (seed : UInt64) :
    fuse_sized 3817515691 seed 40 =
      some (.Ok { segment_length := 262144, segment_count := 16381, seed := seed }) := by rfl

theorem fuse_sized_first_err (seed : UInt64) :
    fuse_sized 3817515692 seed 40 = some (.Err .InvalidConfig) := by rfl

theorem fuse_sized_max_u32 (seed : UInt64) :
    fuse_sized 4294967295 seed 40 = some (.Err .InvalidConfig) := by rfl

end Sizing
end Oak.Stdlib.ProbabilisticFilters
