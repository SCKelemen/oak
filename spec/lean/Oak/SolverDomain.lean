import Oak.SolverDomainExtracted

set_option autoImplicit false
namespace Oak.SolverDomain

/-- The largest case budget accepted by the self-hosted solver. -/
def bound : Nat := 2^32 - 1

private theorem max_nat : DOMAIN_MAX.toNat = bound := by decide +kernel

theorem mul_exact (a b : UInt64) (ha : a.toNat ≤ bound) (hb : b.toNat ≤ bound) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
  have h := Nat.mul_le_mul ha hb
  change a.toNat * b.toNat < 18446744073709551616
  change a.toNat * b.toNat ≤ 18446744065119617025 at h
  omega

theorem add_exact (a b : UInt64) (ha : a.toNat ≤ bound) (hb : b.toNat ≤ bound) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
  change a.toNat + b.toNat < 18446744073709551616
  unfold bound at ha hb
  omega

/-- A disjoint sum yields its exact finite cardinality or the refusal sentinel. -/
theorem sum_correct (a b : UInt64) (fuel : Nat) :
    domain_sum a b fuel = some
      (if a.toNat ≤ bound ∧ b.toNat ≤ bound ∧ a.toNat + b.toNat ≤ bound
       then a + b else DOMAIN_INFINITE) := by
  simp only [domain_sum, UInt64.lt_iff_toNat_lt, max_nat, Option.pure_def,
    Bool.or_eq_true, decide_eq_true_eq]
  by_cases ha : a.toNat ≤ bound
  · by_cases hb : b.toNat ≤ bound
    · by_cases h : a.toNat + b.toNat ≤ bound
      · simp [ha, hb, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, add_exact a b ha hb, h, Nat.not_lt.mpr h]
      · simp [ha, hb, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, add_exact a b ha hb, h, Nat.lt_of_not_ge h]
    · simp [hb, Nat.lt_of_not_ge hb]
  · simp [ha, Nat.lt_of_not_ge ha]

/-- A Cartesian product yields its exact finite cardinality or the refusal sentinel. -/
theorem product_correct (a b : UInt64) (fuel : Nat) :
    domain_product a b fuel = some
      (if a.toNat ≤ bound ∧ b.toNat ≤ bound ∧ a.toNat * b.toNat ≤ bound
       then a * b else DOMAIN_INFINITE) := by
  simp only [domain_product, UInt64.lt_iff_toNat_lt, max_nat, Option.pure_def,
    Bool.or_eq_true, decide_eq_true_eq]
  by_cases ha : a.toNat ≤ bound
  · by_cases hb : b.toNat ≤ bound
    · by_cases h : a.toNat * b.toNat ≤ bound
      · simp [ha, hb, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, mul_exact a b ha hb, h, Nat.not_lt.mpr h]
      · simp [ha, hb, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, mul_exact a b ha hb, h, Nat.lt_of_not_ge h]
    · simp [hb, Nat.lt_of_not_ge hb]
  · simp [ha, Nat.lt_of_not_ge ha]

/-- Decoding the last field of a finite record gives two in-range ranks.
    The original rank is uniquely reconstructed by multiplication and addition. -/
theorem record_rank (rank remaining field : Nat) (nonempty : 0 < field)
    (inRange : rank < remaining * field) :
    rank / field < remaining ∧ rank % field < field ∧
    rank % field + field * (rank / field) = rank := by
  exact ⟨(Nat.div_lt_iff_lt_mul nonempty).mpr inRange,
    Nat.mod_lt _ nonempty, Nat.mod_add_div _ _⟩

end Oak.SolverDomain
