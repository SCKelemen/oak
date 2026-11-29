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

/-- The digits of a record rank, with the last declared field first. A
    zero-field record has one inhabitant. An empty field has no digit. -/
def Digits : List Nat → Type
  | [] => Unit
  | n :: ns => Fin n × Digits ns

def encode : (ns : List Nat) → Digits ns → Nat
  | [], () => 0
  | n :: ns, (digit, rest) => digit.val + n * encode ns rest

/-- The right-to-left quotient/remainder traversal in the finite enumerator. -/
def decode : (ns : List Nat) → Nat → Option (Digits ns)
  | [], rank => if rank = 0 then some () else none
  | n :: ns, rank => do
    if h : 0 < n then
      let rest ← decode ns (rank / n)
      return (⟨rank % n, Nat.mod_lt _ h⟩, rest)
    else none

/-- Every possible tuple is recovered from its mixed-radix rank. -/
theorem decode_encode (ns : List Nat) (ds : Digits ns) :
    decode ns (encode ns ds) = some ds := by
  induction ns with
  | nil => cases ds; rfl
  | cons n ns ih =>
    obtain ⟨digit, rest⟩ := ds
    have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) digit.isLt
    simp [encode, decode, pos, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt digit.isLt, Nat.mod_eq_of_lt digit.isLt, ih]
    rfl

/-- Each enumerated rank selects exactly one tuple and re-encodes to itself. -/
theorem decode_in_range (ns : List Nat) (rank : Nat) (inside : rank < ns.prod) :
    ∃ ds, decode ns rank = some ds ∧ encode ns ds = rank := by
  induction ns generalizing rank with
  | nil =>
    have : rank = 0 := by simpa using inside
    subst rank
    exact ⟨(), rfl, rfl⟩
  | cons n ns ih =>
    simp only [List.prod_cons] at inside
    have pos : 0 < n := by cases n <;> simp_all
    obtain ⟨rest, hr, he⟩ := ih (rank / n) (Nat.div_lt_of_lt_mul inside)
    exact ⟨(⟨rank % n, Nat.mod_lt _ pos⟩, rest),
      by simp [decode, pos, hr]; rfl, by simp [encode, he, Nat.mod_add_div]⟩

theorem encode_in_range (ns : List Nat) (ds : Digits ns) :
    encode ns ds < ns.prod := by
  induction ns with
  | nil => cases ds; decide
  | cons n ns ih =>
    obtain ⟨digit, rest⟩ := ds
    have h := Nat.mul_le_mul_left n (ih rest)
    simp only [encode, List.prod_cons]
    calc
      digit.val + n * encode ns rest < n + n * encode ns rest :=
        Nat.add_lt_add_right digit.isLt _
      _ = n * (encode ns rest + 1) := by simp [Nat.mul_add, Nat.add_comm]
      _ ≤ n * ns.prod := h

end Oak.SolverDomain
