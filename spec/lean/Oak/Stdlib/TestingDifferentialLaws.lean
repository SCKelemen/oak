/-!
# Oak.Stdlib.TestingDifferentialLaws — multiset equality and ULP distance

Two comparisons a differential test leans on, as models with their laws.

`unordered_equal` of `stdlib/testing/differential.oak` compares the lengths
and then, for every element of the first view, its count in both views.
`unordered_iff_perm`: that is exactly "one view is a permutation of the
other", so it is an equivalence relation (`unordered_refl`,
`unordered_symm`, `unordered_trans`).

`test_ulp_distance_f64` of `stdlib/testing.oak` maps the bit pattern of a
non-NaN double to an ordered key (`test_ordered_key_f64`) and subtracts the
keys. Over bit patterns as naturals below `2^64`: the distance is symmetric
(`dist_symm`), zero on equal bits (`dist_self`), zero only on equal bits or
the two zeros (`dist_zero_iff`), satisfies the triangle inequality
(`dist_triangle`), and stays below the value reserved for a NaN against a
number (`dist_lt_max`). `ulpDistance` adds the NaN rule and is symmetric
(`ulpDistance_symm`).
-/

namespace Oak.Stdlib.TestingDifferential

/-! ## unordered_equal -/

/-- The model of `unordered_equal`: equal lengths, and every element of `a`
occurs as often in `b` as in `a`. -/
def unorderedEqual {α : Type} [BEq α] (a b : List α) : Bool :=
  a.length == b.length && a.all (fun x => a.count x == b.count x)

theorem perm_of_counts {α : Type} [BEq α] [LawfulBEq α] (a b : List α)
    (hlen : a.length = b.length) (hcount : ∀ x ∈ a, a.count x = b.count x) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp hlen.symm
    subst this
    exact List.Perm.refl _
  | cons x rest ih =>
    have hx : x ∈ b := by
      have h := hcount x List.mem_cons_self
      rw [List.count_cons_self] at h
      exact List.count_pos_iff.mp (by omega)
    have hrest : rest.Perm (b.erase x) := by
      apply ih
      · rw [List.length_erase_of_mem hx, ← hlen]; rfl
      · intro y hy
        have h := hcount y (List.mem_cons_of_mem _ hy)
        by_cases hyx : y = x
        · subst hyx
          rw [List.count_cons_self] at h
          rw [List.count_erase_self]
          omega
        · rw [List.count_cons_of_ne (fun hxy => hyx hxy.symm)] at h
          rw [List.count_erase_of_ne hyx]
          exact h
    exact (hrest.cons x).trans (List.perm_cons_erase hx).symm

/-- `unordered_equal` holds exactly when one view is a permutation of the
other. -/
theorem unordered_iff_perm {α : Type} [BEq α] [LawfulBEq α] (a b : List α) :
    unorderedEqual a b = true ↔ a.Perm b := by
  unfold unorderedEqual
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · intro ⟨hlen, hall⟩
    exact perm_of_counts a b hlen (fun x hx => beq_iff_eq.mp (hall x hx))
  · intro hperm
    exact ⟨hperm.length_eq, fun x _ => beq_iff_eq.mpr (hperm.count_eq x)⟩

theorem unordered_refl {α : Type} [BEq α] [LawfulBEq α] (a : List α) :
    unorderedEqual a a = true :=
  (unordered_iff_perm a a).mpr (List.Perm.refl a)

theorem unordered_symm {α : Type} [BEq α] [LawfulBEq α] (a b : List α)
    (h : unorderedEqual a b = true) : unorderedEqual b a = true :=
  (unordered_iff_perm b a).mpr ((unordered_iff_perm a b).mp h).symm

theorem unordered_trans {α : Type} [BEq α] [LawfulBEq α] (a b c : List α)
    (hab : unorderedEqual a b = true) (hbc : unorderedEqual b c = true) :
    unorderedEqual a c = true :=
  (unordered_iff_perm a c).mpr
    (((unordered_iff_perm a b).mp hab).trans ((unordered_iff_perm b c).mp hbc))

/-! ## ULP distance -/

/-- `test_ordered_key_f64` on the bit pattern: `magnitude` is the bits
without the sign; a negative number (sign bit set) maps below `2^63`, a
non-negative one at or above it. Both zeros map to `2^63`. -/
def key (bits : Nat) : Nat :=
  if bits ≥ 9223372036854775808 then 9223372036854775808 - bits % 9223372036854775808
  else 9223372036854775808 + bits % 9223372036854775808

/-- The distance of two non-NaN bit patterns: the difference of their keys. -/
def dist (a b : Nat) : Nat :=
  if key a ≥ key b then key a - key b else key b - key a

/-- The key fits in 64 bits and the subtraction in it cannot wrap. -/
theorem key_bounds (bits : Nat) :
    0 < key bits ∧ key bits < 18446744073709551616 := by
  unfold key; split <;> omega

theorem dist_symm (a b : Nat) : dist a b = dist b a := by
  unfold dist; split <;> split <;> omega

theorem dist_self (a : Nat) : dist a a = 0 := by
  unfold dist; split <;> omega

/-- Zero distance only on equal bits, or between the two zeros. -/
theorem dist_zero_iff (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    dist a b = 0 ↔
      a = b ∨ (a % 9223372036854775808 = 0 ∧ b % 9223372036854775808 = 0) := by
  unfold dist key
  split <;> split <;> split <;> omega

theorem dist_triangle (a b c : Nat) : dist a c ≤ dist a b + dist b c := by
  unfold dist
  split <;> split <;> split <;> omega

/-- Two numbers are never at the distance reserved for a NaN against a
number. -/
theorem dist_lt_max (a b : Nat) : dist a b < 18446744073709551615 := by
  have hka := key_bounds a
  have hkb := key_bounds b
  unfold dist
  split <;> omega

/-- A double is a NaN when its exponent field (bits 52 to 62) is all ones
and its fraction (bits 0 to 51) is not zero. -/
def isNaN (bits : Nat) : Bool :=
  (bits / 4503599627370496) % 2048 == 2047 && bits % 4503599627370496 != 0

/-- `test_ulp_distance_f64`. The NaN rule is the definition's side
condition: two NaNs are at distance zero whatever their payloads, and a NaN
against a number is at the maximum distance `2^64 - 1`. -/
def ulpDistance (a b : Nat) : Nat :=
  if isNaN a && isNaN b then 0
  else if isNaN a || isNaN b then 18446744073709551615
  else dist a b

theorem ulpDistance_symm (a b : Nat) : ulpDistance a b = ulpDistance b a := by
  unfold ulpDistance
  rw [Bool.and_comm (isNaN a), Bool.or_comm (isNaN a), dist_symm a b]

/-- The full distance is zero exactly between two NaNs, or between two
numbers with equal bits or both zero. -/
theorem ulpDistance_zero_iff (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    ulpDistance a b = 0 ↔
      (isNaN a = true ∧ isNaN b = true) ∨
        (isNaN a = false ∧ isNaN b = false ∧
          (a = b ∨ (a % 9223372036854775808 = 0 ∧ b % 9223372036854775808 = 0))) := by
  unfold ulpDistance
  cases hna : isNaN a <;> cases hnb : isNaN b <;> simp [dist_zero_iff a b ha hb]

end Oak.Stdlib.TestingDifferential
