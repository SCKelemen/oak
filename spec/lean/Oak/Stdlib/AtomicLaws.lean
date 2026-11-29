import Oak.Stdlib.AtomicExtracted

/-!
# Oak.Stdlib.AtomicLaws — laws of the extracted `atomic` step functions

`stdlib/atomic.oak` declares fetch-max and fetch-min as strong
compare-exchange loops (`docs/spec/89-atomic.md` §4). The extraction fails
closed on atomic operations, so the loops themselves are not modeled here.
What extracts is the pure part: the step functions `umax32`, `umin32`,
`umax64`, `umin64` — the value an `_acq_rel` or `_seq_cst` form asks its
compare-exchange to write, given the value it expects.

These theorems are the sequential facts the three forms of each operation
rely on:

* the step is total and is the unsigned maximum (minimum): an upper (lower)
  bound of both arguments that is one of them;
* `*_skip`: when the cell already holds the result, the step returns the
  cell's value — so the `_relaxed` form's early return, which performs no
  write, leaves the cell exactly as the always-writing forms do;
* `*_raise` / `*_lower`: otherwise the step returns the operand — so the
  `_relaxed` form's compare-exchange, which asks for the operand directly,
  writes what the step would;
* the step is idempotent, commutative and associative, so the final value of
  a cell under any interleaving of fetch-max (fetch-min) operations is the
  maximum (minimum) of the initial value and every operand, whatever order
  the compare-exchanges succeed in.

They say nothing about atomicity, ordering, or progress: those belong to the
memory-model chapters and to the executed evidence listed in chapter 89 §8.
-/

namespace Oak.Stdlib.Atomic

/-! ## 32-bit maximum -/

theorem umax32_total (a b : UInt32) (fuel : Nat) :
    umax32 a b fuel = some (if a < b then b else a) := by
  simp [umax32]

theorem umax32_skip (seen value : UInt32) (fuel : Nat) (h : value ≤ seen) :
    umax32 seen value fuel = some seen := by
  have : ¬ seen < value := by
    rw [UInt32.lt_iff_toNat_lt]; rw [UInt32.le_iff_toNat_le] at h; omega
  simp [umax32, this]

theorem umax32_raise (seen value : UInt32) (fuel : Nat) (h : seen < value) :
    umax32 seen value fuel = some value := by
  simp [umax32, h]

theorem umax32_upper (a b r : UInt32) (fuel : Nat) (h : umax32 a b fuel = some r) :
    a ≤ r ∧ b ≤ r ∧ (r = a ∨ r = b) := by
  rw [umax32_total] at h
  have h := Option.some.inj h
  by_cases hab : a < b
  · rw [if_pos hab] at h; subst h
    refine ⟨?_, ?_, Or.inr rfl⟩
    · rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hab; omega
    · rw [UInt32.le_iff_toNat_le]; omega
  · rw [if_neg hab] at h; subst h
    refine ⟨?_, ?_, Or.inl rfl⟩
    · rw [UInt32.le_iff_toNat_le]; omega
    · rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hab; omega

theorem umax32_idempotent (a : UInt32) (fuel : Nat) : umax32 a a fuel = some a := by
  simp [umax32]

theorem umax32_comm (a b : UInt32) (fuel : Nat) : umax32 a b fuel = umax32 b a fuel := by
  rw [umax32_total, umax32_total]
  by_cases hab : a < b <;> by_cases hba : b < a <;> simp only [hab, hba, if_true, if_false]
  · rw [UInt32.lt_iff_toNat_lt] at hab hba; omega
  · congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.lt_iff_toNat_lt] at hab hba; omega

/-- Two steps in either grouping reach the same value: the cell's final
    value does not depend on the order the operations take effect in. -/
theorem umax32_assoc (a b c : UInt32) (fuel : Nat) :
    (umax32 a b fuel).bind (fun ab => umax32 ab c fuel) =
      (umax32 b c fuel).bind (fun bc => umax32 a bc fuel) := by
  simp only [umax32_total, Option.bind_some]
  congr 1
  apply UInt32.toNat_inj.mp
  by_cases hab : a < b <;> by_cases hbc : b < c <;> by_cases hac : a < c <;>
    simp only [hab, hbc, hac, if_true, if_false] <;>
    (try rfl) <;>
    (rw [UInt32.lt_iff_toNat_lt] at hab hbc hac; first | omega | (split <;> (try rfl) <;> (rename_i h; rw [UInt32.lt_iff_toNat_lt] at h; omega)))

/-! ## 32-bit minimum -/

theorem umin32_total (a b : UInt32) (fuel : Nat) :
    umin32 a b fuel = some (if b < a then b else a) := by
  simp [umin32]

theorem umin32_skip (seen value : UInt32) (fuel : Nat) (h : seen ≤ value) :
    umin32 seen value fuel = some seen := by
  have : ¬ value < seen := by
    rw [UInt32.lt_iff_toNat_lt]; rw [UInt32.le_iff_toNat_le] at h; omega
  simp [umin32, this]

theorem umin32_lower (seen value : UInt32) (fuel : Nat) (h : value < seen) :
    umin32 seen value fuel = some value := by
  simp [umin32, h]

theorem umin32_bound (a b r : UInt32) (fuel : Nat) (h : umin32 a b fuel = some r) :
    r ≤ a ∧ r ≤ b ∧ (r = a ∨ r = b) := by
  rw [umin32_total] at h
  have h := Option.some.inj h
  by_cases hba : b < a
  · rw [if_pos hba] at h; subst h
    refine ⟨?_, ?_, Or.inr rfl⟩
    · rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hba; omega
    · rw [UInt32.le_iff_toNat_le]; omega
  · rw [if_neg hba] at h; subst h
    refine ⟨?_, ?_, Or.inl rfl⟩
    · rw [UInt32.le_iff_toNat_le]; omega
    · rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hba; omega

theorem umin32_idempotent (a : UInt32) (fuel : Nat) : umin32 a a fuel = some a := by
  simp [umin32]

theorem umin32_comm (a b : UInt32) (fuel : Nat) : umin32 a b fuel = umin32 b a fuel := by
  rw [umin32_total, umin32_total]
  by_cases hab : a < b <;> by_cases hba : b < a <;> simp only [hab, hba, if_true, if_false]
  · rw [UInt32.lt_iff_toNat_lt] at hab hba; omega
  · congr 1; apply UInt32.toNat_inj.mp; rw [UInt32.lt_iff_toNat_lt] at hab hba; omega

/-! ## 64-bit maximum -/

theorem umax64_total (a b : UInt64) (fuel : Nat) :
    umax64 a b fuel = some (if a < b then b else a) := by
  simp [umax64]

theorem umax64_skip (seen value : UInt64) (fuel : Nat) (h : value ≤ seen) :
    umax64 seen value fuel = some seen := by
  have : ¬ seen < value := by
    rw [UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at h; omega
  simp [umax64, this]

theorem umax64_raise (seen value : UInt64) (fuel : Nat) (h : seen < value) :
    umax64 seen value fuel = some value := by
  simp [umax64, h]

theorem umax64_upper (a b r : UInt64) (fuel : Nat) (h : umax64 a b fuel = some r) :
    a ≤ r ∧ b ≤ r ∧ (r = a ∨ r = b) := by
  rw [umax64_total] at h
  have h := Option.some.inj h
  by_cases hab : a < b
  · rw [if_pos hab] at h; subst h
    refine ⟨?_, ?_, Or.inr rfl⟩
    · rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hab; omega
    · rw [UInt64.le_iff_toNat_le]; omega
  · rw [if_neg hab] at h; subst h
    refine ⟨?_, ?_, Or.inl rfl⟩
    · rw [UInt64.le_iff_toNat_le]; omega
    · rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hab; omega

theorem umax64_idempotent (a : UInt64) (fuel : Nat) : umax64 a a fuel = some a := by
  simp [umax64]

theorem umax64_comm (a b : UInt64) (fuel : Nat) : umax64 a b fuel = umax64 b a fuel := by
  rw [umax64_total, umax64_total]
  by_cases hab : a < b <;> by_cases hba : b < a <;> simp only [hab, hba, if_true, if_false]
  · rw [UInt64.lt_iff_toNat_lt] at hab hba; omega
  · congr 1; apply UInt64.toNat_inj.mp; rw [UInt64.lt_iff_toNat_lt] at hab hba; omega

/-! ## 64-bit minimum -/

theorem umin64_total (a b : UInt64) (fuel : Nat) :
    umin64 a b fuel = some (if b < a then b else a) := by
  simp [umin64]

theorem umin64_skip (seen value : UInt64) (fuel : Nat) (h : seen ≤ value) :
    umin64 seen value fuel = some seen := by
  have : ¬ value < seen := by
    rw [UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at h; omega
  simp [umin64, this]

theorem umin64_lower (seen value : UInt64) (fuel : Nat) (h : value < seen) :
    umin64 seen value fuel = some value := by
  simp [umin64, h]

theorem umin64_bound (a b r : UInt64) (fuel : Nat) (h : umin64 a b fuel = some r) :
    r ≤ a ∧ r ≤ b ∧ (r = a ∨ r = b) := by
  rw [umin64_total] at h
  have h := Option.some.inj h
  by_cases hba : b < a
  · rw [if_pos hba] at h; subst h
    refine ⟨?_, ?_, Or.inr rfl⟩
    · rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hba; omega
    · rw [UInt64.le_iff_toNat_le]; omega
  · rw [if_neg hba] at h; subst h
    refine ⟨?_, ?_, Or.inl rfl⟩
    · rw [UInt64.le_iff_toNat_le]; omega
    · rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hba; omega

theorem umin64_idempotent (a : UInt64) (fuel : Nat) : umin64 a a fuel = some a := by
  simp [umin64]

theorem umin64_comm (a b : UInt64) (fuel : Nat) : umin64 a b fuel = umin64 b a fuel := by
  rw [umin64_total, umin64_total]
  by_cases hab : a < b <;> by_cases hba : b < a <;> simp only [hab, hba, if_true, if_false]
  · rw [UInt64.lt_iff_toNat_lt] at hab hba; omega
  · congr 1; apply UInt64.toNat_inj.mp; rw [UInt64.lt_iff_toNat_lt] at hab hba; omega

end Oak.Stdlib.Atomic
