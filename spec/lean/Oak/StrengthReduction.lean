import Std.Tactic.BVDecide

/-!
# Oak.StrengthReduction — the constant-arithmetic rewrites the native lane emits

The AArch64 lane lowers a multiplication by a constant power of two to a
left shift, an unsigned division by one to a right shift, and an unsigned
remainder by one to a mask (docs/spec/94-assembler.md §9.ac, the first
increment of the optimization system, docs/spec/90-backend.md §16). The
verifier proves each lowered body against its Oak source by its own
models; these theorems are the laws those models rest on, stated over
`BitVec` at the machine widths with the shift count a variable, so they
cover every constant the lowering may meet — including a count at or past
the width, where both sides are zero (or, for the remainder, the
dividend), and division by a power of two that wrapped to zero, where
`BitVec` division by zero is zero and the shift is zero too.
-/

namespace Oak.StrengthReduction

/-- The shifted register operand in full-width ADD and SUB computes the same
modular result as scaling the right operand before the arithmetic operation. -/
theorem scaled_add_sub {w : Nat} (base index : BitVec w) (shift : Nat) :
    (base + (index <<< shift) = base + index * BitVec.twoPow w shift) ∧
    (base - (index <<< shift) = base - index * BitVec.twoPow w shift) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact ⟨rfl, rfl⟩

/-- `x * 2^k = x << k` at 8 bits, every `k`. -/
theorem mul_pow_two_8 (x k : BitVec 8) : x * (1#8 <<< k) = x <<< k := by bv_decide
/-- `x / 2^k = x >> k` (unsigned) at 8 bits, every `k`. -/
theorem udiv_pow_two_8 (x k : BitVec 8) : x / (1#8 <<< k) = x >>> k := by bv_decide
/-- `x % 2^k = x & (2^k - 1)` (unsigned) at 8 bits, every `k`. -/
theorem umod_pow_two_8 (x k : BitVec 8) : x % (1#8 <<< k) = x &&& ((1#8 <<< k) - 1) := by bv_decide

theorem mul_pow_two_16 (x k : BitVec 16) : x * (1#16 <<< k) = x <<< k := by bv_decide
theorem udiv_pow_two_16 (x k : BitVec 16) : x / (1#16 <<< k) = x >>> k := by bv_decide
theorem umod_pow_two_16 (x k : BitVec 16) : x % (1#16 <<< k) = x &&& ((1#16 <<< k) - 1) := by bv_decide

theorem mul_pow_two_32 (x k : BitVec 32) : x * (1#32 <<< k) = x <<< k := by bv_decide
theorem udiv_pow_two_32 (x k : BitVec 32) : x / (1#32 <<< k) = x >>> k := by
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  by_cases hk : k.toNat < 32
  · exact BitVec.udiv_twoPow_eq_of_lt hk
  · have hk' : 32 ≤ k.toNat := Nat.le_of_not_lt hk
    rw [BitVec.shiftLeft_eq_zero hk', BitVec.udiv_zero, BitVec.ushiftRight_eq_zero hk']
theorem umod_pow_two_32 (x k : BitVec 32) : x % (1#32 <<< k) = x &&& ((1#32 <<< k) - 1) := by
  rw [BitVec.shiftLeft_eq']
  by_cases hk : k.toNat < 32
  · change x % BitVec.twoPow 32 k.toNat = x &&& (BitVec.twoPow 32 k.toNat - 1)
    have hpow := BitVec.toNat_twoPow_of_lt hk
    have hle : (1 : BitVec 32) ≤ BitVec.twoPow 32 k.toNat := by
      rw [BitVec.le_def, hpow]
      exact Nat.two_pow_pos _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_sub_of_le hle, hpow]
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm
  · have hl : 32 ≤ k.toNat := Nat.le_of_not_gt hk
    rw [BitVec.shiftLeft_eq_zero hl]
    simp only [BitVec.umod_zero]
    exact (BitVec.and_allOnes (x := x)).symm

/-- A product by one plus a power of two is a shifted add at any word width. -/
theorem mul_one_add_twoPow (x : BitVec w) (k : Nat) :
    x * (1#w + BitVec.twoPow w k) = x + (x <<< k) := by
  rw [BitVec.mul_add, BitVec.mul_one, BitVec.mul_twoPow_eq_shiftLeft]

/-- A nonzero constant divisor never meets the zero-divisor trap: the
    lowering's `cbz` on the divisor can go. -/
theorem nonzero_divisor_no_trap {w : Nat} (b : BitVec w) (h : b ≠ 0) : ¬ (b == 0) = true := by
  simpa using h

end Oak.StrengthReduction
