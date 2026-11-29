import Oak.Stdlib.BitsExtracted
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.BitsLaws — laws of the extracted `bits` package

`BitsExtracted.lean` is generated from `stdlib/bits.oak`, so these theorems
are about the definitions Oak compiles, subject to the extractor/compiler
correspondence of `docs/spec/95-extraction.md`. Every theorem is universally
quantified over its operands (and over the fuel, which no operation
consumes: the package has no loop and no recursion).

The reference semantics is Lean's own `BitVec` vocabulary — `cpop`, `clz`,
`ctz`, `reverse`, `rotateLeft`, `rotateRight` — and, for the multiword
arithmetic, the natural numbers. The bit-level goals are discharged by
`bv_decide`: a SAT solver's LRAT certificate replayed by Lean's verified
checker, which runs as compiled code, so each such theorem rests on that
proof's `bv_decide` native-evaluation axiom beside the standard three
(`#print axioms` lists it). The carry, borrow, and product theorems use no
SAT step and no such axiom: they are arithmetic over `Nat` (`omega` over the
wrapped words, and for the 64-bit product the four partial products as
opaque terms), where a 64-bit multiplier is not a reasonable SAT problem.

Sections:

1. population count: `count_ones` is `cpop`; complement, extremes;
2. zero counts and bit length: `clz`/`ctz`, the width at zero, the bounds;
3. rotation: `rotateLeft`/`rotateRight` at `count mod width`, so every count
   is accepted; inverses, composition, multiples of the width;
4. reversal: `reverse`, byte order, involutions, and the count exchanges;
5. powers of two: exactly one bit; the least power at or above an operand
   and the exact overflow boundary;
6. multiword arithmetic: carry, borrow, and double-width product equal the
   mathematical sum, difference, and product.
-/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536

namespace Oak.Stdlib.Bits

/-- Unfold every operation of the package to its bit-vector term. -/
local macro "bits_unfold" : tactic => `(tactic| simp only [
  count_ones_u8, count_ones_u16, count_ones_u32, count_ones_u64,
  reverse_bytes_u16, reverse_bytes_u32, reverse_bytes_u64,
  reverse_bits_u8, reverse_bits_u16, reverse_bits_u32, reverse_bits_u64,
  trailing_zeros_u8, trailing_zeros_u16, trailing_zeros_u32, trailing_zeros_u64,
  leading_zeros_u8, leading_zeros_u16, leading_zeros_u32, leading_zeros_u64,
  bit_len_u8, bit_len_u16, bit_len_u32, bit_len_u64,
  rotate_left_u8, rotate_left_u16, rotate_left_u32, rotate_left_u64,
  rotate_right_u8, rotate_right_u16, rotate_right_u32, rotate_right_u64,
  is_power_of_two_u8, is_power_of_two_u16, is_power_of_two_u32, is_power_of_two_u64,
  bne, bind, pure, Option.bind, Option.some.injEq])

/-- Unfold, then decide the remaining bit-vector goal. -/
local macro "bits_decide" : tactic =>
  `(tactic| (bits_unfold <;> bv_decide (config := { timeout := 120 })))

/-- The same, for the few 64-bit goals whose SAT search takes tens of
seconds. The limits are wall-clock, so both are far above the solve time on
an idle machine. -/
local macro "bits_decide_slow" : tactic =>
  `(tactic| (bits_unfold <;> bv_decide (config := { timeout := 900 })))

/-! ## 1. Population count -/

/-- `count_ones_u8` is the population count of its 8 bits. -/
theorem count_ones_u8_spec (x : UInt8) (fuel : Nat) :
    count_ones_u8 x fuel = some (UInt32.ofBitVec (x.toBitVec.cpop.setWidth 32)) := by
  bits_decide

/-- Every bit is a one in `x` or in its complement, never both. -/
theorem count_ones_u8_complement (x : UInt8) (fuel : Nat) :
    (do
      let ones ← count_ones_u8 x fuel
      let zeros ← count_ones_u8 (~~~x) fuel
      pure (ones + zeros)) = some 8 := by
  bits_decide

/-- The count is bounded by the width, zero exactly at zero, and the width
exactly at the all-ones word. -/
theorem count_ones_u8_bounds (x : UInt8) (n : UInt32) (fuel : Nat)
    (h : count_ones_u8 x fuel = some n) :
    n ≤ 8 ∧ (n = 0 ↔ x = 0) ∧ (n = 8 ↔ x = 255) := by
  rw [count_ones_u8_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `count_ones_u16` is the population count of its 16 bits. -/
theorem count_ones_u16_spec (x : UInt16) (fuel : Nat) :
    count_ones_u16 x fuel = some (UInt32.ofBitVec (x.toBitVec.cpop.setWidth 32)) := by
  bits_decide

/-- Every bit is a one in `x` or in its complement, never both. -/
theorem count_ones_u16_complement (x : UInt16) (fuel : Nat) :
    (do
      let ones ← count_ones_u16 x fuel
      let zeros ← count_ones_u16 (~~~x) fuel
      pure (ones + zeros)) = some 16 := by
  bits_decide

/-- The count is bounded by the width, zero exactly at zero, and the width
exactly at the all-ones word. -/
theorem count_ones_u16_bounds (x : UInt16) (n : UInt32) (fuel : Nat)
    (h : count_ones_u16 x fuel = some n) :
    n ≤ 16 ∧ (n = 0 ↔ x = 0) ∧ (n = 16 ↔ x = 65535) := by
  rw [count_ones_u16_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `count_ones_u32` is the population count of its 32 bits. -/
theorem count_ones_u32_spec (x : UInt32) (fuel : Nat) :
    count_ones_u32 x fuel = some (UInt32.ofBitVec (x.toBitVec.cpop.setWidth 32)) := by
  bits_decide

/-- Every bit is a one in `x` or in its complement, never both. -/
theorem count_ones_u32_complement (x : UInt32) (fuel : Nat) :
    (do
      let ones ← count_ones_u32 x fuel
      let zeros ← count_ones_u32 (~~~x) fuel
      pure (ones + zeros)) = some 32 := by
  bits_decide

/-- The count is bounded by the width, zero exactly at zero, and the width
exactly at the all-ones word. -/
theorem count_ones_u32_bounds (x : UInt32) (n : UInt32) (fuel : Nat)
    (h : count_ones_u32 x fuel = some n) :
    n ≤ 32 ∧ (n = 0 ↔ x = 0) ∧ (n = 32 ↔ x = 4294967295) := by
  rw [count_ones_u32_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `count_ones_u64` is the population count of its 64 bits. -/
theorem count_ones_u64_spec (x : UInt64) (fuel : Nat) :
    count_ones_u64 x fuel = some (UInt32.ofBitVec (x.toBitVec.cpop.setWidth 32)) := by
  bits_decide

/-- Every bit is a one in `x` or in its complement, never both. -/
theorem count_ones_u64_complement (x : UInt64) (fuel : Nat) :
    (do
      let ones ← count_ones_u64 x fuel
      let zeros ← count_ones_u64 (~~~x) fuel
      pure (ones + zeros)) = some 64 := by
  bits_decide

/-- The count is bounded by the width, zero exactly at zero, and the width
exactly at the all-ones word. -/
theorem count_ones_u64_bounds (x : UInt64) (n : UInt32) (fuel : Nat)
    (h : count_ones_u64 x fuel = some n) :
    n ≤ 64 ∧ (n = 0 ↔ x = 0) ∧ (n = 64 ↔ x = 18446744073709551615) := by
  rw [count_ones_u64_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-! ## 2. Zero counts and bit length -/

/-- `leading_zeros_u8` is `clz`: the zeros above the highest one bit. -/
theorem leading_zeros_u8_spec (x : UInt8) (fuel : Nat) :
    leading_zeros_u8 x fuel = some (UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- `trailing_zeros_u8` is `ctz`: the zeros below the lowest one bit. -/
theorem trailing_zeros_u8_spec (x : UInt8) (fuel : Nat) :
    trailing_zeros_u8 x fuel = some (UInt32.ofBitVec (x.toBitVec.ctz.setWidth 32)) := by
  bits_decide

/-- Zero has no one bit: both counts are the width, not a trap. -/
theorem leading_zeros_u8_zero (fuel : Nat) : leading_zeros_u8 0 fuel = some 8 := by
  bits_decide

theorem trailing_zeros_u8_zero (fuel : Nat) : trailing_zeros_u8 0 fuel = some 8 := by
  bits_decide

/-- The leading count is at most the width, the width exactly at zero, and
zero exactly when the top bit is set. -/
theorem leading_zeros_u8_bounds (x : UInt8) (n : UInt32) (fuel : Nat)
    (h : leading_zeros_u8 x fuel = some n) :
    n ≤ 8 ∧ (n = 8 ↔ x = 0) ∧ (n = 0 ↔ x ≥ 128) := by
  rw [leading_zeros_u8_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- The trailing count is at most the width, the width exactly at zero, and
zero exactly when the operand is odd. -/
theorem trailing_zeros_u8_bounds (x : UInt8) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u8 x fuel = some n) :
    n ≤ 8 ∧ (n = 8 ↔ x = 0) ∧ (n = 0 ↔ x &&& 1 = 1) := by
  rw [trailing_zeros_u8_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- A nonzero operand has a one bit exactly at its trailing count and none
below it. -/
theorem trailing_zeros_u8_lowest (x : UInt8) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u8 x fuel = some n) (hx : x ≠ 0) :
    (x >>> (n).toUInt8) &&& 1 = 1 ∧ x &&& (((1 : UInt8) <<< (n).toUInt8) - 1) = 0 := by
  rw [trailing_zeros_u8_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `bit_len_u8` is the width less the leading zeros. -/
theorem bit_len_u8_spec (x : UInt8) (fuel : Nat) :
    bit_len_u8 x fuel = some (8 - UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- The bit length is at most the width and zero exactly at zero; a nonzero
operand has its highest one bit at position `bit_len - 1`. -/
theorem bit_len_u8_bounds (x : UInt8) (n : UInt32) (fuel : Nat)
    (h : bit_len_u8 x fuel = some n) :
    n ≤ 8 ∧ (n = 0 ↔ x = 0) ∧ (x ≠ 0 → x >>> (n - 1).toUInt8 = 1) := by
  rw [bit_len_u8_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `leading_zeros_u16` is `clz`: the zeros above the highest one bit. -/
theorem leading_zeros_u16_spec (x : UInt16) (fuel : Nat) :
    leading_zeros_u16 x fuel = some (UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- `trailing_zeros_u16` is `ctz`: the zeros below the lowest one bit. -/
theorem trailing_zeros_u16_spec (x : UInt16) (fuel : Nat) :
    trailing_zeros_u16 x fuel = some (UInt32.ofBitVec (x.toBitVec.ctz.setWidth 32)) := by
  bits_decide

/-- Zero has no one bit: both counts are the width, not a trap. -/
theorem leading_zeros_u16_zero (fuel : Nat) : leading_zeros_u16 0 fuel = some 16 := by
  bits_decide

theorem trailing_zeros_u16_zero (fuel : Nat) : trailing_zeros_u16 0 fuel = some 16 := by
  bits_decide

/-- The leading count is at most the width, the width exactly at zero, and
zero exactly when the top bit is set. -/
theorem leading_zeros_u16_bounds (x : UInt16) (n : UInt32) (fuel : Nat)
    (h : leading_zeros_u16 x fuel = some n) :
    n ≤ 16 ∧ (n = 16 ↔ x = 0) ∧ (n = 0 ↔ x ≥ 32768) := by
  rw [leading_zeros_u16_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- The trailing count is at most the width, the width exactly at zero, and
zero exactly when the operand is odd. -/
theorem trailing_zeros_u16_bounds (x : UInt16) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u16 x fuel = some n) :
    n ≤ 16 ∧ (n = 16 ↔ x = 0) ∧ (n = 0 ↔ x &&& 1 = 1) := by
  rw [trailing_zeros_u16_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- A nonzero operand has a one bit exactly at its trailing count and none
below it. -/
theorem trailing_zeros_u16_lowest (x : UInt16) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u16 x fuel = some n) (hx : x ≠ 0) :
    (x >>> (n).toUInt16) &&& 1 = 1 ∧ x &&& (((1 : UInt16) <<< (n).toUInt16) - 1) = 0 := by
  rw [trailing_zeros_u16_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `bit_len_u16` is the width less the leading zeros. -/
theorem bit_len_u16_spec (x : UInt16) (fuel : Nat) :
    bit_len_u16 x fuel = some (16 - UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- The bit length is at most the width and zero exactly at zero; a nonzero
operand has its highest one bit at position `bit_len - 1`. -/
theorem bit_len_u16_bounds (x : UInt16) (n : UInt32) (fuel : Nat)
    (h : bit_len_u16 x fuel = some n) :
    n ≤ 16 ∧ (n = 0 ↔ x = 0) ∧ (x ≠ 0 → x >>> (n - 1).toUInt16 = 1) := by
  rw [bit_len_u16_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `leading_zeros_u32` is `clz`: the zeros above the highest one bit. -/
theorem leading_zeros_u32_spec (x : UInt32) (fuel : Nat) :
    leading_zeros_u32 x fuel = some (UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- `trailing_zeros_u32` is `ctz`: the zeros below the lowest one bit. -/
theorem trailing_zeros_u32_spec (x : UInt32) (fuel : Nat) :
    trailing_zeros_u32 x fuel = some (UInt32.ofBitVec (x.toBitVec.ctz.setWidth 32)) := by
  bits_decide

/-- Zero has no one bit: both counts are the width, not a trap. -/
theorem leading_zeros_u32_zero (fuel : Nat) : leading_zeros_u32 0 fuel = some 32 := by
  bits_decide

theorem trailing_zeros_u32_zero (fuel : Nat) : trailing_zeros_u32 0 fuel = some 32 := by
  bits_decide

/-- The leading count is at most the width, the width exactly at zero, and
zero exactly when the top bit is set. -/
theorem leading_zeros_u32_bounds (x : UInt32) (n : UInt32) (fuel : Nat)
    (h : leading_zeros_u32 x fuel = some n) :
    n ≤ 32 ∧ (n = 32 ↔ x = 0) ∧ (n = 0 ↔ x ≥ 2147483648) := by
  rw [leading_zeros_u32_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- The trailing count is at most the width, the width exactly at zero, and
zero exactly when the operand is odd. -/
theorem trailing_zeros_u32_bounds (x : UInt32) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u32 x fuel = some n) :
    n ≤ 32 ∧ (n = 32 ↔ x = 0) ∧ (n = 0 ↔ x &&& 1 = 1) := by
  rw [trailing_zeros_u32_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- A nonzero operand has a one bit exactly at its trailing count and none
below it. -/
theorem trailing_zeros_u32_lowest (x : UInt32) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u32 x fuel = some n) (hx : x ≠ 0) :
    (x >>> (n)) &&& 1 = 1 ∧ x &&& (((1 : UInt32) <<< (n)) - 1) = 0 := by
  rw [trailing_zeros_u32_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `bit_len_u32` is the width less the leading zeros. -/
theorem bit_len_u32_spec (x : UInt32) (fuel : Nat) :
    bit_len_u32 x fuel = some (32 - UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- The bit length is at most the width and zero exactly at zero; a nonzero
operand has its highest one bit at position `bit_len - 1`. -/
theorem bit_len_u32_bounds (x : UInt32) (n : UInt32) (fuel : Nat)
    (h : bit_len_u32 x fuel = some n) :
    n ≤ 32 ∧ (n = 0 ↔ x = 0) ∧ (x ≠ 0 → x >>> (n - 1) = 1) := by
  rw [bit_len_u32_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `leading_zeros_u64` is `clz`: the zeros above the highest one bit. -/
theorem leading_zeros_u64_spec (x : UInt64) (fuel : Nat) :
    leading_zeros_u64 x fuel = some (UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- `trailing_zeros_u64` is `ctz`: the zeros below the lowest one bit. -/
theorem trailing_zeros_u64_spec (x : UInt64) (fuel : Nat) :
    trailing_zeros_u64 x fuel = some (UInt32.ofBitVec (x.toBitVec.ctz.setWidth 32)) := by
  bits_decide

/-- Zero has no one bit: both counts are the width, not a trap. -/
theorem leading_zeros_u64_zero (fuel : Nat) : leading_zeros_u64 0 fuel = some 64 := by
  bits_decide

theorem trailing_zeros_u64_zero (fuel : Nat) : trailing_zeros_u64 0 fuel = some 64 := by
  bits_decide

/-- The leading count is at most the width, the width exactly at zero, and
zero exactly when the top bit is set. -/
theorem leading_zeros_u64_bounds (x : UInt64) (n : UInt32) (fuel : Nat)
    (h : leading_zeros_u64 x fuel = some n) :
    n ≤ 64 ∧ (n = 64 ↔ x = 0) ∧ (n = 0 ↔ x ≥ 9223372036854775808) := by
  rw [leading_zeros_u64_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- The trailing count is at most the width, the width exactly at zero, and
zero exactly when the operand is odd. -/
theorem trailing_zeros_u64_bounds (x : UInt64) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u64 x fuel = some n) :
    n ≤ 64 ∧ (n = 64 ↔ x = 0) ∧ (n = 0 ↔ x &&& 1 = 1) := by
  rw [trailing_zeros_u64_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- A nonzero operand has a one bit exactly at its trailing count and none
below it. -/
theorem trailing_zeros_u64_lowest (x : UInt64) (n : UInt32) (fuel : Nat)
    (h : trailing_zeros_u64 x fuel = some n) (hx : x ≠ 0) :
    (x >>> (n).toUInt64) &&& 1 = 1 ∧ x &&& (((1 : UInt64) <<< (n).toUInt64) - 1) = 0 := by
  rw [trailing_zeros_u64_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-- `bit_len_u64` is the width less the leading zeros. -/
theorem bit_len_u64_spec (x : UInt64) (fuel : Nat) :
    bit_len_u64 x fuel = some (64 - UInt32.ofBitVec (x.toBitVec.clz.setWidth 32)) := by
  bits_decide

/-- The bit length is at most the width and zero exactly at zero; a nonzero
operand has its highest one bit at position `bit_len - 1`. -/
theorem bit_len_u64_bounds (x : UInt64) (n : UInt32) (fuel : Nat)
    (h : bit_len_u64 x fuel = some n) :
    n ≤ 64 ∧ (n = 0 ↔ x = 0) ∧ (x ≠ 0 → x >>> (n - 1).toUInt64 = 1) := by
  rw [bit_len_u64_spec] at h
  have h := Option.some.inj h
  subst h
  bv_decide (config := { timeout := 120 })

/-! ## 3. Rotation -/

/-- `rotate_left_u8` is `BitVec.rotateLeft` by the count: every `u32` count is
accepted and only `count mod 8` matters. -/
theorem rotate_left_u8_spec (x : UInt8) (count : UInt32) (fuel : Nat) :
    rotate_left_u8 x count fuel =
      some (UInt8.ofBitVec (x.toBitVec.rotateLeft count.toNat)) := by
  have hmod : x.toBitVec.rotateLeft count.toNat = x.toBitVec.rotateLeft (count &&& 7).toNat := by
    have hk : (count &&& 7).toNat = count.toNat % 8 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 3
    rw [hk, BitVec.rotateLeft, BitVec.rotateLeft, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_left_u8, pure, Option.some.injEq]
  generalize hc : count &&& 7 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- `rotate_right_u8` is `BitVec.rotateRight` by the count: every `u32` count is
accepted and only `count mod 8` matters. -/
theorem rotate_right_u8_spec (x : UInt8) (count : UInt32) (fuel : Nat) :
    rotate_right_u8 x count fuel =
      some (UInt8.ofBitVec (x.toBitVec.rotateRight count.toNat)) := by
  have hmod : x.toBitVec.rotateRight count.toNat = x.toBitVec.rotateRight (count &&& 7).toNat := by
    have hk : (count &&& 7).toNat = count.toNat % 8 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 3
    rw [hk, BitVec.rotateRight, BitVec.rotateRight, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_right_u8, pure, Option.some.injEq]
  generalize hc : count &&& 7 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- Rotating left and then right by the same count is the identity, for
every count: none traps and none is rejected. -/
theorem rotate_u8_left_right (x : UInt8) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u8 x count fuel
      rotate_right_u8 y count fuel) = some x := by
  bits_decide

theorem rotate_u8_right_left (x : UInt8) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_right_u8 x count fuel
      rotate_left_u8 y count fuel) = some x := by
  bits_decide

/-- A count that is a multiple of the width, zero included, returns the
operand. -/
theorem rotate_left_u8_multiple (x : UInt8) (count : UInt32) (fuel : Nat)
    (h : count % 8 = 0) : rotate_left_u8 x count fuel = some x := by
  bits_decide

theorem rotate_right_u8_multiple (x : UInt8) (count : UInt32) (fuel : Nat)
    (h : count % 8 = 0) : rotate_right_u8 x count fuel = some x := by
  bits_decide

/-- Counts compose additively; the 32-bit sum of the counts wraps at a
multiple of the width, so the wrap is invisible. -/
theorem rotate_left_u8_add (x : UInt8) (a b : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u8 x a fuel
      rotate_left_u8 y b fuel) = rotate_left_u8 x (a + b) fuel := by
  bits_decide

/-- A right rotation is the left rotation by the negated count. -/
theorem rotate_right_u8_eq_left_neg (x : UInt8) (count : UInt32) (fuel : Nat) :
    rotate_right_u8 x count fuel = rotate_left_u8 x (0 - count) fuel := by
  bits_decide

/-- Rotation moves bits and neither creates nor destroys one. -/
theorem rotate_left_u8_count_ones (x : UInt8) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u8 x count fuel
      count_ones_u8 y fuel) = count_ones_u8 x fuel := by
  bits_decide

/-- `rotate_left_u16` is `BitVec.rotateLeft` by the count: every `u32` count is
accepted and only `count mod 16` matters. -/
theorem rotate_left_u16_spec (x : UInt16) (count : UInt32) (fuel : Nat) :
    rotate_left_u16 x count fuel =
      some (UInt16.ofBitVec (x.toBitVec.rotateLeft count.toNat)) := by
  have hmod : x.toBitVec.rotateLeft count.toNat = x.toBitVec.rotateLeft (count &&& 15).toNat := by
    have hk : (count &&& 15).toNat = count.toNat % 16 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    rw [hk, BitVec.rotateLeft, BitVec.rotateLeft, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_left_u16, pure, Option.some.injEq]
  generalize hc : count &&& 15 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- `rotate_right_u16` is `BitVec.rotateRight` by the count: every `u32` count is
accepted and only `count mod 16` matters. -/
theorem rotate_right_u16_spec (x : UInt16) (count : UInt32) (fuel : Nat) :
    rotate_right_u16 x count fuel =
      some (UInt16.ofBitVec (x.toBitVec.rotateRight count.toNat)) := by
  have hmod : x.toBitVec.rotateRight count.toNat = x.toBitVec.rotateRight (count &&& 15).toNat := by
    have hk : (count &&& 15).toNat = count.toNat % 16 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    rw [hk, BitVec.rotateRight, BitVec.rotateRight, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_right_u16, pure, Option.some.injEq]
  generalize hc : count &&& 15 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- Rotating left and then right by the same count is the identity, for
every count: none traps and none is rejected. -/
theorem rotate_u16_left_right (x : UInt16) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u16 x count fuel
      rotate_right_u16 y count fuel) = some x := by
  bits_decide

theorem rotate_u16_right_left (x : UInt16) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_right_u16 x count fuel
      rotate_left_u16 y count fuel) = some x := by
  bits_decide

/-- A count that is a multiple of the width, zero included, returns the
operand. -/
theorem rotate_left_u16_multiple (x : UInt16) (count : UInt32) (fuel : Nat)
    (h : count % 16 = 0) : rotate_left_u16 x count fuel = some x := by
  bits_decide

theorem rotate_right_u16_multiple (x : UInt16) (count : UInt32) (fuel : Nat)
    (h : count % 16 = 0) : rotate_right_u16 x count fuel = some x := by
  bits_decide

/-- Counts compose additively; the 32-bit sum of the counts wraps at a
multiple of the width, so the wrap is invisible. -/
theorem rotate_left_u16_add (x : UInt16) (a b : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u16 x a fuel
      rotate_left_u16 y b fuel) = rotate_left_u16 x (a + b) fuel := by
  bits_decide

/-- A right rotation is the left rotation by the negated count. -/
theorem rotate_right_u16_eq_left_neg (x : UInt16) (count : UInt32) (fuel : Nat) :
    rotate_right_u16 x count fuel = rotate_left_u16 x (0 - count) fuel := by
  bits_decide

/-- Rotation moves bits and neither creates nor destroys one. -/
theorem rotate_left_u16_count_ones (x : UInt16) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u16 x count fuel
      count_ones_u16 y fuel) = count_ones_u16 x fuel := by
  bits_decide

/-- `rotate_left_u32` is `BitVec.rotateLeft` by the count: every `u32` count is
accepted and only `count mod 32` matters. -/
theorem rotate_left_u32_spec (x : UInt32) (count : UInt32) (fuel : Nat) :
    rotate_left_u32 x count fuel =
      some (UInt32.ofBitVec (x.toBitVec.rotateLeft count.toNat)) := by
  have hmod : x.toBitVec.rotateLeft count.toNat = x.toBitVec.rotateLeft (count &&& 31).toNat := by
    have hk : (count &&& 31).toNat = count.toNat % 32 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 5
    rw [hk, BitVec.rotateLeft, BitVec.rotateLeft, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_left_u32, pure, Option.some.injEq]
  generalize hc : count &&& 31 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- `rotate_right_u32` is `BitVec.rotateRight` by the count: every `u32` count is
accepted and only `count mod 32` matters. -/
theorem rotate_right_u32_spec (x : UInt32) (count : UInt32) (fuel : Nat) :
    rotate_right_u32 x count fuel =
      some (UInt32.ofBitVec (x.toBitVec.rotateRight count.toNat)) := by
  have hmod : x.toBitVec.rotateRight count.toNat = x.toBitVec.rotateRight (count &&& 31).toNat := by
    have hk : (count &&& 31).toNat = count.toNat % 32 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 5
    rw [hk, BitVec.rotateRight, BitVec.rotateRight, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_right_u32, pure, Option.some.injEq]
  generalize hc : count &&& 31 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- Rotating left and then right by the same count is the identity, for
every count: none traps and none is rejected. -/
theorem rotate_u32_left_right (x : UInt32) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u32 x count fuel
      rotate_right_u32 y count fuel) = some x := by
  bits_decide

theorem rotate_u32_right_left (x : UInt32) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_right_u32 x count fuel
      rotate_left_u32 y count fuel) = some x := by
  bits_decide

/-- A count that is a multiple of the width, zero included, returns the
operand. -/
theorem rotate_left_u32_multiple (x : UInt32) (count : UInt32) (fuel : Nat)
    (h : count % 32 = 0) : rotate_left_u32 x count fuel = some x := by
  bits_decide

theorem rotate_right_u32_multiple (x : UInt32) (count : UInt32) (fuel : Nat)
    (h : count % 32 = 0) : rotate_right_u32 x count fuel = some x := by
  bits_decide

/-- Counts compose additively; the 32-bit sum of the counts wraps at a
multiple of the width, so the wrap is invisible. -/
theorem rotate_left_u32_add (x : UInt32) (a b : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u32 x a fuel
      rotate_left_u32 y b fuel) = rotate_left_u32 x (a + b) fuel := by
  bits_decide

/-- A right rotation is the left rotation by the negated count. -/
theorem rotate_right_u32_eq_left_neg (x : UInt32) (count : UInt32) (fuel : Nat) :
    rotate_right_u32 x count fuel = rotate_left_u32 x (0 - count) fuel := by
  bits_decide

/-- `rotate_left_u64` is `BitVec.rotateLeft` by the count: every `u32` count is
accepted and only `count mod 64` matters. -/
theorem rotate_left_u64_spec (x : UInt64) (count : UInt32) (fuel : Nat) :
    rotate_left_u64 x count fuel =
      some (UInt64.ofBitVec (x.toBitVec.rotateLeft count.toNat)) := by
  have hmod : x.toBitVec.rotateLeft count.toNat = x.toBitVec.rotateLeft (count &&& 63).toNat := by
    have hk : (count &&& 63).toNat = count.toNat % 64 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 6
    rw [hk, BitVec.rotateLeft, BitVec.rotateLeft, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_left_u64, pure, Option.some.injEq]
  generalize hc : count &&& 63 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 ∨ k = 47 ∨ k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨ k = 60 ∨ k = 61 ∨ k = 62 ∨ k = 63 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- `rotate_right_u64` is `BitVec.rotateRight` by the count: every `u32` count is
accepted and only `count mod 64` matters. -/
theorem rotate_right_u64_spec (x : UInt64) (count : UInt32) (fuel : Nat) :
    rotate_right_u64 x count fuel =
      some (UInt64.ofBitVec (x.toBitVec.rotateRight count.toNat)) := by
  have hmod : x.toBitVec.rotateRight count.toNat = x.toBitVec.rotateRight (count &&& 63).toNat := by
    have hk : (count &&& 63).toNat = count.toNat % 64 := by
      simp only [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 6
    rw [hk, BitVec.rotateRight, BitVec.rotateRight, Nat.mod_mod]
  rw [hmod]
  simp only [rotate_right_u64, pure, Option.some.injEq]
  generalize hc : count &&& 63 = k
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 ∨ k = 47 ∨ k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨ k = 60 ∨ k = 61 ∨ k = 62 ∨ k = 63 := by
    subst hc
    bv_decide (config := { timeout := 120 })
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide (config := { timeout := 120 })

/-- Rotating left and then right by the same count is the identity, for
every count: none traps and none is rejected. -/
theorem rotate_u64_left_right (x : UInt64) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u64 x count fuel
      rotate_right_u64 y count fuel) = some x := by
  bits_decide

theorem rotate_u64_right_left (x : UInt64) (count : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_right_u64 x count fuel
      rotate_left_u64 y count fuel) = some x := by
  bits_decide

/-- A count that is a multiple of the width, zero included, returns the
operand. -/
theorem rotate_left_u64_multiple (x : UInt64) (count : UInt32) (fuel : Nat)
    (h : count % 64 = 0) : rotate_left_u64 x count fuel = some x := by
  bits_decide

theorem rotate_right_u64_multiple (x : UInt64) (count : UInt32) (fuel : Nat)
    (h : count % 64 = 0) : rotate_right_u64 x count fuel = some x := by
  bits_decide

/-- Counts compose additively; the 32-bit sum of the counts wraps at a
multiple of the width, so the wrap is invisible. -/
theorem rotate_left_u64_add (x : UInt64) (a b : UInt32) (fuel : Nat) :
    (do
      let y ← rotate_left_u64 x a fuel
      rotate_left_u64 y b fuel) = rotate_left_u64 x (a + b) fuel := by
  bits_decide_slow

/-- A right rotation is the left rotation by the negated count. -/
theorem rotate_right_u64_eq_left_neg (x : UInt64) (count : UInt32) (fuel : Nat) :
    rotate_right_u64 x count fuel = rotate_left_u64 x (0 - count) fuel := by
  bits_decide

/-! ## 4. Bit and byte reversal -/

/-- `reverse_bits_u8` is `BitVec.reverse`: bit `i` moves to bit `7 - i`. -/
theorem reverse_bits_u8_spec (x : UInt8) (fuel : Nat) :
    reverse_bits_u8 x fuel = some (UInt8.ofBitVec x.toBitVec.reverse) := by
  bits_decide

/-- Bit reversal is an involution. -/
theorem reverse_bits_u8_involutive (x : UInt8) (fuel : Nat) :
    (do
      let y ← reverse_bits_u8 x fuel
      reverse_bits_u8 y fuel) = some x := by
  bits_decide

/-- Bit reversal exchanges the leading and trailing zero counts. -/
theorem leading_zeros_u8_reverse_bits (x : UInt8) (fuel : Nat) :
    (do
      let y ← reverse_bits_u8 x fuel
      leading_zeros_u8 y fuel) = trailing_zeros_u8 x fuel := by
  bits_decide

theorem trailing_zeros_u8_reverse_bits (x : UInt8) (fuel : Nat) :
    (do
      let y ← reverse_bits_u8 x fuel
      trailing_zeros_u8 y fuel) = leading_zeros_u8 x fuel := by
  bits_decide

/-- Bit reversal preserves the population count. -/
theorem count_ones_u8_reverse_bits (x : UInt8) (fuel : Nat) :
    (do
      let y ← reverse_bits_u8 x fuel
      count_ones_u8 y fuel) = count_ones_u8 x fuel := by
  bits_decide

/-- `reverse_bits_u16` is `BitVec.reverse`: bit `i` moves to bit `15 - i`. -/
theorem reverse_bits_u16_spec (x : UInt16) (fuel : Nat) :
    reverse_bits_u16 x fuel = some (UInt16.ofBitVec x.toBitVec.reverse) := by
  bits_decide

/-- Bit reversal is an involution. -/
theorem reverse_bits_u16_involutive (x : UInt16) (fuel : Nat) :
    (do
      let y ← reverse_bits_u16 x fuel
      reverse_bits_u16 y fuel) = some x := by
  bits_decide

/-- Bit reversal exchanges the leading and trailing zero counts. -/
theorem leading_zeros_u16_reverse_bits (x : UInt16) (fuel : Nat) :
    (do
      let y ← reverse_bits_u16 x fuel
      leading_zeros_u16 y fuel) = trailing_zeros_u16 x fuel := by
  bits_decide

theorem trailing_zeros_u16_reverse_bits (x : UInt16) (fuel : Nat) :
    (do
      let y ← reverse_bits_u16 x fuel
      trailing_zeros_u16 y fuel) = leading_zeros_u16 x fuel := by
  bits_decide

/-- Bit reversal preserves the population count. -/
theorem count_ones_u16_reverse_bits (x : UInt16) (fuel : Nat) :
    (do
      let y ← reverse_bits_u16 x fuel
      count_ones_u16 y fuel) = count_ones_u16 x fuel := by
  bits_decide

/-- `reverse_bytes_u16` lays the 2 bytes out in the opposite order: the
lowest byte becomes the highest. -/
theorem reverse_bytes_u16_spec (x : UInt16) (fuel : Nat) :
    reverse_bytes_u16 x fuel = some (UInt16.ofBitVec (x.toBitVec.extractLsb' 0 8 ++ x.toBitVec.extractLsb' 8 8)) := by
  bits_decide

/-- Byte reversal is an involution. -/
theorem reverse_bytes_u16_involutive (x : UInt16) (fuel : Nat) :
    (do
      let y ← reverse_bytes_u16 x fuel
      reverse_bytes_u16 y fuel) = some x := by
  bits_decide

/-- Byte reversal preserves the population count. -/
theorem count_ones_u16_reverse_bytes (x : UInt16) (fuel : Nat) :
    (do
      let y ← reverse_bytes_u16 x fuel
      count_ones_u16 y fuel) = count_ones_u16 x fuel := by
  bits_decide

/-- `reverse_bits_u32` is `BitVec.reverse`: bit `i` moves to bit `31 - i`. -/
theorem reverse_bits_u32_spec (x : UInt32) (fuel : Nat) :
    reverse_bits_u32 x fuel = some (UInt32.ofBitVec x.toBitVec.reverse) := by
  bits_decide

/-- Bit reversal is an involution. -/
theorem reverse_bits_u32_involutive (x : UInt32) (fuel : Nat) :
    (do
      let y ← reverse_bits_u32 x fuel
      reverse_bits_u32 y fuel) = some x := by
  bits_decide

/-- Bit reversal exchanges the leading and trailing zero counts. -/
theorem leading_zeros_u32_reverse_bits (x : UInt32) (fuel : Nat) :
    (do
      let y ← reverse_bits_u32 x fuel
      leading_zeros_u32 y fuel) = trailing_zeros_u32 x fuel := by
  bits_decide

theorem trailing_zeros_u32_reverse_bits (x : UInt32) (fuel : Nat) :
    (do
      let y ← reverse_bits_u32 x fuel
      trailing_zeros_u32 y fuel) = leading_zeros_u32 x fuel := by
  bits_decide

/-- Bit reversal preserves the population count. -/
theorem count_ones_u32_reverse_bits (x : UInt32) (fuel : Nat) :
    (do
      let y ← reverse_bits_u32 x fuel
      count_ones_u32 y fuel) = count_ones_u32 x fuel := by
  bits_decide

/-- `reverse_bytes_u32` lays the 4 bytes out in the opposite order: the
lowest byte becomes the highest. -/
theorem reverse_bytes_u32_spec (x : UInt32) (fuel : Nat) :
    reverse_bytes_u32 x fuel = some (UInt32.ofBitVec (x.toBitVec.extractLsb' 0 8 ++ x.toBitVec.extractLsb' 8 8 ++ x.toBitVec.extractLsb' 16 8 ++ x.toBitVec.extractLsb' 24 8)) := by
  bits_decide

/-- Byte reversal is an involution. -/
theorem reverse_bytes_u32_involutive (x : UInt32) (fuel : Nat) :
    (do
      let y ← reverse_bytes_u32 x fuel
      reverse_bytes_u32 y fuel) = some x := by
  bits_decide

/-- Byte reversal preserves the population count. -/
theorem count_ones_u32_reverse_bytes (x : UInt32) (fuel : Nat) :
    (do
      let y ← reverse_bytes_u32 x fuel
      count_ones_u32 y fuel) = count_ones_u32 x fuel := by
  bits_decide

/-- `reverse_bits_u64` is `BitVec.reverse`: bit `i` moves to bit `63 - i`. -/
theorem reverse_bits_u64_spec (x : UInt64) (fuel : Nat) :
    reverse_bits_u64 x fuel = some (UInt64.ofBitVec x.toBitVec.reverse) := by
  bits_decide

/-- Bit reversal is an involution. -/
theorem reverse_bits_u64_involutive (x : UInt64) (fuel : Nat) :
    (do
      let y ← reverse_bits_u64 x fuel
      reverse_bits_u64 y fuel) = some x := by
  bits_decide

/-- Bit reversal exchanges the leading and trailing zero counts. -/
theorem leading_zeros_u64_reverse_bits (x : UInt64) (fuel : Nat) :
    (do
      let y ← reverse_bits_u64 x fuel
      leading_zeros_u64 y fuel) = trailing_zeros_u64 x fuel := by
  bits_decide

theorem trailing_zeros_u64_reverse_bits (x : UInt64) (fuel : Nat) :
    (do
      let y ← reverse_bits_u64 x fuel
      trailing_zeros_u64 y fuel) = leading_zeros_u64 x fuel := by
  bits_decide

/-- Bit reversal preserves the population count. -/
theorem count_ones_u64_reverse_bits (x : UInt64) (fuel : Nat) :
    (do
      let y ← reverse_bits_u64 x fuel
      count_ones_u64 y fuel) = count_ones_u64 x fuel := by
  bits_decide_slow

/-- `reverse_bytes_u64` lays the 8 bytes out in the opposite order: the
lowest byte becomes the highest. -/
theorem reverse_bytes_u64_spec (x : UInt64) (fuel : Nat) :
    reverse_bytes_u64 x fuel = some (UInt64.ofBitVec (x.toBitVec.extractLsb' 0 8 ++ x.toBitVec.extractLsb' 8 8 ++ x.toBitVec.extractLsb' 16 8 ++ x.toBitVec.extractLsb' 24 8 ++ x.toBitVec.extractLsb' 32 8 ++ x.toBitVec.extractLsb' 40 8 ++ x.toBitVec.extractLsb' 48 8 ++ x.toBitVec.extractLsb' 56 8)) := by
  bits_decide

/-- Byte reversal is an involution. -/
theorem reverse_bytes_u64_involutive (x : UInt64) (fuel : Nat) :
    (do
      let y ← reverse_bytes_u64 x fuel
      reverse_bytes_u64 y fuel) = some x := by
  bits_decide

/-- Byte reversal preserves the population count. -/
theorem count_ones_u64_reverse_bytes (x : UInt64) (fuel : Nat) :
    (do
      let y ← reverse_bytes_u64 x fuel
      count_ones_u64 y fuel) = count_ones_u64 x fuel := by
  bits_decide_slow

/-! ## 5. Powers of two -/

/-- The 64-bit overflow boundary is written `1 << 63` in the source. -/
private theorem top_u64 : (1 : UInt64) <<< 63 = 9223372036854775808 := by decide

/-- A power of two is a word with exactly one bit set; zero is not one. -/
theorem is_power_of_two_u8_spec (x : UInt8) (fuel : Nat) :
    is_power_of_two_u8 x fuel = some (x.toBitVec.cpop == 1#8) := by
  bits_decide

/-- Above `2^7` no power of two fits the width: the result is the
overflow, never a wrapped zero. -/
theorem next_power_of_two_u8_overflow (x : UInt8) (fuel : Nat) (h : x > 128) :
    next_power_of_two_u8 x fuel = some (.Err .Overflow) := by
  simp [next_power_of_two_u8, top_u64, h]

/-- Up to `2^7` the result is a power of two at or above the operand
whose half is below it: the least such power. Zero rounds up to one. -/
theorem next_power_of_two_u8_least (x : UInt8) (fuel : Nat) (h : x ≤ 128) :
    ∃ r : UInt8, next_power_of_two_u8 x fuel = some (.Ok r) ∧
      r.toBitVec.cpop = 1#8 ∧ x ≤ r ∧ (x = 0 ∨ r >>> 1 < x) := by
  have hgt : ¬ (x > 128) := by
    intro hgt
    exact absurd h (by bv_decide (config := { timeout := 120 }))
  by_cases hsmall : x ≤ 1
  · refine ⟨1, by simp [next_power_of_two_u8, top_u64, hgt, hsmall], ?_⟩
    bv_decide (config := { timeout := 120 })
  · refine ⟨_, by simp only [next_power_of_two_u8, top_u64, hgt, hsmall, decide_false, decide_true,
      Bool.false_eq_true, if_false, bind, pure, Option.bind]; rfl, ?_⟩
    bv_decide (config := { timeout := 120 })

/-- A power of two is its own next power of two. -/
theorem next_power_of_two_u8_fixed (x : UInt8) (fuel : Nat) (h : x.toBitVec.cpop = 1#8) :
    next_power_of_two_u8 x fuel = some (.Ok x) := by
  have hle : x ≤ 128 := by bv_decide (config := { timeout := 120 })
  obtain ⟨r, hr, hpow, hge, hmin⟩ := next_power_of_two_u8_least x fuel hle
  rw [hr]
  have : r = x := by bv_decide (config := { timeout := 120 })
  rw [this]

/-- A power of two is a word with exactly one bit set; zero is not one. -/
theorem is_power_of_two_u16_spec (x : UInt16) (fuel : Nat) :
    is_power_of_two_u16 x fuel = some (x.toBitVec.cpop == 1#16) := by
  bits_decide

/-- Above `2^15` no power of two fits the width: the result is the
overflow, never a wrapped zero. -/
theorem next_power_of_two_u16_overflow (x : UInt16) (fuel : Nat) (h : x > 32768) :
    next_power_of_two_u16 x fuel = some (.Err .Overflow) := by
  simp [next_power_of_two_u16, top_u64, h]

/-- Up to `2^15` the result is a power of two at or above the operand
whose half is below it: the least such power. Zero rounds up to one. -/
theorem next_power_of_two_u16_least (x : UInt16) (fuel : Nat) (h : x ≤ 32768) :
    ∃ r : UInt16, next_power_of_two_u16 x fuel = some (.Ok r) ∧
      r.toBitVec.cpop = 1#16 ∧ x ≤ r ∧ (x = 0 ∨ r >>> 1 < x) := by
  have hgt : ¬ (x > 32768) := by
    intro hgt
    exact absurd h (by bv_decide (config := { timeout := 120 }))
  by_cases hsmall : x ≤ 1
  · refine ⟨1, by simp [next_power_of_two_u16, top_u64, hgt, hsmall], ?_⟩
    bv_decide (config := { timeout := 120 })
  · refine ⟨_, by simp only [next_power_of_two_u16, top_u64, hgt, hsmall, decide_false, decide_true,
      Bool.false_eq_true, if_false, bind, pure, Option.bind]; rfl, ?_⟩
    bv_decide (config := { timeout := 120 })

/-- A power of two is its own next power of two. -/
theorem next_power_of_two_u16_fixed (x : UInt16) (fuel : Nat) (h : x.toBitVec.cpop = 1#16) :
    next_power_of_two_u16 x fuel = some (.Ok x) := by
  have hle : x ≤ 32768 := by bv_decide (config := { timeout := 120 })
  obtain ⟨r, hr, hpow, hge, hmin⟩ := next_power_of_two_u16_least x fuel hle
  rw [hr]
  have : r = x := by bv_decide (config := { timeout := 120 })
  rw [this]

/-- A power of two is a word with exactly one bit set; zero is not one. -/
theorem is_power_of_two_u32_spec (x : UInt32) (fuel : Nat) :
    is_power_of_two_u32 x fuel = some (x.toBitVec.cpop == 1#32) := by
  bits_decide

/-- Above `2^31` no power of two fits the width: the result is the
overflow, never a wrapped zero. -/
theorem next_power_of_two_u32_overflow (x : UInt32) (fuel : Nat) (h : x > 2147483648) :
    next_power_of_two_u32 x fuel = some (.Err .Overflow) := by
  simp [next_power_of_two_u32, top_u64, h]

/-- Up to `2^31` the result is a power of two at or above the operand
whose half is below it: the least such power. Zero rounds up to one. -/
theorem next_power_of_two_u32_least (x : UInt32) (fuel : Nat) (h : x ≤ 2147483648) :
    ∃ r : UInt32, next_power_of_two_u32 x fuel = some (.Ok r) ∧
      r.toBitVec.cpop = 1#32 ∧ x ≤ r ∧ (x = 0 ∨ r >>> 1 < x) := by
  have hgt : ¬ (x > 2147483648) := by
    intro hgt
    exact absurd h (by bv_decide (config := { timeout := 120 }))
  by_cases hsmall : x ≤ 1
  · refine ⟨1, by simp [next_power_of_two_u32, top_u64, hgt, hsmall], ?_⟩
    bv_decide (config := { timeout := 120 })
  · refine ⟨_, by simp only [next_power_of_two_u32, top_u64, hgt, hsmall, decide_false, decide_true,
      Bool.false_eq_true, if_false, bind, pure, Option.bind]; rfl, ?_⟩
    bv_decide (config := { timeout := 120 })

/-- A power of two is its own next power of two. -/
theorem next_power_of_two_u32_fixed (x : UInt32) (fuel : Nat) (h : x.toBitVec.cpop = 1#32) :
    next_power_of_two_u32 x fuel = some (.Ok x) := by
  have hle : x ≤ 2147483648 := by bv_decide (config := { timeout := 120 })
  obtain ⟨r, hr, hpow, hge, hmin⟩ := next_power_of_two_u32_least x fuel hle
  rw [hr]
  have : r = x := by bv_decide (config := { timeout := 120 })
  rw [this]

/-- A power of two is a word with exactly one bit set; zero is not one. -/
theorem is_power_of_two_u64_spec (x : UInt64) (fuel : Nat) :
    is_power_of_two_u64 x fuel = some (x.toBitVec.cpop == 1#64) := by
  bits_decide

/-- Above `2^63` no power of two fits the width: the result is the
overflow, never a wrapped zero. -/
theorem next_power_of_two_u64_overflow (x : UInt64) (fuel : Nat) (h : x > 9223372036854775808) :
    next_power_of_two_u64 x fuel = some (.Err .Overflow) := by
  simp [next_power_of_two_u64, top_u64, h]

/-- Up to `2^63` the result is a power of two at or above the operand
whose half is below it: the least such power. Zero rounds up to one. -/
theorem next_power_of_two_u64_least (x : UInt64) (fuel : Nat) (h : x ≤ 9223372036854775808) :
    ∃ r : UInt64, next_power_of_two_u64 x fuel = some (.Ok r) ∧
      r.toBitVec.cpop = 1#64 ∧ x ≤ r ∧ (x = 0 ∨ r >>> 1 < x) := by
  have hgt : ¬ (x > 9223372036854775808) := by
    intro hgt
    exact absurd h (by bv_decide (config := { timeout := 120 }))
  by_cases hsmall : x ≤ 1
  · refine ⟨1, by simp [next_power_of_two_u64, top_u64, hgt, hsmall], ?_⟩
    bv_decide (config := { timeout := 120 })
  · refine ⟨_, by simp only [next_power_of_two_u64, top_u64, hgt, hsmall, decide_false, decide_true,
      Bool.false_eq_true, if_false, bind, pure, Option.bind]; rfl, ?_⟩
    bv_decide (config := { timeout := 120 })

/-- A power of two is its own next power of two. -/
theorem next_power_of_two_u64_fixed (x : UInt64) (fuel : Nat) (h : x.toBitVec.cpop = 1#64) :
    next_power_of_two_u64 x fuel = some (.Ok x) := by
  have hle : x ≤ 9223372036854775808 := by bv_decide (config := { timeout := 120 })
  obtain ⟨r, hr, hpow, hge, hmin⟩ := next_power_of_two_u64_least x fuel hle
  rw [hr]
  have : r = x := by bv_decide (config := { timeout := 120 })
  rw [this]

/-! ## 6. Multiword arithmetic

Stated over `Nat`: the left side is the mathematical value the result record
denotes, the right side the mathematical sum, difference, or product of the
operands. `Bool.toNat` reads a carry or borrow as 0 or 1. -/

/-- `sum + 2^32 * carry_out = a + b + carry_in`, exactly. -/
theorem add_carry_u32_exact (a b : UInt32) (carry : Bool) (fuel : Nat) :
    ∃ r : SumU32, add_carry_u32 a b carry fuel = some r ∧
      r.sum.toNat + 2 ^ 32 * r.carry.toNat = a.toNat + b.toNat + carry.toNat := by
  refine ⟨_, rfl, ?_⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases carry <;>
    simp [UInt32.toNat_add, UInt32.lt_iff_toNat_lt, Bool.toNat, Bool.cond_eq_ite] <;>
    split <;> omega

/-- `difference + b + borrow_in = a + 2^32 * borrow_out`, exactly: the
difference is the mathematical one when no borrow leaves, and `2^32` above
it when one does. -/
theorem sub_borrow_u32_exact (a b : UInt32) (borrow : Bool) (fuel : Nat) :
    ∃ r : DifferenceU32, sub_borrow_u32 a b borrow fuel = some r ∧
      r.difference.toNat + b.toNat + borrow.toNat = a.toNat + 2 ^ 32 * r.borrow.toNat := by
  refine ⟨_, rfl, ?_⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases borrow <;>
    simp [UInt32.toNat_sub, UInt32.lt_iff_toNat_lt, Bool.toNat, Bool.cond_eq_ite] <;>
    split <;> omega

/-- `sum + 2^64 * carry_out = a + b + carry_in`, exactly. -/
theorem add_carry_u64_exact (a b : UInt64) (carry : Bool) (fuel : Nat) :
    ∃ r : SumU64, add_carry_u64 a b carry fuel = some r ∧
      r.sum.toNat + 2 ^ 64 * r.carry.toNat = a.toNat + b.toNat + carry.toNat := by
  refine ⟨_, rfl, ?_⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases carry <;>
    simp [UInt64.toNat_add, UInt64.lt_iff_toNat_lt, Bool.toNat, Bool.cond_eq_ite] <;>
    split <;> omega

/-- `difference + b + borrow_in = a + 2^64 * borrow_out`, exactly: the
difference is the mathematical one when no borrow leaves, and `2^64` above
it when one does. -/
theorem sub_borrow_u64_exact (a b : UInt64) (borrow : Bool) (fuel : Nat) :
    ∃ r : DifferenceU64, sub_borrow_u64 a b borrow fuel = some r ∧
      r.difference.toNat + b.toNat + borrow.toNat = a.toNat + 2 ^ 64 * r.borrow.toNat := by
  refine ⟨_, rfl, ?_⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases borrow <;>
    simp [UInt64.toNat_sub, UInt64.lt_iff_toNat_lt, Bool.toNat, Bool.cond_eq_ite] <;>
    split <;> omega

/-- `high * 2^32 + low = a * b`, exactly. -/
theorem mul_wide_u32_exact (a b : UInt32) (fuel : Nat) :
    ∃ r : ProductU32, mul_wide_u32 a b fuel = some r ∧
      r.high.toNat * 2 ^ 32 + r.low.toNat = a.toNat * b.toNat := by
  refine ⟨_, rfl, ?_⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hp : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 64 := by decide
  simp [UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  generalize a.toNat * b.toNat = p at hp ⊢
  omega

/-- The schoolbook identity over 32-bit halves. -/
private theorem mul_split (A B : Nat) :
    A * B = (A / 2 ^ 32) * (B / 2 ^ 32) * 2 ^ 64
      + ((A / 2 ^ 32) * (B % 2 ^ 32) + (A % 2 ^ 32) * (B / 2 ^ 32)) * 2 ^ 32
      + (A % 2 ^ 32) * (B % 2 ^ 32) := by
  have hA : A = (A / 2 ^ 32) * 2 ^ 32 + A % 2 ^ 32 := by omega
  have hB : B = (B / 2 ^ 32) * 2 ^ 32 + B % 2 ^ 32 := by omega
  generalize A / 2 ^ 32 = a1 at *
  generalize A % 2 ^ 32 = a0 at *
  generalize B / 2 ^ 32 = b1 at *
  generalize B % 2 ^ 32 = b0 at *
  subst hA hB
  grind

/-- `high * 2^64 + low = a * b`, exactly. The definition forms four 32-bit
partial products and no integer wider than 64 bits; each is bounded by
`(2^32 - 1)^2`, so no intermediate sum wraps, and the rest is linear. -/
theorem mul_wide_u64_exact (a b : UInt64) (fuel : Nat) :
    ∃ r : ProductU64, mul_wide_u64 a b fuel = some r ∧
      r.high.toNat * 2 ^ 64 + r.low.toNat = a.toNat * b.toNat := by
  refine ⟨_, rfl, ?_⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp [UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  have hand : ∀ x : Nat, x &&& 4294967295 = x % 4294967296 :=
    fun x => Nat.and_two_pow_sub_one_eq_mod x 32
  simp only [hand]
  have hsplit := mul_split a.toNat b.toNat
  simp only [Nat.reducePow] at hsplit ha hb
  have h11 : a.toNat / 4294967296 * (b.toNat / 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h10 : a.toNat / 4294967296 * (b.toNat % 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h01 : a.toNat % 4294967296 * (b.toNat / 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h00 : a.toNat % 4294967296 * (b.toNat % 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  generalize a.toNat / 4294967296 * (b.toNat / 4294967296) = p11 at *
  generalize a.toNat / 4294967296 * (b.toNat % 4294967296) = p10 at *
  generalize a.toNat % 4294967296 * (b.toNat / 4294967296) = p01 at *
  generalize a.toNat % 4294967296 * (b.toNat % 4294967296) = p00 at *
  generalize a.toNat * b.toNat = product at *
  omega

end Oak.Stdlib.Bits
