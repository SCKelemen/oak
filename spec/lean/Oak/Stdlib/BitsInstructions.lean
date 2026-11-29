import Oak.Intrinsics
import Oak.Stdlib.BitsLaws

/-!
# Oak.Stdlib.BitsInstructions — the `bits` bodies as machine instructions

`BitsLaws.lean` proves each extracted `bits` definition equal to its
mathematical meaning. This module restates the two families a backend
selects with two-operand instructions against the instruction functions of
`Oak.Intrinsics` (`docs/spec/92-ffi.md` §3.2), for every operand:

* `mul_wide_u64` is `UMULH` and `MUL`: the by-parts high word over 32-bit
  halves is `⌊a · b / 2^64⌋`. This is the identity the native verifier's
  spelling of the by-parts sum as `umulh` rests on (`asm/high_product.go`);
  a 64-bit multiplier is beyond the bit-level deciders, so it is proved here
  over the naturals, with Lean's standard axioms only.
* `rotate_right` is `RORV` at the count and `rotate_left` is `RORV` at the
  negated count, at 32 and 64 bits.

The statements are about the definitions `BitsExtracted.lean` holds, subject
to the extractor/compiler correspondence of `docs/spec/95-extraction.md`;
they say nothing about the Go verifier's implementation of the spelling.
-/

namespace Oak.Stdlib.Bits

open Oak.Intrinsics

/-- **`mul_wide_u64` is `UMULH` and `MUL`.** The high word of the schoolbook
product over 32-bit halves is the instruction's `⌊a · b / 2^64⌋`, and the low
word is the wrapping product. -/
theorem mul_wide_u64_high_is_umulh (a b : UInt64) (fuel : Nat) :
    ∃ r : ProductU64, mul_wide_u64 a b fuel = some r ∧
      r.high = umulh a b ∧ r.low = a * b := by
  obtain ⟨r, hr, hexact⟩ := mul_wide_u64_exact a b fuel
  have hlow : r.low = a * b := by
    simp only [mul_wide_u64, pure, Option.some.injEq] at hr
    rw [← hr]
  refine ⟨r, hr, ?_, hlow⟩
  apply UInt64.toNat_inj.mp
  rw [umulh_toNat]
  have hl := r.low.toNat_lt
  generalize a.toNat * b.toNat = product at hexact ⊢
  omega

/-- The by-parts sum itself, as an expression over two words: what the
verifier spells `a umulh b`. -/
theorem by_parts_high_is_umulh (a b : UInt64) :
    let a_low : UInt64 := a &&& (4294967295 : UInt64)
    let a_high : UInt64 := a >>> (32 : UInt64)
    let b_low : UInt64 := b &&& (4294967295 : UInt64)
    let b_high : UInt64 := b >>> (32 : UInt64)
    let middle : UInt64 := a_high * b_low + ((a_low * b_low) >>> (32 : UInt64))
    let cross : UInt64 := (middle &&& (4294967295 : UInt64)) + a_low * b_high
    a_high * b_high + (middle >>> (32 : UInt64)) + (cross >>> (32 : UInt64)) = umulh a b := by
  obtain ⟨r, hr, hhigh, _⟩ := mul_wide_u64_high_is_umulh a b 0
  simp only [mul_wide_u64, pure, Option.some.injEq] at hr
  intro a_low a_high b_low b_high middle cross
  rw [← hhigh, ← hr]

/-- `rotate_right_u32` is `RORV`. -/
theorem rotate_right_u32_is_rorv (x count : UInt32) (fuel : Nat) :
    rotate_right_u32 x count fuel = some (rorv32 x count) :=
  rotate_right_u32_spec x count fuel

/-- `rotate_left_u32` is `RORV` at the negated count. -/
theorem rotate_left_u32_is_rorv (x count : UInt32) (fuel : Nat) :
    rotate_left_u32 x count fuel = some (rorv32 x (0 - count)) := by
  rw [← rotate_right_u32_is_rorv x (0 - count) fuel, rotate_right_u32_eq_left_neg]
  have h : (0 : UInt32) - (0 - count) = count := by bv_decide (config := { timeout := 120 })
  rw [h]

/-- `rotate_right_u64` is `RORV`: the `u32` count widens without changing its
remainder modulo 64. -/
theorem rotate_right_u64_is_rorv (x : UInt64) (count : UInt32) (fuel : Nat) :
    rotate_right_u64 x count fuel = some (rorv64 x count.toUInt64) := by
  rw [rotate_right_u64_spec]
  simp [rorv64]

/-- `rotate_left_u64` is `RORV` at the negated count. -/
theorem rotate_left_u64_is_rorv (x : UInt64) (count : UInt32) (fuel : Nat) :
    rotate_left_u64 x count fuel = some (rorv64 x (0 - count).toUInt64) := by
  rw [← rotate_right_u64_is_rorv x (0 - count) fuel, rotate_right_u64_eq_left_neg]
  have h : (0 : UInt32) - (0 - count) = count := by bv_decide (config := { timeout := 120 })
  rw [h]

end Oak.Stdlib.Bits
