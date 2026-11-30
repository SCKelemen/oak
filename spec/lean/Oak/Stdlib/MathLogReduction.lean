import Oak.Stdlib.MathExtracted
import Std.Tactic.BVDecide

/-! Bit-level equivalence between the logarithm range reductions in Oak math and
the split-word formulas they replaced. Both sides call the same floating-point
kernels on the same arguments. The bit-vector equalities use Lean’s
`bv_decide` native certificate checker. -/

namespace Oak.Stdlib.Math

/-- Reducing a normal input to log preserves the significand, the exponent
passed to the polynomial, and the mantissa used to select its evaluation order. -/
theorem log_normalized_split_words (x : Float) (k0 : Int64) (fuel : Nat) :
    log_normalized x k0 fuel = (do
      let hx ← high_word x fuel
      let mant := hx &&& 0xfffff
      let carry := (mant + 614244) &&& 0x100000
      let xn ← with_high_word x (mant ||| (carry ^^^ 0x3ff00000)) fuel
      let k := k0 + (hx >>> 20).toInt64 - 1023
      log_reduced xn (k + (carry >>> 20).toInt64) mant fuel) := by
  simp [log_normalized, log_significand, high_word, with_high_word, low_word]
  generalize x.toBits = bits
  congr 1
  · apply congrArg Float.ofBits
    bv_decide
  · bv_decide

/-- For any correction c, the extracted log1p reduction feeds the same
significand and exponent to the polynomial as the split-word construction. -/
theorem log1p_reduce_split_words (u : Float) (c : Float) (fuel : Nat) :
    (do
      let k ← log1p_exponent u fuel
      log1p_reduce u k c fuel) = (do
      let hx ← high_word u fuel
      let biased := hx + 614242
      let k := (biased >>> 20).toInt64 - 1023
      let xn ← with_high_word u ((biased &&& 0xfffff) + 1072079006) fuel
      log1p_tail (xn - Float.ofBits 0x3ff0000000000000) k c fuel) := by
  simp [log1p_exponent, log1p_reduce, log_significand, high_word, with_high_word, low_word]
  generalize u.toBits = bits
  congr 3 <;> bv_decide

end Oak.Stdlib.Math
