import Oak.StrengthReduction
import Lean

/-! Check the unsigned quotient and remainder rewrites and their proof axioms.
For shift counts at or above 32, the divisor wraps to zero. BitVec gives a
zero quotient and preserves the dividend as the remainder. -/

open Lean Elab Command
open Oak.StrengthReduction

example (x k : BitVec 32) : x / (1#32 <<< k) = x >>> k := udiv_pow_two_32 x k

-- The SAT propagation loop decodes a watch or literal index and a watch slot.
example (word : BitVec 32) : word / 2#32 = word >>> 1#32 := udiv_pow_two_32 word 1#32
example (word : BitVec 32) : word % 2#32 = word &&& 1#32 := umod_pow_two_32 word 1#32

-- Zero shift, highest in-range shift, first wrapped divisor, and largest count.
example (x : BitVec 32) : x / (1#32 <<< 0#32) = x := by
  rw [udiv_pow_two_32]
  rfl

example (x : BitVec 32) : x / (1#32 <<< 31#32) = x >>> 31#32 :=
  udiv_pow_two_32 x 31#32

example (x : BitVec 32) : x / (1#32 <<< 32#32) = 0#32 := by
  rw [udiv_pow_two_32, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq_zero (by decide)]

example (x : BitVec 32) : x / (1#32 <<< 4294967295#32) = 0#32 := by
  rw [udiv_pow_two_32, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq_zero (by decide)]

-- Concrete values pin the unsigned top-bit and division-by-zero semantics.
example : 4294967295#32 / (1#32 <<< 31#32) = 1#32 := by decide
example : 4294967295#32 / (1#32 <<< 32#32) = 0#32 := by decide
example : 4294967295#32 / 0#32 = 0#32 := by decide

-- A three-word row stride and the highest encodable 64-bit shift.
example (x : BitVec 32) : x * 3#32 = x + (x <<< 1) := mul_one_add_twoPow x 1
example (x : BitVec 64) : x * 0x8000000000000001#64 = x + (x <<< 63) := mul_one_add_twoPow x 63

run_cmd do
  for name in [``Oak.StrengthReduction.udiv_pow_two_32, ``Oak.StrengthReduction.umod_pow_two_32,
      ``Oak.StrengthReduction.mul_one_add_twoPow] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
