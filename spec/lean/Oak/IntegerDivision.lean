import Std.Tactic.BVDecide

/-!
# Oak.IntegerDivision — the remainder as a - (a / b) * b

The assembler-unit verifier (docs/spec/94-assembler.md §8, thirty-first
increment) models integer division by a divisor that is not a constant
power of two as an uninterpreted operation of its operands — `udiv`,
`sdiv` in `asm/floats_ops.go`, shared with the Oak side by the same
Ackermann abstraction the float operations use (`Oak.Uninterpreted`) —
and every remainder as `a - (a / b) * b`: the Oak `%`, the AArch64
lowering's `sdiv`/`udiv` followed by `msub`, and RISC-V's `rem`/`remu`,
which the RV64 executor spells out the same way. The theorems below are
the definitions those spellings rely on: for every divisor, the machine
remainder equals the dividend less the quotient times the divisor
(RISC-V unprivileged spec §7.2 defines `rem` so, `rem` by zero being the
dividend and `div` by zero -1: `a - (-1) * 0 = a`; Arm's `udiv`/`sdiv` by
zero yield 0 and `msub` then gives `a`, the same identity). Both lanes
trap on a zero divisor before the operation, so the applications the
verifier compares lie off `b = 0`, where the two lanes' quotients agree
with the abstraction's single function of the operands.
-/

namespace Oak.IntegerDivision

/-- The unsigned remainder is the dividend less the quotient times the
    divisor, at every divisor, zero included (`x % 0 = x`, `x / 0 = 0`
    in `BitVec`), at every width: through the natural numbers, where
    `q * b ≤ a` keeps the subtraction from wrapping. -/
theorem umod_eq_sub_udiv_mul {w : Nat} (a b : BitVec w) : a % b = a - a / b * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv]
  have hdiv : a.toNat / b.toNat * b.toNat + a.toNat % b.toNat = a.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod a.toNat b.toNat
  have ha := a.isLt
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  generalize a.toNat / b.toNat * b.toNat = q at *
  generalize a.toNat % b.toNat = r at *
  generalize a.toNat = n at *
  generalize 2 ^ w = p at *
  rw [Nat.mod_eq_of_lt (by omega : q < p)]
  rw [show p - q + n = (n - q) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The source checker computes the quotient by shifting and subtracts
the whole multiple to recover the remainder. The divisor is a nonzero
power of two representable at the checked width. -/
theorem unsignedPowerOfTwo {w k : Nat} (a : BitVec w) (hk : k < w) :
    a / BitVec.twoPow w k = a >>> k ∧
      a % BitVec.twoPow w k = a - ((a >>> k) <<< k) := by
  have quotient := BitVec.udiv_twoPow_eq_of_lt (x := a) hk
  exact ⟨quotient, by rw [umod_eq_sub_udiv_mul, quotient, BitVec.mul_twoPow_eq_shiftLeft]⟩

/-- The source checker divides the unsigned magnitudes, then restores
the quotient's sign and the dividend's sign for the remainder. Negation
at width w also covers the minimum signed word and a divisor of -1. -/
theorem signedPowerOfTwo {w k : Nat} (a b : BitVec w) (hk : k < w)
    (hd : (if b.msb then -b else b) = BitVec.twoPow w k) :
    let m := if a.msb then -a else a
    let q := m >>> k
    let r := m - (q <<< k)
    a.sdiv b = (if a.msb != b.msb then -q else q) ∧
      a.srem b = (if a.msb then -r else r) := by
  cases ha : a.msb <;> cases hb : b.msb <;>
    simp [ha, hb, BitVec.sdiv_eq, BitVec.srem_eq] at hd ⊢ <;>
    simpa only [hd] using unsignedPowerOfTwo (a := _) hk

/-- The source checker tests each shifted divisor against the remaining dividend. -/
def checkedByteDiv (x d : BitVec 8) : BitVec 8 × BitVec 8 :=
  [7, 6, 5, 4, 3, 2, 1, 0].foldl (fun (q, r) (k : Nat) =>
    let fits := d ≤ r >>> k
    (q ||| (if fits then (1 : BitVec 8) <<< k else 0),
     if fits then r - (d <<< k) else r)) (0, x)

/-- The theorem lowerers bring down the next dividend bit and subtract d
when the resulting partial remainder is large enough. -/
def loweredByteDiv (x d : BitVec 8) : BitVec 8 × BitVec 8 :=
  [7, 6, 5, 4, 3, 2, 1, 0].foldl (fun (q, r) (k : Nat) =>
    let prefixBits := (r <<< 1) ||| ((x >>> k) &&& 1)
    let fits := d ≤ prefixBits
    (q ||| (if fits then (1 : BitVec 8) <<< k else 0),
     if fits then prefixBits - d else prefixBits)) (0, 0)

/-- Oak traps before observing either output when the divisor is zero. -/
theorem unsignedByteDiv (x d : BitVec 8) (hd : d ≠ 0) :
    checkedByteDiv x d = (x / d, x % d) ∧ loweredByteDiv x d = (x / d, x % d) := by
  simp only [checkedByteDiv, loweredByteDiv, List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  bv_decide (config := { timeout := 120 })

/-- The signed remainder (RISC-V `rem`, the sign of the dividend) is the
    dividend less the truncated quotient times the divisor: decided at
    the byte width, where the bit-level decision is immediate; the
    identity is width-independent, as the definitions of `srem` and
    `sdiv` through the magnitudes show. -/
theorem srem_eq_sub_sdiv_mul_8 (a b : BitVec 8) : a.srem b = a - a.sdiv b * b := by
  bv_decide (config := { timeout := 120 })

end Oak.IntegerDivision
