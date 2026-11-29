import Oak.Stdlib.BitsLaws
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.BitsRealization — the C backend's builtin forms of `bits`

`docs/spec/74-bits.md` §3: the Oak body of every `bits` operation is its
definition. For 21 operations the C backend (`codegen/bits_realization.go`)
emits a compiler builtin beside that body and selects it where the target
has the instruction, so the instruction does not depend on the C optimizer
recognizing a shift-and-mask sequence:

```c
u32 oak_bits__leading_uzeros_uu8( u8 x ) {
#if defined(OAK_BITS_COUNT_ZEROS)
    return x == 0u ? 8u : (u32)__builtin_clz( (u32)x ) - 24u;
#else
    ...the Oak body...
#endif
}
```

`75-standard-library.md` §11 and §18 admit such a substitution only when it
is machine-checked to preserve the definition. This module is that check. It

1. states the builtins' documented contract (GCC, "Other Built-in Functions
   Provided by GCC" and "Built-in Functions to Perform Arithmetic with
   Overflow Checking"; Clang implements the same):
   * `__builtin_popcount(x)` / `ll`: the number of 1-bits in `x`;
   * `__builtin_clz(x)` / `ll`: the number of leading 0-bits in `x`,
     starting at the most significant bit; **undefined when `x` is 0**;
   * `__builtin_ctz(x)` / `ll`: the number of trailing 0-bits in `x`,
     starting at the least significant bit; **undefined when `x` is 0**;
   * `__builtin_add_overflow(a, b, &r)` / `sub`: the operation is performed
     in infinite precision, `r` receives the result wrapped to its type, and
     the builtin returns true exactly when the infinite-precision result
     does not fit that type;
   * `unsigned __int128` arithmetic is arithmetic modulo `2^128`;
2. transliterates each emitted C body over that contract, with `none` for
   an evaluation of a builtin where it is undefined;
3. proves each transliteration equal, for every operand, to the extracted
   Oak definition (`BitsExtracted.lean`, held to `stdlib/bits.oak` by the
   extraction drift test). Because the extracted definitions never return
   `none`, each equality also says the undefined case is never evaluated.

`unsigned int` is the 32-bit operand and `unsigned long long` the 64-bit one
(the emitted gate tests `__SIZEOF_INT__ == 4 && __SIZEOF_LONG_LONG__ == 8`).
A count is returned as `int`, is nonnegative and at most 64, and is cast to
`u32`, so the contract is stated with the count already in `UInt32`. A `u8`
or `u16` operand is cast to `u32` before it reaches a builtin, so no integer
promotion is left to the C compiler. `Bool` crosses the boundary as the two
values 0 and 1: `(uW)( carry != 0 )` is the word 0 or 1, and
`(Bool)( first | second )` is the disjunction of two builtin reports.

Scope: the helpers' text given the builtins' contract. The builtins
themselves, the C compiler, and the emission of the surrounding function
are assumed, as for `Oak.CheckedArithmeticRefinement`. The emitted text is
pinned to these transliterations by `codegen/bits_realization_test.go`.

The count theorems reduce to bit-vector goals discharged by `bv_decide` and
so rest on its native-evaluation axiom, like `BitsLaws`; the carry, borrow,
and product theorems use only Lean's standard axioms.
-/

set_option maxRecDepth 65536

namespace Oak.Stdlib.Bits.Realization

open Oak.Stdlib.Bits

/-! ## 1. The builtins' contract -/

/-- `__builtin_popcount`: the number of 1-bits. -/
def builtin_popcount (x : UInt32) : UInt32 := UInt32.ofBitVec (x.toBitVec.cpop.setWidth 32)

/-- `__builtin_popcountll`: the number of 1-bits. -/
def builtin_popcountll (x : UInt64) : UInt32 := UInt32.ofBitVec (x.toBitVec.cpop.setWidth 32)

/-- `__builtin_clz`: the number of leading 0-bits; undefined at 0. -/
def builtin_clz (x : UInt32) : Option UInt32 :=
  if x = 0 then none else some (UInt32.ofBitVec (x.toBitVec.clz.setWidth 32))

/-- `__builtin_clzll`: the number of leading 0-bits; undefined at 0. -/
def builtin_clzll (x : UInt64) : Option UInt32 :=
  if x = 0 then none else some (UInt32.ofBitVec (x.toBitVec.clz.setWidth 32))

/-- `__builtin_ctz`: the number of trailing 0-bits; undefined at 0. -/
def builtin_ctz (x : UInt32) : Option UInt32 :=
  if x = 0 then none else some (UInt32.ofBitVec (x.toBitVec.ctz.setWidth 32))

/-- `__builtin_ctzll`: the number of trailing 0-bits; undefined at 0. -/
def builtin_ctzll (x : UInt64) : Option UInt32 :=
  if x = 0 then none else some (UInt32.ofBitVec (x.toBitVec.ctz.setWidth 32))

/-- `__builtin_add_overflow` at `u32`: the wrapped sum and whether the exact
sum does not fit. -/
def builtin_add_overflow_u32 (a b : UInt32) : UInt32 × Bool :=
  (a + b, decide (2 ^ 32 ≤ a.toNat + b.toNat))

/-- `__builtin_add_overflow` at `u64`. -/
def builtin_add_overflow_u64 (a b : UInt64) : UInt64 × Bool :=
  (a + b, decide (2 ^ 64 ≤ a.toNat + b.toNat))

/-- `__builtin_sub_overflow` at `u32`: the wrapped difference and whether
the exact difference is negative. -/
def builtin_sub_overflow_u32 (a b : UInt32) : UInt32 × Bool :=
  (a - b, decide (a.toNat < b.toNat))

/-- `__builtin_sub_overflow` at `u64`. -/
def builtin_sub_overflow_u64 (a b : UInt64) : UInt64 × Bool :=
  (a - b, decide (a.toNat < b.toNat))

/-- `(uW)( flag != 0 )`. -/
def word32 (flag : Bool) : UInt32 := if flag then 1 else 0

/-- `(uW)( flag != 0 )`. -/
def word64 (flag : Bool) : UInt64 := if flag then 1 else 0

/-! ## 2. The emitted bodies -/

/-- `return (u32)__builtin_popcount( (u32)x );` -/
def count_ones_u8 (x : UInt8) : Option UInt32 := some (builtin_popcount x.toUInt32)

/-- `return (u32)__builtin_popcount( (u32)x );` -/
def count_ones_u16 (x : UInt16) : Option UInt32 := some (builtin_popcount x.toUInt32)

/-- `return (u32)__builtin_popcount( x );` -/
def count_ones_u32 (x : UInt32) : Option UInt32 := some (builtin_popcount x)

/-- `return (u32)__builtin_popcountll( x );` -/
def count_ones_u64 (x : UInt64) : Option UInt32 := some (builtin_popcountll x)

/-- `return x == 0u ? 8u : (u32)__builtin_clz( (u32)x ) - 24u;` -/
def leading_zeros_u8 (x : UInt8) : Option UInt32 :=
  if x = 0 then some 8 else (builtin_clz x.toUInt32).map (· - 24)

/-- `return x == 0u ? 16u : (u32)__builtin_clz( (u32)x ) - 16u;` -/
def leading_zeros_u16 (x : UInt16) : Option UInt32 :=
  if x = 0 then some 16 else (builtin_clz x.toUInt32).map (· - 16)

/-- `return x == 0u ? 32u : (u32)__builtin_clz( x );` -/
def leading_zeros_u32 (x : UInt32) : Option UInt32 :=
  if x = 0 then some 32 else builtin_clz x

/-- `return x == 0u ? 64u : (u32)__builtin_clzll( x );` -/
def leading_zeros_u64 (x : UInt64) : Option UInt32 :=
  if x = 0 then some 64 else builtin_clzll x

/-- `return (u32)__builtin_ctz( (u32)x | 0x100u );` -/
def trailing_zeros_u8 (x : UInt8) : Option UInt32 := builtin_ctz (x.toUInt32 ||| 0x100)

/-- `return (u32)__builtin_ctz( (u32)x | 0x10000u );` -/
def trailing_zeros_u16 (x : UInt16) : Option UInt32 := builtin_ctz (x.toUInt32 ||| 0x10000)

/-- `return x == 0u ? 32u : (u32)__builtin_ctz( x );` -/
def trailing_zeros_u32 (x : UInt32) : Option UInt32 :=
  if x = 0 then some 32 else builtin_ctz x

/-- `return x == 0u ? 64u : (u32)__builtin_ctzll( x );` -/
def trailing_zeros_u64 (x : UInt64) : Option UInt32 :=
  if x = 0 then some 64 else builtin_ctzll x

/-- `return x == 0u ? 0u : 32u - (u32)__builtin_clz( (u32)x );` -/
def bit_len_u8 (x : UInt8) : Option UInt32 :=
  if x = 0 then some 0 else (builtin_clz x.toUInt32).map (32 - ·)

/-- `return x == 0u ? 0u : 32u - (u32)__builtin_clz( (u32)x );` -/
def bit_len_u16 (x : UInt16) : Option UInt32 :=
  if x = 0 then some 0 else (builtin_clz x.toUInt32).map (32 - ·)

/-- `return x == 0u ? 0u : 32u - (u32)__builtin_clz( x );` -/
def bit_len_u32 (x : UInt32) : Option UInt32 :=
  if x = 0 then some 0 else (builtin_clz x).map (32 - ·)

/-- `return x == 0u ? 0u : 64u - (u32)__builtin_clzll( x );` -/
def bit_len_u64 (x : UInt64) : Option UInt32 :=
  if x = 0 then some 0 else (builtin_clzll x).map (64 - ·)

/-- ```c
u32 partial, result;
int first = __builtin_add_overflow( a, b, &partial );
int second = __builtin_add_overflow( partial, (u32)( carry != 0 ), &result );
return ((SumU32){ .sum = result, .carry = (Bool)( first | second ) });
``` -/
def add_carry_u32 (a b : UInt32) (carry : Bool) : SumU32 :=
  let first := builtin_add_overflow_u32 a b
  let second := builtin_add_overflow_u32 first.1 (word32 carry)
  { sum := second.1, carry := first.2 || second.2 }

/-- ```c
u64 partial, result;
int first = __builtin_add_overflow( a, b, &partial );
int second = __builtin_add_overflow( partial, (u64)( carry != 0 ), &result );
return ((SumU64){ .sum = result, .carry = (Bool)( first | second ) });
``` -/
def add_carry_u64 (a b : UInt64) (carry : Bool) : SumU64 :=
  let first := builtin_add_overflow_u64 a b
  let second := builtin_add_overflow_u64 first.1 (word64 carry)
  { sum := second.1, carry := first.2 || second.2 }

/-- ```c
u32 partial, result;
int first = __builtin_sub_overflow( a, b, &partial );
int second = __builtin_sub_overflow( partial, (u32)( borrow != 0 ), &result );
return ((DifferenceU32){ .difference = result, .borrow = (Bool)( first | second ) });
``` -/
def sub_borrow_u32 (a b : UInt32) (borrow : Bool) : DifferenceU32 :=
  let first := builtin_sub_overflow_u32 a b
  let second := builtin_sub_overflow_u32 first.1 (word32 borrow)
  { difference := second.1, borrow := first.2 || second.2 }

/-- ```c
u64 partial, result;
int first = __builtin_sub_overflow( a, b, &partial );
int second = __builtin_sub_overflow( partial, (u64)( borrow != 0 ), &result );
return ((DifferenceU64){ .difference = result, .borrow = (Bool)( first | second ) });
``` -/
def sub_borrow_u64 (a b : UInt64) (borrow : Bool) : DifferenceU64 :=
  let first := builtin_sub_overflow_u64 a b
  let second := builtin_sub_overflow_u64 first.1 (word64 borrow)
  { difference := second.1, borrow := first.2 || second.2 }

/-- ```c
unsigned __int128 product = (unsigned __int128)a * (unsigned __int128)b;
return ((ProductU64){ .high = (u64)( product >> 64 ), .low = (u64)product });
```
The product is taken modulo `2^128`; each conversion to `u64` is modulo
`2^64`. -/
def mul_wide_u64 (a b : UInt64) : ProductU64 :=
  let product : Nat := (a.toNat * b.toNat) % 2 ^ 128
  { high := UInt64.ofNat (product / 2 ^ 64), low := UInt64.ofNat product }

/-! ## 3. Each emitted body is the Oak definition -/

/-- Unfold the transliterations and the builtins' contract. -/
local macro "realization_unfold" : tactic => `(tactic| simp only [
  count_ones_u8, count_ones_u16, count_ones_u32, count_ones_u64,
  leading_zeros_u8, leading_zeros_u16, leading_zeros_u32, leading_zeros_u64,
  trailing_zeros_u8, trailing_zeros_u16, trailing_zeros_u32, trailing_zeros_u64,
  bit_len_u8, bit_len_u16, bit_len_u32, bit_len_u64,
  builtin_popcount, builtin_popcountll, builtin_clz, builtin_clzll, builtin_ctz, builtin_ctzll])

theorem count_ones_u8_eq (x : UInt8) (fuel : Nat) :
    count_ones_u8 x = Bits.count_ones_u8 x fuel := by
  rw [Bits.count_ones_u8_spec]
  realization_unfold
  congr 1
  bv_decide (config := { timeout := 120 })

theorem count_ones_u16_eq (x : UInt16) (fuel : Nat) :
    count_ones_u16 x = Bits.count_ones_u16 x fuel := by
  rw [Bits.count_ones_u16_spec]
  realization_unfold
  congr 1
  bv_decide (config := { timeout := 120 })

theorem count_ones_u32_eq (x : UInt32) (fuel : Nat) :
    count_ones_u32 x = Bits.count_ones_u32 x fuel := by
  rw [Bits.count_ones_u32_spec]
  realization_unfold

theorem count_ones_u64_eq (x : UInt64) (fuel : Nat) :
    count_ones_u64 x = Bits.count_ones_u64 x fuel := by
  rw [Bits.count_ones_u64_spec]
  realization_unfold

/-! The zero counts. In each proof the `x = 0` branch never reaches the
builtin, and in the other branch the builtin's operand is shown nonzero
before its contract is used. -/

theorem leading_zeros_u8_eq (x : UInt8) (fuel : Nat) :
    leading_zeros_u8 x = Bits.leading_zeros_u8 x fuel := by
  rw [Bits.leading_zeros_u8_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · have hw : x.toUInt32 ≠ 0 := by bv_decide (config := { timeout := 120 })
    simp only [hx, hw, if_false, Option.map_some, Option.some.injEq]
    bv_decide (config := { timeout := 120 })

theorem leading_zeros_u16_eq (x : UInt16) (fuel : Nat) :
    leading_zeros_u16 x = Bits.leading_zeros_u16 x fuel := by
  rw [Bits.leading_zeros_u16_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · have hw : x.toUInt32 ≠ 0 := by bv_decide (config := { timeout := 120 })
    simp only [hx, hw, if_false, Option.map_some, Option.some.injEq]
    bv_decide (config := { timeout := 120 })

theorem leading_zeros_u32_eq (x : UInt32) (fuel : Nat) :
    leading_zeros_u32 x = Bits.leading_zeros_u32 x fuel := by
  rw [Bits.leading_zeros_u32_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · simp only [hx, if_false]

theorem leading_zeros_u64_eq (x : UInt64) (fuel : Nat) :
    leading_zeros_u64 x = Bits.leading_zeros_u64 x fuel := by
  rw [Bits.leading_zeros_u64_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · simp only [hx, if_false]

/-- The sentinel bit makes the builtin's operand nonzero for every `x`. -/
theorem trailing_zeros_u8_eq (x : UInt8) (fuel : Nat) :
    trailing_zeros_u8 x = Bits.trailing_zeros_u8 x fuel := by
  rw [Bits.trailing_zeros_u8_spec]
  realization_unfold
  have hw : x.toUInt32 ||| 0x100 ≠ 0 := by bv_decide (config := { timeout := 120 })
  simp only [hw, if_false, Option.some.injEq]
  bv_decide (config := { timeout := 120 })

theorem trailing_zeros_u16_eq (x : UInt16) (fuel : Nat) :
    trailing_zeros_u16 x = Bits.trailing_zeros_u16 x fuel := by
  rw [Bits.trailing_zeros_u16_spec]
  realization_unfold
  have hw : x.toUInt32 ||| 0x10000 ≠ 0 := by bv_decide (config := { timeout := 120 })
  simp only [hw, if_false, Option.some.injEq]
  bv_decide (config := { timeout := 120 })

theorem trailing_zeros_u32_eq (x : UInt32) (fuel : Nat) :
    trailing_zeros_u32 x = Bits.trailing_zeros_u32 x fuel := by
  rw [Bits.trailing_zeros_u32_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · simp only [hx, if_false]

theorem trailing_zeros_u64_eq (x : UInt64) (fuel : Nat) :
    trailing_zeros_u64 x = Bits.trailing_zeros_u64 x fuel := by
  rw [Bits.trailing_zeros_u64_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · simp only [hx, if_false]

theorem bit_len_u8_eq (x : UInt8) (fuel : Nat) :
    bit_len_u8 x = Bits.bit_len_u8 x fuel := by
  rw [Bits.bit_len_u8_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · have hw : x.toUInt32 ≠ 0 := by bv_decide (config := { timeout := 120 })
    simp only [hx, hw, if_false, Option.map_some, Option.some.injEq]
    bv_decide (config := { timeout := 120 })

theorem bit_len_u16_eq (x : UInt16) (fuel : Nat) :
    bit_len_u16 x = Bits.bit_len_u16 x fuel := by
  rw [Bits.bit_len_u16_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · have hw : x.toUInt32 ≠ 0 := by bv_decide (config := { timeout := 120 })
    simp only [hx, hw, if_false, Option.map_some, Option.some.injEq]
    bv_decide (config := { timeout := 120 })

theorem bit_len_u32_eq (x : UInt32) (fuel : Nat) :
    bit_len_u32 x = Bits.bit_len_u32 x fuel := by
  rw [Bits.bit_len_u32_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · simp only [hx, if_false, Option.map_some]

theorem bit_len_u64_eq (x : UInt64) (fuel : Nat) :
    bit_len_u64 x = Bits.bit_len_u64 x fuel := by
  rw [Bits.bit_len_u64_spec]
  realization_unfold
  by_cases hx : x = 0
  · subst hx; rfl
  · simp only [hx, if_false, Option.map_some]

/-! The carry and borrow chains. Both sides compute the same wrapped word;
the outgoing bit is compared over `Nat`, where the builtin's report ("the
exact result does not fit") and the Oak body's comparison of wrapped words
are the same condition. -/

theorem add_carry_u32_eq (a b : UInt32) (carry : Bool) (fuel : Nat) :
    some (add_carry_u32 a b carry) = Bits.add_carry_u32 a b carry fuel := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases carry <;>
    simp [add_carry_u32, Bits.add_carry_u32, builtin_add_overflow_u32, word32,
      UInt32.toNat_add, UInt32.lt_iff_toNat_lt]
  all_goals (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)

theorem add_carry_u64_eq (a b : UInt64) (carry : Bool) (fuel : Nat) :
    some (add_carry_u64 a b carry) = Bits.add_carry_u64 a b carry fuel := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases carry <;>
    simp [add_carry_u64, Bits.add_carry_u64, builtin_add_overflow_u64, word64,
      UInt64.toNat_add, UInt64.lt_iff_toNat_lt]
  all_goals (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)

theorem sub_borrow_u32_eq (a b : UInt32) (borrow : Bool) (fuel : Nat) :
    some (sub_borrow_u32 a b borrow) = Bits.sub_borrow_u32 a b borrow fuel := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases borrow <;>
    simp [sub_borrow_u32, Bits.sub_borrow_u32, builtin_sub_overflow_u32, word32,
      UInt32.toNat_sub, UInt32.lt_iff_toNat_lt] <;>
    omega

theorem sub_borrow_u64_eq (a b : UInt64) (borrow : Bool) (fuel : Nat) :
    some (sub_borrow_u64 a b borrow) = Bits.sub_borrow_u64 a b borrow fuel := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases borrow <;>
    simp [sub_borrow_u64, Bits.sub_borrow_u64, builtin_sub_overflow_u64, word64,
      UInt64.toNat_sub, UInt64.lt_iff_toNat_lt] <;>
    omega

/-- The double-width product. `BitsLaws.mul_wide_u64_exact` says the Oak
body's two words denote `a * b`; two words below `2^64` that denote the same
number are the quotient and remainder by `2^64`, which is what the 128-bit
product's two halves are. -/
theorem mul_wide_u64_eq (a b : UInt64) (fuel : Nat) :
    some (mul_wide_u64 a b) = Bits.mul_wide_u64 a b fuel := by
  obtain ⟨r, hr, hexact⟩ := Bits.mul_wide_u64_exact a b fuel
  rw [hr]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hhigh := r.high.toNat_lt
  have hlow := r.low.toNat_lt
  have hp : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by decide
  obtain ⟨high, low⟩ := r
  simp only [mul_wide_u64, Option.some.injEq, ProductU64.mk.injEq]
  simp only at hexact hhigh hlow
  rw [Nat.mod_eq_of_lt hp]
  generalize a.toNat * b.toNat = p at hexact hp
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat']
    omega
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat']
    omega

end Oak.Stdlib.Bits.Realization
