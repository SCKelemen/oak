import Oak.Stdlib.CmpExtracted
import Oak.FloatBits
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.CmpLaws — the order laws of the extracted `cmp` package

`CmpExtracted.lean` is generated from `stdlib/cmp.oak`; the integer templates
are extracted at `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, and `i64`.
Every theorem here is universally quantified over the machine values and over
the fuel argument, so each also states totality: the operation answers `some`
for every input and every fuel, including zero.

The laws are about the extracted value semantics. The extractor and compiler
correspondence described by `docs/spec/95-extraction.md` remains trusted;
these are not implementation-refinement proofs.

The float total order is proved over bit patterns (`total_bits_u32`,
`total_bits_u64`) and lifted to `Float32`/`Float` through `toBits`, which is
how the extraction renders `u32_bits_f32`/`u64_bits_f64`. Lean's `Float`
comparison is opaque, so nothing is proved here about `partial_f32` and
`partial_f64`, and the refinement of IEEE `<` is proved against the
bit-level model `Oak.FloatBits` for binary32 only.
-/

namespace Oak.Stdlib.Cmp

/-! ## The Ordering algebra -/

theorem reverse_involutive (o : Ordering) (fuel : Nat) :
    (reverse o fuel).bind (fun r => reverse r fuel) = some o := by
  cases o <;> rfl

theorem reverse_equal_iff (o : Ordering) (fuel : Nat) :
    reverse o fuel = some .Equal ↔ o = .Equal := by
  cases o <;> simp [reverse]

/-- `then` is associative. -/
theorem then_associative (a b c : Ordering) (fuel : Nat) :
    (then_ a b fuel).bind (fun ab => then_ ab c fuel) =
      (then_ b c fuel).bind (fun bc => then_ a bc fuel) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `Equal` is the left identity of `then`. -/
theorem then_equal_left (o : Ordering) (fuel : Nat) : then_ .Equal o fuel = some o := rfl

/-- `Equal` is the right identity of `then`. -/
theorem then_equal_right (o : Ordering) (fuel : Nat) : then_ o .Equal fuel = some o := by
  cases o <;> rfl

/-- A decided first key ignores the second: `Less` and `Greater` absorb. -/
theorem then_less_left (o : Ordering) (fuel : Nat) : then_ .Less o fuel = some .Less := rfl
theorem then_greater_left (o : Ordering) (fuel : Nat) : then_ .Greater o fuel = some .Greater := rfl

/-- Reversing a lexicographic comparison reverses each key. -/
theorem reverse_then (a b : Ordering) (fuel : Nat) :
    (then_ a b fuel).bind (fun ab => reverse ab fuel) =
      (reverse a fuel).bind (fun ra => (reverse b fuel).bind (fun rb => then_ ra rb fuel)) := by
  cases a <;> cases b <;> rfl

/-- `sign` is -1, 0, 1 and distinguishes the three outcomes. -/
theorem sign_less (fuel : Nat) : sign .Less fuel = some (-1) := rfl
theorem sign_equal (fuel : Nat) : sign .Equal fuel = some 0 := rfl
theorem sign_greater (fuel : Nat) : sign .Greater fuel = some 1 := rfl

theorem sign_injective (a b : Ordering) (fuel : Nat) (h : sign a fuel = sign b fuel) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [sign] at h)

theorem sign_reverse (o : Ordering) (fuel : Nat) :
    (reverse o fuel).bind (fun r => sign r fuel) = (sign o fuel).map (fun s => 0 - s) := by
  cases o <;> rfl

/-- The predicates partition the outcomes and relate as their names say. -/
theorem predicates_exclusive (o : Ordering) (fuel : Nat) :
    (is_less o fuel = some true ∧ is_equal o fuel = some false ∧ is_greater o fuel = some false) ∨
    (is_less o fuel = some false ∧ is_equal o fuel = some true ∧ is_greater o fuel = some false) ∨
    (is_less o fuel = some false ∧ is_equal o fuel = some false ∧ is_greater o fuel = some true) := by
  cases o <;> simp [is_less, is_equal, is_greater]

theorem is_less_or_equal_eq (o : Ordering) (fuel : Nat) :
    is_less_or_equal o fuel = (is_greater o fuel).map (!·) := by
  cases o <;> rfl

theorem is_greater_or_equal_eq (o : Ordering) (fuel : Nat) :
    is_greater_or_equal o fuel = (is_less o fuel).map (!·) := by
  cases o <;> rfl

theorem is_not_equal_eq (o : Ordering) (fuel : Nat) :
    is_not_equal o fuel = (is_equal o fuel).map (!·) := by
  cases o <;> rfl

theorem is_less_reverse (o : Ordering) (fuel : Nat) :
    (reverse o fuel).bind (fun r => is_less r fuel) = is_greater o fuel := by
  cases o <;> rfl

/-! ## Machine integers

One command states the laws of one instantiation; it is applied to the eight
extracted integer types below. Each proof unfolds the extracted definitions
to closed conditionals over the machine comparison and decides the result
over the bit vectors. -/

open Lean in
macro "integer_order_laws " t:ident ty:ident : command => do
  let suffix := t.getId.toString
  let op (name : String) : Ident := mkIdent (Name.mkSimple s!"{name}_{suffix}")
  let law (name : String) : Ident := mkIdent (Name.mkSimple s!"{name}_{suffix}")
  let compare := op "compare"
  let minimum := op "min"
  let maximum := op "max"
  let clamp := op "clamp"
  let decide ← `(tactic| (simp only [$compare:ident, $minimum:ident, $maximum:ident, $clamp:ident,
      reverse, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind,
      Option.some.injEq, ne_eq] at * <;> bv_decide (config := { timeout := 120 })))
  `(
    /-- The closed form: total for every operand and every fuel. -/
    theorem $(law "compare_spec") (a b : $ty) (fuel : Nat) :
        $compare a b fuel = some (if a < b then .Less else if a = b then .Equal else .Greater) := by
      simp [$compare:ident]

    /-- Reflexivity. -/
    theorem $(law "compare_reflexive") (a : $ty) (fuel : Nat) :
        $compare a a fuel = some .Equal := by
      simp [$compare:ident]

    /-- `Equal` is exactly machine equality. -/
    theorem $(law "compare_equal_iff") (a b : $ty) (fuel : Nat) :
        $compare a b fuel = some .Equal ↔ a = b := by
      $decide:tactic

    /-- `Less` is exactly the machine `<`. -/
    theorem $(law "compare_less_iff") (a b : $ty) (fuel : Nat) :
        $compare a b fuel = some .Less ↔ a < b := by
      $decide:tactic

    /-- `Greater` is exactly the converse of the machine `<`. -/
    theorem $(law "compare_greater_iff") (a b : $ty) (fuel : Nat) :
        $compare a b fuel = some .Greater ↔ b < a := by
      $decide:tactic

    /-- Swapping the operands reverses the outcome. -/
    theorem $(law "compare_converse") (a b : $ty) (fuel : Nat) :
        $compare a b fuel = ($compare b a fuel).bind (fun o => reverse o fuel) := by
      $decide:tactic

    /-- Antisymmetry of the non-strict order. -/
    theorem $(law "compare_antisymmetric") (a b : $ty) (fuel : Nat)
        (hab : $compare a b fuel ≠ some .Greater) (hba : $compare b a fuel ≠ some .Greater) :
        a = b := by
      $decide:tactic

    /-- Transitivity of the non-strict order. -/
    theorem $(law "compare_transitive") (a b c : $ty) (fuel : Nat)
        (hab : $compare a b fuel ≠ some .Greater) (hbc : $compare b c fuel ≠ some .Greater) :
        $compare a c fuel ≠ some .Greater := by
      $decide:tactic

    /-- Transitivity of the strict order. -/
    theorem $(law "compare_less_transitive") (a b c : $ty) (fuel : Nat)
        (hab : $compare a b fuel = some .Less) (hbc : $compare b c fuel = some .Less) :
        $compare a c fuel = some .Less := by
      $decide:tactic

    /-- Totality: any two values are comparable in one direction. -/
    theorem $(law "compare_total") (a b : $ty) (fuel : Nat) :
        $compare a b fuel ≠ some .Greater ∨ $compare b a fuel ≠ some .Greater := by
      $decide:tactic

    theorem $(law "min_spec") (a b : $ty) (fuel : Nat) :
        $minimum a b fuel = some (if b < a then b else a) := by
      simp [$minimum:ident]

    theorem $(law "max_spec") (a b : $ty) (fuel : Nat) :
        $maximum a b fuel = some (if a < b then b else a) := by
      simp [$maximum:ident]

    theorem $(law "min_commutative") (a b : $ty) (fuel : Nat) :
        $minimum a b fuel = $minimum b a fuel := by
      $decide:tactic

    theorem $(law "max_commutative") (a b : $ty) (fuel : Nat) :
        $maximum a b fuel = $maximum b a fuel := by
      $decide:tactic

    theorem $(law "min_idempotent") (a : $ty) (fuel : Nat) :
        $minimum a a fuel = some a := by
      simp [$minimum:ident]

    theorem $(law "max_idempotent") (a : $ty) (fuel : Nat) :
        $maximum a a fuel = some a := by
      simp [$maximum:ident]

    theorem $(law "min_associative") (a b c : $ty) (fuel : Nat) :
        ($minimum a b fuel).bind (fun ab => $minimum ab c fuel) =
          ($minimum b c fuel).bind (fun bc => $minimum a bc fuel) := by
      $decide:tactic

    theorem $(law "max_associative") (a b c : $ty) (fuel : Nat) :
        ($maximum a b fuel).bind (fun ab => $maximum ab c fuel) =
          ($maximum b c fuel).bind (fun bc => $maximum a bc fuel) := by
      $decide:tactic

    /-- The minimum is an operand at or below both operands. -/
    theorem $(law "min_lower_bound") (a b m : $ty) (fuel : Nat)
        (h : $minimum a b fuel = some m) : (m = a ∨ m = b) ∧ m ≤ a ∧ m ≤ b := by
      $decide:tactic

    /-- The maximum is an operand at or above both operands. -/
    theorem $(law "max_upper_bound") (a b m : $ty) (fuel : Nat)
        (h : $maximum a b fuel = some m) : (m = a ∨ m = b) ∧ a ≤ m ∧ b ≤ m := by
      $decide:tactic

    theorem $(law "min_le_max") (a b lo hi : $ty) (fuel : Nat)
        (hlo : $minimum a b fuel = some lo) (hhi : $maximum a b fuel = some hi) : lo ≤ hi := by
      $decide:tactic

    /-- Absorption: the lattice laws connecting the two operations. -/
    theorem $(law "max_absorbs_min") (a b : $ty) (fuel : Nat) :
        ($minimum a b fuel).bind (fun m => $maximum a m fuel) = some a := by
      $decide:tactic

    theorem $(law "min_absorbs_max") (a b : $ty) (fuel : Nat) :
        ($maximum a b fuel).bind (fun m => $minimum a m fuel) = some a := by
      $decide:tactic

    /-- `min` and `max` select by `compare`. -/
    theorem $(law "min_of_compare") (a b : $ty) (fuel : Nat) :
        $minimum a b fuel = some (if $compare a b fuel = some .Greater then b else a) := by
      simp only [$(law "min_spec"):ident, $(law "compare_greater_iff"):ident]

    theorem $(law "max_of_compare") (a b : $ty) (fuel : Nat) :
        $maximum a b fuel = some (if $compare a b fuel = some .Less then b else a) := by
      simp only [$(law "max_spec"):ident, $(law "compare_less_iff"):ident]

    /-- `clamp` is the minimum of the maximum, for every argument. -/
    theorem $(law "clamp_eq_min_max") (x low high : $ty) (fuel : Nat) :
        $clamp x low high fuel = ($maximum x low fuel).bind (fun r => $minimum r high fuel) := by
      $decide:tactic

    /-- With ordered bounds the result lies between them. -/
    theorem $(law "clamp_in_range") (x low high r : $ty) (fuel : Nat) (hbounds : low ≤ high)
        (h : $clamp x low high fuel = some r) : low ≤ r ∧ r ≤ high := by
      $decide:tactic

    /-- A value already in range is returned unchanged. -/
    theorem $(law "clamp_fixes_range") (x low high : $ty) (fuel : Nat)
        (hlow : low ≤ x) (hhigh : x ≤ high) : $clamp x low high fuel = some x := by
      $decide:tactic

    theorem $(law "clamp_idempotent") (x low high : $ty) (fuel : Nat) :
        ($clamp x low high fuel).bind (fun r => $clamp r low high fuel) =
          $clamp x low high fuel := by
      $decide:tactic

    /-- Inverted bounds are not a trap: the result is the upper bound. -/
    theorem $(law "clamp_inverted_bounds") (x low high : $ty) (fuel : Nat) (hbounds : high < low) :
        $clamp x low high fuel = some high := by
      $decide:tactic
  )

integer_order_laws u8 UInt8
integer_order_laws u16 UInt16
integer_order_laws u32 UInt32
integer_order_laws u64 UInt64
integer_order_laws i8 Int8
integer_order_laws i16 Int16
integer_order_laws i32 Int32
integer_order_laws i64 Int64

/-! ## The float total order over bit patterns -/

/-- Unfold the total-order definitions to closed conditionals over the keys. -/
macro "total_unfold" : tactic =>
  `(tactic| simp only [total_bits_u32, total_bits_u64, total_key_bits_u32, total_key_bits_u64,
      compare_i32, compare_i64, reverse, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.bind, Option.some.injEq, ne_eq] at *)

/-- The key is injective: distinct patterns have distinct keys. -/
theorem total_key_bits_u32_injective (a b : UInt32) (fuel : Nat)
    (h : total_key_bits_u32 a fuel = total_key_bits_u32 b fuel) : a = b := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_key_bits_u64_injective (a b : UInt64) (fuel : Nat)
    (h : total_key_bits_u64 a fuel = total_key_bits_u64 b fuel) : a = b := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-- The total order is the signed integer order of the keys. -/
theorem total_bits_u32_eq_compare_keys (a b : UInt32) (fuel : Nat) :
    total_bits_u32 a b fuel =
      (total_key_bits_u32 a fuel).bind (fun ka =>
        (total_key_bits_u32 b fuel).bind (fun kb => compare_i32 ka kb fuel)) := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_eq_compare_keys (a b : UInt64) (fuel : Nat) :
    total_bits_u64 a b fuel =
      (total_key_bits_u64 a fuel).bind (fun ka =>
        (total_key_bits_u64 b fuel).bind (fun kb => compare_i64 ka kb fuel)) := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u32_reflexive (a : UInt32) (fuel : Nat) :
    total_bits_u32 a a fuel = some .Equal := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_reflexive (a : UInt64) (fuel : Nat) :
    total_bits_u64 a a fuel = some .Equal := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-- Consistency with equality: `Equal` exactly for identical patterns, so a
NaN is never `Equal` to a different value and the zeros are distinct. -/
theorem total_bits_u32_equal_iff (a b : UInt32) (fuel : Nat) :
    total_bits_u32 a b fuel = some .Equal ↔ a = b := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_equal_iff (a b : UInt64) (fuel : Nat) :
    total_bits_u64 a b fuel = some .Equal ↔ a = b := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u32_converse (a b : UInt32) (fuel : Nat) :
    total_bits_u32 a b fuel = (total_bits_u32 b a fuel).bind (fun o => reverse o fuel) := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_converse (a b : UInt64) (fuel : Nat) :
    total_bits_u64 a b fuel = (total_bits_u64 b a fuel).bind (fun o => reverse o fuel) := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u32_antisymmetric (a b : UInt32) (fuel : Nat)
    (hab : total_bits_u32 a b fuel ≠ some .Greater) (hba : total_bits_u32 b a fuel ≠ some .Greater) :
    a = b := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_antisymmetric (a b : UInt64) (fuel : Nat)
    (hab : total_bits_u64 a b fuel ≠ some .Greater) (hba : total_bits_u64 b a fuel ≠ some .Greater) :
    a = b := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u32_transitive (a b c : UInt32) (fuel : Nat)
    (hab : total_bits_u32 a b fuel ≠ some .Greater) (hbc : total_bits_u32 b c fuel ≠ some .Greater) :
    total_bits_u32 a c fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_transitive (a b c : UInt64) (fuel : Nat)
    (hab : total_bits_u64 a b fuel ≠ some .Greater) (hbc : total_bits_u64 b c fuel ≠ some .Greater) :
    total_bits_u64 a c fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u32_less_transitive (a b c : UInt32) (fuel : Nat)
    (hab : total_bits_u32 a b fuel = some .Less) (hbc : total_bits_u32 b c fuel = some .Less) :
    total_bits_u32 a c fuel = some .Less := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_less_transitive (a b c : UInt64) (fuel : Nat)
    (hab : total_bits_u64 a b fuel = some .Less) (hbc : total_bits_u64 b c fuel = some .Less) :
    total_bits_u64 a c fuel = some .Less := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u32_total (a b : UInt32) (fuel : Nat) :
    total_bits_u32 a b fuel ≠ some .Greater ∨ total_bits_u32 b a fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_total (a b : UInt64) (fuel : Nat) :
    total_bits_u64 a b fuel ≠ some .Greater ∨ total_bits_u64 b a fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-- Negative zero orders strictly below positive zero. -/
theorem total_bits_u32_zeros (fuel : Nat) :
    total_bits_u32 0x80000000 0 fuel = some .Less := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_zeros (fuel : Nat) :
    total_bits_u64 0x8000000000000000 0 fuel = some .Less := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-- The extremes: the negative NaN with every payload bit set is the least
pattern and the positive one is the greatest. -/
theorem total_bits_u32_least (a : UInt32) (fuel : Nat) :
    total_bits_u32 0xFFFFFFFF a fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u32_greatest (a : UInt32) (fuel : Nat) :
    total_bits_u32 a 0x7FFFFFFF fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_least (a : UInt64) (fuel : Nat) :
    total_bits_u64 0xFFFFFFFFFFFFFFFF a fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

theorem total_bits_u64_greatest (a : UInt64) (fuel : Nat) :
    total_bits_u64 a 0x7FFFFFFFFFFFFFFF fuel ≠ some .Greater := by
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-! ### Agreement with the bit-level IEEE model (binary32)

`Oak.FloatBits` defines `totalOrder`, IEEE `<` (`flt`), IEEE `==` (`feq`),
and `isNaN` over `BitVec 32`: the circuits the theorem decider uses. -/

/-- `total_bits_u32` is not `Greater` exactly when IEEE 754 `totalOrder` holds. -/
theorem total_bits_u32_agrees_with_totalOrder (a b : UInt32) (fuel : Nat) :
    total_bits_u32 a b fuel ≠ some .Greater ↔
      Oak.FloatBits.totalOrder a.toBitVec b.toBitVec = true := by
  simp only [Oak.FloatBits.totalOrder, Oak.FloatBits.totalKey, Oak.FloatBits.sign,
    Oak.FloatBits.magMask]
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-- The total order refines IEEE `<`: whatever `<` orders, it orders the same way. -/
theorem total_bits_u32_refines_less (a b : UInt32) (fuel : Nat)
    (h : Oak.FloatBits.flt a.toBitVec b.toBitVec = true) :
    total_bits_u32 a b fuel = some .Less := by
  simp only [Oak.FloatBits.flt, Oak.FloatBits.isNaN, Oak.FloatBits.bothZero, Oak.FloatBits.sign,
    Oak.FloatBits.magMask, Oak.FloatBits.expMask, Oak.FloatBits.manMask] at h
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-- Where IEEE `==` holds, the total order separates only the two zeros. -/
theorem total_bits_u32_equal_or_zeros (a b : UInt32) (fuel : Nat)
    (h : Oak.FloatBits.feq a.toBitVec b.toBitVec = true) :
    total_bits_u32 a b fuel = some .Equal ∨
      Oak.FloatBits.bothZero a.toBitVec b.toBitVec = true := by
  simp only [Oak.FloatBits.feq, Oak.FloatBits.isNaN, Oak.FloatBits.bothZero,
    Oak.FloatBits.magMask, Oak.FloatBits.expMask, Oak.FloatBits.manMask] at *
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-- A NaN is never `Equal` to a non-NaN value. -/
theorem total_bits_u32_nan_not_equal (a b : UInt32) (fuel : Nat)
    (ha : Oak.FloatBits.isNaN a.toBitVec = true) (hb : Oak.FloatBits.isNaN b.toBitVec = false) :
    total_bits_u32 a b fuel ≠ some .Equal := by
  simp only [Oak.FloatBits.isNaN, Oak.FloatBits.expMask, Oak.FloatBits.manMask] at ha hb
  total_unfold <;> bv_decide (config := { timeout := 120 })

/-! ### The float entry points

`total_f32` and `total_f64` are the pattern order at `toBits`, so every law
above holds of the floats with pattern equality in place of `=`. -/

theorem total_f32_eq_bits (a b : Float32) (fuel : Nat) :
    total_f32 a b fuel = total_bits_u32 a.toBits b.toBits fuel := by
  simp [total_f32]

theorem total_f64_eq_bits (a b : Float) (fuel : Nat) :
    total_f64 a b fuel = total_bits_u64 a.toBits b.toBits fuel := by
  simp [total_f64]

theorem total_key_f32_eq_bits (x : Float32) (fuel : Nat) :
    total_key_f32 x fuel = total_key_bits_u32 x.toBits fuel := by
  simp [total_key_f32]

theorem total_key_f64_eq_bits (x : Float) (fuel : Nat) :
    total_key_f64 x fuel = total_key_bits_u64 x.toBits fuel := by
  simp [total_key_f64]

theorem total_f32_reflexive (a : Float32) (fuel : Nat) : total_f32 a a fuel = some .Equal := by
  rw [total_f32_eq_bits]; exact total_bits_u32_reflexive _ _

theorem total_f64_reflexive (a : Float) (fuel : Nat) : total_f64 a a fuel = some .Equal := by
  rw [total_f64_eq_bits]; exact total_bits_u64_reflexive _ _

theorem total_f32_equal_iff (a b : Float32) (fuel : Nat) :
    total_f32 a b fuel = some .Equal ↔ a.toBits = b.toBits := by
  rw [total_f32_eq_bits]; exact total_bits_u32_equal_iff _ _ _

theorem total_f64_equal_iff (a b : Float) (fuel : Nat) :
    total_f64 a b fuel = some .Equal ↔ a.toBits = b.toBits := by
  rw [total_f64_eq_bits]; exact total_bits_u64_equal_iff _ _ _

theorem total_f32_converse (a b : Float32) (fuel : Nat) :
    total_f32 a b fuel = (total_f32 b a fuel).bind (fun o => reverse o fuel) := by
  rw [total_f32_eq_bits, total_f32_eq_bits]; exact total_bits_u32_converse _ _ _

theorem total_f64_converse (a b : Float) (fuel : Nat) :
    total_f64 a b fuel = (total_f64 b a fuel).bind (fun o => reverse o fuel) := by
  rw [total_f64_eq_bits, total_f64_eq_bits]; exact total_bits_u64_converse _ _ _

theorem total_f32_transitive (a b c : Float32) (fuel : Nat)
    (hab : total_f32 a b fuel ≠ some .Greater) (hbc : total_f32 b c fuel ≠ some .Greater) :
    total_f32 a c fuel ≠ some .Greater := by
  rw [total_f32_eq_bits] at *; exact total_bits_u32_transitive _ _ _ _ hab hbc

theorem total_f64_transitive (a b c : Float) (fuel : Nat)
    (hab : total_f64 a b fuel ≠ some .Greater) (hbc : total_f64 b c fuel ≠ some .Greater) :
    total_f64 a c fuel ≠ some .Greater := by
  rw [total_f64_eq_bits] at *; exact total_bits_u64_transitive _ _ _ _ hab hbc

theorem total_f32_total (a b : Float32) (fuel : Nat) :
    total_f32 a b fuel ≠ some .Greater ∨ total_f32 b a fuel ≠ some .Greater := by
  rw [total_f32_eq_bits, total_f32_eq_bits]; exact total_bits_u32_total _ _ _

theorem total_f64_total (a b : Float) (fuel : Nat) :
    total_f64 a b fuel ≠ some .Greater ∨ total_f64 b a fuel ≠ some .Greater := by
  rw [total_f64_eq_bits, total_f64_eq_bits]; exact total_bits_u64_total _ _ _

end Oak.Stdlib.Cmp
