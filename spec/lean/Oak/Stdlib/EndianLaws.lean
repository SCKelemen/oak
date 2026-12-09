import Oak.Stdlib.EndianExtracted
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.EndianLaws — laws of the extracted `endian` package

The fixed-width codecs validate the complete byte range before any access.
These theorems make failure atomicity an optimization precondition: a target
load/store realization may replace the scalar code only when it preserves the
same guard, byte order, result, and caller-owned storage.
-/

namespace Oak.Stdlib.Endian

/-- The guard every codec evaluates first is the core prelude's range
predicate, and it is exactly a nonwrapping natural-number range check: the
sum is in `Nat`, so no `u32` offset can wrap it into acceptance. -/
theorem index_range_fits_success_iff (length offset width : UInt32) (fuel : Nat) :
    endian_range_fits_impl length offset width fuel = some true ↔
      offset.toNat + width.toNat ≤ length.toNat := by
  by_cases hoff : offset > length
  · have hnat : length.toNat < offset.toNat := UInt32.lt_iff_toNat_lt.mp hoff
    simp [endian_range_fits_impl, hoff]
    omega
  · have hle : offset ≤ length := by
      change ¬ length < offset at hoff
      rw [UInt32.lt_iff_toNat_lt] at hoff
      rw [UInt32.le_iff_toNat_le]
      omega
    have hsub : (length - offset).toNat = length.toNat - offset.toNat :=
      UInt32.toNat_sub_of_le _ _ hle
    simp only [endian_range_fits_impl, hoff, decide_false, Bool.false_eq_true, ↓reduceIte,
      pure, Option.some.injEq, decide_eq_true_eq]
    rw [UInt32.le_iff_toNat_le, hsub]
    have : offset.toNat ≤ length.toNat := UInt32.le_iff_toNat_le.mp hle
    omega

/-- Every rejected little-endian 16-bit write preserves the full destination. -/
theorem write_u16_le_failure_atomic (dst : Array UInt8) (offset : UInt32)
    (value : UInt16) (fuel : Nat)
    (h : endian_range_fits_impl dst.size.toUInt32 offset 2 fuel = some false) :
    write_u16_le dst offset value fuel =
      some (.Err .BufferTooSmall, dst) := by
  simp [write_u16_le, h]

/-- Every rejected big-endian 16-bit write preserves the full destination. -/
theorem write_u16_be_failure_atomic (dst : Array UInt8) (offset : UInt32)
    (value : UInt16) (fuel : Nat)
    (h : endian_range_fits_impl dst.size.toUInt32 offset 2 fuel = some false) :
    write_u16_be dst offset value fuel =
      some (.Err .BufferTooSmall, dst) := by
  simp [write_u16_be, h]

/-- Every rejected little-endian 32-bit write preserves the full destination. -/
theorem write_u32_le_failure_atomic (dst : Array UInt8) (offset : UInt32)
    (value : UInt32) (fuel : Nat)
    (h : endian_range_fits_impl dst.size.toUInt32 offset 4 fuel = some false) :
    write_u32_le dst offset value fuel =
      some (.Err .BufferTooSmall, dst) := by
  simp [write_u32_le, h]

/-- Every rejected big-endian 32-bit write preserves the full destination. -/
theorem write_u32_be_failure_atomic (dst : Array UInt8) (offset : UInt32)
    (value : UInt32) (fuel : Nat)
    (h : endian_range_fits_impl dst.size.toUInt32 offset 4 fuel = some false) :
    write_u32_be dst offset value fuel =
      some (.Err .BufferTooSmall, dst) := by
  simp [write_u32_be, h]

/-- Every rejected little-endian 64-bit write preserves the full destination. -/
theorem write_u64_le_failure_atomic (dst : Array UInt8) (offset : UInt32)
    (value : UInt64) (fuel : Nat)
    (h : endian_range_fits_impl dst.size.toUInt32 offset 8 fuel = some false) :
    write_u64_le dst offset value fuel =
      some (.Err .BufferTooSmall, dst) := by
  simp [write_u64_le, h]

/-- Every rejected big-endian 64-bit write preserves the full destination. -/
theorem write_u64_be_failure_atomic (dst : Array UInt8) (offset : UInt32)
    (value : UInt64) (fuel : Nat)
    (h : endian_range_fits_impl dst.size.toUInt32 offset 8 fuel = some false) :
    write_u64_be dst offset value fuel =
      some (.Err .BufferTooSmall, dst) := by
  simp [write_u64_be, h]

/-- Every 32-bit little-endian payload round-trips in place at any fitting offset. -/
theorem write_read_u32_le (dst : Array UInt8) (offset : UInt32) (v : UInt32) (fuel : Nat)
    (hsmall : dst.size < 2 ^ 32) (hfit : offset.toNat + 4 ≤ dst.size) :
    ∃ out, write_u32_le dst offset v fuel = some (.Ok 4, out) ∧
      read_u32_le out offset fuel = some (.Ok v) := by
  have hlen : dst.size.toUInt32.toNat = dst.size := Nat.mod_eq_of_lt hsmall
  have guard := (index_range_fits_success_iff dst.size.toUInt32 offset 4 fuel).mpr
    (by simpa [hlen] using hfit)
  simp [write_u32_le, read_u32_le, guard, Array.size_setIfInBounds]
  simp (disch := omega) [Nat.mod_eq_of_lt, Array.size_setIfInBounds, if_pos]
  bv_decide

/-- Every 64-bit little-endian payload round-trips in place at any fitting offset. -/
theorem write_read_u64_le (dst : Array UInt8) (offset : UInt32) (v : UInt64) (fuel : Nat)
    (hsmall : dst.size < 2 ^ 32) (hfit : offset.toNat + 8 ≤ dst.size) :
    ∃ out, write_u64_le dst offset v fuel = some (.Ok 8, out) ∧
      read_u64_le out offset fuel = some (.Ok v) := by
  have hlen : dst.size.toUInt32.toNat = dst.size := Nat.mod_eq_of_lt hsmall
  have guard := (index_range_fits_success_iff dst.size.toUInt32 offset 8 fuel).mpr
    (by simpa [hlen] using hfit)
  simp [write_u64_le, read_u64_le, guard, Array.size_setIfInBounds]
  simp (disch := omega) [Nat.mod_eq_of_lt, Array.size_setIfInBounds, if_pos]
  bv_decide

/-- The little-endian definition fixes the least-significant byte first. -/
theorem read_u16_le_example :
    read_u16_le #[0x34, 0x12] 0 0 = some (.Ok 0x1234) := by
  native_decide

/-- The big-endian definition fixes the most-significant byte first. -/
theorem read_u32_be_example :
    read_u32_be #[0x12, 0x34, 0x56, 0x78] 0 0 =
      some (.Ok 0x12345678) := by
  native_decide

/-- Rejected reads return the same recoverable error and perform no access. -/
theorem read_u64_le_failure (src : Array UInt8) (offset : UInt32) (fuel : Nat)
    (h : endian_range_fits_impl src.size.toUInt32 offset 8 fuel = some false) :
    read_u64_le src offset fuel = some (.Err .BufferTooSmall) := by
  simp [read_u64_le, h]

end Oak.Stdlib.Endian
