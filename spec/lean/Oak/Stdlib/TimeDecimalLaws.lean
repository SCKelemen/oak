import Oak.Stdlib.TimeCalendarExtracted
import Std.Tactic.BVDecide

/-! # Canonical decimal calendar text
Fixed-width digit reconstruction and the ten-byte formatter/parser bridge.
The numeric bounds and digit reconstruction use ordinary natural-number arithmetic.
-/
namespace Oak.Stdlib.Time
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- One ASCII decimal digit, as written by put_digits. -/
def decimal_byte (n : UInt32) : UInt8 := 48 + (n % 10).toUInt8

private theorem decimal_byte_toNat (n : UInt32) :
    (decimal_byte n).toNat = 48 + n.toNat % 10 := by
  simp only [decimal_byte, UInt8.toNat_add, UInt32.toNat_toUInt8, UInt32.toNat_mod]
  change (48 + n.toNat % 10 % 256) % 256 = 48 + n.toNat % 10
  omega

theorem decimal_byte_bounds (n : UInt32) :
    48 ≤ decimal_byte n ∧ decimal_byte n ≤ 57 := by
  simp only [UInt8.le_iff_toNat_le, decimal_byte_toNat]
  change 48 ≤ 48 + n.toNat % 10 ∧ 48 + n.toNat % 10 ≤ 57
  omega

theorem decimal_byte_value (n : UInt32) :
    ((decimal_byte n).toUInt32 - 48) % 256 = n % 10 := by
  apply UInt32.toNat_inj.mp
  have h : (48 : UInt32) ≤ (decimal_byte n).toUInt32 := by
    rw [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32, decimal_byte_toNat]
    change 48 ≤ 48 + n.toNat % 10
    omega
  simp only [UInt32.toNat_mod, UInt32.toNat_sub_of_le _ _ h, UInt8.toNat_toUInt32,
    decimal_byte_toNat]
  change (48 + n.toNat % 10 - 48) % 256 = n.toNat % 10
  omega

theorem decimal_byte_digit (n : UInt32) (fuel : Nat) :
    is_digit (decimal_byte n) fuel = some true := by
  obtain ⟨hl, hh⟩ := decimal_byte_bounds n
  simp [is_digit, hl, hh]

/-- The fixed-width canonical calendar spelling. -/
def calendar_text (y m d : UInt32) : Array UInt8 :=
  #[decimal_byte (y / 10 / 10 / 10), decimal_byte (y / 10 / 10),
    decimal_byte (y / 10), decimal_byte y, 45,
    decimal_byte (m / 10), decimal_byte m, 45,
    decimal_byte (d / 10), decimal_byte d]

private theorem decimal_step (v : UInt32) : (v / 10) * 10 + v % 10 = v := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, UInt32.toNat_mod,
    Nat.mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt v.toNat_lt]

theorem decimal_two (v : UInt32) (h : v < 100) :
    (v / 10 % 10) * 10 + v % 10 = v := by
  have hd : (v / 10) < 10 := by
    simp [UInt32.lt_iff_toNat_lt, UInt32.toNat_div] at h ⊢
    omega
  rw [UInt32.mod_eq_of_lt hd, decimal_step]

private theorem decimal_four (v : UInt32) (h : v < 10000) :
    (((v / 10 / 10 / 10 % 10) * 10 + v / 10 / 10 % 10) * 10 +
      v / 10 % 10) * 10 + v % 10 = v := by
  have hd : (v / 10 / 10 / 10) < 10 := by
    simp [UInt32.lt_iff_toNat_lt, UInt32.toNat_div, Nat.div_div_eq_div_mul] at h ⊢
    omega
  rw [UInt32.mod_eq_of_lt hd, decimal_step, decimal_step, decimal_step]

theorem read_calendar_year (y m d : UInt32) (fuel : Nat) (hy : y < 10000) :
    read_digits (calendar_text y m d) 0 4 (fuel + 11) = some y := by
  simp [read_digits, read_digits.loop1, calendar_text, decimal_byte_digit,
    decimal_byte_value, decimal_four y hy, BAD_DIGITS]

theorem write_calendar_text (d : Date) (fuel : Nat) :
    write_date (Array.replicate 10 0) 0 d (fuel + 11) =
      some ((), calendar_text d.year.toUInt32 d.month.toUInt32 d.day.toUInt32) := by
  simp [write_date, put_digits, put_digits.loop1, calendar_text, decimal_byte,
    Array.replicate_succ, Array.setIfInBounds, Array.set]

private theorem decimal_byte_not_week (n : UInt32) : decimal_byte n ≠ 87 := by
  intro he
  have h := (decimal_byte_bounds n).2
  rw [he] at h
  exact (by decide : ¬ (87 : UInt8) ≤ 57) h

/-- Parsing the canonical calendar spelling recovers its numeric fields. -/
theorem parse_calendar_text (y m d : UInt32) (fuel : Nat)
    (hy : y < 10000) (hm : m < 100) (hd : d < 100) :
    parse_iso_date (calendar_text y m d) (fuel + 11) =
      date_create y.toInt32 m.toUInt8 d.toUInt8 (fuel + 11) := by
  have ybad : y ≠ BAD_DIGITS := by rintro rfl; exact (by decide : ¬ BAD_DIGITS < 10000) hy
  have mbad : m ≠ BAD_DIGITS := by rintro rfl; exact (by decide : ¬ BAD_DIGITS < 100) hm
  have dbad : d ≠ BAD_DIGITS := by rintro rfl; exact (by decide : ¬ BAD_DIGITS < 100) hd
  simp [parse_iso_date, read_digits, read_digits.loop1, calendar_text,
    decimal_byte_digit, decimal_byte_value, decimal_four y hy,
    decimal_two m hm, decimal_two d hd, decimal_byte_not_week,
    ybad, mbad, dbad]

/-- Copying all ten canonical bytes returns the exact calendar spelling. -/
theorem copy_calendar_text (dst : Array UInt8) (y m d : UInt32) (fuel : Nat)
    (h : dst.size = 10) :
    copy_time_text dst (calendar_text y m d) 10 (fuel + 11) =
      some (.Ok 10, calendar_text y m d) := by
  simp [copy_time_text, copy_time_text.loop1, h]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds, h]
  by_cases hi : i < 10
  · have hi0 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hi0 with hi0 | hi0 | hi0 | hi0 | hi0 | hi0 | hi0 | hi0 | hi0 | hi0 <;>
      subst i <;> simp [calendar_text]
  · have hi0 : ∀ j, j < 10 → j ≠ i := by omega
    have hr : (calendar_text y m d).size ≤ i := by simpa [calendar_text] using Nat.le_of_not_gt hi
    simp [hi0, Array.getElem?_eq_none (by omega : dst.size ≤ i), Array.getElem?_eq_none hr]

end Oak.Stdlib.Time
