import Oak.Stdlib.Utf8Extracted

/-!
# Oak.Stdlib.Utf8Laws — laws of the extracted `utf8` leaf

The `utf8` package owns UTF-8 well-formedness below every text package
(`docs/spec/72-utf8.md`). These theorems are stated directly over the
extraction of its scalar file and the Table 3-7 kernel
(`Utf8Extracted.lean`, where the leaf's members carry the flat spellings
`utf8_pkg_<name>`).

What is proved here: the scalar-value predicate and the encoded width are
exactly their Unicode definitions for every `u32`; the three lookup tables
hold exactly the lead classes, widths, and second-byte ranges of Unicode
Table 3-7, for all 256 lead bytes; the kernel's verdict on one representative
of each kind of row and of each ill-formed class; and the empty-input results
of the two scans.

What is not proved here: the composition, that `utf8_sequence_width` is
nonzero exactly on the well-formed sequences of `Oak.Utf8Validity.Seq` for
all four-byte inputs, and that `first_error_at` and `count` therefore accept
exactly the valid streams.
The vector validator has that theorem (`Oak.Utf8Blocks.program_valid`); the
scalar scans are held to it by differential tests, not by proof.
-/

set_option maxRecDepth 65536

namespace Oak.Stdlib.Utf8

/-! ## Scalar values and their widths -/

/-- `is_scalar` is exactly the Unicode definition of a scalar value: a code
point at most U+10FFFF and outside the surrogate range U+D800..U+DFFF. -/
theorem is_scalar_iff (value : UInt32) (fuel : Nat) :
    utf8_pkg_is_scalar value fuel = some true ↔
      value.toNat ≤ 0x10FFFF ∧ (value.toNat < 0xD800 ∨ 0xDFFF < value.toNat) := by
  simp [utf8_pkg_is_scalar, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt]

/-- `is_scalar` is total: it answers for every input and every fuel. -/
theorem is_scalar_total (value : UInt32) (fuel : Nat) :
    ∃ answer, utf8_pkg_is_scalar value fuel = some answer := by
  simp [utf8_pkg_is_scalar]

/-- One byte encodes exactly the values below U+0080. -/
theorem scalar_width_one_iff (value : UInt32) (fuel : Nat) :
    utf8_pkg_scalar_width value fuel = some 1 ↔ value.toNat < 0x80 := by
  simp only [utf8_pkg_scalar_width, pure, Option.some.injEq, UInt32.lt_iff_toNat_lt,
    decide_eq_true_eq]
  split <;> rename_i h1
  · simp at h1; simpa using h1
  · simp at h1
    split <;> rename_i h2
    · simp at h2; simp; omega
    · split <;> simp <;> omega

/-- Two bytes encode exactly U+0080..U+07FF. -/
theorem scalar_width_two_iff (value : UInt32) (fuel : Nat) :
    utf8_pkg_scalar_width value fuel = some 2 ↔
      0x80 ≤ value.toNat ∧ value.toNat < 0x800 := by
  simp only [utf8_pkg_scalar_width, pure, Option.some.injEq, UInt32.lt_iff_toNat_lt,
    decide_eq_true_eq]
  split <;> rename_i h1
  · simp at h1; simp; omega
  · simp at h1
    split <;> rename_i h2
    · simp at h2; simp; omega
    · simp at h2
      split <;> simp <;> omega

/-- Three bytes encode exactly U+0800..U+FFFF (by magnitude: the surrogate
range is excluded by `is_scalar`, not by the width). -/
theorem scalar_width_three_iff (value : UInt32) (fuel : Nat) :
    utf8_pkg_scalar_width value fuel = some 3 ↔
      0x800 ≤ value.toNat ∧ value.toNat < 0x10000 := by
  simp only [utf8_pkg_scalar_width, pure, Option.some.injEq, UInt32.lt_iff_toNat_lt,
    decide_eq_true_eq]
  split <;> rename_i h1
  · simp at h1; simp; omega
  · simp at h1
    split <;> rename_i h2
    · simp at h2; simp; omega
    · simp at h2
      split <;> rename_i h3
      · simp at h3; simp; omega
      · simp at h3; simp; omega

/-- Every width is between one and four bytes. -/
theorem scalar_width_bounds (value : UInt32) (fuel : Nat) :
    ∃ width, utf8_pkg_scalar_width value fuel = some width ∧
      1 ≤ width.toNat ∧ width.toNat ≤ 4 := by
  simp only [utf8_pkg_scalar_width, pure]
  split
  · exact ⟨1, rfl, by decide, by decide⟩
  · split
    · exact ⟨2, rfl, by decide, by decide⟩
    · split
      · exact ⟨3, rfl, by decide, by decide⟩
      · exact ⟨4, rfl, by decide, by decide⟩

/-! ## The Table 3-7 tables

The three lookup tables are read in the kernel (`decide +kernel`) for all 256
lead bytes: which bytes can lead a sequence, the width each lead announces,
and the range its second byte must fall in are exactly the rows of Unicode
Table 3-7. -/

/-- The width Table 3-7 gives a lead byte: one for ASCII, two for `C2..DF`,
three for `E0..EF`, four for `F0..F4`, and none for a continuation byte, the
overlong leads `C0` and `C1`, and `F5..FF`. -/
def leadWidth (b : Nat) : Nat :=
  if b < 0x80 then 1 else if b < 0xC2 then 0 else if b < 0xE0 then 2
  else if b < 0xF0 then 3 else if b < 0xF5 then 4 else 0

/-- The inclusive range Table 3-7 gives the second byte of a multi-byte
sequence: narrowed after `E0` and `F0` (no overlong forms), after `ED` (no
surrogates), and after `F4` (nothing above U+10FFFF). -/
def secondRange (b : Nat) : Nat × Nat :=
  if b = 0xE0 then (0xA0, 0xBF) else if b = 0xED then (0x80, 0x9F)
  else if b = 0xF0 then (0x90, 0xBF) else if b = 0xF4 then (0x80, 0x8F) else (0x80, 0xBF)

/-- A table entry is zero exactly for the bytes that cannot lead a sequence. -/
theorem lead_rejected_iff : ∀ b : Fin 256,
    UTF8_LEAD.getD b.val 0 = 0 ↔ leadWidth b.val = 0 := by decide +kernel

/-- ASCII bytes carry the entry 1, which the kernel answers before reading a
second byte. -/
theorem lead_ascii : ∀ b : Fin 256,
    b.val < 0x80 → UTF8_LEAD.getD b.val 0 = 1 := by decide +kernel

/-- The low three bits of every entry are the width Table 3-7 gives the lead. -/
theorem lead_width : ∀ b : Fin 256,
    (UTF8_LEAD.getD b.val 0).toNat % 8 = leadWidth b.val := by decide +kernel

/-- For every multi-byte lead, the range selected by the entry's high bits is
the second-byte range of its Table 3-7 row. -/
theorem lead_second_range : ∀ b : Fin 256, 2 ≤ leadWidth b.val →
    ((UTF8_SECOND_LO.getD ((UTF8_LEAD.getD b.val 0).toNat / 16 % 8) 0).toNat,
     (UTF8_SECOND_HI.getD ((UTF8_LEAD.getD b.val 0).toNat / 16 % 8) 0).toNat) =
      secondRange b.val := by decide +kernel

/-! ## The kernel on representatives

One accepted sequence from each kind of Table 3-7 row and one rejected input
from each ill-formed class, through the whole of `utf8_sequence_width`. -/

/-- The kernel does not read its fuel: it has no loop. -/
theorem sequence_width_fuel (first second third fourth : UInt32) (fuel : Nat) :
    utf8_sequence_width first second third fourth fuel =
      utf8_sequence_width first second third fourth 0 := rfl

/-- ASCII: `41` is a one-byte sequence. -/
theorem sequence_width_ascii (fuel : Nat) :
    utf8_sequence_width 0x41 0 0 0 fuel = some 1 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `C2 80` (U+0080) is the first two-byte sequence. -/
theorem sequence_width_two (fuel : Nat) :
    utf8_sequence_width 0xC2 0x80 0 0 fuel = some 2 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `E0 A0 80` (U+0800) is the first three-byte sequence. -/
theorem sequence_width_three_e0 (fuel : Nat) :
    utf8_sequence_width 0xE0 0xA0 0x80 0 fuel = some 3 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `ED 9F BF` (U+D7FF) is the last scalar value before the surrogates. -/
theorem sequence_width_three_ed (fuel : Nat) :
    utf8_sequence_width 0xED 0x9F 0xBF 0 fuel = some 3 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `F0 90 80 80` (U+10000) is the first four-byte sequence. -/
theorem sequence_width_four_f0 (fuel : Nat) :
    utf8_sequence_width 0xF0 0x90 0x80 0x80 fuel = some 4 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `F4 8F BF BF` (U+10FFFF) is the last scalar value. -/
theorem sequence_width_four_f4 (fuel : Nat) :
    utf8_sequence_width 0xF4 0x8F 0xBF 0xBF fuel = some 4 := by
  rw [sequence_width_fuel]; decide +kernel

/-- A continuation byte cannot start a sequence. -/
theorem sequence_width_stray_continuation (fuel : Nat) :
    utf8_sequence_width 0x80 0x80 0x80 0x80 fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `C0 80` is an overlong two-byte form: `C0` and `C1` never lead. -/
theorem sequence_width_overlong_two (fuel : Nat) :
    utf8_sequence_width 0xC0 0x80 0 0 fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `E0 9F BF` is an overlong three-byte form. -/
theorem sequence_width_overlong_three (fuel : Nat) :
    utf8_sequence_width 0xE0 0x9F 0xBF 0 fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `ED A0 80` would encode the surrogate U+D800. -/
theorem sequence_width_surrogate (fuel : Nat) :
    utf8_sequence_width 0xED 0xA0 0x80 0 fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `F0 8F BF BF` is an overlong four-byte form. -/
theorem sequence_width_overlong_four (fuel : Nat) :
    utf8_sequence_width 0xF0 0x8F 0xBF 0xBF fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `F4 90 80 80` would encode U+110000, above the last scalar value. -/
theorem sequence_width_too_large (fuel : Nat) :
    utf8_sequence_width 0xF4 0x90 0x80 0x80 fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-- `F5` and above never lead a sequence. -/
theorem sequence_width_invalid_lead (fuel : Nat) :
    utf8_sequence_width 0xF5 0x80 0x80 0x80 fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-- A lead byte without its continuation (a zero stands for a missing byte). -/
theorem sequence_width_truncated (fuel : Nat) :
    utf8_sequence_width 0xE2 0x82 0 0 fuel = some 0 := by
  rw [sequence_width_fuel]; decide +kernel

/-! ## The scans on empty input -/

/-- Nothing is ill-formed in an empty view: the first error is its length,
whatever the starting offset. One fuel step evaluates the loop guard. -/
theorem first_error_at_empty (start : UInt32) (fuel : Nat) :
    utf8_pkg_first_error_at #[] start (fuel + 1) = some 0 := by
  simp [utf8_pkg_first_error_at, utf8_pkg_first_error_at.loop1]

/-- An empty view holds zero scalar values. -/
theorem count_empty (fuel : Nat) :
    utf8_pkg_count #[] (fuel + 1) = some (.Ok 0) := by
  simp [utf8_pkg_count, utf8_pkg_count.loop1]

end Oak.Stdlib.Utf8
