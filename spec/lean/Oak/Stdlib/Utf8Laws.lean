import Oak.Stdlib.Utf8Extracted

/-!
# Oak.Stdlib.Utf8Laws — laws of the extracted `utf8` leaf

The `utf8` package owns UTF-8 well-formedness below every text package
(`docs/spec/72-utf8.md`). These theorems are stated directly over the
extraction of its scalar file and the Table 3-7 kernel
(`Utf8Extracted.lean`, where the leaf's members carry the flat spellings
`utf8_pkg_<name>`).

What is proved here: the scalar-value predicate and the encoded width are
exactly their Unicode definitions for every `u32`; the two lookup tables
hold exactly the lead classes, widths, and second-byte ranges of Unicode
Table 3-7, for all 256 lead bytes; the kernel's verdict on one representative
of each kind of row and of each ill-formed class. The ASCII run scan
terminates at the first high byte or the view end. The error offset is the
view length for every ASCII suffix and every start at or past the end.
Both public scans have the specified empty-input results.

The full kernel theorem is `sequence_width_spec` in `Utf8SequenceLaws.lean`.
It compares the returned width with `Oak.Utf8Validity.Seq` on every byte window.
`Utf8ScanLaws.lean` lifts the kernel and ASCII scan laws to the error offset
and scalar count on whole views.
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

The two lookup tables are read in the kernel (`decide +kernel`) for all 256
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

/-- All sixteen bytes with the same high nibble carry the same permissions. -/
theorem second_class_block : ∀ b : Fin 256,
    UTF8_SECOND.getD b.val 0 = UTF8_SECOND.getD (16 * (b.val / 16)) 0 := by decide +kernel

/-- For each multibyte lead and each possible high nibble of the second byte,
the two table entries intersect exactly on the allowed Table 3-7 range. -/
theorem lead_second_range : ∀ a : Fin 256, 2 ≤ leadWidth a.val → ∀ n : Fin 16,
    (((UTF8_SECOND.getD (16 * n.val) 0).toUInt32 &&& (UTF8_LEAD.getD a.val 0).toUInt32) == 0) =
      decide (n.val < (secondRange a.val).1 / 16 ∨ (secondRange a.val).2 / 16 < n.val) := by
  decide +kernel

/-! ## The kernel on representatives

One accepted sequence from each kind of Table 3-7 row and one rejected input
from each ill-formed class, through the whole of `utf8_sequence_width`. -/

/-- The kernel does not read its fuel: it has no loop. -/
theorem sequence_width_fuel (first : UInt32) (second : UInt8) (third fourth : UInt32) (fuel : Nat) :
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

/-! ## The ASCII run consumed by the scans -/

private theorem high_bit_clear (b : UInt8) : b &&& 128 = 0 ↔ b < 128 := by
  have h : ∀ i : Fin 256, i.val.toUInt8 &&& 128 = 0 ↔ i.val.toUInt8 < 128 := by decide +kernel
  simpa using h ⟨b.toNat, b.toNat_lt⟩

private theorem no_high_bits_iff (src : Array UInt8) (at_ : UInt32) :
    Oak.Simd.Bytes16.any (Oak.Simd.Bytes16.andMask (Oak.Simd.Bytes16.load src at_)
      (Oak.Simd.Bytes16.splat 128)) = false ↔
    ∀ i < 16, src.getD (at_.toNat + i) 0 < 128 := by
  simp [Oak.Simd.Bytes16.any, Vector.any_eq_false, Oak.Simd.Bytes16.andMask,
    Oak.Simd.Bytes16.splat, Oak.Simd.Bytes16.load, high_bit_clear]

private theorem full_block (src : Array UInt8) (a : UInt32) (sizeFits : src.size < 2^32) :
    (decide (16 ≤ src.size.toUInt32) && decide (a ≤ src.size.toUInt32 - 16)) = true ↔
      a.toNat + 16 ≤ src.size := by
  have hs : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  by_cases large : (16 : UInt32) ≤ src.size.toUInt32
  · have diff := UInt32.toNat_sub_of_le _ _ large
    simp only [large, decide_true, Bool.true_and, decide_eq_true_eq, UInt32.le_iff_toNat_le, diff, hs]
    have h := UInt32.le_iff_toNat_le.mp large
    change 16 ≤ src.size.toUInt32.toNat at h
    change a.toNat ≤ src.size - 16 ↔ _
    omega
  · have h : ¬16 ≤ src.size := by simpa [UInt32.le_iff_toNat_le, hs] using large
    simp [large]; omega

/-- The extracted fast path accepts exactly the complete 16-byte ASCII blocks. -/
theorem ascii_block_iff (src : Array UInt8) (at_ : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2^32) :
    utf8_pkg_ascii_block src at_ fuel = some true ↔
      at_.toNat + 16 ≤ src.size ∧ ∀ i < 16, src.getD (at_.toNat + i) 0 < 128 := by
  by_cases fits : at_.toNat + 16 ≤ src.size
  · have live := (full_block src at_ sizeFits).mpr fits
    simp only [utf8_pkg_ascii_block, if_pos live, pure, Pure.pure]
    simp [no_high_bits_iff, fits]
  · have short := mt (full_block src at_ sizeFits).mp fits
    simp only [utf8_pkg_ascii_block, if_neg short, pure, Pure.pure]
    simp [fits]

/-- Every byte advanced over is ASCII, and both offsets stay within the view. -/
private def AsciiSpan (src : Array UInt8) (a b : UInt32) : Prop :=
  a.toNat ≤ b.toNat ∧ b.toNat ≤ src.size ∧
    ∀ i, a.toNat ≤ i → i < b.toNat → src.getD i 0 < 128

private theorem span_refl {src : Array UInt8} {a : UInt32} (h : a.toNat ≤ src.size) :
    AsciiSpan src a a := ⟨Nat.le_refl _, h, by omega⟩

private theorem span_trans {src : Array UInt8} {a b c : UInt32}
    (h₁ : AsciiSpan src a b) (h₂ : AsciiSpan src b c) : AsciiSpan src a c := by
  obtain ⟨hab, _, left⟩ := h₁
  obtain ⟨hbc, hc, right⟩ := h₂
  refine ⟨Nat.le_trans hab hbc, hc, ?_⟩
  intro i ai ic
  by_cases h : i < b.toNat
  · exact left i ai h
  · exact right i (by omega) ic

private theorem block_loop_span (src : Array UInt8) (sizeFits : src.size < 2^32)
    (fuel : Nat) (a : UInt32) (start : a.toNat ≤ src.size) (enough : src.size - a.toNat < fuel) :
    ∃ b, utf8_pkg_ascii_end.loop1 src a fuel = some b ∧ AsciiSpan src a b ∧
      ¬(b.toNat + 16 ≤ src.size ∧ ∀ i < 16, src.getD (b.toNat + i) 0 < 128) := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    have total : ∃ flag, utf8_pkg_ascii_block src a fuel = some flag := by
      unfold utf8_pkg_ascii_block
      split <;> simp
    obtain ⟨flag, h⟩ := total
    cases flag with
    | false =>
      exact ⟨a, by simp [utf8_pkg_ascii_end.loop1, h], span_refl start,
        fun full => by simpa [h] using (ascii_block_iff src a fuel sizeFits).mpr full⟩
    | true =>
      obtain ⟨fits, lanes⟩ := (ascii_block_iff src a fuel sizeFits).mp h
      have next : (a + 16).toNat = a.toNat + 16 := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by simpa using Nat.lt_of_le_of_lt fits sizeFits)]
        rfl
      obtain ⟨b, done_, rest, stop⟩ := ih (a + 16) (by omega) (by omega)
      refine ⟨b, by simpa [utf8_pkg_ascii_end.loop1, h] using done_, span_trans ?_ rest, stop⟩
      refine ⟨by omega, by omega, ?_⟩
      intro i ai ib
      have key := lanes (i - a.toNat) (by omega)
      rwa [Nat.add_sub_of_le ai] at key

private theorem tail_loop_span (src : Array UInt8) (sizeFits : src.size < 2^32)
    (fuel : Nat) (a : UInt32) (start : a.toNat ≤ src.size) (enough : src.size - a.toNat < fuel) :
    ∃ b, utf8_pkg_ascii_end.loop2 src a fuel = some b ∧ AsciiSpan src a b ∧
      (b.toNat = src.size ∨ 128 ≤ src.getD b.toNat 0) := by
  have hs : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    by_cases step : a < src.size.toUInt32 ∧ src.getD a.toNat 0 < 128
    · obtain ⟨before, byte⟩ := step
      have bounds : a.toNat < src.size := by simpa [UInt32.lt_iff_toNat_lt, hs] using before
      have next : (a + 1).toNat = a.toNat + 1 := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change a.toNat + 1 < 2^32; omega)]
        rfl
      have cont : (decide (a < src.size.toUInt32) && decide (src.getD a.toNat 0 < 128)) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true before, decide_eq_true byte⟩
      obtain ⟨b, done_, rest, stop⟩ := ih (a + 1) (by omega) (by omega)
      refine ⟨b, by rw [utf8_pkg_ascii_end.loop2, cont]; exact done_,
        span_trans ?_ rest, stop⟩
      refine ⟨by omega, by omega, ?_⟩
      intro i ai ib
      have : i = a.toNat := by omega
      simpa [this] using byte
    · have halt : (decide (a < src.size.toUInt32) && decide (src.getD a.toNat 0 < 128)) = false := by
        simpa using step
      refine ⟨a, by rw [utf8_pkg_ascii_end.loop2, halt]; rfl, span_refl start, ?_⟩
      by_cases atEnd : a.toNat = src.size
      · exact Or.inl atEnd
      · have before : a < src.size.toUInt32 := by rw [UInt32.lt_iff_toNat_lt, hs]; omega
        have stopped : ¬src.getD a.toNat 0 < 128 := fun small => step ⟨before, small⟩
        exact Or.inr (by rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at stopped; omega)

private theorem mixed_prefix (src : Array UInt8) (a : UInt32) (sizeFits : src.size < 2^32)
    (fits : a.toNat + 16 ≤ src.size) (mixed : ¬∀ i < 16, src.getD (a.toNat+i) 0 < 128) :
    let v := Oak.Simd.Bytes16.load src a
    let b := a + Oak.Simd.ctz32 (Oak.Simd.Bytes16.mask v)
    AsciiSpan src a b ∧ 128 ≤ src.getD b.toNat 0 := by
  let v := Oak.Simd.Bytes16.load src a
  let idx := v.toList.findIdx (fun b => 128 ≤ b)
  have hit : ∃ x ∈ v.toList, 128 ≤ x := by
    apply Classical.byContradiction
    intro h
    apply mixed
    intro i hi
    have mem : v.toList[i]'(by simpa using hi) ∈ v.toList := List.getElem_mem _
    have low : ¬128 ≤ v.toList[i]'(by simpa using hi) := fun high => h ⟨_, mem, high⟩
    simpa [v, Oak.Simd.Bytes16.load] using low
  have live : idx < 16 := by
    simpa [idx] using List.findIdx_lt_length_of_exists (xs := v.toList)
      (p := fun b => decide (128 ≤ b)) (by simpa using hit)
  have value := Oak.Simd.ctz32_mask v hit
  have next : (a + Oak.Simd.ctz32 (Oak.Simd.Bytes16.mask v)).toNat = a.toNat + idx := by
    rw [UInt32.toNat_add, value, Nat.mod_eq_of_lt (by change a.toNat + idx < 2^32; omega)]
  change AsciiSpan src a (a + Oak.Simd.ctz32 v.mask) ∧ 128 ≤ src.getD (a + Oak.Simd.ctz32 v.mask).toNat 0
  unfold AsciiSpan
  rw [next]
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · intro i left right
    have low := List.not_of_lt_findIdx (xs := v.toList) (p := fun b => decide (128 ≤ b))
      (i := i - a.toNat) (by change i-a.toNat < idx; omega)
    simpa [v, Oak.Simd.Bytes16.load, Nat.add_sub_of_le left] using low
  · have high := List.findIdx_getElem (xs := v.toList) (p := fun b => decide (128 ≤ b))
      (w := by simpa [idx] using live)
    simpa [idx, v, Oak.Simd.Bytes16.load] using high

/-- Within an Oak byte view, the extracted scan terminates at the first non-ASCII
byte or the end of the view. Every skipped byte contributes one UTF-8 scalar. -/
theorem ascii_end_spec (src : Array UInt8) (a : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2^32) (start : a.toNat ≤ src.size) (enough : src.size - a.toNat < fuel) :
    ∃ b, utf8_pkg_ascii_end src a fuel = some b ∧
      a.toNat ≤ b.toNat ∧ b.toNat ≤ src.size ∧
      (∀ i, a.toNat ≤ i → i < b.toNat → src.getD i 0 < 128) ∧
      (b.toNat = src.size ∨ 128 ≤ src.getD b.toNat 0) := by
  obtain ⟨mid, blocks, first, stopped⟩ := block_loop_span src sizeFits fuel a start enough
  have ordered := first.1
  by_cases full : mid.toNat + 16 ≤ src.size
  · have guard_ := (full_block src mid sizeFits).mpr full
    obtain ⟨part, high⟩ := mixed_prefix src mid sizeFits full (fun low => stopped ⟨full, low⟩)
    have span := span_trans first part
    exact ⟨_, by simp only [utf8_pkg_ascii_end, blocks, bind, Option.bind, pure, Pure.pure, if_pos guard_], span.1, span.2.1, span.2.2, Or.inr high⟩
  · have guard_ := mt (full_block src mid sizeFits).mp full
    obtain ⟨b, tail_, second, stop⟩ := tail_loop_span src sizeFits fuel mid first.2.1 (by omega)
    have span := span_trans first second
    exact ⟨b, by simp only [utf8_pkg_ascii_end, blocks, bind, Option.bind, pure, Pure.pure, if_neg guard_, tail_], span.1, span.2.1, span.2.2, stop⟩

/-- An all-ASCII suffix has no encoding error, at every valid starting offset. -/
theorem first_error_at_ascii (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2^32) (within : start.toNat ≤ src.size)
    (enough : src.size - start.toNat < fuel + 1)
    (ascii : ∀ i, start.toNat ≤ i → i < src.size → src.getD i 0 < 128) :
    utf8_pkg_first_error_at src start (fuel + 1) = some src.size.toUInt32 := by
  obtain ⟨b, scanned, ordered, fits, _, stop⟩ :=
    ascii_end_spec src start (fuel + 1) sizeFits within enough
  have atEnd : b.toNat = src.size := by
    rcases stop with h | high
    · exact h
    · by_cases eq : b.toNat = src.size
      · exact eq
      · have low := ascii b.toNat ordered (by omega)
        rw [UInt8.lt_iff_toNat_lt] at low
        rw [UInt8.le_iff_toNat_le] at high
        omega
  have sizeEq : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have same : b = src.size.toUInt32 := UInt32.toNat_inj.mp (atEnd.trans sizeEq.symm)
  simp [utf8_pkg_first_error_at, scanned, same, utf8_pkg_scalar_error_at, utf8_pkg_scalar_error_at.loop1]

/-- Starting at or past the end returns the length without decoding a byte. -/
theorem first_error_at_past_end (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2^32) (past : src.size ≤ start.toNat) :
    utf8_pkg_first_error_at src start (fuel + 1) = some src.size.toUInt32 := by
  have sizeEq : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have done_ : ¬start < UInt32.ofNat src.size := by
    change ¬start < src.size.toUInt32
    simp [UInt32.lt_iff_toNat_lt, sizeEq, Nat.not_lt.mpr past]
  obtain ⟨flag, block⟩ : ∃ flag, utf8_pkg_ascii_block src start fuel = some flag := by
    unfold utf8_pkg_ascii_block
    split <;> simp
  cases flag with
  | true =>
    have fits := ((ascii_block_iff src start fuel sizeFits).mp block).1
    omega
  | false =>
    have noBlock := mt (full_block src start sizeFits).mp (by omega)
    simp only [utf8_pkg_first_error_at, utf8_pkg_ascii_end, utf8_pkg_ascii_end.loop1, block, bind, Option.bind, pure, Pure.pure, Bool.false_eq_true, if_false, if_neg noBlock]
    simp [utf8_pkg_ascii_end.loop2, done_, utf8_pkg_scalar_error_at,
      utf8_pkg_scalar_error_at.loop1]

/-! ## The scans on empty input -/

/-- Nothing is ill-formed in an empty view, whatever the starting offset. -/
theorem first_error_at_empty (start : UInt32) (fuel : Nat) :
    utf8_pkg_first_error_at #[] start (fuel + 1) = some 0 := by
  exact first_error_at_past_end #[] start fuel (by decide) (Nat.zero_le _)

/-- An empty view holds zero scalar values. -/
theorem count_empty (fuel : Nat) :
    utf8_pkg_count #[] (fuel + 1) = some (.Ok 0) := by
  simp [utf8_pkg_count, utf8_pkg_count.loop1]

end Oak.Stdlib.Utf8
