import Oak.Stdlib.StrconvSignedLaws

/-!
# Oak.Stdlib.StrconvSignedRoundtripLaws — signed decimal round trips

For every value of every signed width, parsing the bytes the formatter wrote
returns that value, including the minimum, whose magnitude exists only in
the unsigned type. The same theorems bound the output length by the
published maximum of each type.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- A byte of a view taken out of a larger buffer. -/
theorem extract_getD (a : Array UInt8) (o n j : Nat) (hn : o + n ≤ a.size) (hj : j < n) :
    (a.extract o (o + n)).getD j 0 = a.getD (o + j) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  have : j < min (o + n) a.size - o := by omega
  simp [this]

theorem extract_size (a : Array UInt8) (o n : Nat) (hn : o + n ≤ a.size) : (a.extract o (o + n)).size = n := by
  rw [Array.size_extract]
  omega

/-- A signed parse of `-` followed by exactly the digits of an in-bound
magnitude returns the magnitude's two's-complement negation. -/
theorem signed_parse_of_negative_text (text : Array UInt8) (cut : UInt64) (m fuel : Nat)
    (hsize : text.size < 4294967296) (hbound : cut.toNat * 10 + 8 < 18446744073709551616)
    (hfuel : text.size < fuel) (h1 : 1 < text.size) (hminus : text.getD 0 0 = 45)
    (hv : m < 10 ^ (text.size - 1)) (hle : m ≤ cut.toNat * 10 + 8)
    (hb : ∀ j, j < text.size - 1 → text.getD (1 + j) 0 = digit_byte m (text.size - 1 - 1 - j)) :
    ∃ r, scan_signed text 0 cut fuel = some r ∧
      finish r text.size.toUInt32 fuel = some (Result_u64_ParseError.Ok (0 - UInt64.ofNat m)) := by
  have hn := size_toUInt32_toNat text hsize
  obtain ⟨r, hr, hres⟩ := parse_decimal_of_digits text (0 + 1) cut 8 m fuel hsize (by decide)
    (by change cut.toNat * 10 + 8 < _; exact hbound) hfuel (by change 1 < text.size; exact h1)
    (by change m < 10 ^ (text.size - 1); exact hv) (by change m ≤ cut.toNat * 10 + 8; exact hle)
    (by
      intro j hj
      change text.getD (1 + j) 0 = digit_byte m (text.size - 1 - 1 - j)
      exact hb j hj)
  have hlt : (0 : UInt32) < text.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by rw [hn]; change 0 < text.size; omega)
  refine ⟨{ value := 0 - r.value, end_ := r.end_, state := r.state }, ?_, ?_⟩
  · unfold scan_signed
    simp only [bind, pure, Option.bind, hlt, decide_true, Bool.true_and, UInt32.toNat_zero, hminus,
      beq_self_eq_true, ite_true, hr]
  · rw [finish_value, hres, ← finish_ok_value r _ _ _ hres]
    rfl

/-- A signed parse of exactly the digits of an in-bound value returns it. -/
theorem signed_parse_of_digits_text (text : Array UInt8) (cut : UInt64) (v fuel : Nat)
    (hsize : text.size < 4294967296) (hbound : cut.toNat * 10 + 8 < 18446744073709551616)
    (hfuel : text.size < fuel) (h1 : 0 < text.size)
    (hv : v < 10 ^ text.size) (hle : v ≤ cut.toNat * 10 + 7)
    (hb : ∀ j, j < text.size → text.getD j 0 = digit_byte v (text.size - 1 - j)) :
    ∃ r, scan_signed text 0 cut fuel = some r ∧
      finish r text.size.toUInt32 fuel = some (Result_u64_ParseError.Ok (UInt64.ofNat v)) := by
  obtain ⟨r, hr, hres⟩ := parse_decimal_of_digits text 0 cut 7 v fuel hsize (by decide)
    (by change cut.toNat * 10 + 7 < _; omega) hfuel (by change 0 < text.size; exact h1)
    (by change v < 10 ^ (text.size - 0); exact hv) (by change v ≤ cut.toNat * 10 + 7; exact hle)
    (by
      intro j hj
      change text.getD (0 + j) 0 = digit_byte v (text.size - 0 - 1 - j)
      rw [Nat.zero_add]
      exact hb j (by omega))
  have hfirst : (text.getD (0 : UInt32).toNat 0 == 45) = false := by
    have := digit_byte_is_digit v (text.size - 1 - 0)
    rw [← hb 0 h1] at this
    cases hx : (text.getD (0 : UInt32).toNat 0 == 45)
    · rfl
    · have he : text.getD 0 0 = 45 := by simpa using hx
      rw [he] at this
      exact absurd this.1 (by decide)
  refine ⟨r, ?_, hres⟩
  unfold scan_signed
  simp only [bind, pure, Option.bind, hfirst, Bool.and_false, Bool.false_eq_true, ite_false, hr]

/-- The round trip at the level every signed width shares: `format_i64`
followed by a signed parse under the bound pair of `cut` returns the
value's bits, for any value whose magnitude that pair admits, in at most `d`
bytes when the magnitude has fewer than `d` digits. -/
theorem format_i64_parse_bits (dst : Array UInt8) (offset : UInt32) (value : Int64) (cut : UInt64)
    (d fuel fuel' : Nat) (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296)
    (hbound : cut.toNat * 10 + 8 < 18446744073709551616) (hd : d ≤ 20) (hd2 : 2 ≤ d)
    (hneg : value < 0 → (0 - value.toUInt64).toNat ≤ cut.toNat * 10 + 8 ∧ (0 - value.toUInt64).toNat < 10 ^ (d - 1))
    (hpos : ¬ value < 0 → value.toUInt64.toNat ≤ cut.toNat * 10 + 7 ∧ value.toUInt64.toNat < 10 ^ d) :
    ∃ n : UInt32, n.toNat ≤ d ∧
      (offset.toNat + n.toNat ≤ dst.size →
        ∃ out, format_i64 dst offset value fuel = some (Result_u32_FormatError.Ok n, out) ∧
          ∃ r, scan_signed (out.extract offset.toNat (offset.toNat + n.toNat)) 0 cut fuel' = some r ∧
            finish r (out.extract offset.toNat (offset.toNat + n.toNat)).size.toUInt32 fuel' =
              some (Result_u64_ParseError.Ok value.toUInt64)) ∧
      (dst.size < offset.toNat + n.toNat →
        format_i64 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  by_cases hsign : value < 0
  · obtain ⟨hmle, hmd⟩ := hneg hsign
    obtain ⟨c, _, h1, _, hv, hlow, hc1, hok, herr⟩ := format_i64_negative dst offset value fuel hsign hfuel hsize
    have hcd := count_bound (0 - value.toUInt64).toNat c.toNat 0 (d - 1) hlow (by simpa using hmd) (by omega)
    refine ⟨c + 1, by rw [hc1]; omega, ?_, ?_⟩
    · intro hfit
      rw [hc1] at hfit
      obtain ⟨out, hfmt, hs, hminus, hb, _⟩ := hok (by omega)
      have hsz := extract_size out offset.toNat (c.toNat + 1) (by rw [hs]; omega)
      rw [hc1]
      obtain ⟨r, hr, hres⟩ := signed_parse_of_negative_text (out.extract offset.toNat (offset.toNat + (c.toNat + 1)))
        cut (0 - value.toUInt64).toNat fuel' (by rw [hsz]; omega) hbound (by rw [hsz]; omega) (by rw [hsz]; omega)
        (by rw [extract_getD out _ _ 0 (by rw [hs]; omega) (by omega)]; exact hminus)
        (by rw [hsz]; exact hv) hmle
        (by
          intro j hj
          rw [hsz] at hj
          rw [hsz, extract_getD out _ _ (1 + j) (by rw [hs]; omega) (by omega)]
          have := hb j (by omega)
          have he : offset.toNat + (1 + j) = offset.toNat + 1 + j := by omega
          rw [he, this]
          congr 1)
      refine ⟨out, hfmt, r, hr, ?_⟩
      rw [hres, UInt64.ofNat_toNat]
      congr 2
      bv_decide (config := { timeout := 120 })
    · intro hsmall
      rw [hc1] at hsmall
      exact herr (by omega)
  · obtain ⟨hvle, hvd⟩ := hpos hsign
    obtain ⟨c, _, h1, _, hv, hlow, hok, herr⟩ := format_u64_exact dst offset value.toUInt64 fuel hfuel hsize
    have hcd := count_bound value.toUInt64.toNat c.toNat 0 d hlow (by simpa using hvd) (by omega)
    refine ⟨c, by omega, ?_, ?_⟩
    · intro hfit
      obtain ⟨out, hfmt, hw⟩ := hok hfit
      obtain ⟨hsz, hb⟩ := written_extract hw
      obtain ⟨r, hr, hres⟩ := signed_parse_of_digits_text (out.extract offset.toNat (offset.toNat + c.toNat))
        cut value.toUInt64.toNat fuel' (by rw [hsz]; omega) hbound (by rw [hsz]; omega) (by rw [hsz]; omega)
        (by rw [hsz]; exact hv) hvle (by rw [hsz]; exact hb)
      refine ⟨out, by rw [format_i64_nonneg _ _ _ _ hsign]; exact hfmt, r, hr, ?_⟩
      rw [hres, UInt64.ofNat_toNat]
    · intro hsmall
      rw [format_i64_nonneg _ _ _ _ hsign]
      exact herr hsmall

/-- `parse_i64 (format_i64 x) = Ok x` for every `i64`, in at most 20 bytes. -/
theorem format_parse_i64 (dst : Array UInt8) (offset : UInt32) (value : Int64) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ n : UInt32, n.toNat ≤ 20 ∧
      (offset.toNat + n.toNat ≤ dst.size →
        ∃ out, format_i64 dst offset value fuel = some (Result_u32_FormatError.Ok n, out) ∧
          parse_i64 (out.extract offset.toNat (offset.toNat + n.toNat)) fuel' =
            some (Result_i64_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + n.toNat →
        format_i64 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨n, hn, hok, herr⟩ := format_i64_parse_bits dst offset value 922337203685477580 20 fuel fuel'
    hfuel hfuel' hsize (by decide) (by omega) (by omega)
    (by
      intro h
      have hm : (0 - value.toUInt64) ≤ 9223372036854775808 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change (0 - value.toUInt64).toNat ≤ 9223372036854775808 at this
      exact ⟨by change _ ≤ 9223372036854775808; exact this, by omega⟩)
    (by
      intro h
      have hm : value.toUInt64 ≤ 9223372036854775807 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change value.toUInt64.toNat ≤ 9223372036854775807 at this
      exact ⟨by change _ ≤ 9223372036854775807; exact this, by omega⟩)
  refine ⟨n, hn, ?_, herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, hfmt, ?_⟩
  unfold parse_i64
  simp only [bind, pure, Option.bind, hr, hres, Int64.toInt64_toUInt64]

/-- `parse_i32 (format_i32 x) = Ok x` for every `i32`, in at most 11 bytes. -/
theorem format_parse_i32 (dst : Array UInt8) (offset : UInt32) (value : Int32) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ n : UInt32, n.toNat ≤ 11 ∧
      (offset.toNat + n.toNat ≤ dst.size →
        ∃ out, format_i32 dst offset value fuel = some (Result_u32_FormatError.Ok n, out) ∧
          parse_i32 (out.extract offset.toNat (offset.toNat + n.toNat)) fuel' =
            some (Result_i32_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + n.toNat →
        format_i32 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨n, hn, hok, herr⟩ := format_i64_parse_bits dst offset value.toInt64 214748364 11 fuel fuel'
    hfuel hfuel' hsize (by decide) (by omega) (by omega)
    (by
      intro h
      have hm : (0 - value.toInt64.toUInt64) ≤ 2147483648 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change (0 - value.toInt64.toUInt64).toNat ≤ 2147483648 at this
      exact ⟨by change _ ≤ 2147483648; exact this, by omega⟩)
    (by
      intro h
      have hm : value.toInt64.toUInt64 ≤ 2147483647 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change value.toInt64.toUInt64.toNat ≤ 2147483647 at this
      exact ⟨by change _ ≤ 2147483647; exact this, by omega⟩)
  refine ⟨n, hn, ?_, by rw [format_i32_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_i32_eq]; exact hfmt, ?_⟩
  unfold parse_i32
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  bv_decide (config := { timeout := 120 })

/-- `parse_i16 (format_i16 x) = Ok x` for every `i16`, in at most 6 bytes. -/
theorem format_parse_i16 (dst : Array UInt8) (offset : UInt32) (value : Int16) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ n : UInt32, n.toNat ≤ 6 ∧
      (offset.toNat + n.toNat ≤ dst.size →
        ∃ out, format_i16 dst offset value fuel = some (Result_u32_FormatError.Ok n, out) ∧
          parse_i16 (out.extract offset.toNat (offset.toNat + n.toNat)) fuel' =
            some (Result_i16_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + n.toNat →
        format_i16 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨n, hn, hok, herr⟩ := format_i64_parse_bits dst offset value.toInt64 3276 6 fuel fuel'
    hfuel hfuel' hsize (by decide) (by omega) (by omega)
    (by
      intro h
      have hm : (0 - value.toInt64.toUInt64) ≤ 32768 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change (0 - value.toInt64.toUInt64).toNat ≤ 32768 at this
      exact ⟨by change _ ≤ 32768; exact this, by omega⟩)
    (by
      intro h
      have hm : value.toInt64.toUInt64 ≤ 32767 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change value.toInt64.toUInt64.toNat ≤ 32767 at this
      exact ⟨by change _ ≤ 32767; exact this, by omega⟩)
  refine ⟨n, hn, ?_, by rw [format_i16_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_i16_eq]; exact hfmt, ?_⟩
  unfold parse_i16
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  bv_decide (config := { timeout := 120 })

/-- `parse_i8 (format_i8 x) = Ok x` for every `i8`, in at most 4 bytes. -/
theorem format_parse_i8 (dst : Array UInt8) (offset : UInt32) (value : Int8) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ n : UInt32, n.toNat ≤ 4 ∧
      (offset.toNat + n.toNat ≤ dst.size →
        ∃ out, format_i8 dst offset value fuel = some (Result_u32_FormatError.Ok n, out) ∧
          parse_i8 (out.extract offset.toNat (offset.toNat + n.toNat)) fuel' =
            some (Result_i8_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + n.toNat →
        format_i8 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨n, hn, hok, herr⟩ := format_i64_parse_bits dst offset value.toInt64 12 4 fuel fuel'
    hfuel hfuel' hsize (by decide) (by omega) (by omega)
    (by
      intro h
      have hm : (0 - value.toInt64.toUInt64) ≤ 128 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change (0 - value.toInt64.toUInt64).toNat ≤ 128 at this
      exact ⟨by change _ ≤ 128; exact this, by omega⟩)
    (by
      intro h
      have hm : value.toInt64.toUInt64 ≤ 127 := by bv_decide (config := { timeout := 120 })
      have := UInt64.le_iff_toNat_le.mp hm
      change value.toInt64.toUInt64.toNat ≤ 127 at this
      exact ⟨by change _ ≤ 127; exact this, by omega⟩)
  refine ⟨n, hn, ?_, by rw [format_i8_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_i8_eq]; exact hfmt, ?_⟩
  unfold parse_i8
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  bv_decide (config := { timeout := 120 })

end Oak.Stdlib.Strconv
