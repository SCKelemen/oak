import Oak.Stdlib.StrconvParseLaws

/-!
# Oak.Stdlib.StrconvRoundtripLaws — unsigned decimal round trips

For every value of every unsigned width, parsing the bytes the formatter
wrote returns that value: `parse_uN (format_uN x) = Ok x`. The statement is
about the extracted formatter and the extracted parser composed, not about
either one's model.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Reading the leading `m` of the `n` digits of `v` gives `v` without its
`n - m` low digits. -/
theorem decimal_value_of_digits (src : Array UInt8) (s v n : Nat) (hv : v < 10 ^ n)
    (hb : ∀ j, j < n → src.getD (s + j) 0 = digit_byte v (n - 1 - j)) :
    ∀ m, m ≤ n → decimal_value src s m = v / 10 ^ (n - m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [decimal_value, Nat.sub_zero]
    exact (Nat.div_eq_of_lt hv).symm
  | succ m ih =>
    intro hm
    rw [decimal_value, ih (by omega), hb m (by omega), digit_byte_toNat]
    have he : n - m = (n - 1 - m) + 1 := by omega
    have hq : v / 10 ^ (n - m) = v / 10 ^ (n - 1 - m) / 10 := by
      rw [he, Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hn : n - (m + 1) = n - 1 - m := by omega
    rw [hq, hn]
    omega

/-- A bounded parse from `start` of exactly the digits of an in-bound value
returns it. -/
theorem parse_decimal_of_digits (text : Array UInt8) (start : UInt32) (cut limit : UInt64) (v fuel : Nat)
    (hsize : text.size < 4294967296) (hl : limit.toNat < 10)
    (hbound : cut.toNat * 10 + limit.toNat < 18446744073709551616) (hfuel : text.size < fuel)
    (hc : start.toNat < text.size) (hv : v < 10 ^ (text.size - start.toNat))
    (hle : v ≤ cut.toNat * 10 + limit.toNat)
    (hb : ∀ j, j < text.size - start.toNat →
      text.getD (start.toNat + j) 0 = digit_byte v (text.size - start.toNat - 1 - j)) :
    ∃ r, scan_decimal text start cut limit fuel = some r ∧
      finish r text.size.toUInt32 fuel = some (Result_u64_ParseError.Ok (UInt64.ofNat v)) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_decimal_spec text start cut limit fuel hsize hl hbound hfuel
  have hdv := decimal_value_of_digits text start.toNat v (text.size - start.toNat) hv hb
  have hdig : ∀ j, start.toNat ≤ j → j < text.size → IsDigit (text.getD j 0) := by
    intro j hj hj2
    have := hb (j - start.toNat) (by omega)
    have hp : start.toNat + (j - start.toNat) = j := by omega
    rw [hp] at this
    rw [this]
    exact digit_byte_is_digit _ _
  refine ⟨r, hr, ?_⟩
  rw [hres]
  cases res with
  | Ok v' =>
    obtain ⟨_, _, hval, _⟩ := hp
    rw [hdv _ (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.div_one] at hval
    rw [← hval, UInt64.ofNat_toNat]
  | Err e =>
    cases e with
    | Empty => simp only [Parsed] at hp; omega
    | InvalidDigit p => exact absurd (hdig p.toNat hp.1 hp.2.1) hp.2.2.1
    | OutOfRange =>
      obtain ⟨e, he0, he, _, _, hgt⟩ := hp
      rw [hdv (e - start.toNat + 1) (by omega)] at hgt
      have := Nat.div_le_self v (10 ^ (text.size - start.toNat - (e - start.toNat + 1)))
      omega

/-- The bytes a successful format wrote, taken as a view of their own. -/
theorem written_extract {dst out : Array UInt8} {v o c : Nat} (h : Written dst out v (o + c) o) :
    (out.extract o (o + c)).size = c ∧
      ∀ j, j < c → (out.extract o (o + c)).getD j 0 = digit_byte v (c - 1 - j) := by
  obtain ⟨hs, hb, _, _⟩ := format_u64_written h
  have hes := h.2.2.1
  have hsz : (out.extract o (o + c)).size = c := by
    rw [Array.size_extract]
    omega
  refine ⟨hsz, ?_⟩
  intro j hj
  rw [← hb j hj]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  have : j < min (o + c) out.size - o := by omega
  simp [this]

/-- `parse_u64 (format_u64 x) = Ok x` for every `u64`. -/
theorem format_parse_u64 (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, decimal_len_u64 value fuel = some c ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_u64 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_u64 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u64_ParseError.Ok value)) := by
  obtain ⟨c, hc, h1, h20, hv, _, hok, _⟩ := format_u64_exact dst offset value fuel hfuel hsize
  refine ⟨c, hc, ?_⟩
  intro hfit
  obtain ⟨out, hfmt, hw⟩ := hok hfit
  obtain ⟨hsz, hb⟩ := written_extract hw
  have hmax := value.toNat_lt
  obtain ⟨r, hr, hres⟩ := parse_decimal_of_digits (out.extract offset.toNat (offset.toNat + c.toNat))
    0 1844674407370955161 5 value.toNat fuel' (by rw [hsz]; omega) (by decide) (by decide) (by rw [hsz]; omega)
    (by rw [hsz]; exact h1) (by rw [hsz]; exact hv) (by change value.toNat ≤ 18446744073709551615; omega)
    (by rw [hsz]; simpa using hb)
  refine ⟨out, hfmt, ?_⟩
  unfold parse_u64
  simp only [bind, Option.bind, hr, hres, UInt64.ofNat_toNat]

/-- `parse_u32 (format_u32 x) = Ok x` for every `u32`. -/
theorem format_parse_u32 (dst : Array UInt8) (offset : UInt32) (value : UInt32) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, decimal_len_u64 value.toUInt64 fuel = some c ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_u32 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_u32 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u32_ParseError.Ok value)) := by
  obtain ⟨c, hc, h1, h20, hv, _, hok, _⟩ := format_u64_exact dst offset value.toUInt64 fuel hfuel hsize
  refine ⟨c, hc, ?_⟩
  intro hfit
  obtain ⟨out, hfmt, hw⟩ := hok hfit
  obtain ⟨hsz, hb⟩ := written_extract hw
  have hmax := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt32.toNat_toUInt64 value
  obtain ⟨r, hr, hres⟩ := parse_decimal_of_digits (out.extract offset.toNat (offset.toNat + c.toNat))
    0 429496729 5 value.toUInt64.toNat fuel' (by rw [hsz]; omega) (by decide) (by decide) (by rw [hsz]; omega)
    (by rw [hsz]; exact h1) (by rw [hsz]; exact hv)
    (by rw [hwide]; change value.toNat ≤ 4294967295; omega) (by rw [hsz]; simpa using hb)
  refine ⟨out, by rw [format_u32_eq]; exact hfmt, ?_⟩
  unfold parse_u32
  simp only [bind, Option.bind, hr, hres, UInt64.ofNat_toNat, pure]
  congr 2
  exact UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, hwide]; exact Nat.mod_eq_of_lt hmax)

/-- `parse_u16 (format_u16 x) = Ok x` for every `u16`. -/
theorem format_parse_u16 (dst : Array UInt8) (offset : UInt32) (value : UInt16) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, decimal_len_u64 value.toUInt64 fuel = some c ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_u16 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_u16 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u16_ParseError.Ok value)) := by
  obtain ⟨c, hc, h1, h20, hv, _, hok, _⟩ := format_u64_exact dst offset value.toUInt64 fuel hfuel hsize
  refine ⟨c, hc, ?_⟩
  intro hfit
  obtain ⟨out, hfmt, hw⟩ := hok hfit
  obtain ⟨hsz, hb⟩ := written_extract hw
  have hmax := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt16.toNat_toUInt64 value
  obtain ⟨r, hr, hres⟩ := parse_decimal_of_digits (out.extract offset.toNat (offset.toNat + c.toNat))
    0 6553 5 value.toUInt64.toNat fuel' (by rw [hsz]; omega) (by decide) (by decide) (by rw [hsz]; omega)
    (by rw [hsz]; exact h1) (by rw [hsz]; exact hv)
    (by rw [hwide]; change value.toNat ≤ 65535; omega) (by rw [hsz]; simpa using hb)
  refine ⟨out, by rw [format_u16_eq]; exact hfmt, ?_⟩
  unfold parse_u16
  simp only [bind, Option.bind, hr, hres, UInt64.ofNat_toNat, pure]
  congr 2
  exact UInt16.toNat_inj.mp (by rw [UInt64.toNat_toUInt16, hwide]; exact Nat.mod_eq_of_lt hmax)

/-- `parse_u8 (format_u8 x) = Ok x` for every `u8`. -/
theorem format_parse_u8 (dst : Array UInt8) (offset : UInt32) (value : UInt8) (fuel fuel' : Nat)
    (hfuel : 11 ≤ fuel) (hfuel' : 21 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, decimal_len_u64 value.toUInt64 fuel = some c ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_u8 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_u8 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u8_ParseError.Ok value)) := by
  obtain ⟨c, hc, h1, h20, hv, _, hok, _⟩ := format_u64_exact dst offset value.toUInt64 fuel hfuel hsize
  refine ⟨c, hc, ?_⟩
  intro hfit
  obtain ⟨out, hfmt, hw⟩ := hok hfit
  obtain ⟨hsz, hb⟩ := written_extract hw
  have hmax := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt8.toNat_toUInt64 value
  obtain ⟨r, hr, hres⟩ := parse_decimal_of_digits (out.extract offset.toNat (offset.toNat + c.toNat))
    0 25 5 value.toUInt64.toNat fuel' (by rw [hsz]; omega) (by decide) (by decide) (by rw [hsz]; omega)
    (by rw [hsz]; exact h1) (by rw [hsz]; exact hv)
    (by rw [hwide]; change value.toNat ≤ 255; omega) (by rw [hsz]; simpa using hb)
  refine ⟨out, by rw [format_u8_eq]; exact hfmt, ?_⟩
  unfold parse_u8
  simp only [bind, Option.bind, hr, hres, UInt64.ofNat_toNat, pure]
  congr 2
  exact UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, hwide]; exact Nat.mod_eq_of_lt hmax)

end Oak.Stdlib.Strconv
