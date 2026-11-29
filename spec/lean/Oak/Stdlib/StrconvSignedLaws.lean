import Oak.Stdlib.StrconvRoundtripLaws
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.StrconvSignedLaws — signed decimal formatting and parsing

A signed number is an optional `-` and the decimal digits of its magnitude.
The magnitude is formed and bounded in `u64`, where the magnitude of the
minimum is representable, so neither direction negates in the signed type.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Formatting -/

/-- A non-negative value is formatted as the unsigned value with its bits. -/
theorem format_i64_nonneg (dst : Array UInt8) (offset : UInt32) (value : Int64) (fuel : Nat)
    (h : ¬ value < 0) : format_i64 dst offset value fuel = format_u64 dst offset value.toUInt64 fuel := by
  unfold format_i64
  simp only [h, decide_false, Bool.false_eq_true, ite_false, bind, pure, Option.bind]
  cases format_u64 dst offset value.toUInt64 fuel <;> rfl

/-- The complete behavior of `format_i64` on a negative value. With `c` the
digit count of the magnitude: when `c + 1` bytes fit at `offset` the result
is `Ok (c + 1)`, byte `offset` is `-`, the magnitude's digits follow, and
every other byte is the input's; otherwise the result is `BufferTooSmall`
and the destination is the input destination. -/
theorem format_i64_negative (dst : Array UInt8) (offset : UInt32) (value : Int64) (fuel : Nat)
    (h : value < 0) (hfuel : 11 ≤ fuel) (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, decimal_len_u64 (0 - value.toUInt64) fuel = some c ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 20 ∧
      (0 - value.toUInt64).toNat < 10 ^ c.toNat ∧
      (c.toNat = 1 ∨ 10 ^ (c.toNat - 1) ≤ (0 - value.toUInt64).toNat) ∧
      (c + 1).toNat = c.toNat + 1 ∧
      (offset.toNat + c.toNat + 1 ≤ dst.size →
        ∃ out, format_i64 dst offset value fuel = some (Result_u32_FormatError.Ok (c + 1), out) ∧
          out.size = dst.size ∧ out.getD offset.toNat 0 = 45 ∧
          (∀ j, j < c.toNat →
            out.getD (offset.toNat + 1 + j) 0 = digit_byte (0 - value.toUInt64).toNat (c.toNat - 1 - j)) ∧
          (∀ k, k < offset.toNat ∨ offset.toNat + c.toNat + 1 ≤ k → out[k]? = dst[k]?)) ∧
      (dst.size < offset.toNat + c.toNat + 1 →
        format_i64 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨c, hc, h1, h20, hv, hlow⟩ := decimal_len_u64_spec (0 - value.toUInt64) fuel
  have hn := size_toUInt32_toNat dst hsize
  have hc1 : (c + 1).toNat = c.toNat + 1 := by
    rw [UInt32.toNat_add]
    exact Nat.mod_eq_of_lt (by change c.toNat + 1 < 4294967296; omega)
  refine ⟨c, hc, h1, h20, hv, hlow, hc1, ?_, ?_⟩
  · intro hfit
    have ho : offset ≤ dst.size.toUInt32 := UInt32.le_iff_toNat_le.mpr (by rw [hn]; omega)
    have hcnt : c < dst.size.toUInt32 - offset := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ ho, hn]; omega
    have hend : (offset + c + 1).toNat = offset.toNat + c.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_add]
      change ((offset.toNat + c.toNat) % 4294967296 + 1) % 4294967296 = _
      omega
    obtain ⟨out, hw, hwr⟩ := write_decimal_exact (dst.setIfInBounds offset.toNat 45) (offset + c + 1)
      (0 - value.toUInt64) c.toNat fuel hv hlow h1 h20 (by rw [hend]; omega)
      (by rw [hend, Array.size_setIfInBounds]; exact hfit) hfuel
    rw [hend] at hwr
    have he : offset.toNat + c.toNat + 1 - c.toNat = offset.toNat + 1 := by omega
    rw [he] at hwr
    have he2 : offset.toNat + c.toNat + 1 = offset.toNat + 1 + c.toNat := by omega
    rw [he2] at hwr
    obtain ⟨hs, hb, _, hf⟩ := format_u64_written hwr
    refine ⟨out, ?_, by rw [hs, Array.size_setIfInBounds], ?_, hb, ?_⟩
    · unfold format_i64
      simp only [h, decide_true, ite_true, bind, pure, Option.bind, hc, ho, hcnt, Bool.and_self, hw]
    · have := hf offset.toNat (Or.inl (by omega))
      have hlt : offset.toNat < dst.size := by omega
      simp [Array.getD_eq_getD_getElem?, this, Array.getElem?_setIfInBounds_self_of_lt hlt]
    · intro k hk
      have hne : offset.toNat ≠ k := by omega
      rw [hf k (by omega), Array.getElem?_setIfInBounds_ne hne]
  · intro hsmall
    unfold format_i64
    by_cases ho : offset ≤ dst.size.toUInt32
    · have hcnt : ¬ (c < dst.size.toUInt32 - offset) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ ho, hn]
        have := UInt32.le_iff_toNat_le.mp ho
        rw [hn] at this
        omega
      simp only [h, decide_true, ite_true, bind, pure, Option.bind, hc, ho, hcnt, decide_false,
        Bool.and_false, Bool.false_eq_true, ite_false]
    · simp only [h, decide_true, ite_true, bind, pure, Option.bind, hc, ho, decide_false,
        Bool.false_and, Bool.false_eq_true, ite_false]

/-- The narrower signed formatters are `format_i64` of the widened value. -/
theorem format_i32_eq (dst : Array UInt8) (offset : UInt32) (value : Int32) (fuel : Nat) :
    format_i32 dst offset value fuel = format_i64 dst offset value.toInt64 fuel := by
  unfold format_i32
  cases format_i64 dst offset value.toInt64 fuel <;> rfl

theorem format_i16_eq (dst : Array UInt8) (offset : UInt32) (value : Int16) (fuel : Nat) :
    format_i16 dst offset value fuel = format_i64 dst offset value.toInt64 fuel := by
  unfold format_i16
  cases format_i64 dst offset value.toInt64 fuel <;> rfl

theorem format_i8_eq (dst : Array UInt8) (offset : UInt32) (value : Int8) (fuel : Nat) :
    format_i8 dst offset value fuel = format_i64 dst offset value.toInt64 fuel := by
  unfold format_i8
  cases format_i64 dst offset value.toInt64 fuel <;> rfl

/-! ## The magnitude as an integer -/

/-- A magnitude below `2 ^ 63` read back as `i64` is itself. -/
theorem magnitude_toInt_nonneg (m : UInt64) (h : m.toNat < 9223372036854775808) :
    m.toInt64.toInt = (m.toNat : Int) := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_bmod]
  have : m.toBitVec.toNat = m.toNat := rfl
  rw [this]
  simp only [Int.bmod]
  omega

/-- A magnitude of at most `2 ^ 63`, negated in `u64` and read back as
`i64`, is the negative integer: the parser's negation never wraps. -/
theorem magnitude_toInt_neg (m : UInt64) (h : m.toNat ≤ 9223372036854775808) :
    ((0 : UInt64) - m).toInt64.toInt = -(m.toNat : Int) := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_bmod]
  have : ((0 : UInt64) - m).toBitVec.toNat = ((0 : UInt64) - m).toNat := rfl
  rw [this, UInt64.toNat_sub]
  have hm := m.toNat_lt
  simp only [Int.bmod]
  change (if ((((2 ^ 64 - m.toNat + (0 : UInt64).toNat) % 2 ^ 64 : Nat) : Int) % ((2 ^ 64 : Nat) : Int)) <
    (((2 ^ 64 : Nat) : Int) + 1) / 2 then _ else _) = _
  simp only [UInt64.toNat_zero]
  omega

/-! ## Parsing -/

/-- `finish` reads the value only on success, so replacing a scan's value
replaces the success payload and nothing else. -/
theorem finish_value (r : Scan) (w : UInt64) (n : UInt32) (fuel : Nat) :
    finish { value := w, end_ := r.end_, state := r.state } n fuel =
      (finish r n fuel).map (fun res => match res with
        | .Ok _ => Result_u64_ParseError.Ok w
        | .Err e => Result_u64_ParseError.Err e) := by
  unfold finish
  simp only [pure, Option.map]
  cases r.state <;> simp only <;> split <;> rfl

/-- A successful `finish` returns the scan's own value. -/
theorem finish_ok_value (r : Scan) (n : UInt32) (fuel : Nat) (v : UInt64)
    (h : finish r n fuel = some (Result_u64_ParseError.Ok v)) : v = r.value := by
  unfold finish at h
  simp only [pure, Option.some.injEq] at h
  cases hs : r.state <;> rw [hs] at h <;> simp only at h
  · split at h <;> cases h
    rfl
  · split at h <;> cases h
  · cases h

/-- The complete behavior of a signed whole-input parse for the bound pair
`cut * 10 + 7` (no sign) and `cut * 10 + 8` (after `-`). When the input
begins with `-`, the bytes after it are parsed as an unsigned number under
the larger bound and the result is its two's-complement negation; otherwise
the whole input is parsed under the smaller bound. A leading `+` is
therefore an `InvalidDigit 0`. -/
theorem signed_parse_spec (src : Array UInt8) (cut : UInt64) (fuel : Nat)
    (hsize : src.size < 4294967296) (hbound : cut.toNat * 10 + 8 < 18446744073709551616)
    (hfuel : src.size < fuel) :
    ∃ r res, scan_signed src 0 cut fuel = some r ∧
      ((0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 1 (cut.toNat * 10 + 8) res ∧
          finish r src.size.toUInt32 fuel = some (match res with
            | .Ok m => Result_u64_ParseError.Ok (0 - m)
            | .Err e => Result_u64_ParseError.Err e)) ∧
      (¬ (0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 0 (cut.toNat * 10 + 7) res ∧ finish r src.size.toUInt32 fuel = some res) := by
  have hn := size_toUInt32_toNat src hsize
  by_cases hneg : 0 < src.size ∧ src.getD 0 0 = 45
  · obtain ⟨r, res, hr, hres, hp⟩ := parse_decimal_spec src (0 + 1) cut 8 fuel hsize (by decide)
      (by change cut.toNat * 10 + 8 < _; exact hbound) hfuel
    have hlt : (0 : UInt32) < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by rw [hn]; exact hneg.1)
    refine ⟨{ value := 0 - r.value, end_ := r.end_, state := r.state }, res, ?_, ?_, fun h => absurd hneg h⟩
    · unfold scan_signed
      simp only [bind, pure, Option.bind, hlt, decide_true, Bool.true_and, UInt32.toNat_zero, hneg.2,
        beq_self_eq_true, ite_true, hr]
    · intro _
      refine ⟨hp, ?_⟩
      rw [finish_value, hres]
      cases res with
      | Ok v => rw [finish_ok_value r _ _ v hres]; rfl
      | Err e => rfl
  · obtain ⟨r, res, hr, hres, hp⟩ := parse_decimal_spec src 0 cut 7 fuel hsize (by decide)
      (by change cut.toNat * 10 + 7 < _; omega) hfuel
    have hcond : ((decide ((0 : UInt32) < src.size.toUInt32)) && (src.getD (0 : UInt32).toNat 0 == 45)) = false := by
      cases hx : ((decide ((0 : UInt32) < src.size.toUInt32)) && (src.getD (0 : UInt32).toNat 0 == 45))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt32.toNat_zero] at hx
        have := UInt32.lt_iff_toNat_lt.mp hx.1
        rw [hn] at this
        exact hneg ⟨this, hx.2⟩
    refine ⟨r, res, ?_, fun h => absurd h hneg, fun _ => ⟨hp, hres⟩⟩
    unfold scan_signed
    simp only [bind, pure, Option.bind, hcond, Bool.false_eq_true, ite_false, hr]

/-- `parse_i64` terminates on every input; its result is the signed
contract at the bounds `2 ^ 63 - 1` and `2 ^ 63` read as `i64` bits. With
`magnitude_toInt_nonneg` and `magnitude_toInt_neg` the accepted value is
exactly the integer the text denotes. -/
theorem parse_i64_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res : Result_u64_ParseError,
      ((0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 1 9223372036854775808 res ∧ parse_i64 src fuel = some (match res with
          | .Ok m => Result_i64_ParseError.Ok (0 - m).toInt64
          | .Err e => Result_i64_ParseError.Err e)) ∧
      (¬ (0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 0 9223372036854775807 res ∧ parse_i64 src fuel = some (match res with
          | .Ok m => Result_i64_ParseError.Ok m.toInt64
          | .Err e => Result_i64_ParseError.Err e)) := by
  obtain ⟨r, res, hr, hn, hp⟩ := signed_parse_spec src 922337203685477580 fuel hsize (by decide) hfuel
  refine ⟨res, ?_, ?_⟩
  · intro h
    obtain ⟨hpar, hfin⟩ := hn h
    refine ⟨hpar, ?_⟩
    unfold parse_i64
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl
  · intro h
    obtain ⟨hpar, hfin⟩ := hp h
    refine ⟨hpar, ?_⟩
    unfold parse_i64
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl

theorem parse_i32_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res : Result_u64_ParseError,
      ((0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 1 2147483648 res ∧ parse_i32 src fuel = some (match res with
          | .Ok m => Result_i32_ParseError.Ok (0 - m).toInt64.toInt32
          | .Err e => Result_i32_ParseError.Err e)) ∧
      (¬ (0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 0 2147483647 res ∧ parse_i32 src fuel = some (match res with
          | .Ok m => Result_i32_ParseError.Ok m.toInt64.toInt32
          | .Err e => Result_i32_ParseError.Err e)) := by
  obtain ⟨r, res, hr, hn, hp⟩ := signed_parse_spec src 214748364 fuel hsize (by decide) hfuel
  refine ⟨res, ?_, ?_⟩
  · intro h
    obtain ⟨hpar, hfin⟩ := hn h
    refine ⟨hpar, ?_⟩
    unfold parse_i32
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl
  · intro h
    obtain ⟨hpar, hfin⟩ := hp h
    refine ⟨hpar, ?_⟩
    unfold parse_i32
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl

theorem parse_i16_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res : Result_u64_ParseError,
      ((0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 1 32768 res ∧ parse_i16 src fuel = some (match res with
          | .Ok m => Result_i16_ParseError.Ok (0 - m).toInt64.toInt16
          | .Err e => Result_i16_ParseError.Err e)) ∧
      (¬ (0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 0 32767 res ∧ parse_i16 src fuel = some (match res with
          | .Ok m => Result_i16_ParseError.Ok m.toInt64.toInt16
          | .Err e => Result_i16_ParseError.Err e)) := by
  obtain ⟨r, res, hr, hn, hp⟩ := signed_parse_spec src 3276 fuel hsize (by decide) hfuel
  refine ⟨res, ?_, ?_⟩
  · intro h
    obtain ⟨hpar, hfin⟩ := hn h
    refine ⟨hpar, ?_⟩
    unfold parse_i16
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl
  · intro h
    obtain ⟨hpar, hfin⟩ := hp h
    refine ⟨hpar, ?_⟩
    unfold parse_i16
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl

theorem parse_i8_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res : Result_u64_ParseError,
      ((0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 1 128 res ∧ parse_i8 src fuel = some (match res with
          | .Ok m => Result_i8_ParseError.Ok (0 - m).toInt64.toInt8
          | .Err e => Result_i8_ParseError.Err e)) ∧
      (¬ (0 < src.size ∧ src.getD 0 0 = 45) →
        Parsed src 0 127 res ∧ parse_i8 src fuel = some (match res with
          | .Ok m => Result_i8_ParseError.Ok m.toInt64.toInt8
          | .Err e => Result_i8_ParseError.Err e)) := by
  obtain ⟨r, res, hr, hn, hp⟩ := signed_parse_spec src 12 fuel hsize (by decide) hfuel
  refine ⟨res, ?_, ?_⟩
  · intro h
    obtain ⟨hpar, hfin⟩ := hn h
    refine ⟨hpar, ?_⟩
    unfold parse_i8
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl
  · intro h
    obtain ⟨hpar, hfin⟩ := hp h
    refine ⟨hpar, ?_⟩
    unfold parse_i8
    simp only [bind, pure, Option.bind, hr, hfin]
    cases res <;> rfl

end Oak.Stdlib.Strconv
