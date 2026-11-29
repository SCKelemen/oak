import Oak.Stdlib.StrconvScanLaws

/-!
# Oak.Stdlib.StrconvParseLaws — whole-input unsigned decimal parsing

`parse_u64`, `parse_u32`, `parse_u16` and `parse_u8` are the completion of
one scan (`finish`). Their result is characterized for every input: which
inputs are accepted, with which exact value, and which input shape each
failure cause reports. The four shapes are mutually exclusive and cover
every byte sequence, so the characterization determines the result.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The contract of a decimal parse of the bytes from `start` to the end of
the input under the inclusive bound `bound`.

* `Ok v`: there is at least one byte from `start`, every one is a digit, and
  `v` is their exact decimal value, which does not exceed the bound.
* `Empty`: there is no byte at `start`.
* `InvalidDigit p`: byte `p` is the first non-digit at or after `start`, and
  the digits before it do not exceed the bound.
* `OutOfRange`: some run of digits from `start` is within the bound and the
  next digit takes it above the bound. -/
def Parsed (src : Array UInt8) (start bound : Nat) : Result_u64_ParseError → Prop
  | .Ok v => start < src.size ∧ (∀ j, start ≤ j → j < src.size → IsDigit (src.getD j 0)) ∧
      v.toNat = decimal_value src start (src.size - start) ∧ v.toNat ≤ bound
  | .Err .Empty => src.size ≤ start
  | .Err (.InvalidDigit p) => start ≤ p.toNat ∧ p.toNat < src.size ∧ ¬ IsDigit (src.getD p.toNat 0) ∧
      (∀ j, start ≤ j → j < p.toNat → IsDigit (src.getD j 0)) ∧
      decimal_value src start (p.toNat - start) ≤ bound
  | .Err .OutOfRange => ∃ e, start ≤ e ∧ e < src.size ∧ (∀ j, start ≤ j → j ≤ e → IsDigit (src.getD j 0)) ∧
      decimal_value src start (e - start) ≤ bound ∧ bound < decimal_value src start (e - start + 1)

/-- Completing a scan yields the parse contract from the scan's start. -/
theorem finish_spec (src : Array UInt8) (r : Scan) (start bound fuel : Nat) (hsize : src.size < 4294967296)
    (h : Scanned src start bound r) :
    ∃ res, finish r src.size.toUInt32 fuel = some res ∧ Parsed src start bound res := by
  have hn := size_toUInt32_toNat src hsize
  obtain ⟨hse, hall, hval, hle, hdig, hnone, hout⟩ := h
  unfold finish
  cases hstate : r.state with
  | Digits =>
    obtain ⟨h1, h2, h3⟩ := hdig hstate
    by_cases he : r.end_ = src.size.toUInt32
    · have hen : r.end_.toNat = src.size := by rw [he, hn]
      refine ⟨Result_u64_ParseError.Ok r.value, by simp [pure, he], ?_⟩
      exact ⟨by omega, fun j hj hj2 => hall j hj (by omega), by rw [hval, hen], hle⟩
    · have hen : r.end_.toNat < src.size := by
        have : r.end_.toNat ≠ src.size := fun hc => he (UInt32.toNat_inj.mp (by rw [hc, hn]))
        omega
      refine ⟨Result_u64_ParseError.Err (ParseError.InvalidDigit r.end_), by simp [pure, he], ?_⟩
      exact ⟨hse, hen, h3 hen, fun j hj hj2 => hall j hj hj2, by rw [← hval]; exact hle⟩
  | NoDigits =>
    obtain ⟨h1, h2⟩ := hnone hstate
    by_cases he : r.end_ ≥ src.size.toUInt32
    · have hz : src.size ≤ start := by
        have := UInt32.le_iff_toNat_le.mp he
        rw [hn, h1] at this
        exact this
      exact ⟨Result_u64_ParseError.Err ParseError.Empty, by simp [pure, he], hz⟩
    · have hpos : start < src.size := by
        have : ¬ (src.size.toUInt32.toNat ≤ r.end_.toNat) := fun hc => he (UInt32.le_iff_toNat_le.mpr hc)
        rw [hn, h1] at this
        omega
      refine ⟨Result_u64_ParseError.Err (ParseError.InvalidDigit r.end_), by simp [pure, he], ?_⟩
      refine ⟨by omega, by rw [h1]; exact hpos, by rw [h1]; exact h2 hpos, fun j hj hj2 => by omega, ?_⟩
      rw [h1]
      simp [decimal_value]
  | OutOfRange =>
    obtain ⟨h1, h2, h3⟩ := hout hstate
    refine ⟨Result_u64_ParseError.Err ParseError.OutOfRange, by simp [pure], ?_⟩
    refine ⟨r.end_.toNat, hse, h1, ?_, by rw [← hval]; exact hle, ?_⟩
    · intro j hj hj2
      by_cases hje : j = r.end_.toNat
      · rw [hje]; exact h2
      · exact hall j hj (by omega)
    · rw [decimal_value, ← hval]
      have hp : start + (r.end_.toNat - start) = r.end_.toNat := by omega
      rw [hp]
      exact h3

/-- A bounded parse from a position: `scan_decimal` there, completed by
`finish`. Every decimal parser is this with its own start and bound. -/
theorem parse_decimal_spec (src : Array UInt8) (start : UInt32) (cut limit : UInt64) (fuel : Nat)
    (hsize : src.size < 4294967296) (hl : limit.toNat < 10)
    (hbound : cut.toNat * 10 + limit.toNat < 18446744073709551616) (hfuel : src.size < fuel) :
    ∃ r res, scan_decimal src start cut limit fuel = some r ∧ finish r src.size.toUInt32 fuel = some res ∧
      Parsed src start.toNat (cut.toNat * 10 + limit.toNat) res := by
  obtain ⟨r, hr, hs⟩ := scan_decimal_spec src start cut limit fuel hsize hl hbound hfuel
  obtain ⟨res, hres, hp⟩ := finish_spec src r _ _ fuel hsize hs
  exact ⟨r, res, hr, hres, hp⟩

/-- `parse_u64` terminates on every input and its result satisfies the parse
contract with bound `2 ^ 64 - 1`: it never returns a wrapped value. -/
theorem parse_u64_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, parse_u64 src fuel = some res ∧ Parsed src 0 18446744073709551615 res := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_decimal_spec src 0 1844674407370955161 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨res, ?_, hp⟩
  unfold parse_u64
  simp only [bind, Option.bind, hr, hres]

/-- The narrower parsers return the bounded 64-bit result with its value
narrowed; the value is within the bound, so the narrowing is exact. -/
theorem parse_u32_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, Parsed src 0 4294967295 res ∧ parse_u32 src fuel = some (match res with
      | .Ok v => Result_u32_ParseError.Ok v.toUInt32
      | .Err e => Result_u32_ParseError.Err e) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_decimal_spec src 0 429496729 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨res, hp, ?_⟩
  unfold parse_u32
  simp only [bind, pure, Option.bind, hr, hres]
  cases res <;> rfl

theorem parse_u16_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, Parsed src 0 65535 res ∧ parse_u16 src fuel = some (match res with
      | .Ok v => Result_u16_ParseError.Ok v.toUInt16
      | .Err e => Result_u16_ParseError.Err e) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_decimal_spec src 0 6553 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨res, hp, ?_⟩
  unfold parse_u16
  simp only [bind, pure, Option.bind, hr, hres]
  cases res <;> rfl

theorem parse_u8_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, Parsed src 0 255 res ∧ parse_u8 src fuel = some (match res with
      | .Ok v => Result_u8_ParseError.Ok v.toUInt8
      | .Err e => Result_u8_ParseError.Err e) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_decimal_spec src 0 25 5 fuel hsize (by decide) (by decide) hfuel
  refine ⟨res, hp, ?_⟩
  unfold parse_u8
  simp only [bind, pure, Option.bind, hr, hres]
  cases res <;> rfl

end Oak.Stdlib.Strconv
