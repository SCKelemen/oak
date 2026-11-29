import Oak.Stdlib.StrconvRadixLaws
import Oak.Stdlib.StrconvParseLaws
import Oak.Stdlib.StrconvSignedRoundtripLaws

/-!
# Oak.Stdlib.StrconvHexLaws — hexadecimal and binary entry points

The per-width hexadecimal and binary formatters are `format_radix` with a
fixed shift, mask, and symbol table; the hexadecimal parsers are one scan
(`scan_hex`) completed by `finish`. This file states the formatters' exact
behavior and maxima, characterizes the hexadecimal scanner and parsers for
every input, and proves `parse_hex_uN (format_hex_uN x) = Ok x` in both
letter cases.
-/

namespace Oak.Stdlib.Strconv
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## Symbol tables -/

/-- The value of a hexadecimal digit byte of either case; 16 for any other
byte. -/
def hex_digit_value (b : UInt8) : Nat :=
  if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then b.toNat - 48
  else if 97 ≤ b.toNat ∧ b.toNat ≤ 102 then b.toNat - 87
  else if 65 ≤ b.toNat ∧ b.toNat ≤ 70 then b.toNat - 55
  else 16

/-- The byte is a hexadecimal digit of either case. -/
def IsHexDigit (b : UInt8) : Prop := hex_digit_value b < 16

theorem hex_digit_value_le (b : UInt8) : hex_digit_value b ≤ 16 := by
  unfold hex_digit_value
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- The lowercase table maps each digit to a byte with that value. -/
theorem digits_lower_value : ∀ d, d < 16 → hex_digit_value (DIGITS_LOWER.getD d 0) = d := by decide

/-- The uppercase table maps each digit to a byte with that value. -/
theorem digits_upper_value : ∀ d, d < 16 → hex_digit_value (DIGITS_UPPER.getD d 0) = d := by decide

/-- The lowercase table is `0`–`9` then `a`–`f`. -/
theorem digits_lower_bytes : ∀ d, d < 16 →
    (DIGITS_LOWER.getD d 0).toNat = if d < 10 then 48 + d else 87 + d := by decide

/-- The uppercase table is `0`–`9` then `A`–`F`. -/
theorem digits_upper_bytes : ∀ d, d < 16 →
    (DIGITS_UPPER.getD d 0).toNat = if d < 10 then 48 + d else 55 + d := by decide

/-- The binary formatters use the first two symbols, `0` and `1`. -/
theorem digits_binary_bytes : ∀ d, d < 2 → (DIGITS_LOWER.getD d 0).toNat = 48 + d := by decide

/-- The decoder the scanner calls is `hex_digit_value`. -/
theorem hex_value_spec (b : UInt8) (fuel : Nat) : hex_value b fuel = some (UInt64.ofNat (hex_digit_value b)) := by
  have hb := b.toNat_lt
  unfold hex_value hex_digit_value
  simp only [pure, ge_iff_le, UInt8.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq]
  have h48 : (48 : UInt8).toNat = 48 := rfl
  have h57 : (57 : UInt8).toNat = 57 := rfl
  have h97 : (97 : UInt8).toNat = 97 := rfl
  have h102 : (102 : UInt8).toNat = 102 := rfl
  have h65 : (65 : UInt8).toNat = 65 := rfl
  have h70 : (70 : UInt8).toNat = 70 := rfl
  rw [h48, h57, h97, h102, h65, h70]
  have conv : ∀ k : UInt8, k.toNat ≤ b.toNat → (b - k).toUInt64 = UInt64.ofNat (b.toNat - k.toNat) := by
    intro k hk
    apply UInt64.toNat_inj.mp
    have hkl := k.toNat_lt
    rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr hk), UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by omega)).symm
  by_cases h1 : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · simp only [h1, and_self, ite_true]
    rw [conv 48 (by rw [h48]; exact h1.1)]
    rfl
  · by_cases h2 : 97 ≤ b.toNat ∧ b.toNat ≤ 102
    · simp only [h1, h2, and_self, ite_true, ite_false]
      rw [conv 87 (by change 87 ≤ b.toNat; omega)]
      rfl
    · by_cases h3 : 65 ≤ b.toNat ∧ b.toNat ≤ 70
      · simp only [h1, h2, h3, and_self, ite_true, ite_false]
        rw [conv 55 (by change 55 ≤ b.toNat; omega)]
        rfl
      · simp only [h1, h2, h3, ite_false]
        rfl

/-! ## Formatting -/

theorem format_hex_u64_eq (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel : Nat) :
    format_hex_u64 dst offset value fuel = format_radix dst offset value 4 15 DIGITS_LOWER fuel := by
  unfold format_hex_u64
  cases format_radix dst offset value 4 15 DIGITS_LOWER fuel <;> rfl

theorem format_hex_u32_eq (dst : Array UInt8) (offset : UInt32) (value : UInt32) (fuel : Nat) :
    format_hex_u32 dst offset value fuel = format_radix dst offset value.toUInt64 4 15 DIGITS_LOWER fuel := by
  unfold format_hex_u32
  cases format_radix dst offset value.toUInt64 4 15 DIGITS_LOWER fuel <;> rfl

theorem format_hex_u16_eq (dst : Array UInt8) (offset : UInt32) (value : UInt16) (fuel : Nat) :
    format_hex_u16 dst offset value fuel = format_radix dst offset value.toUInt64 4 15 DIGITS_LOWER fuel := by
  unfold format_hex_u16
  cases format_radix dst offset value.toUInt64 4 15 DIGITS_LOWER fuel <;> rfl

theorem format_hex_u8_eq (dst : Array UInt8) (offset : UInt32) (value : UInt8) (fuel : Nat) :
    format_hex_u8 dst offset value fuel = format_radix dst offset value.toUInt64 4 15 DIGITS_LOWER fuel := by
  unfold format_hex_u8
  cases format_radix dst offset value.toUInt64 4 15 DIGITS_LOWER fuel <;> rfl

theorem format_hex_upper_u64_eq (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel : Nat) :
    format_hex_upper_u64 dst offset value fuel = format_radix dst offset value 4 15 DIGITS_UPPER fuel := by
  unfold format_hex_upper_u64
  cases format_radix dst offset value 4 15 DIGITS_UPPER fuel <;> rfl

theorem format_hex_upper_u32_eq (dst : Array UInt8) (offset : UInt32) (value : UInt32) (fuel : Nat) :
    format_hex_upper_u32 dst offset value fuel = format_radix dst offset value.toUInt64 4 15 DIGITS_UPPER fuel := by
  unfold format_hex_upper_u32
  cases format_radix dst offset value.toUInt64 4 15 DIGITS_UPPER fuel <;> rfl

theorem format_hex_upper_u16_eq (dst : Array UInt8) (offset : UInt32) (value : UInt16) (fuel : Nat) :
    format_hex_upper_u16 dst offset value fuel = format_radix dst offset value.toUInt64 4 15 DIGITS_UPPER fuel := by
  unfold format_hex_upper_u16
  cases format_radix dst offset value.toUInt64 4 15 DIGITS_UPPER fuel <;> rfl

theorem format_hex_upper_u8_eq (dst : Array UInt8) (offset : UInt32) (value : UInt8) (fuel : Nat) :
    format_hex_upper_u8 dst offset value fuel = format_radix dst offset value.toUInt64 4 15 DIGITS_UPPER fuel := by
  unfold format_hex_upper_u8
  cases format_radix dst offset value.toUInt64 4 15 DIGITS_UPPER fuel <;> rfl

theorem format_binary_u64_eq (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel : Nat) :
    format_binary_u64 dst offset value fuel = format_radix dst offset value 1 1 DIGITS_LOWER fuel := by
  unfold format_binary_u64
  cases format_radix dst offset value 1 1 DIGITS_LOWER fuel <;> rfl

theorem format_binary_u32_eq (dst : Array UInt8) (offset : UInt32) (value : UInt32) (fuel : Nat) :
    format_binary_u32 dst offset value fuel = format_radix dst offset value.toUInt64 1 1 DIGITS_LOWER fuel := by
  unfold format_binary_u32
  cases format_radix dst offset value.toUInt64 1 1 DIGITS_LOWER fuel <;> rfl

theorem format_binary_u16_eq (dst : Array UInt8) (offset : UInt32) (value : UInt16) (fuel : Nat) :
    format_binary_u16 dst offset value fuel = format_radix dst offset value.toUInt64 1 1 DIGITS_LOWER fuel := by
  unfold format_binary_u16
  cases format_radix dst offset value.toUInt64 1 1 DIGITS_LOWER fuel <;> rfl

theorem format_binary_u8_eq (dst : Array UInt8) (offset : UInt32) (value : UInt8) (fuel : Nat) :
    format_binary_u8 dst offset value fuel = format_radix dst offset value.toUInt64 1 1 DIGITS_LOWER fuel := by
  unfold format_binary_u8
  cases format_radix dst offset value.toUInt64 1 1 DIGITS_LOWER fuel <;> rfl

/-- Hexadecimal formatting, exactly: with `c` the digit count, `Ok c` and
exactly the digit symbols at `offset` when they fit, `BufferTooSmall` and an
unchanged destination otherwise. `symbols` is `DIGITS_LOWER` for
`format_hex_uN` and `DIGITS_UPPER` for `format_hex_upper_uN`. -/
theorem format_hex_exact (dst symbols : Array UInt8) (offset : UInt32) (value : UInt64) (fuel : Nat)
    (hfuel : 66 ≤ fuel) (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, radix_len value 4 fuel = some c ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 64 ∧
      value.toNat / (2 ^ 4) ^ c.toNat = 0 ∧ (c.toNat = 1 ∨ value.toNat / (2 ^ 4) ^ (c.toNat - 1) ≠ 0) ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_radix dst offset value 4 15 symbols fuel = some (Result_u32_FormatError.Ok c, out) ∧
          RadixWritten symbols dst out 4 value.toNat (offset.toNat + c.toNat) offset.toNat) ∧
      (dst.size < offset.toNat + c.toNat →
        format_radix dst offset value 4 15 symbols fuel =
          some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) :=
  format_radix_exact dst symbols offset value 4 15 4 fuel rfl (by omega) (by omega) rfl hfuel hsize

/-- Binary formatting, exactly, in the same shape. -/
theorem format_binary_exact (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel : Nat)
    (hfuel : 66 ≤ fuel) (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, radix_len value 1 fuel = some c ∧ 1 ≤ c.toNat ∧ c.toNat ≤ 64 ∧
      value.toNat / (2 ^ 1) ^ c.toNat = 0 ∧ (c.toNat = 1 ∨ value.toNat / (2 ^ 1) ^ (c.toNat - 1) ≠ 0) ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_radix dst offset value 1 1 DIGITS_LOWER fuel = some (Result_u32_FormatError.Ok c, out) ∧
          RadixWritten DIGITS_LOWER dst out 1 value.toNat (offset.toNat + c.toNat) offset.toNat) ∧
      (dst.size < offset.toNat + c.toNat →
        format_radix dst offset value 1 1 DIGITS_LOWER fuel =
          some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) :=
  format_radix_exact dst DIGITS_LOWER offset value 1 1 1 fuel rfl (by omega) (by omega) rfl hfuel hsize

/-- The published maxima: a value below `2 ^ bits` has at most `bits / 4`
hexadecimal digits and at most `bits` binary digits. -/
theorem hex_len_max (v c bits4 : Nat) (hv : v < (2 ^ 4) ^ bits4)
    (hlow : c = 1 ∨ v / (2 ^ 4) ^ (c - 1) ≠ 0) (hm : 1 ≤ bits4) : c ≤ bits4 :=
  radix_count_bound v 4 c bits4 hv hlow hm

theorem binary_len_max (v c bits : Nat) (hv : v < (2 ^ 1) ^ bits)
    (hlow : c = 1 ∨ v / (2 ^ 1) ^ (c - 1) ≠ 0) (hm : 1 ≤ bits) : c ≤ bits :=
  radix_count_bound v 1 c bits hv hlow hm

/-! ## Scanning and parsing -/

/-- The mathematical value of the `n` bytes at `s` read as hexadecimal
digits. -/
def hex_value_of (src : Array UInt8) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => hex_value_of src s n * 16 + hex_digit_value (src.getD (s + n) 0)

/-- The hexadecimal scanner's contract, in the shape of `Scanned`. -/
def ScannedHex (src : Array UInt8) (start bound : Nat) (r : Scan) : Prop :=
  start ≤ r.end_.toNat ∧
  (∀ j, start ≤ j → j < r.end_.toNat → IsHexDigit (src.getD j 0)) ∧
  r.value.toNat = hex_value_of src start (r.end_.toNat - start) ∧
  r.value.toNat ≤ bound ∧
  (r.state = ScanState.Digits →
    start < r.end_.toNat ∧ r.end_.toNat ≤ src.size ∧
      (r.end_.toNat < src.size → ¬ IsHexDigit (src.getD r.end_.toNat 0))) ∧
  (r.state = ScanState.NoDigits →
    r.end_.toNat = start ∧ (start < src.size → ¬ IsHexDigit (src.getD start 0))) ∧
  (r.state = ScanState.OutOfRange →
    r.end_.toNat < src.size ∧ IsHexDigit (src.getD r.end_.toNat 0) ∧
      bound < r.value.toNat * 16 + hex_digit_value (src.getD r.end_.toNat 0))

/-- Shifting in a digit is multiplying by sixteen and adding it, when the
value has four free high bits. -/
theorem shift_or_digit (value digit : UInt64) (hv : value ≤ 1152921504606846975) (hd : digit < 16) :
    (value <<< 4) ||| digit = value * 16 + digit := by
  bv_decide (config := { timeout := 120 })

/-- The hexadecimal scan loop, from any state satisfying its invariant,
terminates in a state satisfying the contract. The bound is `2 ^ k - 1`
with `k ≥ 4`, stated as `maximum % 16 = 15`. -/
theorem scan_hex_loop (src : Array UInt8) (maximum : UInt64) (start : Nat)
    (hsize : src.size < 4294967296) (hmax : maximum.toNat % 16 = 15) :
    ∀ (fuel : Nat) (at_ : UInt32) (value : UInt64) (state : ScanState) (more : Bool),
      start ≤ at_.toNat →
      (∀ j, start ≤ j → j < at_.toNat → IsHexDigit (src.getD j 0)) →
      value.toNat = hex_value_of src start (at_.toNat - start) →
      value.toNat ≤ maximum.toNat →
      (more = true → at_.toNat < src.size ∧
        ((at_.toNat = start ∧ state = ScanState.NoDigits) ∨ (start < at_.toNat ∧ state = ScanState.Digits))) →
      (more = false → ScannedHex src start maximum.toNat { value := value, end_ := at_, state := state }) →
      0 < fuel → (more = true → src.size - at_.toNat < fuel) →
      ∃ at' value' state' more',
        scan_hex.loop1 src maximum src.size.toUInt32 at_ value state more fuel = some (at', value', state', more') ∧
        ScannedHex src start maximum.toNat { value := value', end_ := at', state := state' } := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro at_ value state more hs hall hval hle hmore hdone _ hfuel
    unfold scan_hex.loop1
    cases more with
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure]
      exact ⟨at_, value, state, false, rfl, hdone rfl⟩
    | true =>
      obtain ⟨hlt, hstate⟩ := hmore rfl
      have hf := hfuel rfl
      have hn := size_toUInt32_toNat src hsize
      have hmaxlt := maximum.toNat_lt
      have hnext : (at_ + 1).toNat = at_.toNat + 1 := by
        rw [UInt32.toNat_add]
        exact Nat.mod_eq_of_lt (by change at_.toNat + 1 < 4294967296; omega)
      have hdle := hex_digit_value_le (src.getD at_.toNat 0)
      have hdn : (UInt64.ofNat (hex_digit_value (src.getD at_.toNat 0))).toNat = hex_digit_value (src.getD at_.toNat 0) := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have hcut : (maximum >>> 4).toNat = maximum.toNat / 16 := by
        rw [shift_toNat maximum 4 4 rfl (by omega)]
      simp only [ite_true, bind, pure, Option.bind, hex_value_spec]
      by_cases hd : UInt64.ofNat (hex_digit_value (src.getD at_.toNat 0)) < 16
      · have hdig : IsHexDigit (src.getD at_.toNat 0) := by
          have := UInt64.lt_iff_toNat_lt.mp hd
          rw [hdn] at this
          exact this
        by_cases hr : value ≤ maximum >>> 4
        · have hrn : value.toNat ≤ maximum.toNat / 16 := by
            have := UInt64.le_iff_toNat_le.mp hr
            rw [hcut] at this
            exact this
          have hv60 : value ≤ 1152921504606846975 :=
            UInt64.le_iff_toNat_le.mpr (by change value.toNat ≤ 1152921504606846975; omega)
          have hnv : ((value <<< 4) ||| UInt64.ofNat (hex_digit_value (src.getD at_.toNat 0))).toNat =
              value.toNat * 16 + hex_digit_value (src.getD at_.toNat 0) := by
            rw [shift_or_digit value _ hv60 hd, UInt64.toNat_add, UInt64.toNat_mul, hdn]
            change (value.toNat * 16 % 18446744073709551616 + _) % 18446744073709551616 = _
            have : hex_digit_value (src.getD at_.toNat 0) < 16 := hdig
            omega
          have hfit : value.toNat * 16 + hex_digit_value (src.getD at_.toNat 0) ≤ maximum.toNat := by
            have : hex_digit_value (src.getD at_.toNat 0) < 16 := hdig
            omega
          have hi := ih (at_ + 1) ((value <<< 4) ||| UInt64.ofNat (hex_digit_value (src.getD at_.toNat 0)))
            ScanState.Digits (decide (at_ + 1 < src.size.toUInt32))
            (by rw [hnext]; omega)
            (by
              intro j h1 h2
              rw [hnext] at h2
              by_cases hj : j = at_.toNat
              · subst hj; exact hdig
              · exact hall j h1 (by omega))
            (by
              rw [hnv, hnext, hval]
              have he : at_.toNat + 1 - start = (at_.toNat - start) + 1 := by omega
              rw [he, hex_value_of]
              have hp : start + (at_.toNat - start) = at_.toNat := by omega
              rw [hp])
            (by rw [hnv]; exact hfit)
            (by
              intro hm
              have : at_.toNat + 1 < src.size := by
                have := of_decide_eq_true hm
                rw [UInt32.lt_iff_toNat_lt, hnext, hn] at this
                exact this
              rw [hnext]
              exact ⟨this, Or.inr ⟨by omega, rfl⟩⟩)
            (by
              intro hm
              have hge : src.size ≤ at_.toNat + 1 := by
                have := of_decide_eq_false hm
                rw [UInt32.lt_iff_toNat_lt, hnext, hn] at this
                omega
              refine ⟨by simp only [hnext]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro j h1 h2
                simp only [hnext] at h2
                by_cases hj : j = at_.toNat
                · subst hj; exact hdig
                · exact hall j h1 (by omega)
              · simp only [hnv, hnext, hval]
                have he : at_.toNat + 1 - start = (at_.toNat - start) + 1 := by omega
                rw [he, hex_value_of]
                have hp : start + (at_.toNat - start) = at_.toNat := by omega
                rw [hp]
              · simp only [hnv]; exact hfit
              · intro _
                simp only [hnext]
                exact ⟨by omega, by omega, fun h => by omega⟩
              · intro h; cases h
              · intro h; cases h)
            (by omega)
            (by intro _; rw [hnext]; omega)
          simp only [hd, decide_true, ite_true, hr]
          exact hi
        · have hrn : maximum.toNat / 16 < value.toNat := by
            have : ¬ (value.toNat ≤ (maximum >>> 4).toNat) := fun h => hr (UInt64.le_iff_toNat_le.mpr h)
            rw [hcut] at this
            omega
          have hi := ih at_ value ScanState.OutOfRange false hs hall hval hle
            (by intro h; cases h)
            (by
              intro _
              refine ⟨hs, hall, hval, hle, ?_, ?_, ?_⟩
              · intro h; cases h
              · intro h; cases h
              · intro _
                refine ⟨hlt, hdig, ?_⟩
                simp only
                omega)
            (by omega)
            (by intro h; cases h)
          simp only [hd, decide_true, ite_true, hr, decide_false, Bool.false_eq_true, ite_false]
          exact hi
      · have hnd : ¬ IsHexDigit (src.getD at_.toNat 0) := by
          intro h
          exact hd (UInt64.lt_iff_toNat_lt.mpr (by rw [hdn]; exact h))
        have hi := ih at_ value state false hs hall hval hle
          (by intro h; cases h)
          (by
            intro _
            refine ⟨hs, hall, hval, hle, ?_, ?_, ?_⟩
            · intro h
              rcases hstate with ⟨_, h2⟩ | ⟨h1, _⟩
              · simp only at h; rw [h2] at h; cases h
              · exact ⟨h1, by simp only; omega, fun _ => hnd⟩
            · intro h
              rcases hstate with ⟨h1, _⟩ | ⟨_, h2⟩
              · simp only
                exact ⟨h1, fun _ => by rw [← h1]; exact hnd⟩
              · simp only at h; rw [h2] at h; cases h
            · intro h
              rcases hstate with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (simp only at h; rw [h2] at h; cases h))
          (by omega)
          (by intro h; cases h)
        simp only [hd, decide_false, Bool.false_eq_true, ite_false]
        exact hi

/-- `scan_hex` terminates on every input with fuel above the input length
and returns a scan satisfying the contract. -/
theorem scan_hex_spec (src : Array UInt8) (start : UInt32) (maximum : UInt64) (fuel : Nat)
    (hsize : src.size < 4294967296) (hmax : maximum.toNat % 16 = 15) (hfuel : src.size < fuel) :
    ∃ r, scan_hex src start maximum fuel = some r ∧ ScannedHex src start.toNat maximum.toNat r := by
  have hn := size_toUInt32_toNat src hsize
  obtain ⟨at', value', state', more', hloop, hpost⟩ :=
    scan_hex_loop src maximum start.toNat hsize hmax fuel start 0 ScanState.NoDigits
      (decide (start < src.size.toUInt32)) (Nat.le_refl _) (fun j h1 h2 => by omega)
      (by simp [hex_value_of]) (by simp)
      (by
        intro hm
        have := of_decide_eq_true hm
        rw [UInt32.lt_iff_toNat_lt, hn] at this
        exact ⟨this, Or.inl ⟨rfl, rfl⟩⟩)
      (by
        intro hm
        have hge : src.size ≤ start.toNat := by
          have := of_decide_eq_false hm
          rw [UInt32.lt_iff_toNat_lt, hn] at this
          omega
        refine ⟨Nat.le_refl _, fun j h1 h2 => by simp only at h2; omega, by simp [hex_value_of], by simp, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro _; exact ⟨rfl, fun h => by omega⟩
        · intro h; cases h)
      (by omega) (by intro _; omega)
  refine ⟨{ value := value', end_ := at', state := state' }, ?_, hpost⟩
  unfold scan_hex
  simp only [bind, pure, Option.bind, hloop]

/-- The contract of a whole-input hexadecimal parse, in the shape of
`Parsed`. -/
def ParsedHex (src : Array UInt8) (bound : Nat) : Result_u64_ParseError → Prop
  | .Ok v => 0 < src.size ∧ (∀ j, j < src.size → IsHexDigit (src.getD j 0)) ∧
      v.toNat = hex_value_of src 0 src.size ∧ v.toNat ≤ bound
  | .Err .Empty => src.size = 0
  | .Err (.InvalidDigit p) => p.toNat < src.size ∧ ¬ IsHexDigit (src.getD p.toNat 0) ∧
      (∀ j, j < p.toNat → IsHexDigit (src.getD j 0)) ∧ hex_value_of src 0 p.toNat ≤ bound
  | .Err .OutOfRange => ∃ e, e < src.size ∧ (∀ j, j ≤ e → IsHexDigit (src.getD j 0)) ∧
      hex_value_of src 0 e ≤ bound ∧ bound < hex_value_of src 0 (e + 1)

/-- Completing a hexadecimal scan from the start of the input yields the
parse contract. -/
theorem finish_hex_spec (src : Array UInt8) (r : Scan) (bound fuel : Nat) (hsize : src.size < 4294967296)
    (h : ScannedHex src 0 bound r) :
    ∃ res, finish r src.size.toUInt32 fuel = some res ∧ ParsedHex src bound res := by
  have hn := size_toUInt32_toNat src hsize
  obtain ⟨_, hall, hval, hle, hdig, hnone, hout⟩ := h
  simp only [Nat.sub_zero] at hval
  unfold finish
  cases hstate : r.state with
  | Digits =>
    obtain ⟨h1, h2, h3⟩ := hdig hstate
    by_cases he : r.end_ = src.size.toUInt32
    · have hen : r.end_.toNat = src.size := by rw [he, hn]
      refine ⟨Result_u64_ParseError.Ok r.value, by simp [pure, he], ?_⟩
      exact ⟨by omega, fun j hj => hall j (by omega) (by omega), by rw [hval, hen], hle⟩
    · have hen : r.end_.toNat < src.size := by
        have : r.end_.toNat ≠ src.size := fun hc => he (UInt32.toNat_inj.mp (by rw [hc, hn]))
        omega
      refine ⟨Result_u64_ParseError.Err (ParseError.InvalidDigit r.end_), by simp [pure, he], ?_⟩
      exact ⟨hen, h3 hen, fun j hj => hall j (by omega) hj, by rw [← hval]; exact hle⟩
  | NoDigits =>
    obtain ⟨h1, h2⟩ := hnone hstate
    by_cases he : r.end_ ≥ src.size.toUInt32
    · have hz : src.size = 0 := by
        have := UInt32.le_iff_toNat_le.mp he
        rw [hn, h1] at this
        omega
      exact ⟨Result_u64_ParseError.Err ParseError.Empty, by simp [pure, he], hz⟩
    · have hpos : 0 < src.size := by
        have : ¬ (src.size.toUInt32.toNat ≤ r.end_.toNat) := fun hc => he (UInt32.le_iff_toNat_le.mpr hc)
        rw [hn, h1] at this
        omega
      refine ⟨Result_u64_ParseError.Err (ParseError.InvalidDigit r.end_), by simp [pure, he], ?_⟩
      refine ⟨by rw [h1]; exact hpos, by rw [h1]; exact h2 hpos, fun j hj => by omega, ?_⟩
      rw [h1]
      simp [hex_value_of]
  | OutOfRange =>
    obtain ⟨h1, h2, h3⟩ := hout hstate
    refine ⟨Result_u64_ParseError.Err ParseError.OutOfRange, by simp [pure], ?_⟩
    refine ⟨r.end_.toNat, h1, ?_, by rw [← hval]; exact hle, ?_⟩
    · intro j hj
      by_cases hje : j = r.end_.toNat
      · rw [hje]; exact h2
      · exact hall j (by omega) (by omega)
    · rw [hex_value_of, ← hval, Nat.zero_add]
      exact h3

/-- A bounded whole-input hexadecimal parse: `scan_hex` from the start,
completed by `finish`. -/
theorem parse_hex_spec (src : Array UInt8) (maximum : UInt64) (fuel : Nat)
    (hsize : src.size < 4294967296) (hmax : maximum.toNat % 16 = 15) (hfuel : src.size < fuel) :
    ∃ r res, scan_hex src 0 maximum fuel = some r ∧ finish r src.size.toUInt32 fuel = some res ∧
      ParsedHex src maximum.toNat res := by
  obtain ⟨r, hr, hs⟩ := scan_hex_spec src 0 maximum fuel hsize hmax hfuel
  obtain ⟨res, hres, hp⟩ := finish_hex_spec src r _ fuel hsize hs
  exact ⟨r, res, hr, hres, hp⟩

/-- `parse_hex_u64` terminates on every input and its result satisfies the
hexadecimal parse contract with bound `2 ^ 64 - 1`. -/
theorem parse_hex_u64_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, parse_hex_u64 src fuel = some res ∧ ParsedHex src 18446744073709551615 res := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_hex_spec src 18446744073709551615 fuel hsize (by decide) hfuel
  refine ⟨res, ?_, hp⟩
  unfold parse_hex_u64
  simp only [bind, Option.bind, hr, hres]

theorem parse_hex_u32_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, ParsedHex src 4294967295 res ∧ parse_hex_u32 src fuel = some (match res with
      | .Ok v => Result_u32_ParseError.Ok v.toUInt32
      | .Err e => Result_u32_ParseError.Err e) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_hex_spec src 4294967295 fuel hsize (by decide) hfuel
  refine ⟨res, hp, ?_⟩
  unfold parse_hex_u32
  simp only [bind, pure, Option.bind, hr, hres]
  cases res <;> rfl

theorem parse_hex_u16_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, ParsedHex src 65535 res ∧ parse_hex_u16 src fuel = some (match res with
      | .Ok v => Result_u16_ParseError.Ok v.toUInt16
      | .Err e => Result_u16_ParseError.Err e) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_hex_spec src 65535 fuel hsize (by decide) hfuel
  refine ⟨res, hp, ?_⟩
  unfold parse_hex_u16
  simp only [bind, pure, Option.bind, hr, hres]
  cases res <;> rfl

theorem parse_hex_u8_spec (src : Array UInt8) (fuel : Nat) (hsize : src.size < 4294967296) (hfuel : src.size < fuel) :
    ∃ res, ParsedHex src 255 res ∧ parse_hex_u8 src fuel = some (match res with
      | .Ok v => Result_u8_ParseError.Ok v.toUInt8
      | .Err e => Result_u8_ParseError.Err e) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_hex_spec src 255 fuel hsize (by decide) hfuel
  refine ⟨res, hp, ?_⟩
  unfold parse_hex_u8
  simp only [bind, pure, Option.bind, hr, hres]
  cases res <;> rfl

/-! ## Round trips -/

/-- Reading the leading `m` of the `n` hexadecimal digits of `v`, written
with a table that maps each digit to a byte of that value, gives `v` without
its `n - m` low digits. -/
theorem hex_value_of_digits (symbols src : Array UInt8) (s v n : Nat) (hv : v / (2 ^ 4) ^ n = 0)
    (hsym : ∀ d, d < 16 → hex_digit_value (symbols.getD d 0) = d)
    (hb : ∀ j, j < n → src.getD (s + j) 0 = radix_byte symbols 4 v (n - 1 - j)) :
    ∀ m, m ≤ n → hex_value_of src s m = v / (2 ^ 4) ^ (n - m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [hex_value_of, Nat.sub_zero]
    exact hv.symm
  | succ m ih =>
    intro hm
    rw [hex_value_of, ih (by omega), hb m (by omega), radix_byte,
      hsym _ (Nat.mod_lt _ (by decide))]
    have he : n - m = (n - 1 - m) + 1 := by omega
    have hq : v / (2 ^ 4) ^ (n - m) = v / (2 ^ 4) ^ (n - 1 - m) / 2 ^ 4 := by
      rw [he, div_pow_succ]
    have hn : n - (m + 1) = n - 1 - m := by omega
    rw [hq, hn]
    have h16 : (2 : Nat) ^ 4 = 16 := by decide
    rw [h16]
    omega

/-- A bounded hexadecimal parse of exactly the digits of an in-bound value
returns it. -/
theorem parse_hex_of_digits (symbols text : Array UInt8) (maximum : UInt64) (v fuel : Nat)
    (hsize : text.size < 4294967296) (hmax : maximum.toNat % 16 = 15) (hfuel : text.size < fuel)
    (hc : 1 ≤ text.size) (hv : v / (2 ^ 4) ^ text.size = 0) (hle : v ≤ maximum.toNat)
    (hsym : ∀ d, d < 16 → hex_digit_value (symbols.getD d 0) = d)
    (hb : ∀ j, j < text.size → text.getD j 0 = radix_byte symbols 4 v (text.size - 1 - j)) :
    ∃ r, scan_hex text 0 maximum fuel = some r ∧
      finish r text.size.toUInt32 fuel = some (Result_u64_ParseError.Ok (UInt64.ofNat v)) := by
  obtain ⟨r, res, hr, hres, hp⟩ := parse_hex_spec text maximum fuel hsize hmax hfuel
  have hdv := hex_value_of_digits symbols text 0 v text.size hv hsym (by simpa using hb)
  have hdig : ∀ j, j < text.size → IsHexDigit (text.getD j 0) := by
    intro j hj
    rw [hb j hj, radix_byte]
    have hlt : v / (2 ^ 4) ^ (text.size - 1 - j) % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
    unfold IsHexDigit
    rw [hsym _ hlt]
    exact hlt
  refine ⟨r, hr, ?_⟩
  rw [hres]
  cases res with
  | Ok v' =>
    obtain ⟨_, _, hval, _⟩ := hp
    rw [hdv text.size (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.div_one] at hval
    rw [← hval, UInt64.ofNat_toNat]
  | Err e =>
    cases e with
    | Empty => simp only [ParsedHex] at hp; omega
    | InvalidDigit p => exact absurd (hdig p.toNat hp.1) hp.2.1
    | OutOfRange =>
      obtain ⟨e, he, _, _, hgt⟩ := hp
      rw [hdv (e + 1) (by omega)] at hgt
      have := Nat.div_le_self v ((2 ^ 4) ^ (text.size - (e + 1)))
      omega

/-- The round trip every hexadecimal width shares: `format_radix` with a
shift of four and a table of the right values, then a hexadecimal parse
under a bound the value does not exceed. -/
theorem format_radix_parse_hex (dst symbols : Array UInt8) (offset : UInt32) (value maximum : UInt64)
    (fuel fuel' : Nat) (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296)
    (hmax : maximum.toNat % 16 = 15) (hle : value.toNat ≤ maximum.toNat)
    (hsym : ∀ d, d < 16 → hex_digit_value (symbols.getD d 0) = d) :
    ∃ c : UInt32, c.toNat ≤ 64 ∧
      (c.toNat = 1 ∨ value.toNat / (2 ^ 4) ^ (c.toNat - 1) ≠ 0) ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_radix dst offset value 4 15 symbols fuel = some (Result_u32_FormatError.Ok c, out) ∧
          ∃ r, scan_hex (out.extract offset.toNat (offset.toNat + c.toNat)) 0 maximum fuel' = some r ∧
            finish r (out.extract offset.toNat (offset.toNat + c.toNat)).size.toUInt32 fuel' =
              some (Result_u64_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_radix dst offset value 4 15 symbols fuel =
          some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  obtain ⟨c, _, h1, h64, hz, hlow, hok, herr⟩ := format_hex_exact dst symbols offset value fuel hfuel hsize
  refine ⟨c, h64, hlow, ?_, herr⟩
  intro hfit
  obtain ⟨out, hfmt, hw⟩ := hok hfit
  obtain ⟨hs, hb, _⟩ := format_radix_written hw
  have hsz := extract_size out offset.toNat c.toNat (by rw [hs]; exact hfit)
  obtain ⟨r, hr, hres⟩ := parse_hex_of_digits symbols (out.extract offset.toNat (offset.toNat + c.toNat))
    maximum value.toNat fuel' (by rw [hsz]; omega) hmax (by rw [hsz]; omega) (by rw [hsz]; exact h1)
    (by rw [hsz]; exact hz) hle hsym
    (by
      intro j hj
      rw [hsz] at hj
      rw [hsz, extract_getD out _ _ j (by rw [hs]; exact hfit) hj]
      exact hb j hj)
  refine ⟨out, hfmt, r, hr, ?_⟩
  rw [hres, UInt64.ofNat_toNat]

/-- `parse_hex_u64 (format_hex_u64 x) = Ok x` for every `u64`, in at most 16 bytes. -/
theorem format_hex_u64_parse (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 16 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_u64 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u64 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u64_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_u64 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toNat = value.toNat := rfl
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_LOWER offset value 18446744073709551615 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 18446744073709551615; omega) digits_lower_value
  have hcd : c.toNat ≤ 16 := hex_len_max value.toNat c.toNat 16
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 16; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_u64_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_u64_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u64
  simp only [bind, Option.bind, hr, hres]

/-- `parse_hex_u32 (format_hex_u32 x) = Ok x` for every `u32`, in at most 8 bytes. -/
theorem format_hex_u32_parse (dst : Array UInt8) (offset : UInt32) (value : UInt32) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 8 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_u32 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u32 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u32_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_u32 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt32.toNat_toUInt64 value
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_LOWER offset value.toUInt64 4294967295 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 4294967295; omega) digits_lower_value
  have hcd : c.toNat ≤ 8 := hex_len_max value.toUInt64.toNat c.toNat 8
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 8; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_u32_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_u32_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u32
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  exact UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, hwide]; exact Nat.mod_eq_of_lt hmaxv)

/-- `parse_hex_u16 (format_hex_u16 x) = Ok x` for every `u16`, in at most 4 bytes. -/
theorem format_hex_u16_parse (dst : Array UInt8) (offset : UInt32) (value : UInt16) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 4 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_u16 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u16 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u16_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_u16 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt16.toNat_toUInt64 value
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_LOWER offset value.toUInt64 65535 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 65535; omega) digits_lower_value
  have hcd : c.toNat ≤ 4 := hex_len_max value.toUInt64.toNat c.toNat 4
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 4; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_u16_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_u16_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u16
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  exact UInt16.toNat_inj.mp (by rw [UInt64.toNat_toUInt16, hwide]; exact Nat.mod_eq_of_lt hmaxv)

/-- `parse_hex_u8 (format_hex_u8 x) = Ok x` for every `u8`, in at most 2 bytes. -/
theorem format_hex_u8_parse (dst : Array UInt8) (offset : UInt32) (value : UInt8) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 2 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_u8 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u8 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u8_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_u8 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt8.toNat_toUInt64 value
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_LOWER offset value.toUInt64 255 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 255; omega) digits_lower_value
  have hcd : c.toNat ≤ 2 := hex_len_max value.toUInt64.toNat c.toNat 2
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 2; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_u8_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_u8_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u8
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  exact UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, hwide]; exact Nat.mod_eq_of_lt hmaxv)

/-- `parse_hex_u64 (format_hex_upper_u64 x) = Ok x` for every `u64`, in at most 16 bytes. -/
theorem format_hex_upper_u64_parse (dst : Array UInt8) (offset : UInt32) (value : UInt64) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 16 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_upper_u64 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u64 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u64_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_upper_u64 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toNat = value.toNat := rfl
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_UPPER offset value 18446744073709551615 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 18446744073709551615; omega) digits_upper_value
  have hcd : c.toNat ≤ 16 := hex_len_max value.toNat c.toNat 16
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 16; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_upper_u64_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_upper_u64_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u64
  simp only [bind, Option.bind, hr, hres]

/-- `parse_hex_u32 (format_hex_upper_u32 x) = Ok x` for every `u32`, in at most 8 bytes. -/
theorem format_hex_upper_u32_parse (dst : Array UInt8) (offset : UInt32) (value : UInt32) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 8 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_upper_u32 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u32 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u32_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_upper_u32 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt32.toNat_toUInt64 value
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_UPPER offset value.toUInt64 4294967295 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 4294967295; omega) digits_upper_value
  have hcd : c.toNat ≤ 8 := hex_len_max value.toUInt64.toNat c.toNat 8
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 8; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_upper_u32_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_upper_u32_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u32
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  exact UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, hwide]; exact Nat.mod_eq_of_lt hmaxv)

/-- `parse_hex_u16 (format_hex_upper_u16 x) = Ok x` for every `u16`, in at most 4 bytes. -/
theorem format_hex_upper_u16_parse (dst : Array UInt8) (offset : UInt32) (value : UInt16) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 4 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_upper_u16 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u16 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u16_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_upper_u16 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt16.toNat_toUInt64 value
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_UPPER offset value.toUInt64 65535 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 65535; omega) digits_upper_value
  have hcd : c.toNat ≤ 4 := hex_len_max value.toUInt64.toNat c.toNat 4
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 4; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_upper_u16_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_upper_u16_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u16
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  exact UInt16.toNat_inj.mp (by rw [UInt64.toNat_toUInt16, hwide]; exact Nat.mod_eq_of_lt hmaxv)

/-- `parse_hex_u8 (format_hex_upper_u8 x) = Ok x` for every `u8`, in at most 2 bytes. -/
theorem format_hex_upper_u8_parse (dst : Array UInt8) (offset : UInt32) (value : UInt8) (fuel fuel' : Nat)
    (hfuel : 66 ≤ fuel) (hfuel' : 66 ≤ fuel') (hsize : dst.size < 4294967296) :
    ∃ c : UInt32, c.toNat ≤ 2 ∧
      (offset.toNat + c.toNat ≤ dst.size →
        ∃ out, format_hex_upper_u8 dst offset value fuel = some (Result_u32_FormatError.Ok c, out) ∧
          parse_hex_u8 (out.extract offset.toNat (offset.toNat + c.toNat)) fuel' =
            some (Result_u8_ParseError.Ok value)) ∧
      (dst.size < offset.toNat + c.toNat →
        format_hex_upper_u8 dst offset value fuel = some (Result_u32_FormatError.Err FormatError.BufferTooSmall, dst)) := by
  have hmaxv := value.toNat_lt
  have hwide : value.toUInt64.toNat = value.toNat := UInt8.toNat_toUInt64 value
  obtain ⟨c, _, hlow, hok, herr⟩ := format_radix_parse_hex dst DIGITS_UPPER offset value.toUInt64 255 fuel fuel'
    hfuel hfuel' hsize (by decide) (by rw [hwide]; change value.toNat ≤ 255; omega) digits_upper_value
  have hcd : c.toNat ≤ 2 := hex_len_max value.toUInt64.toNat c.toNat 2
    (by rw [hwide]; change value.toNat < (2 ^ 4) ^ 2; omega) hlow (by omega)
  refine ⟨c, hcd, ?_, by rw [format_hex_upper_u8_eq]; exact herr⟩
  intro hfit
  obtain ⟨out, hfmt, r, hr, hres⟩ := hok hfit
  refine ⟨out, by rw [format_hex_upper_u8_eq]; exact hfmt, ?_⟩
  unfold parse_hex_u8
  simp only [bind, pure, Option.bind, hr, hres]
  congr 2
  exact UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, hwide]; exact Nat.mod_eq_of_lt hmaxv)

end Oak.Stdlib.Strconv
