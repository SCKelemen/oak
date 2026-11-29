import Oak.Stdlib.StringsUtf16SizeLaws
import Std.Tactic.BVDecide

/-! # Reading one scalar after UTF-8 conversion preflight -/

namespace Oak.Stdlib.Strings
open Oak.Utf8Validity (Seq scalar2 scalar3 scalar4)

-- The payload masks and shifts implement the positional arithmetic of Table 3-7.
private theorem value2 (a b : UInt32) (fuel : Nat) (ha : 192 ≤ a ∧ a < 224) (hb : 128 ≤ b ∧ b < 192) :
    utf8_value2 a b fuel = some ((a-192)*64+(b-128)) := by
  simp [utf8_value2]; bv_decide

private theorem value3 (a b c : UInt32) (fuel : Nat) (ha : 224 ≤ a ∧ a < 240)
    (hb : 128 ≤ b ∧ b < 192) (hc : 128 ≤ c ∧ c < 192) :
    utf8_value3 a b c fuel = some (((a-224)*64+(b-128))*64+(c-128)) := by
  simp [utf8_value3]; bv_decide

private theorem value4 (a b c d : UInt32) (fuel : Nat) (ha : 240 ≤ a ∧ a < 248)
    (hb : 128 ≤ b ∧ b < 192)
    (hc : 128 ≤ c ∧ c < 192) (hd : 128 ≤ d ∧ d < 192) :
    utf8_value4 a b c d fuel = some ((((a-240)*64+(b-128))*64+(c-128))*64+(d-128)) := by
  simp [utf8_value4]; bv_decide

private theorem cast_small (n : Nat) (small : n < 256) : n.toUInt32.toNat = n :=
  Nat.mod_eq_of_lt (by omega)

private theorem word_range (lo n hi : Nat) (small : hi ≤ 255) (h : lo ≤ n ∧ n < hi) :
    lo.toUInt32 ≤ n.toUInt32 ∧ n.toUInt32 < hi.toUInt32 := by
  simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, cast_small lo (by omega),
    cast_small n (by omega), cast_small hi (by omega), h, and_self]

private theorem value2_nat (a b fuel : Nat) (ha : 192 ≤ a ∧ a < 224) (hb : 128 ≤ b ∧ b < 192) :
    utf8_value2 a.toUInt32 b.toUInt32 fuel = some ((scalar2 a b).toUInt32) := by
  rw [value2 _ _ _ (word_range 192 a 224 (by decide) ha) (word_range 128 b 192 (by decide) hb)]
  simp (disch := omega) [scalar2, Nat.toUInt32, UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_sub]

private theorem value3_nat (a b c fuel : Nat)
    (ha : 224 ≤ a ∧ a < 240) (hb : 128 ≤ b ∧ b < 192) (hc : 128 ≤ c ∧ c < 192) :
    utf8_value3 a.toUInt32 b.toUInt32 c.toUInt32 fuel = some ((scalar3 a b c).toUInt32) := by
  rw [value3 _ _ _ _ (word_range 224 a 240 (by decide) ha) (word_range 128 b 192 (by decide) hb)
    (word_range 128 c 192 (by decide) hc)]
  simp (disch := omega) [scalar3, Nat.toUInt32, UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_sub]

private theorem value4_nat (a b c d fuel : Nat)
    (ha : 240 ≤ a ∧ a < 248) (hb : 128 ≤ b ∧ b < 192)
    (hc : 128 ≤ c ∧ c < 192) (hd : 128 ≤ d ∧ d < 192) :
    utf8_value4 a.toUInt32 b.toUInt32 c.toUInt32 d.toUInt32 fuel = some ((scalar4 a b c d).toUInt32) := by
  rw [value4 _ _ _ _ _ (word_range 240 a 248 (by decide) ha) (word_range 128 b 192 (by decide) hb)
    (word_range 128 c 192 (by decide) hc) (word_range 128 d 192 (by decide) hd)]
  simp (disch := omega) [scalar4, Nat.toUInt32, UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_sub]

/-- The validated reader touches a complete sequence at a scalar boundary and
returns its Unicode scalar value and the first byte after it. -/
theorem utf8_validated_scalar_spec (src : Array UInt8) (at_ : UInt32) (fuel : Nat)
    (sizeFits : src.size < 2^32) {bytes rest : List Nat} {u : Nat} (seq : Seq bytes u)
    (input : (src.toList.map UInt8.toNat).drop at_.toNat = bytes ++ rest) :
    utf8_validated_scalar src at_ fuel = some ⟨u.toUInt32, (at_.toNat+bytes.length).toUInt32⟩ := by
  have lengths := congrArg List.length input
  simp only [List.length_drop, List.length_map, Array.length_toList, List.length_append] at lengths
  have positive := (Oak.Utf8Validity.seq_length_bounds seq).1
  have fits : at_.toNat+bytes.length ≤ src.size := by omega
  have read (k : Nat) (hk : k < bytes.length) :
      (src.getD (at_+k.toUInt32).toNat 0).toUInt32 = bytes[k].toUInt32 := by
    have atNat : (at_+k.toUInt32).toNat = at_.toNat+k := by
      have kFits : k.toUInt32.toNat = k := Nat.mod_eq_of_lt (by omega)
      rw [UInt32.toNat_add, kFits, Nat.mod_eq_of_lt (by omega)]
    have eq := congrArg (fun bs => bs[k]?) input
    simp [List.getElem?_drop, List.getElem?_append_left hk, hk, show at_.toNat+k < src.size by omega] at eq
    simp [atNat, Array.getD, show at_.toNat+k < src.size by omega, ←eq]
  have finish : (at_.toNat+bytes.length).toUInt32 = at_ + bytes.length.toUInt32 := by simp [Nat.toUInt32, UInt32.ofNat_add]
  rw [finish]
  have a := read 0
  have b := read 1
  have c := read 2
  have d := read 3
  cases seq <;>
    simp only [show (0:Nat).toUInt32 = 0 from rfl, show (1:Nat).toUInt32 = 1 from rfl,
      show (2:Nat).toUInt32 = 2 from rfl, show (3:Nat).toUInt32 = 3 from rfl,
      UInt32.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at a b c d <;>
    simp (disch := simp) only [utf8_validated_scalar, a, b, c, d, List.length_cons,
      List.length_nil, decide_eq_true_eq] <;>
    simp (disch := omega) only [UInt32.lt_iff_toNat_lt, cast_small, UInt32.toNat_ofNat,
      if_pos, if_neg, bind, Option.bind, pure, Pure.pure, value2_nat, value3_nat, value4_nat] <;>
    rfl

/-- A conversion reports its sizing error first. With valid input, it checks
the measured length against the destination before making its first store. -/
inductive ConversionFailure (capacity : UInt32) : Result_u32_TextError → TextError → Prop where
  | sizing (reason : TextError) : ConversionFailure capacity (.Err reason) reason
  | short (needed : UInt32) (small : capacity < needed) : ConversionFailure capacity (.Ok needed) .DestinationTooSmall

theorem utf8_to_utf16_failure (dst : Array UInt16) (src : Array UInt8) (fuel : Nat)
    {m : Result_u32_TextError} {reason : TextError} (sized : utf8_to_utf16_size src fuel = some m)
    (reject : ConversionFailure dst.size.toUInt32 m reason) :
    utf8_to_utf16 dst src fuel = some (.Err reason, dst) := by
  cases reject <;> simp_all [utf8_to_utf16, text_result_ok, text_result_value]

theorem utf8_to_utf32_failure (dst : Array UInt32) (src : Array UInt8) (fuel : Nat)
    {m : Result_u32_TextError} {reason : TextError} (sized : utf8_to_utf32_size src fuel = some m)
    (reject : ConversionFailure dst.size.toUInt32 m reason) :
    utf8_to_utf32 dst src fuel = some (.Err reason, dst) := by
  cases reject <;> simp_all [utf8_to_utf32, text_result_ok, text_result_value]

theorem utf8_to_utf16_bytes_failure (dst : Array UInt8) (src : Array UInt8) (big : Bool) (fuel : Nat)
    {m : Result_u32_TextError} {reason : TextError} (sized : utf8_to_utf16_bytes_size src fuel = some m)
    (reject : ConversionFailure dst.size.toUInt32 m reason) :
    utf8_to_utf16_bytes dst src big fuel = some (.Err reason, dst) := by
  cases reject <;> simp_all [utf8_to_utf16_bytes, text_result_ok, text_result_value]

end Oak.Stdlib.Strings
