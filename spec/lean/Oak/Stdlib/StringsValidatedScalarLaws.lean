import Oak.Stdlib.StringsUtf16SizeLaws

/-! # Reading one scalar after UTF-8 conversion preflight -/

namespace Oak.Stdlib.Strings
open Oak.Utf8Validity (Seq scalar2 scalar3 scalar4)

private theorem cast_small (n : Nat) (small : n < 256) : n.toUInt32.toNat = n :=
  Nat.mod_eq_of_lt (by omega)

private theorem value2_nat (a b fuel : Nat) (ha : 192 ≤ a ∧ a < 224) (hb : 128 ≤ b ∧ b < 192) :
    utf8_value2 a.toUInt32 b.toUInt32 fuel = some ((scalar2 a b).toUInt32) := by
  have lower : 0x3080 ≤ (a <<< 6) + b := by simp [Nat.shiftLeft_eq]; omega
  have value : scalar2 a b = (a <<< 6) + b - 0x3080 := by
    simp [scalar2, Nat.shiftLeft_eq]; omega
  rw [value]
  simp only [utf8_value2, Nat.toUInt32, UInt32.ofNat_sub lower, UInt32.ofNat_add,
    UInt32.ofNat_shiftLeft a 6 (by decide)]
  rfl

private theorem value3_nat (a b c fuel : Nat)
    (ha : 224 ≤ a ∧ a < 240) (hb : 128 ≤ b ∧ b < 192) (hc : 128 ≤ c ∧ c < 192) :
    utf8_value3 a.toUInt32 b.toUInt32 c.toUInt32 fuel = some ((scalar3 a b c).toUInt32) := by
  have lower : 0xe2080 ≤ (a <<< 12) + (b <<< 6) + c := by simp [Nat.shiftLeft_eq]; omega
  have value : scalar3 a b c = (a <<< 12) + (b <<< 6) + c - 0xe2080 := by
    simp [scalar3, Nat.shiftLeft_eq]; omega
  rw [value]
  simp only [utf8_value3, Nat.toUInt32, UInt32.ofNat_sub lower, UInt32.ofNat_add,
    UInt32.ofNat_shiftLeft a 12 (by decide), UInt32.ofNat_shiftLeft b 6 (by decide)]
  rfl

private theorem value4_nat (a b c d fuel : Nat)
    (ha : 240 ≤ a ∧ a < 248) (hb : 128 ≤ b ∧ b < 192)
    (hc : 128 ≤ c ∧ c < 192) (hd : 128 ≤ d ∧ d < 192) :
    utf8_value4 a.toUInt32 b.toUInt32 c.toUInt32 d.toUInt32 fuel = some ((scalar4 a b c d).toUInt32) := by
  have lower : 0x3c82080 ≤ (a <<< 18) + (b <<< 12) + (c <<< 6) + d := by simp [Nat.shiftLeft_eq]; omega
  have value : scalar4 a b c d = (a <<< 18) + (b <<< 12) + (c <<< 6) + d - 0x3c82080 := by
    simp [scalar4, Nat.shiftLeft_eq]; omega
  rw [value]
  simp only [utf8_value4, Nat.toUInt32, UInt32.ofNat_sub lower, UInt32.ofNat_add,
    UInt32.ofNat_shiftLeft a 18 (by decide), UInt32.ofNat_shiftLeft b 12 (by decide), UInt32.ofNat_shiftLeft c 6 (by decide)]
  rfl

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

/-- Widening a byte view by index preserves the unused destination suffix. -/
theorem widen_loop_spec {α : Type} (widen : UInt8 → α)
    (loop_ : Array α → Array UInt8 → UInt32 → Nat → Option (Array α × UInt32))
    (step : ∀ dst src at_ fuel, loop_ dst src at_ (fuel+1) =
      if at_ < src.size.toUInt32 then
        loop_ (dst.setIfInBounds at_.toNat (widen (src.getD at_.toNat 0))) src (at_+1) fuel
      else some (dst, at_))
    (src : Array UInt8) (sizeFits : src.size < 2^32) (bs : List UInt8)
    (dst : Array α) (at_ : UInt32) (fuel : Nat)
    (fits : at_.toNat ≤ src.size) (input : src.toList.drop at_.toNat = bs)
    (before room after : List α) (pos : at_.toNat = before.length) (slots : room.length = bs.length)
    (shape : dst.toList = before ++ room ++ after) (enough : bs.length < fuel) :
    loop_ dst src at_ fuel =
      some ((before ++ bs.map widen ++ after).toArray, src.size.toUInt32) := by
  have n : src.size.toUInt32.toNat = src.size := Nat.mod_eq_of_lt sizeFits
  have extent := congrArg List.length input
  simp only [List.length_drop, Array.length_toList] at extent
  induction bs generalizing at_ fuel dst before room with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have off : at_ = src.size.toUInt32 := UInt32.toNat_inj.mp (by simp at extent; omega)
      have empty_ : room = [] := List.length_eq_zero_iff.mp slots
      have dstEq : dst = (before++after).toArray := by simpa [empty_] using congrArg List.toArray shape
      rw [step]; simp [off, dstEq]
  | cons b bs ih =>
    simp only [List.length_cons] at extent slots enough
    have live : at_ < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have next : (at_+1).toNat = at_.toNat+1 := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change at_.toNat+1 < 2^32; omega)]; rfl
    rw [List.drop_eq_getElem_cons (by simp; omega)] at input
    obtain ⟨head,rest⟩ := List.cons.inj input
    have value : src.getD at_.toNat 0 = b := by simpa [Array.getD, show at_.toNat < src.size by omega] using head
    cases room with
    | nil => simp at slots
    | cons old spare =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        let nextDst := dst.setIfInBounds at_.toNat (widen b)
        have write : nextDst.toList = (before++[(widen b)]) ++ spare ++ after := by
          simp [nextDst, shape, pos, List.append_assoc, List.set_append_right]
        have tail := ih nextDst (at_+1) fuel (by omega) (next ▸ rest) (before++[(widen b)]) spare
          (by simp [next, pos]) (by simpa using slots) write (by omega) (by omega)
        rw [step]
        simpa [live, value, nextDst, List.append_assoc] using tail

end Oak.Stdlib.Strings
