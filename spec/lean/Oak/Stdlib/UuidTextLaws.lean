import Std.Tactic.BVDecide
import Oak.Stdlib.UuidLaws
import Oak.Stdlib.UuidBytesLaws

/-!
# Oak.Stdlib.UuidTextLaws — which texts `uuid_parse` accepts, and the canonical form

Laws of the extracted `uuid` package (`Oak/Stdlib/UuidExtracted.lean`,
generated from `stdlib/uuid.oak`). `UuidLaws.lean` proves that formatting a
value and parsing the text gives the value back. This module proves the
other half, for every input text.

RFC 9562 section 4 gives the text form as
`4hexOctet "-" 2hexOctet "-" 2hexOctet "-" 2hexOctet "-" 6hexOctet`, where
`hexOctet = HEXDIG HEXDIG` and a digit is `0`-`9`, `a`-`f` or `A`-`F`:
thirty-six characters, hyphens at 8, 13, 18 and 23, hexadecimal digits
everywhere else. `WellFormed` is that grammar.
https://datatracker.ietf.org/doc/html/rfc9562#section-4

* `uuid_parse_ok`, `uuid_parse_malformed`, `uuid_parse_length`,
  `uuid_parse_short`: what `uuid_parse` returns on every input. It accepts
  exactly the well-formed texts (`uuid_parse_ok_iff`); every other text is
  refused, with the destination unchanged.
* `uuid_parse_format`: parsing a well-formed text and formatting the value
  gives the text with its letters in lower case (`asciiLower`), or in upper
  case when asked: the canonical form. With `uuid_format_parse` the two
  functions are inverse up to the case of the letters.
* `uuid_parse_case`: two well-formed texts parse to the same value exactly
  when they are equal up to the case of their letters.

The destination is sixteen bytes and lengths are below 2^32, as in
`UuidLaws.lean`.
-/

namespace Oak.Stdlib.Uuid

set_option maxRecDepth 65536

/-! ## Hexadecimal digits -/

/-- An ASCII hexadecimal digit: `0`-`9`, `A`-`F`, `a`-`f` (RFC 5234 `HEXDIG`,
in either case as RFC 9562 section 4 allows on input). -/
def isHexDig (c : UInt8) : Bool :=
  (decide (48 ≤ c) && decide (c ≤ 57)) || (decide (65 ≤ c) && decide (c ≤ 70)) || (decide (97 ≤ c) && decide (c ≤ 102))

/-- An ASCII upper-case letter mapped to lower case; every other byte kept. -/
def asciiLower (c : UInt8) : UInt8 := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- An ASCII lower-case letter mapped to upper case; every other byte kept. -/
def asciiUpper (c : UInt8) : UInt8 := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

/-- The case `uuid_format` writes. -/
def caseOf (upper : Bool) (c : UInt8) : UInt8 := if upper then asciiUpper c else asciiLower c

theorem hexValue_lt_fin : ∀ v : Fin 256, decide (hexValue v.val.toUInt8 < 16) = isHexDig v.val.toUInt8 := by
  decide +kernel

theorem hexValue_le_fin : ∀ v : Fin 256, hexValue v.val.toUInt8 ≤ 16 := by
  decide +kernel

theorem symbol_value_fin : ∀ (u : Bool) (v : Fin 256), isHexDig v.val.toUInt8 = true →
    symbol u (hexValue v.val.toUInt8).toUInt8 = caseOf u v.val.toUInt8 := by
  decide +kernel

/-- `hex_value` answers a nibble exactly on the hexadecimal digits. -/
theorem hexValue_lt_iff (c : UInt8) : hexValue c < 16 ↔ isHexDig c = true := by
  have := hexValue_lt_fin ⟨c.toNat, UInt8.toNat_lt c⟩
  simp only [Nat.toUInt8, UInt8.ofNat_toNat] at this
  rw [← this, decide_eq_true_iff]

/-- Every other byte reads as sixteen. -/
theorem hexValue_le (c : UInt8) : hexValue c ≤ 16 := by
  have := hexValue_le_fin ⟨c.toNat, UInt8.toNat_lt c⟩
  simpa using this

/-- The symbol `hex_digit` writes for the nibble a digit spells is that digit in the requested case. -/
theorem symbol_value (u : Bool) (c : UInt8) (h : isHexDig c = true) : symbol u (hexValue c).toUInt8 = caseOf u c := by
  have := symbol_value_fin u ⟨c.toNat, UInt8.toNat_lt c⟩
  simp only [Nat.toUInt8, UInt8.ofNat_toNat] at this
  exact this h

/-! ## The grammar -/

/-- The positions of the thirty-two digits. -/
def digitPositions : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

/-- The positions of the four hyphens. -/
def hyphenPositions : List Nat := [8, 13, 18, 23]

/-- The 8-4-4-4-12 text form of RFC 9562 section 4: thirty-six characters,
`-` at 8, 13, 18 and 23, a hexadecimal digit of either case at every other
position.
https://datatracker.ietf.org/doc/html/rfc9562#section-4 -/
def WellFormed (s : Array UInt8) : Prop :=
  s.size = 36 ∧ (∀ i ∈ hyphenPositions, s.getD i 0 = 45) ∧ (∀ i ∈ digitPositions, isHexDig (s.getD i 0) = true)

/-- The digit positions are the positions below thirty-six that are not hyphen positions. -/
theorem digitPositions_spec (i : Nat) : i ∈ digitPositions ↔ i < 36 ∧ i ∉ hyphenPositions := by
  by_cases h : i < 36
  · have key : ∀ k : Fin 36, k.val ∈ digitPositions ↔ k.val < 36 ∧ k.val ∉ hyphenPositions := by decide
    exact key ⟨i, h⟩
  · constructor
    · intro hm
      simp [digitPositions] at hm
      omega
    · intro hm; exact absurd hm.1 h

/-- The byte two characters spell: `uuid_hex_pair` of their values, truncated. -/
def byteOf (a b : UInt8) : UInt8 := (pair (hexValue a) (hexValue b)).toUInt8

/-- The sixteen bytes a text spells, read from the digit positions. -/
def parsedBytes (s : Array UInt8) : Array UInt8 :=
  #[byteOf (s.getD 0 0) (s.getD 1 0),
    byteOf (s.getD 2 0) (s.getD 3 0),
    byteOf (s.getD 4 0) (s.getD 5 0),
    byteOf (s.getD 6 0) (s.getD 7 0),
    byteOf (s.getD 9 0) (s.getD 10 0),
    byteOf (s.getD 11 0) (s.getD 12 0),
    byteOf (s.getD 14 0) (s.getD 15 0),
    byteOf (s.getD 16 0) (s.getD 17 0),
    byteOf (s.getD 19 0) (s.getD 20 0),
    byteOf (s.getD 21 0) (s.getD 22 0),
    byteOf (s.getD 24 0) (s.getD 25 0),
    byteOf (s.getD 26 0) (s.getD 27 0),
    byteOf (s.getD 28 0) (s.getD 29 0),
    byteOf (s.getD 30 0) (s.getD 31 0),
    byteOf (s.getD 32 0) (s.getD 33 0),
    byteOf (s.getD 34 0) (s.getD 35 0)]

/-- The fold of the sixteen pair flags in `uuid_parse`. -/
def digitsOf (s : Array UInt8) : UInt32 :=
  pair (hexValue (s.getD 0 0)) (hexValue (s.getD 1 0)) ||| pair (hexValue (s.getD 2 0)) (hexValue (s.getD 3 0)) ||| pair (hexValue (s.getD 4 0)) (hexValue (s.getD 5 0)) ||| pair (hexValue (s.getD 6 0)) (hexValue (s.getD 7 0)) ||| pair (hexValue (s.getD 9 0)) (hexValue (s.getD 10 0)) ||| pair (hexValue (s.getD 11 0)) (hexValue (s.getD 12 0)) ||| pair (hexValue (s.getD 14 0)) (hexValue (s.getD 15 0)) ||| pair (hexValue (s.getD 16 0)) (hexValue (s.getD 17 0)) ||| pair (hexValue (s.getD 19 0)) (hexValue (s.getD 20 0)) ||| pair (hexValue (s.getD 21 0)) (hexValue (s.getD 22 0)) ||| pair (hexValue (s.getD 24 0)) (hexValue (s.getD 25 0)) ||| pair (hexValue (s.getD 26 0)) (hexValue (s.getD 27 0)) ||| pair (hexValue (s.getD 28 0)) (hexValue (s.getD 29 0)) ||| pair (hexValue (s.getD 30 0)) (hexValue (s.getD 31 0)) ||| pair (hexValue (s.getD 32 0)) (hexValue (s.getD 33 0)) ||| pair (hexValue (s.getD 34 0)) (hexValue (s.getD 35 0))

/-- The fold of the four hyphen tests in `uuid_parse`. -/
def hyphensOf (s : Array UInt8) : UInt32 :=
  ((s.getD 8 0).toUInt32 ^^^ 45) ||| ((s.getD 13 0).toUInt32 ^^^ 45) ||| ((s.getD 18 0).toUInt32 ^^^ 45) ||| ((s.getD 23 0).toUInt32 ^^^ 45)

/-- `uuid_parse` on thirty-six characters and a sixteen-byte destination:
one test, then sixteen stores. -/
theorem uuid_parse_core (dst s : Array UInt8) (fuel : Nat) (hs : s.size = 36) (hd : dst.size = 16) :
    uuid_parse dst s fuel =
      some (if (decide (digitsOf s > 255) || (hyphensOf s != 0)) then (.Err .InvalidCharacter, dst)
        else (.Ok 16, parsedBytes s)) := by
  have h1 : (Nat.toUInt32 36 != (36 : UInt32)) = false := by decide
  have h2 : decide (Nat.toUInt32 36 ≥ (36 : UInt32)) = true := by decide
  have h3 : decide (Nat.toUInt32 16 ≥ (16 : UInt32)) = true := by decide
  unfold uuid_parse digitsOf hyphensOf parsedBytes byteOf
  simp only [hs, hd, h1, h2, h3, UUID_SIZE, UUID_TEXT_SIZE, hex_value_eq, hex_pair_eq, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, overwrite16 dst hd, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  split <;> rfl

theorem digits_ok (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 : UInt32)
    (b0 : h0 ≤ 16) (b1 : h1 ≤ 16) (b2 : h2 ≤ 16) (b3 : h3 ≤ 16) (b4 : h4 ≤ 16) (b5 : h5 ≤ 16) (b6 : h6 ≤ 16) (b7 : h7 ≤ 16) (b8 : h8 ≤ 16) (b9 : h9 ≤ 16) (b10 : h10 ≤ 16) (b11 : h11 ≤ 16) (b12 : h12 ≤ 16) (b13 : h13 ≤ 16) (b14 : h14 ≤ 16) (b15 : h15 ≤ 16) (b16 : h16 ≤ 16) (b17 : h17 ≤ 16) (b18 : h18 ≤ 16) (b19 : h19 ≤ 16) (b20 : h20 ≤ 16) (b21 : h21 ≤ 16) (b22 : h22 ≤ 16) (b23 : h23 ≤ 16) (b24 : h24 ≤ 16) (b25 : h25 ≤ 16) (b26 : h26 ≤ 16) (b27 : h27 ≤ 16) (b28 : h28 ≤ 16) (b29 : h29 ≤ 16) (b30 : h30 ≤ 16) (b31 : h31 ≤ 16) :
    ¬ ((255 : UInt32) < (pair h0 h1 ||| pair h2 h3 ||| pair h4 h5 ||| pair h6 h7 ||| pair h8 h9 ||| pair h10 h11 ||| pair h12 h13 ||| pair h14 h15 ||| pair h16 h17 ||| pair h18 h19 ||| pair h20 h21 ||| pair h22 h23 ||| pair h24 h25 ||| pair h26 h27 ||| pair h28 h29 ||| pair h30 h31)) ↔
      (h0 < 16 ∧ h1 < 16 ∧ h2 < 16 ∧ h3 < 16 ∧ h4 < 16 ∧ h5 < 16 ∧ h6 < 16 ∧ h7 < 16 ∧ h8 < 16 ∧ h9 < 16 ∧ h10 < 16 ∧ h11 < 16 ∧ h12 < 16 ∧ h13 < 16 ∧ h14 < 16 ∧ h15 < 16 ∧ h16 < 16 ∧ h17 < 16 ∧ h18 < 16 ∧ h19 < 16 ∧ h20 < 16 ∧ h21 < 16 ∧ h22 < 16 ∧ h23 < 16 ∧ h24 < 16 ∧ h25 < 16 ∧ h26 < 16 ∧ h27 < 16 ∧ h28 < 16 ∧ h29 < 16 ∧ h30 < 16 ∧ h31 < 16) := by
  unfold pair
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩
    bv_decide (config := { timeout := 120 })

theorem hyphens_ok (x0 x1 x2 x3 : UInt8) :
    ((x0.toUInt32 ^^^ 45) ||| (x1.toUInt32 ^^^ 45) ||| (x2.toUInt32 ^^^ 45) ||| (x3.toUInt32 ^^^ 45)) = 0 ↔
      (x0 = 45 ∧ x1 = 45 ∧ x2 = 45 ∧ x3 = 45) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

/-- The one test of `uuid_parse` passes exactly on the grammar. -/
theorem check_iff (s : Array UInt8) (hs : s.size = 36) :
    (decide (digitsOf s > 255) || (hyphensOf s != 0)) = false ↔ WellFormed s := by
  have hd := digits_ok (hexValue (s.getD 0 0)) (hexValue (s.getD 1 0)) (hexValue (s.getD 2 0)) (hexValue (s.getD 3 0)) (hexValue (s.getD 4 0)) (hexValue (s.getD 5 0)) (hexValue (s.getD 6 0)) (hexValue (s.getD 7 0)) (hexValue (s.getD 9 0)) (hexValue (s.getD 10 0)) (hexValue (s.getD 11 0)) (hexValue (s.getD 12 0)) (hexValue (s.getD 14 0)) (hexValue (s.getD 15 0)) (hexValue (s.getD 16 0)) (hexValue (s.getD 17 0)) (hexValue (s.getD 19 0)) (hexValue (s.getD 20 0)) (hexValue (s.getD 21 0)) (hexValue (s.getD 22 0)) (hexValue (s.getD 24 0)) (hexValue (s.getD 25 0)) (hexValue (s.getD 26 0)) (hexValue (s.getD 27 0)) (hexValue (s.getD 28 0)) (hexValue (s.getD 29 0)) (hexValue (s.getD 30 0)) (hexValue (s.getD 31 0)) (hexValue (s.getD 32 0)) (hexValue (s.getD 33 0)) (hexValue (s.getD 34 0)) (hexValue (s.getD 35 0))
    (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _)
  have hh := hyphens_ok (s.getD 8 0) (s.getD 13 0) (s.getD 18 0) (s.getD 23 0)
  simp only [hexValue_lt_iff] at hd
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq, WellFormed, hs, true_and]
  unfold digitsOf hyphensOf
  rw [show ∀ (x : UInt32), (x > 255) = (255 < x) from fun _ => rfl, hd, hh]
  simp only [hyphenPositions, digitPositions, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨hy, hx⟩
  · rintro ⟨hy, hx⟩; exact ⟨hx, hy⟩

/-! ## What `uuid_parse` returns, on every input -/

/-- A well-formed text is accepted and its sixteen bytes stored. -/
theorem uuid_parse_ok (dst s : Array UInt8) (fuel : Nat) (hw : WellFormed s) (hd : dst.size = 16) :
    uuid_parse dst s fuel = some (.Ok 16, parsedBytes s) := by
  rw [uuid_parse_core dst s fuel hw.1 hd, (check_iff s hw.1).mpr hw]
  rfl

/-- Thirty-six characters that are not the grammar are refused as
InvalidCharacter: a non-digit at a digit position, or anything but `-` at
8, 13, 18 or 23. The destination is unchanged. -/
theorem uuid_parse_malformed (dst s : Array UInt8) (fuel : Nat) (hs : s.size = 36) (hd : dst.size = 16)
    (hn : ¬ WellFormed s) :
    uuid_parse dst s fuel = some (.Err .InvalidCharacter, dst) := by
  have hc : (decide (digitsOf s > 255) || (hyphensOf s != 0)) = true := by
    cases h : (decide (digitsOf s > 255) || (hyphensOf s != 0)) with
    | true => rfl
    | false => exact absurd ((check_iff s hs).mp h) hn
  rw [uuid_parse_core dst s fuel hs hd, hc]
  rfl

/-- Any other length is refused as InvalidLength, whatever the characters
and whatever the destination: no braces, no URN prefix, no 32-digit form,
no surrounding space. The destination is unchanged. -/
theorem uuid_parse_length (dst s : Array UInt8) (fuel : Nat) (hlt : s.size < 4294967296) (hs : s.size ≠ 36) :
    uuid_parse dst s fuel = some (.Err .InvalidLength, dst) := by
  have key : (s.size.toUInt32 != UUID_TEXT_SIZE) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro he
    have := congrArg UInt32.toNat he
    rw [size_toUInt32_toNat s hlt] at this
    exact hs this
  unfold uuid_parse
  rw [if_pos key]
  rfl

/-- Thirty-six characters and a destination shorter than sixteen bytes are
refused as DestinationTooSmall before any character is examined: a
malformed text reports the destination, not the character. -/
theorem uuid_parse_short (dst s : Array UInt8) (fuel : Nat) (hs : s.size = 36) (hd : dst.size < 16) :
    uuid_parse dst s fuel = some (.Err .DestinationTooSmall, dst) := by
  have h1 : (Nat.toUInt32 36 != (36 : UInt32)) = false := by decide
  have h3 : decide (dst.size.toUInt32 ≥ (16 : UInt32)) = false := by
    have := ofNat_lt16 _ hd
    simp only [ge_iff_le, decide_eq_false_iff_not, UInt32.not_le]
    exact this
  unfold uuid_parse
  simp only [hs, h1, h3, UUID_TEXT_SIZE, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
  rfl

/-- `uuid_parse` accepts exactly the grammar of RFC 9562 section 4.
https://datatracker.ietf.org/doc/html/rfc9562#section-4 -/
theorem uuid_parse_ok_iff (dst s : Array UInt8) (fuel : Nat) (hlt : s.size < 4294967296) (hd : dst.size = 16) :
    (∃ n out, uuid_parse dst s fuel = some (.Ok n, out)) ↔ WellFormed s := by
  constructor
  · rintro ⟨n, out, h⟩
    apply Classical.byContradiction
    intro hn
    by_cases hs : s.size = 36
    · rw [uuid_parse_malformed dst s fuel hs hd hn] at h
      simp at h
    · rw [uuid_parse_length dst s fuel hlt hs] at h
      simp at h
  · intro hw
    exact ⟨16, parsedBytes s, uuid_parse_ok dst s fuel hw hd⟩

/-! ## The canonical form -/

theorem symbol_congr (u : Bool) (x y : UInt8) (h : x &&& 15 = y &&& 15) : symbol u x = symbol u y := by
  unfold symbol; rw [h]

theorem pair_hi (h l : UInt32) (hh : h < 16) (hl : l < 16) : ((pair h l).toUInt8 >>> 4) &&& 15 = h.toUInt8 &&& 15 := by
  unfold pair; bv_decide (config := { timeout := 120 })

theorem pair_lo (h l : UInt32) (hh : h < 16) (hl : l < 16) : ((pair h l).toUInt8 &&& 15) &&& 15 = l.toUInt8 &&& 15 := by
  unfold pair; bv_decide (config := { timeout := 120 })

/-- The first symbol of the byte two digits spell is the first digit, in the requested case. -/
theorem symbol_hi (u : Bool) (a b : UInt8) (ha : isHexDig a = true) (hb : isHexDig b = true) :
    symbol u (byteOf a b >>> 4) = caseOf u a := by
  rw [← symbol_value u a ha]
  exact symbol_congr u _ _ (pair_hi _ _ ((hexValue_lt_iff a).mpr ha) ((hexValue_lt_iff b).mpr hb))

/-- The second symbol is the second digit. -/
theorem symbol_lo (u : Bool) (a b : UInt8) (ha : isHexDig a = true) (hb : isHexDig b = true) :
    symbol u (byteOf a b &&& 15) = caseOf u b := by
  rw [← symbol_value u b hb]
  exact symbol_congr u _ _ (pair_lo _ _ ((hexValue_lt_iff a).mpr ha) ((hexValue_lt_iff b).mpr hb))

theorem caseOf_hyphen (u : Bool) : caseOf u 45 = 45 := by
  cases u <;> decide

/-- The text of the bytes a well-formed text spells is that text, its
letters in the case asked for. -/
theorem textOf_parsedBytes (upper : Bool) (s : Array UInt8) (hw : WellFormed s) :
    textOf upper (parsedBytes s) = s.map (caseOf upper) := by
  obtain ⟨hs, hh, hx⟩ := hw
  obtain ⟨l⟩ := s
  match l, hs with
  | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: c13 :: c14 :: c15 :: c16 :: c17 :: c18 :: c19 :: c20 :: c21 :: c22 :: c23 :: c24 :: c25 :: c26 :: c27 :: c28 :: c29 :: c30 :: c31 :: c32 :: c33 :: c34 :: c35 :: [], _ =>
    simp [hyphenPositions] at hh
    simp [digitPositions] at hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
    simp [textOf, parsedBytes, symbol_hi, symbol_lo, caseOf_hyphen, hx]

/-- Parse, then format, is the canonical form: a well-formed text comes
back with its hexadecimal letters in lower case (in upper case when `upper`
is set) and every other character, the hyphens included, as it was. With
`uuid_format_parse` (format, then parse, is the identity) the text form and
the sixteen bytes determine each other up to the case of the letters. -/
theorem uuid_parse_format (dst txt s : Array UInt8) (upper : Bool) (fuel : Nat) (hw : WellFormed s) (hd : dst.size = 16)
    (ht : txt.size = 36) :
    uuid_parse dst s fuel = some (.Ok 16, parsedBytes s) ∧
      uuid_format txt (parsedBytes s) upper fuel = some (.Ok 36, s.map (caseOf upper)) := by
  refine ⟨uuid_parse_ok dst s fuel hw hd, ?_⟩
  rw [uuid_format_eq (parsedBytes s) txt upper fuel rfl ht, textOf_parsedBytes upper s hw]

/-- The canonical form is well formed and is a fixed point: formatting in
lower case writes only lower-case digits. -/
theorem textOf_wellFormed (upper : Bool) (x : Array UInt8) : WellFormed (textOf upper x) := by
  have key : ∀ (u : Bool) (v : Fin 256), isHexDig (symbol u v.val.toUInt8) = true := by decide +kernel
  have sym : ∀ (v : UInt8), isHexDig (symbol upper v) = true := by
    intro v
    have := key upper ⟨v.toNat, UInt8.toNat_lt v⟩
    simpa using this
  refine ⟨rfl, ?_, ?_⟩
  · simp [hyphenPositions, textOf]
  · simp [digitPositions, textOf, sym]

/-! ## Parsing ignores exactly the case of the letters -/

theorem hexValue_lower_fin : ∀ v : Fin 256, hexValue (asciiLower v.val.toUInt8) = hexValue v.val.toUInt8 := by
  decide +kernel

theorem hexValue_lower (c : UInt8) : hexValue (asciiLower c) = hexValue c := by
  have := hexValue_lower_fin ⟨c.toNat, UInt8.toNat_lt c⟩
  simpa using this

theorem parsedBytes_lower (s : Array UInt8) (hs : s.size = 36) : parsedBytes (s.map asciiLower) = parsedBytes s := by
  obtain ⟨l⟩ := s
  match l, hs with
  | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: c13 :: c14 :: c15 :: c16 :: c17 :: c18 :: c19 :: c20 :: c21 :: c22 :: c23 :: c24 :: c25 :: c26 :: c27 :: c28 :: c29 :: c30 :: c31 :: c32 :: c33 :: c34 :: c35 :: [], _ =>
    simp [parsedBytes, byteOf, hexValue_lower]

/-- Two well-formed texts spell the same sixteen bytes exactly when they
are the same text up to the case of their letters: `uuid_parse` identifies
nothing else. -/
theorem uuid_parse_case (s t : Array UInt8) (hs : WellFormed s) (ht : WellFormed t) :
    parsedBytes s = parsedBytes t ↔ s.map asciiLower = t.map asciiLower := by
  have hc : caseOf false = asciiLower := by funext c; rfl
  constructor
  · intro h
    have h1 := textOf_parsedBytes false s hs
    have h2 := textOf_parsedBytes false t ht
    rw [hc] at h1 h2
    rw [← h1, ← h2, h]
  · intro h
    rw [← parsedBytes_lower s hs.1, ← parsedBytes_lower t ht.1, h]

end Oak.Stdlib.Uuid
