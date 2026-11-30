import Std.Tactic.BVDecide
import Oak.Stdlib.UuidLaws
import Oak.Stdlib.UuidTextLaws

/-!
# Oak.Stdlib.UuidFormsLaws — which texts `uuid_parse_any` accepts

Laws of the extracted `uuid` package (`Oak/Stdlib/UuidExtracted.lean`,
generated from `stdlib/uuid.oak`). `uuid_parse_any` takes four spellings,
chosen by length. `UuidLaws.lean` proves that each spelling of a value
parses back to it; this module proves the converse for every input: the
texts accepted are exactly

* the hyphenated form of RFC 9562 section 4 (`WellFormed`, 36 characters);
* thirty-two hexadecimal digits (`SimpleForm`);
* `urn:uuid:` before the hyphenated form (`UrnForm`, 45 characters; RFC
  9562 section 4, the prefix matched without regard to case as RFC 8141
  section 2 requires of the scheme and the namespace identifier);
* the hyphenated form in braces (`BracedForm`, 38 characters),

and nothing else (`uuid_parse_any_ok_iff`), with the bytes stored being the
ones the digits spell (`uuid_parse_simple_ok`, `uuid_parse_urn_ok`,
`uuid_parse_braced_ok`) and every other input refused with the destination
unchanged (`uuid_parse_simple_malformed`, `uuid_parse_urn_malformed`,
`uuid_parse_braced_malformed`, `uuid_parse_any_length`).
https://datatracker.ietf.org/doc/html/rfc9562#section-4
https://datatracker.ietf.org/doc/html/rfc8141#section-2

The destination is sixteen bytes and lengths are below 2^32.
-/

namespace Oak.Stdlib.Uuid

set_option maxRecDepth 65536

/-! ## Thirty-two digits -/

/-- Thirty-two hexadecimal digits of either case. -/
def SimpleForm (s : Array UInt8) : Prop :=
  s.size = 32 ∧ ∀ i, i < 32 → isHexDig (s.getD i 0) = true

/-- The sixteen bytes thirty-two digits spell. -/
def simpleBytes (s : Array UInt8) : Array UInt8 :=
  #[byteOf (s.getD 0 0) (s.getD 1 0),
    byteOf (s.getD 2 0) (s.getD 3 0),
    byteOf (s.getD 4 0) (s.getD 5 0),
    byteOf (s.getD 6 0) (s.getD 7 0),
    byteOf (s.getD 8 0) (s.getD 9 0),
    byteOf (s.getD 10 0) (s.getD 11 0),
    byteOf (s.getD 12 0) (s.getD 13 0),
    byteOf (s.getD 14 0) (s.getD 15 0),
    byteOf (s.getD 16 0) (s.getD 17 0),
    byteOf (s.getD 18 0) (s.getD 19 0),
    byteOf (s.getD 20 0) (s.getD 21 0),
    byteOf (s.getD 22 0) (s.getD 23 0),
    byteOf (s.getD 24 0) (s.getD 25 0),
    byteOf (s.getD 26 0) (s.getD 27 0),
    byteOf (s.getD 28 0) (s.getD 29 0),
    byteOf (s.getD 30 0) (s.getD 31 0)]

/-- The fold of the sixteen pair flags in `uuid_parse_simple`. -/
def simpleDigits (s : Array UInt8) : UInt32 :=
  pair (hexValue (s.getD 0 0)) (hexValue (s.getD 1 0)) ||| pair (hexValue (s.getD 2 0)) (hexValue (s.getD 3 0)) ||| pair (hexValue (s.getD 4 0)) (hexValue (s.getD 5 0)) ||| pair (hexValue (s.getD 6 0)) (hexValue (s.getD 7 0)) ||| pair (hexValue (s.getD 8 0)) (hexValue (s.getD 9 0)) ||| pair (hexValue (s.getD 10 0)) (hexValue (s.getD 11 0)) ||| pair (hexValue (s.getD 12 0)) (hexValue (s.getD 13 0)) ||| pair (hexValue (s.getD 14 0)) (hexValue (s.getD 15 0)) ||| pair (hexValue (s.getD 16 0)) (hexValue (s.getD 17 0)) ||| pair (hexValue (s.getD 18 0)) (hexValue (s.getD 19 0)) ||| pair (hexValue (s.getD 20 0)) (hexValue (s.getD 21 0)) ||| pair (hexValue (s.getD 22 0)) (hexValue (s.getD 23 0)) ||| pair (hexValue (s.getD 24 0)) (hexValue (s.getD 25 0)) ||| pair (hexValue (s.getD 26 0)) (hexValue (s.getD 27 0)) ||| pair (hexValue (s.getD 28 0)) (hexValue (s.getD 29 0)) ||| pair (hexValue (s.getD 30 0)) (hexValue (s.getD 31 0))

theorem uuid_parse_simple_core (dst s : Array UInt8) (f : Nat) (hs : s.size = 32) (hd : dst.size = 16) :
    uuid_parse_simple dst s (f + 17) =
      some (if decide (simpleDigits s > 255) then (.Err .InvalidCharacter, dst) else (.Ok 16, simpleBytes s)) := by
  unfold uuid_parse_simple simpleDigits simpleBytes byteOf
  simp [hs, hd, UUID_SIZE, UUID_SIMPLE_SIZE, uuid_parse_simple.loop1, uuid_parse_simple.loop2, hex_value_eq, hex_pair_eq,
    overwrite16 dst hd]
  split <;> rfl

theorem range32 : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide

theorem simple_check_iff (s : Array UInt8) (hs : s.size = 32) :
    decide (simpleDigits s > 255) = false ↔ SimpleForm s := by
  have hd := digits_ok (hexValue (s.getD 0 0)) (hexValue (s.getD 1 0)) (hexValue (s.getD 2 0)) (hexValue (s.getD 3 0)) (hexValue (s.getD 4 0)) (hexValue (s.getD 5 0)) (hexValue (s.getD 6 0)) (hexValue (s.getD 7 0)) (hexValue (s.getD 8 0)) (hexValue (s.getD 9 0)) (hexValue (s.getD 10 0)) (hexValue (s.getD 11 0)) (hexValue (s.getD 12 0)) (hexValue (s.getD 13 0)) (hexValue (s.getD 14 0)) (hexValue (s.getD 15 0)) (hexValue (s.getD 16 0)) (hexValue (s.getD 17 0)) (hexValue (s.getD 18 0)) (hexValue (s.getD 19 0)) (hexValue (s.getD 20 0)) (hexValue (s.getD 21 0)) (hexValue (s.getD 22 0)) (hexValue (s.getD 23 0)) (hexValue (s.getD 24 0)) (hexValue (s.getD 25 0)) (hexValue (s.getD 26 0)) (hexValue (s.getD 27 0)) (hexValue (s.getD 28 0)) (hexValue (s.getD 29 0)) (hexValue (s.getD 30 0)) (hexValue (s.getD 31 0))
    (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _) (hexValue_le _)
  simp only [hexValue_lt_iff] at hd
  have hall : (∀ i, i < 32 → isHexDig (s.getD i 0) = true) ↔ ∀ i ∈ List.range 32, isHexDig (s.getD i 0) = true := by
    simp only [List.mem_range]
  simp only [decide_eq_false_iff_not, SimpleForm, hs, true_and]
  unfold simpleDigits
  rw [show ∀ (x : UInt32), (x > 255) = (255 < x) from fun _ => rfl, hd, hall, range32]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]

/-- Thirty-two digits are accepted and the bytes they spell stored. -/
theorem uuid_parse_simple_ok (dst s : Array UInt8) (f : Nat) (hw : SimpleForm s) (hd : dst.size = 16) :
    uuid_parse_simple dst s (f + 17) = some (.Ok 16, simpleBytes s) := by
  rw [uuid_parse_simple_core dst s f hw.1 hd, (simple_check_iff s hw.1).mpr hw]
  rfl

/-- Thirty-two characters with a non-digit among them are refused. -/
theorem uuid_parse_simple_malformed (dst s : Array UInt8) (f : Nat) (hs : s.size = 32) (hd : dst.size = 16)
    (hn : ¬ SimpleForm s) :
    uuid_parse_simple dst s (f + 17) = some (.Err .InvalidCharacter, dst) := by
  have hc : decide (simpleDigits s > 255) = true := by
    cases h : decide (simpleDigits s > 255) with
    | true => rfl
    | false => exact absurd ((simple_check_iff s hs).mp h) hn
  rw [uuid_parse_simple_core dst s f hs hd, hc]
  rfl

/-! ## `urn:uuid:` -/

/-- The characters `urn:uuid:`. -/
def urnPrefix : Array UInt8 := #[117, 114, 110, 58, 117, 117, 105, 100, 58]

/-- `urn:uuid:` in any case, then the hyphenated form. -/
def UrnForm (s : Array UInt8) : Prop :=
  s.size = 45 ∧ (∀ i, i < 9 → asciiLower (s.getD i 0) = urnPrefix.getD i 0) ∧ WellFormed (s.extract 9 45)

/-- The prefix test of `uuid_parse_urn`. -/
def urnTest (s : Array UInt8) : UInt32 :=
  (((((((((((s.getD 0 0).toUInt32 ||| 32) ^^^ 117) ||| (((s.getD 1 0).toUInt32 ||| 32) ^^^ 114)) ||| (((s.getD 2 0).toUInt32 ||| 32) ^^^ 110)) ||| ((s.getD 3 0).toUInt32 ^^^ 58)) ||| (((s.getD 4 0).toUInt32 ||| 32) ^^^ 117)) ||| (((s.getD 5 0).toUInt32 ||| 32) ^^^ 117)) ||| (((s.getD 6 0).toUInt32 ||| 32) ^^^ 105)) ||| (((s.getD 7 0).toUInt32 ||| 32) ^^^ 100)) ||| ((s.getD 8 0).toUInt32 ^^^ 58))

theorem or9_zero (t0 t1 t2 t3 t4 t5 t6 t7 t8 : UInt32) :
    (t0 ||| t1 ||| t2 ||| t3 ||| t4 ||| t5 ||| t6 ||| t7 ||| t8) = 0 ↔
      (t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0 ∧ t5 = 0 ∧ t6 = 0 ∧ t7 = 0 ∧ t8 = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    decide

theorem letter_fin : ∀ (p : Fin 5) (v : Fin 256),
    ((v.val.toUInt8.toUInt32 ||| 32) ^^^ (#[117, 114, 110, 105, 100] : Array UInt32).getD p.val 0 = 0) ↔
      asciiLower v.val.toUInt8 = (#[117, 114, 110, 105, 100] : Array UInt8).getD p.val 0 := by
  decide +kernel

theorem colon_fin : ∀ (v : Fin 256), (v.val.toUInt8.toUInt32 ^^^ 58 = 0) ↔ asciiLower v.val.toUInt8 = 58 := by
  decide +kernel

theorem letter_iff (p : Fin 5) (c : UInt8) :
    ((c.toUInt32 ||| 32) ^^^ (#[117, 114, 110, 105, 100] : Array UInt32).getD p.val 0 = 0) ↔
      asciiLower c = (#[117, 114, 110, 105, 100] : Array UInt8).getD p.val 0 := by
  have := letter_fin p ⟨c.toNat, UInt8.toNat_lt c⟩
  simpa using this

theorem colon_iff (c : UInt8) : (c.toUInt32 ^^^ 58 = 0) ↔ asciiLower c = 58 := by
  have := colon_fin ⟨c.toNat, UInt8.toNat_lt c⟩
  simpa using this

theorem urn_test_iff (s : Array UInt8) :
    urnTest s = 0 ↔ ∀ i, i < 9 → asciiLower (s.getD i 0) = urnPrefix.getD i 0 := by
  have hu := letter_iff ⟨0, by decide⟩
  have hr := letter_iff ⟨1, by decide⟩
  have hn := letter_iff ⟨2, by decide⟩
  have hi := letter_iff ⟨3, by decide⟩
  have hd := letter_iff ⟨4, by decide⟩
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at hu hr hn hi hd
  unfold urnTest
  rw [or9_zero, hu, hr, hn, colon_iff, hu, hu, hi, hd, colon_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
      h 6 (by omega), h 7 (by omega), h 8 (by omega)⟩

theorem uuid_parse_urn_core (dst s : Array UInt8) (fuel : Nat) (hs : s.size = 45) (hd : dst.size = 16) :
    uuid_parse_urn dst s fuel =
      (if urnTest s != 0 then some (.Err .InvalidCharacter, dst) else uuid_parse dst (s.extract 9 45) fuel) := by
  have h1 : (Nat.toUInt32 45 != (45 : UInt32)) = false := by decide
  have h2 : decide (Nat.toUInt32 16 < (16 : UInt32)) = false := by decide
  unfold uuid_parse_urn urnTest
  simp only [hs, hd, h1, h2, UUID_SIZE, UUID_URN_SIZE, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind]
  split
  · rfl
  · rw [bind_pair, bind_pair, bind_pair, bind_pair]; rfl

theorem extract_urn_size (s : Array UInt8) (hs : s.size = 45) : (s.extract 9 45).size = 36 := by
  simp [hs]

/-- `urn:uuid:` and a well-formed body are accepted; the bytes are the body's. -/
theorem uuid_parse_urn_ok (dst s : Array UInt8) (fuel : Nat) (hw : UrnForm s) (hd : dst.size = 16) :
    uuid_parse_urn dst s fuel = some (.Ok 16, parsedBytes (s.extract 9 45)) := by
  have ht : (urnTest s != 0) = false := by simpa using (urn_test_iff s).mpr hw.2.1
  rw [uuid_parse_urn_core dst s fuel hw.1 hd, ht]
  exact uuid_parse_ok dst _ fuel hw.2.2 hd

/-- Forty-five characters that are not that are refused. -/
theorem uuid_parse_urn_malformed (dst s : Array UInt8) (fuel : Nat) (hs : s.size = 45) (hd : dst.size = 16)
    (hn : ¬ UrnForm s) :
    uuid_parse_urn dst s fuel = some (.Err .InvalidCharacter, dst) := by
  rw [uuid_parse_urn_core dst s fuel hs hd]
  split
  · rfl
  · rename_i ht
    have ht' : urnTest s = 0 := by simpa using ht
    have hb : ¬ WellFormed (s.extract 9 45) := fun hb => hn ⟨hs, (urn_test_iff s).mp ht', hb⟩
    exact uuid_parse_malformed dst _ fuel (extract_urn_size s hs) hd hb

/-! ## Braces -/

/-- `{`, the hyphenated form, `}`. -/
def BracedForm (s : Array UInt8) : Prop :=
  s.size = 38 ∧ s.getD 0 0 = 123 ∧ s.getD 37 0 = 125 ∧ WellFormed (s.extract 1 37)

theorem uuid_parse_braced_core (dst s : Array UInt8) (fuel : Nat) (hs : s.size = 38) (hd : dst.size = 16) :
    uuid_parse_braced dst s fuel =
      (if ((s.getD 0 0 != 123) || (s.getD 37 0 != 125)) then some (.Err .InvalidCharacter, dst)
        else uuid_parse dst (s.extract 1 37) fuel) := by
  have h1 : (Nat.toUInt32 38 != (38 : UInt32)) = false := by decide
  have h2 : decide (Nat.toUInt32 16 < (16 : UInt32)) = false := by decide
  unfold uuid_parse_braced
  simp only [hs, hd, h1, h2, UUID_SIZE, UUID_BRACED_SIZE, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind]
  split
  · rfl
  · rw [bind_pair, bind_pair, bind_pair, bind_pair]; rfl

theorem extract_braced_size (s : Array UInt8) (hs : s.size = 38) : (s.extract 1 37).size = 36 := by
  simp [hs]

/-- Braces around a well-formed body are accepted; the bytes are the body's. -/
theorem uuid_parse_braced_ok (dst s : Array UInt8) (fuel : Nat) (hw : BracedForm s) (hd : dst.size = 16) :
    uuid_parse_braced dst s fuel = some (.Ok 16, parsedBytes (s.extract 1 37)) := by
  have ht : ((s.getD 0 0 != 123) || (s.getD 37 0 != 125)) = false := by simp [hw.2.1, hw.2.2.1]
  rw [uuid_parse_braced_core dst s fuel hw.1 hd, ht]
  exact uuid_parse_ok dst _ fuel hw.2.2.2 hd

/-- Thirty-eight characters that are not that are refused: both braces are required. -/
theorem uuid_parse_braced_malformed (dst s : Array UInt8) (fuel : Nat) (hs : s.size = 38) (hd : dst.size = 16)
    (hn : ¬ BracedForm s) :
    uuid_parse_braced dst s fuel = some (.Err .InvalidCharacter, dst) := by
  rw [uuid_parse_braced_core dst s fuel hs hd]
  split
  · rfl
  · rename_i ht
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at ht
    have hb : ¬ WellFormed (s.extract 1 37) := fun hb => hn ⟨hs, ht.1, ht.2, hb⟩
    exact uuid_parse_malformed dst _ fuel (extract_braced_size s hs) hd hb

/-! ## The lenient parser -/

/-- A length that is none of the four is refused as InvalidLength. -/
theorem uuid_parse_any_length (dst s : Array UInt8) (fuel : Nat) (hlt : s.size < 4294967296)
    (h36 : s.size ≠ 36) (h32 : s.size ≠ 32) (h45 : s.size ≠ 45) (h38 : s.size ≠ 38) :
    uuid_parse_any dst s fuel = some (.Err .InvalidLength, dst) := by
  have key : ∀ (n : Nat) (m : UInt32), m.toNat = n → s.size ≠ n → (s.size.toUInt32 == m) = false := by
    intro n m hm hne
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg UInt32.toNat he
    rw [size_toUInt32_toNat s hlt, hm] at this
    exact hne this
  unfold uuid_parse_any
  simp only [key 36 UUID_TEXT_SIZE rfl h36, key 32 UUID_SIMPLE_SIZE rfl h32, key 45 UUID_URN_SIZE rfl h45,
    key 38 UUID_BRACED_SIZE rfl h38, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `uuid_parse_any` accepts exactly the four spellings: the hyphenated form
of RFC 9562 section 4, thirty-two digits, the `urn:uuid:` form and the
braced form. No surrounding space, no mixed forms, no braces around the
32-digit form, no other length.
https://datatracker.ietf.org/doc/html/rfc9562#section-4 -/
theorem uuid_parse_any_ok_iff (dst s : Array UInt8) (f : Nat) (hlt : s.size < 4294967296) (hd : dst.size = 16) :
    (∃ n out, uuid_parse_any dst s (f + 17) = some (.Ok n, out)) ↔
      (WellFormed s ∨ SimpleForm s ∨ UrnForm s ∨ BracedForm s) := by
  by_cases h36 : s.size = 36
  · rw [uuid_parse_any_canonical dst s _ h36, uuid_parse_ok_iff dst s _ hlt hd]
    constructor
    · exact Or.inl
    · rintro (h | h | h | h)
      · exact h
      · exact absurd h.1 (by omega)
      · exact absurd h.1 (by omega)
      · exact absurd h.1 (by omega)
  · by_cases h32 : s.size = 32
    · rw [uuid_parse_any_simple dst s _ h32]
      constructor
      · rintro ⟨n, out, h⟩
        refine Or.inr (Or.inl ?_)
        apply Classical.byContradiction
        intro hn
        rw [uuid_parse_simple_malformed dst s f h32 hd hn] at h
        simp at h
      · rintro (h | h | h | h)
        · exact absurd h.1 (by omega)
        · exact ⟨16, _, uuid_parse_simple_ok dst s f h hd⟩
        · exact absurd h.1 (by omega)
        · exact absurd h.1 (by omega)
    · by_cases h45 : s.size = 45
      · rw [uuid_parse_any_urn dst s _ h45]
        constructor
        · rintro ⟨n, out, h⟩
          refine Or.inr (Or.inr (Or.inl ?_))
          apply Classical.byContradiction
          intro hn
          rw [uuid_parse_urn_malformed dst s _ h45 hd hn] at h
          simp at h
        · rintro (h | h | h | h)
          · exact absurd h.1 (by omega)
          · exact absurd h.1 (by omega)
          · exact ⟨16, _, uuid_parse_urn_ok dst s _ h hd⟩
          · exact absurd h.1 (by omega)
      · by_cases h38 : s.size = 38
        · rw [uuid_parse_any_braced dst s _ h38]
          constructor
          · rintro ⟨n, out, h⟩
            refine Or.inr (Or.inr (Or.inr ?_))
            apply Classical.byContradiction
            intro hn
            rw [uuid_parse_braced_malformed dst s _ h38 hd hn] at h
            simp at h
          · rintro (h | h | h | h)
            · exact absurd h.1 (by omega)
            · exact absurd h.1 (by omega)
            · exact absurd h.1 (by omega)
            · exact ⟨16, _, uuid_parse_braced_ok dst s _ h hd⟩
        · rw [uuid_parse_any_length dst s _ hlt h36 h32 h45 h38]
          constructor
          · rintro ⟨n, out, h⟩
            simp at h
          · rintro (h | h | h | h)
            · exact absurd h.1 h36
            · exact absurd h.1 h32
            · exact absurd h.1 h45
            · exact absurd h.1 h38

end Oak.Stdlib.Uuid
