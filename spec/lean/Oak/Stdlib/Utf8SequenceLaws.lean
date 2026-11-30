import Oak.Stdlib.Utf8Laws
import Oak.Utf8Validity

/-! # The scalar UTF-8 kernel and Unicode Table 3-7

The lead table is finite. Check its packed fields once for each lead byte,
then reason symbolically about the other three bytes. The two directions of
`sequence_width_spec` connect the extracted code to the constructors of `Seq`.
-/

namespace Oak.Stdlib.Utf8
open Oak.Utf8Validity (Seq)
set_option maxRecDepth 65536

private def continuation (b : Nat) : Prop := 0x80 ≤ b ∧ b ≤ 0xBF
private instance (b : Nat) : Decidable (continuation b) := inferInstanceAs (Decidable (_ ∧ _))

private def rowWidth (a b c d : Nat) : Nat :=
  let w := leadWidth a
  let range := secondRange a
  if w = 0 then 0 else if w = 1 then 1 else
  if b < range.1 ∨ range.2 < b then 0 else if w = 2 then 2 else
  if ¬continuation c then 0 else if w = 3 then 3 else
  if ¬continuation d then 0 else 4

private theorem lead_fields : ∀ i : Fin 256,
    let info := (UTF8_LEAD.getD i.val 0).toUInt32
    let w := info &&& 7
    decide (info ≤ 1) = decide (leadWidth i.val ≤ 1) ∧
    (leadWidth i.val ≤ 1 → info = (leadWidth i.val).toUInt32) ∧
    (w == 2) = decide (leadWidth i.val = 2) ∧
    (w == 3) = decide (leadWidth i.val = 3) := by decide +kernel

private theorem second_rejected (a b : UInt8) (multi : 2 ≤ leadWidth a.toNat) :
    (((UTF8_SECOND.getD b.toUInt32.toNat 0).toUInt32 &&&
      (UTF8_LEAD.getD a.toNat 0).toUInt32) == 0) =
      decide (b.toNat < (secondRange a.toNat).1 ∨ (secondRange a.toNat).2 < b.toNat) := by
  rw [UInt8.toNat_toUInt32, second_class_block ⟨b.toNat, b.toNat_lt⟩,
    lead_second_range ⟨a.toNat, a.toNat_lt⟩ multi ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩]
  dsimp only
  unfold secondRange
  (repeat' split) <;> simp only [Nat.reduceDiv, decide_eq_decide] <;> omega

private theorem continuation_mask (b : UInt8) :
    (b.toUInt32 &&& 192 != 128) = decide (¬continuation b.toNat) := by
  have h : ∀ i : Fin 256, (i.val.toUInt8.toUInt32 &&& 192 != 128) =
      decide (¬continuation i.val) := by decide +kernel
  simpa using h ⟨b.toNat, b.toNat_lt⟩

theorem lead_index_mask (a : UInt8) : a.toUInt32 &&& 255 = a.toUInt32 := by
  have mask : ∀ i : Fin 256, i.val.toUInt8.toUInt32 &&& 255 = i.val.toUInt8.toUInt32 := by
    decide +kernel
  simpa using mask ⟨a.toNat, a.toNat_lt⟩

private theorem kernel_row (a b c d : UInt8) (fuel : Nat) :
    utf8_sequence_width a.toUInt32 b c.toUInt32 d.toUInt32 fuel =
      some (rowWidth a.toNat b.toNat c.toNat d.toNat).toUInt32 := by
  obtain ⟨small, value, two, three⟩ := lead_fields ⟨a.toNat, a.toNat_lt⟩
  simp only [utf8_sequence_width, lead_index_mask, UInt8.toNat_toUInt32, small, decide_eq_true_eq]
  by_cases direct : leadWidth a.toNat ≤ 1
  · rw [if_pos direct, value direct]
    rcases (show leadWidth a.toNat = 0 ∨ leadWidth a.toNat = 1 by omega) with h | h <;>
      simp [rowWidth, h]
  rw [if_neg direct]
  have z : leadWidth a.toNat ≠ 0 := by omega
  have o : leadWidth a.toNat ≠ 1 := by omega
  simp only [utf8_multibyte_width, second_rejected a b (by omega), two, three, continuation_mask, decide_eq_true_eq,
    pure, rowWidth, z, o, apply_ite Nat.toUInt32]
  rfl

private theorem rowWidth_le (a b c d : Nat) : rowWidth a b c d ≤ 4 := by
  simp only [rowWidth]
  (repeat' split) <;> decide

private theorem rowWidth_eq (a b c d n : Nat) (pos : 0 < n) :
    rowWidth a b c d = n ↔ leadWidth a = n ∧
      (2 ≤ n → (secondRange a).1 ≤ b ∧ b ≤ (secondRange a).2) ∧
      (3 ≤ n → continuation c) ∧ (4 ≤ n → continuation d) := by
  have bound : leadWidth a ≤ 4 := by unfold leadWidth; (repeat' split) <;> decide
  have sizes : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 4 < n := by omega
  rcases sizes with rfl | rfl | rfl | rfl | large <;>
    simp only [rowWidth] <;> (repeat' split) <;> simp_all [continuation] <;> omega

private theorem prefix_of_row (a b c d n : Nat) (pos : 0 < n) (h : rowWidth a b c d = n) :
    ∃ scalar, Seq ([a, b, c, d].take n) scalar := by
  obtain ⟨lead, sec, tc, td⟩ := (rowWidth_eq a b c d n pos).mp h
  have upper := rowWidth_le a b c d
  have sizes : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases sizes with rfl | rfl | rfl | rfl
  · exact ⟨_, .ascii (by unfold leadWidth at lead; (repeat' split at lead) <;> omega)⟩
  · obtain ⟨lo, hi⟩ := sec (by decide)
    have range : 0xC2 ≤ a ∧ a ≤ 0xDF := by unfold leadWidth at lead; (repeat' split at lead) <;> omega
    simp [secondRange, show a ≠ 0xE0 by omega, show a ≠ 0xED by omega,
      show a ≠ 0xF0 by omega, show a ≠ 0xF4 by omega] at lo hi
    exact ⟨_, .two range.1 range.2 lo hi⟩
  · obtain ⟨lo, hi⟩ := sec (by decide)
    obtain ⟨c0, c1⟩ := tc (by decide)
    have range : 0xE0 ≤ a ∧ a ≤ 0xEF := by unfold leadWidth at lead; (repeat' split at lead) <;> omega
    by_cases e0 : a = 0xE0
    · subst a; exact ⟨_, .threeE0 lo hi c0 c1⟩
    by_cases ed : a = 0xED
    · subst a; exact ⟨_, .threeED lo hi c0 c1⟩
    simp [secondRange, e0, ed, show a ≠ 0xF0 by omega, show a ≠ 0xF4 by omega] at lo hi
    by_cases mid : a ≤ 0xEC
    · exact ⟨_, .threeMid (by omega) mid lo hi c0 c1⟩
    · exact ⟨_, .threeHigh (by omega) range.2 lo hi c0 c1⟩
  · obtain ⟨lo, hi⟩ := sec (by decide)
    obtain ⟨c0, c1⟩ := tc (by decide)
    obtain ⟨d0, d1⟩ := td (by decide)
    have range : 0xF0 ≤ a ∧ a ≤ 0xF4 := by unfold leadWidth at lead; (repeat' split at lead) <;> omega
    by_cases f0 : a = 0xF0
    · subst a; exact ⟨_, .fourF0 lo hi c0 c1 d0 d1⟩
    by_cases f4 : a = 0xF4
    · subst a; exact ⟨_, .fourF4 lo hi c0 c1 d0 d1⟩
    simp [secondRange, f0, f4, show a ≠ 0xE0 by omega, show a ≠ 0xED by omega] at lo hi
    exact ⟨_, .fourMid (by omega) (by omega) lo hi c0 c1 d0 d1⟩

private theorem row_of_prefix (a b c d n scalar : Nat) (pos : 0 < n) (bound : n ≤ 4)
    (seq : Seq ([a, b, c, d].take n) scalar) : rowWidth a b c d = n := by
  apply (rowWidth_eq a b c d n pos).mpr
  have sizes : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases sizes with rfl | rfl | rfl | rfl <;> simp at seq <;> cases seq <;>
    simp_all [leadWidth, secondRange, continuation] <;>
    (repeat' split) <;> omega

/-- The extracted kernel recognizes exactly the well-formed prefixes of its
four-byte input window and reports their exact width. -/
theorem sequence_width_spec (a b c d : UInt8) (fuel : Nat) :
    ∃ w : Nat, w ≤ 4 ∧
      utf8_sequence_width a.toUInt32 b c.toUInt32 d.toUInt32 fuel = some w.toUInt32 ∧
      ∀ n, 0 < n → n ≤ 4 → (w = n ↔
        ∃ s, Seq ([a.toNat, b.toNat, c.toNat, d.toNat].take n) s) := by
  refine ⟨_, rowWidth_le .., kernel_row a b c d fuel, ?_⟩
  intro n pos bound
  exact ⟨prefix_of_row _ _ _ _ n pos, fun ⟨s, seq⟩ => row_of_prefix _ _ _ _ n s pos bound seq⟩

end Oak.Stdlib.Utf8
