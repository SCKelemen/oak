import Oak.Stdlib.SlicesU32Extracted
import Oak.Stdlib.BytesLaws

namespace Oak.Stdlib.SlicesU32

/-- The matching loop reaches the first mismatch, or the end when all elements agree. -/
theorem scan_to (s p : Array UInt32) (n stop : UInt32) (width : s.size.toUInt32 = n) (hs : stop ≤ n)
    (same : ∀ j < stop, s.getD j.toNat 0 = p.getD j.toNat 0)
    (done_ : stop = n ∨ s.getD stop.toNat 0 ≠ p.getD stop.toNat 0)
    (fuel : Nat) (i : UInt32) (hi : i ≤ stop) (hf : stop.toNat - i.toNat < fuel) :
    match_at_u32.loop1 p n s i fuel = some stop := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [match_at_u32.loop1]
    by_cases atEnd : i = stop
    · subst i
      rcases done_ with h | h
      · simp [h]
      · have unequal := beq_eq_false_iff_ne.mpr h
        simp only [unequal, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure]
    · have lt := UInt32.lt_of_le_of_ne hi atEnd
      have ilt : i < n := UInt32.lt_of_lt_of_le lt hs
      simp only [width, ilt, decide_true, same i lt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have next : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
        have := UInt32.lt_iff_toNat_lt.mp lt
        have := stop.toNat_lt
        exact Nat.mod_eq_of_lt (by omega)
      have progress := UInt32.lt_iff_toNat_lt.mp lt
      apply ih
      · rw [UInt32.le_iff_toNat_le, next]
        omega
      · rw [next]; omega

/-- Inside a fitting window, the public operation reports true exactly when the
first stopping index reaches the end. Its fuel covers the comparisons and final guard. -/
theorem match_first_stop (s p : Array UInt32) (off stop : UInt32) (fuel : Nat)
    (fits : index_range_fits s.size.toUInt32 off p.size.toUInt32 fuel = some true)
    (hs : s.size < 2^32) (hp : p.size < 2^32) (hk : stop ≤ p.size.toUInt32)
    (same : ∀ j < stop, (s.extract off.toNat (off.toNat+p.size)).getD j.toNat 0 = p.getD j.toNat 0)
    (done_ : stop = p.size.toUInt32 ∨
      (s.extract off.toNat (off.toNat+p.size)).getD stop.toNat 0 ≠ p.getD stop.toNat 0)
    (hf : stop.toNat < fuel) :
    match_at_u32 s p off fuel = some (stop == p.size.toUInt32) := by
  have sw : s.size.toUInt32.toNat = s.size := by
    simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs]
  have pw : p.size.toUInt32.toNat = p.size := by
    simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hp]
  have ok := (Bytes.index_range_fits_success_iff _ _ _ fuel).mp fits
  rw [sw, pw] at ok
  have size : (s.extract off.toNat (off.toNat+p.size)).size = p.size := by
    simp [Array.size_extract, Nat.min_eq_left ok]
  have run := scan_to _ p p.size.toUInt32 stop (by rw [size]) hk same done_ fuel 0
    UInt32.zero_le (by simpa using hf)
  simp [match_at_u32, fits, pw, run]

/-- The range guard rejects a pattern extending beyond the available elements at any fuel. -/
theorem outside (s p : Array UInt32) (off : UInt32) (fuel : Nat)
    (bad : off > s.size.toUInt32 ∨ p.size.toUInt32 > s.size.toUInt32 - off) :
    match_at_u32 s p off fuel = some false := by
  rcases bad with past | wide
  · simp [match_at_u32, index_range_fits, past]
  · by_cases past : off > s.size.toUInt32
    · simp [match_at_u32, index_range_fits, past]
    · have nofit : ¬p.size.toUInt32 ≤ s.size.toUInt32 - off := by
        exact fun h => Nat.not_le_of_gt (UInt32.lt_iff_toNat_lt.mp wide) (UInt32.le_iff_toNat_le.mp h)
      simp [match_at_u32, index_range_fits, past, nofit]

theorem empty (s : Array UInt32) (off : UInt32) (fuel : Nat) (inside : off ≤ s.size.toUInt32) :
    match_at_u32 s #[] off (fuel+1) = some true := by
  have valid : ¬off > s.size.toUInt32 := fun h => Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp inside) (UInt32.lt_iff_toNat_lt.mp h)
  simp [match_at_u32, index_range_fits, valid, match_at_u32.loop1]

/-- Reading a writable span gives the same answer and returns all of its original elements. -/
theorem read_span (s p : Array UInt32) (off : UInt32) (fuel : Nat) :
    slices_span_at s p off fuel = (slices_at s p off fuel).map (fun r => (r, s)) := by
  simp [slices_span_at, slices_at]
  cases match_at_u32 s p off fuel <;> rfl

end Oak.Stdlib.SlicesU32
