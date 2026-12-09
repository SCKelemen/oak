import Oak.Stdlib.SlicesU32Extracted
import Oak.Stdlib.BytesLaws

namespace Oak.Stdlib.SlicesU32

/-- The common-prefix scan stops on either bound or the first unequal pair. -/
theorem prefix_scan_to (s p : Array UInt32) (n stop : UInt32)
    (left : stop ≤ s.size.toUInt32) (right : stop ≤ n)
    (same : ∀ j < stop, s.getD j.toNat 0 = p.getD j.toNat 0)
    (done_ : stop = s.size.toUInt32 ∨ stop = n ∨ s.getD stop.toNat 0 ≠ p.getD stop.toNat 0)
    (fuel : Nat) (i : UInt32) (hi : i ≤ stop) (hf : stop.toNat - i.toNat < fuel) :
    matching_prefix_len_u32.loop1 s p n i fuel = some stop := by
  apply Bytes.scan_to _ (fun j => decide (j < s.size.toUInt32) && decide (j < n) &&
    (s.getD j.toNat 0 == p.getD j.toNat 0)) (fun _ _ => rfl) stop _ _ fuel i hi hf
  · intro j h
    simp [UInt32.lt_of_lt_of_le h left, UInt32.lt_of_lt_of_le h right, same j h]
  · rcases done_ with h | h | h
    · simp [h]
    · simp [h]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.and_false]

/-- On equal-width views the scan has a single end position. -/
theorem scan_to (s p : Array UInt32) (n stop : UInt32) (width : s.size.toUInt32 = n) (hs : stop ≤ n)
    (same : ∀ j < stop, s.getD j.toNat 0 = p.getD j.toNat 0)
    (done_ : stop = n ∨ s.getD stop.toNat 0 ≠ p.getD stop.toNat 0)
    (fuel : Nat) (i : UInt32) (hi : i ≤ stop) (hf : stop.toNat - i.toNat < fuel) :
    matching_prefix_len_u32.loop1 s p n i fuel = some stop :=
  prefix_scan_to s p n stop (by simpa only [width] using hs) hs same (.inr done_) fuel i hi hf

/-- Every pair before k agrees. At k either a view ends or the elements differ.
Only simultaneous exhaustion returns None. The fuel covers the stopping point. -/
theorem first_mismatch_at_stop (a b : Array UInt32) (k fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (ka : k ≤ a.size) (kb : k ≤ b.size)
    (same : ∀ j < k, a.getD j 0 = b.getD j 0)
    (done_ : k = a.size ∨ k = b.size ∨ a.getD k 0 ≠ b.getD k 0) (hf : k < fuel) :
    first_mismatch_u32 a b fuel = some
      (if k = a.size ∧ k = b.size then .None else .Some k.toUInt32) := by
  have kw := Bytes.toUInt32_toNat_of_lt k (by omega)
  have aw := Bytes.toUInt32_toNat_of_lt _ ha
  have bw := Bytes.toUInt32_toNat_of_lt _ hb
  have run := prefix_scan_to a b b.size.toUInt32 k.toUInt32
    (by simpa [UInt32.le_iff_toNat_le, kw, aw] using ka)
    (by simpa [UInt32.le_iff_toNat_le, kw, bw] using kb)
    (fun j h => same j.toNat (by simpa [UInt32.lt_iff_toNat_lt, kw] using h))
    (by rcases done_ with h | h | h
        · exact .inl (congrArg Nat.toUInt32 h)
        · exact .inr (.inl (congrArg Nat.toUInt32 h))
        · exact .inr (.inr (by simpa [kw] using h)))
    fuel 0 UInt32.zero_le (by simpa [kw] using hf)
  have eqA : k.toUInt32 = a.size.toUInt32 ↔ k = a.size :=
    ⟨fun h => by simpa [kw, aw] using congrArg UInt32.toNat h, congrArg Nat.toUInt32⟩
  have eqB : k.toUInt32 = b.size.toUInt32 ↔ k = b.size :=
    ⟨fun h => by simpa [kw, bw] using congrArg UInt32.toNat h, congrArg Nat.toUInt32⟩
  simp [first_mismatch_u32, matching_prefix_len_u32, mismatch_position, run, eqA, eqB]

theorem first_mismatch_spec (a b : Array UInt32) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel) :
    ∃ k ≤ min a.size b.size, (∀ j < k, a.getD j 0 = b.getD j 0) ∧
      (k = min a.size b.size ∨ a.getD k 0 ≠ b.getD k 0) ∧
      first_mismatch_u32 a b fuel = some
        (if k = a.size ∧ k = b.size then .None else .Some k.toUInt32) := by
  obtain ⟨k, h, pre, stop⟩ := Bytes.first_stop (fun j => a.getD j 0 = b.getD j 0) (min a.size b.size)
  refine ⟨k, h, pre, stop, first_mismatch_at_stop a b k fuel ha hb (by omega) (by omega) pre ?_ (by omega)⟩
  rcases stop with last | diff
  · omega
  · exact .inr (.inr diff)

/-- The legacy differential-testing sentinel is never a mismatch index. -/
theorem mismatch_below_longer_length (a b : Array UInt32) (pos : UInt32) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel)
    (hit : first_mismatch_u32 a b fuel = some (.Some pos)) :
    pos.toNat < max a.size b.size := by
  obtain ⟨k, h, _, _, run⟩ := first_mismatch_spec a b fuel ha hb hf
  rw [run] at hit
  split at hit
  · cases hit
  · cases hit
    rw [Bytes.toUInt32_toNat_of_lt _ (by omega)]
    omega

/-- Whole-view equality agrees with array equality for all Oak-sized u32 views. -/
theorem equal_spec (a b : Array UInt32) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : b.size < fuel) :
    equal_u32 a b fuel = some (decide (a = b)) := by
  by_cases width : a.size = b.size
  · obtain ⟨k, le, pre, stop⟩ := Bytes.first_stop (fun j => a.getD j 0 = b.getD j 0) b.size
    have kw := Bytes.toUInt32_toNat_of_lt k (by omega)
    have bw := Bytes.toUInt32_toNat_of_lt _ hb
    have run := scan_to a b b.size.toUInt32 k.toUInt32 (by rw [width])
      (by simpa [UInt32.le_iff_toNat_le, kw, bw] using le)
      (fun j hj => pre j.toNat (by simpa [UInt32.lt_iff_toNat_lt, kw] using hj))
      (by rcases stop with h | h
          · exact .inl (by rw [h])
          · exact .inr (by simpa [kw] using h))
      fuel 0 UInt32.zero_le (by simpa [kw] using Nat.lt_of_le_of_lt le hf)
    by_cases endOfView : k = b.size
    · have same : a = b := Array.ext width fun j ja jb => by
        simpa [Array.getD_eq_getD_getElem?, ja, jb] using pre j (by omega)
      simp [equal_u32, matching_prefix_len_u32, width, run, endOfView, decide_eq_true same]
    · have diff : a ≠ b := fun h => (stop.resolve_left endOfView) (by rw [h])
      have short : k.toUInt32 ≠ b.size.toUInt32 := fun h =>
        endOfView (by simpa [kw, bw] using congrArg UInt32.toNat h)
      simp [equal_u32, matching_prefix_len_u32, width, run, short, diff]
  · have diff : a ≠ b := fun h => width (congrArg Array.size h)
    have lengths : a.size.toUInt32 ≠ b.size.toUInt32 := fun h =>
      width (by simpa [Bytes.toUInt32_toNat_of_lt _ ha, Bytes.toUInt32_toNat_of_lt _ hb] using congrArg UInt32.toNat h)
    simp [equal_u32, lengths, diff]

/-- Inside a fitting window, the public operation reports true exactly when the
first stopping index reaches the end. Its fuel covers the comparisons and final guard. -/
theorem match_first_stop (s p : Array UInt32) (off stop : UInt32) (fuel : Nat)
    (fits : slices_range_fits s.size.toUInt32 off p.size.toUInt32 fuel = some true)
    (hs : s.size < 2^32) (hp : p.size < 2^32) (hk : stop ≤ p.size.toUInt32)
    (same : ∀ j < stop, (s.extract off.toNat (off.toNat+p.size)).getD j.toNat 0 = p.getD j.toNat 0)
    (done_ : stop = p.size.toUInt32 ∨
      (s.extract off.toNat (off.toNat+p.size)).getD stop.toNat 0 ≠ p.getD stop.toNat 0)
    (hf : stop.toNat < fuel) :
    match_at_u32 s p off fuel = some (stop == p.size.toUInt32) := by
  have sw := Bytes.toUInt32_toNat_of_lt _ hs
  have pw := Bytes.toUInt32_toNat_of_lt _ hp
  have ok := (Bytes.index_range_fits_success_iff _ _ _ fuel).mp fits
  rw [sw, pw] at ok
  have size : (s.extract off.toNat (off.toNat+p.size)).size = p.size := by
    simp [Array.size_extract, Nat.min_eq_left ok]
  have run := scan_to _ p p.size.toUInt32 stop (by rw [size]) hk same done_ fuel 0
    UInt32.zero_le (by simpa using hf)
  simp [match_at_u32, fits, pw, equal_u32, matching_prefix_len_u32, size, run]

/-- The complete pattern fits at the element offset and equals that subarray. -/
theorem match_at_spec (s p : Array UInt32) (off : UInt32) (fuel : Nat)
    (hs : s.size < 2^32) (hp : p.size < 2^32) (hf : p.size < fuel) :
    match_at_u32 s p off fuel = some (decide
      (off.toNat + p.size ≤ s.size ∧ s.extract off.toNat (off.toNat + p.size) = p)) := by
  have sw := Bytes.toUInt32_toNat_of_lt _ hs
  have pw := Bytes.toUInt32_toNat_of_lt _ hp
  have guard := Bytes.index_range_fits_success_iff s.size.toUInt32 off p.size.toUInt32 fuel
  rw [sw, pw] at guard
  obtain ⟨b, h⟩ := Bytes.index_range_fits_total s.size.toUInt32 off p.size.toUInt32 fuel
  change slices_range_fits s.size.toUInt32 off p.size.toUInt32 fuel = some b at h
  cases b with
  | true =>
    have fits := guard.mp h
    have size : (s.extract off.toNat (off.toNat + p.size)).size = p.size := by
      simp [Array.size_extract, Nat.min_eq_left fits]
    simp [match_at_u32, h, pw, fits]
    exact equal_spec _ p fuel (by omega) hp hf
  | false =>
    have outside_ : ¬off.toNat + p.size ≤ s.size := by
      intro fits
      have yes : slices_range_fits s.size.toUInt32 off p.size.toUInt32 fuel = some true := guard.mpr fits
      rw [h] at yes
      contradiction
    simp [match_at_u32, h, outside_]

/-- The range guard rejects a pattern extending beyond the available elements at any fuel. -/
theorem outside (s p : Array UInt32) (off : UInt32) (fuel : Nat)
    (bad : off > s.size.toUInt32 ∨ p.size.toUInt32 > s.size.toUInt32 - off) :
    match_at_u32 s p off fuel = some false := by
  rcases bad with past | wide
  · simp [match_at_u32, slices_range_fits, past]
  · by_cases past : off > s.size.toUInt32
    · simp [match_at_u32, slices_range_fits, past]
    · have nofit : ¬p.size.toUInt32 ≤ s.size.toUInt32 - off := by
        exact fun h => Nat.not_le_of_gt (UInt32.lt_iff_toNat_lt.mp wide) (UInt32.le_iff_toNat_le.mp h)
      simp [match_at_u32, slices_range_fits, past, nofit]

theorem empty (s : Array UInt32) (off : UInt32) (fuel : Nat) (inside : off ≤ s.size.toUInt32) :
    match_at_u32 s #[] off (fuel+1) = some true := by
  have valid : ¬off > s.size.toUInt32 := fun h => Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp inside) (UInt32.lt_iff_toNat_lt.mp h)
  simp [match_at_u32, slices_range_fits, valid, equal_u32, matching_prefix_len_u32, matching_prefix_len_u32.loop1,
    Nat.sub_eq_zero_of_le (Nat.min_le_left off.toNat s.size)]

/-- Reading a writable span gives the same answer and returns all of its original elements. -/
theorem read_span (s p : Array UInt32) (off : UInt32) (fuel : Nat) :
    slices_span_at s p off fuel = (slices_at s p off fuel).map (fun r => (r, s)) := by
  simp [slices_span_at, slices_at]
  cases match_at_u32 s p off fuel <;> rfl

theorem range_decide (a : Array UInt32) (pos n : UInt32) (fuel : Nat) (fits : a.size < 2^32) :
    slices_range_fits a.size.toUInt32 pos n fuel = some (decide (pos.toNat+n.toNat ≤ a.size)) := by
  have spec := Bytes.index_range_fits_success_iff a.size.toUInt32 pos n fuel
  rw [Bytes.toUInt32_toNat_of_lt _ fits] at spec
  obtain ⟨b, run⟩ := Bytes.index_range_fits_total a.size.toUInt32 pos n fuel
  change slices_range_fits a.size.toUInt32 pos n fuel = some b at run
  by_cases h : pos.toNat + n.toNat ≤ a.size
  · simp only [h, decide_true]
    exact spec.mpr h
  · cases b with
    | false => simpa [h] using run
    | true => exact (h (spec.mp run)).elim

end Oak.Stdlib.SlicesU32
