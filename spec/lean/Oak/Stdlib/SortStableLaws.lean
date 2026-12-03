import Oak.Stdlib.SortStableWorkspace

/-! Workspace bounds, failure atomicity and the ordered fast path for the
extracted stable sort. The packed record key is in the upper 24 bits. -/
namespace Oak.Stdlib.SortU32

/-- Oak clamps every block end and the doubled width before adding. -/
theorem sort_stable_end_spec (start width n : UInt32) (bounded : start ≤ n) (fuel : Nat) :
    ∃ end_, sort_stable_end start width n fuel = some end_ ∧
      end_.toNat = min (start.toNat + width.toNat) n.toNat := by
  have sub := UInt32.toNat_sub_of_le n start bounded
  by_cases fits : width < n - start
  · have := UInt32.lt_iff_toNat_lt.mp fits
    have := n.toNat_lt
    refine ⟨start + width, by simp [sort_stable_end, fits], ?_⟩
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]
  · have := mt UInt32.lt_iff_toNat_lt.mpr fits
    exact ⟨n, by simp [sort_stable_end, fits], by omega⟩

/-- The outer loop starts at width 16. Its next step either finishes at n
or moves to the next scheduled width. -/
theorem sort_stable_next_pass (w n : UInt32) (k : Nat) (width : w.toNat = stableRunWidth k)
    (live : w < n) (fuel : Nat) :
    ∃ next, sort_stable_end w w n fuel = some next ∧
      next.toNat = min (stableRunWidth (k+1)) n.toNat := by
  obtain ⟨next, run, pos⟩ := sort_stable_end_spec w w n (UInt32.le_of_lt live) fuel
  exact ⟨next, run, by simpa only [width, stableRunWidth_succ] using pos⟩

/-- Every actual merge, including a partial pair on a later subspan,
fits inside the exact workspace. -/
theorem sort_stable_merge_fits (lo width n : UInt32) (k : Nat)
    (scheduled : width.toNat = stableRunWidth k) (live : lo.toNat + width.toNat < n.toNat)
    (fuel : Nat) (enough : 28 ≤ fuel) :
    ∃ hi cap, sort_stable_end (lo+width) width n fuel = some hi ∧
      sort_stable_scratch_len n fuel = some cap ∧
      (hi - (lo+width)).toNat ≤ cap.toNat := by
  have sum : (lo+width).toNat = lo.toNat + width.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  have bound : lo + width ≤ n := UInt32.le_iff_toNat_le.mpr (by omega)
  obtain ⟨hi, run, endPos⟩ := sort_stable_end_spec (lo+width) width n bound fuel
  obtain ⟨cap, capacity, _, bounds, _⟩ := sort_stable_scratch_exact n fuel enough
  have largest := bounds k
  unfold stableRightRun at largest
  refine ⟨hi, cap, run, capacity, ?_⟩
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
  omega

/-- Above the insertion cutoff, a real pair at offset zero needs the entire
advertised workspace if merged. Its right endpoint is the one Oak computes. -/
theorem sort_stable_peak_pair (n : UInt32) (large : 16 < n.toNat)
    (fuel : Nat) (enough : 28 ≤ fuel) :
    ∃ (k : Nat) (w hi cap : UInt32), w.toNat = stableRunWidth k ∧ w < n ∧
      sort_stable_scratch_len n fuel = some cap ∧ sort_stable_end w w n fuel = some hi ∧
      (hi-w).toNat = cap.toNat := by
  obtain ⟨cap, capacity, _, bounds, k, peak⟩ := sort_stable_scratch_exact n fuel enough
  have first := bounds 0
  change min 16 (n.toNat - 16) ≤ cap.toNat at first
  unfold stableRightRun at peak
  have live : stableRunWidth k < n.toNat := by omega
  let w := (stableRunWidth k).toUInt32
  have width : w.toNat = stableRunWidth k :=
    Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)
  have fits := UInt32.lt_iff_toNat_lt.mpr (show w.toNat < n.toNat by omega)
  obtain ⟨hi, run, endPos⟩ := sort_stable_end_spec w w n (UInt32.le_of_lt fits) fuel
  refine ⟨k, w, hi, cap, width, fits, capacity, run, ?_⟩
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
  omega

local notation "ordered" => oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder
local notation "scan" => oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder.loop1

/-- After sizing succeeds, a short workspace returns the documented error
and both original arrays before running any sort loop. -/
theorem sort_stable_short_scratch (xs scratch : Array UInt32) (need : UInt32) (fuel : Nat)
    (capacity : sort_stable_scratch_len xs.size.toUInt32 fuel = some need)
    (short : scratch.size.toUInt32 < need) :
    sort_u32_stable_records xs scratch fuel =
      some (.Err .ScratchTooSmall, xs, scratch) := by
  simp [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder, capacity, short]

/-- The ordering projection of the extracted packed-record specialization. -/
abbrev stableRecordKey (word : UInt32) := word >>> (8 : UInt32)

/-- Adjacent records are in nondecreasing key order from the specified index. -/
def RecordsOrderedFrom (xs : Array UInt32) (start : Nat) : Prop :=
  ∀ j, start ≤ j → j < xs.size → stableRecordKey (xs.getD (j-1) 0) ≤ stableRecordKey (xs.getD j 0)

private def keyOrder (a b : UInt32) : Ordering :=
  if stableRecordKey a < stableRecordKey b then .Less else if stableRecordKey a = stableRecordKey b then .Equal else .Greater

private theorem compare_spec (a b : UInt32) (fuel : Nat) :
    sort_record_order a b fuel = some (keyOrder a b) := by
  by_cases lt : stableRecordKey a < stableRecordKey b <;>
    simp [sort_record_order, sort_same_group, keyOrder, ← stableRecordKey.eq_def, lt]

private theorem compare_ok (a b : UInt32) :
    (keyOrder a b != Ordering.Greater) = decide (stableRecordKey a ≤ stableRecordKey b) := by
  by_cases lt : stableRecordKey a < stableRecordKey b
  · simp [keyOrder, lt, UInt32.le_of_lt lt]; rfl
  · by_cases eq : stableRecordKey a = stableRecordKey b
    · simp [keyOrder, eq]; rfl
    · have gt : ¬stableRecordKey a ≤ stableRecordKey b := by
        intro le
        exact lt (UInt32.lt_iff_toNat_lt.mpr (by
          have := UInt32.le_iff_toNat_le.mp le
          have := mt UInt32.toNat_inj.mp eq
          omega))
      simp [keyOrder, lt, eq, gt]; rfl

/-- The record comparator shifts a preceding value only across a strictly smaller key. -/
theorem sort_record_order_greater (a b : UInt32) (fuel : Nat) :
    ∃ o, sort_record_order a b fuel = some o ∧
      (o == Ordering.Greater) = decide (stableRecordKey b < stableRecordKey a) := by
  refine ⟨_, compare_spec a b fuel, ?_⟩
  have test := congrArg Bool.not (compare_ok a b)
  by_cases le : stableRecordKey a ≤ stableRecordKey b
  · simpa [bne, le, UInt32.not_lt.mpr le] using test
  · simpa [bne, le, UInt32.not_le.mp le] using test

local notation "mergeBack" => oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop2

/-- At every tied comparison in the extracted backward merge the later
slot receives the complete right record. The left cursor stays put. -/
theorem sort_stable_merge_tie (items scratch : Array UInt32) (lo right left dst : UInt32)
    (hasLeft : lo < left) (hasRight : 0 < right)
    (tie : stableRecordKey (items.getD (left-1).toNat 0) = stableRecordKey (scratch.getD (right-1).toNat 0))
    (fuel : Nat) :
    mergeBack items scratch lo right left dst (fuel+1) =
      mergeBack (items.setIfInBounds (dst-1).toNat (scratch.getD (right-1).toNat 0))
        scratch lo (right-1) left (dst-1) fuel := by
  rw [oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop2]
  simp only [hasLeft, hasRight, decide_true, Bool.and_self, ↓reduceIte, compare_spec,
    Option.bind_eq_bind, Option.bind_some, keyOrder, tie, UInt32.lt_irrefl, ↓reduceIte]
  rfl

private theorem scan_spec (xs : Array UInt32) (fits : xs.size < 2^32) (fuel : Nat) :
    ∀ i : UInt32, 0 < i.toNat → xs.size - i.toNat < fuel →
      ∃ stop, scan xs i fuel = some stop ∧
        (xs.size.toUInt32 ≤ stop ↔ RecordsOrderedFrom xs i.toNat) := by
  have sz : xs.size.toUInt32.toNat = xs.size := Nat.mod_eq_of_lt fits
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro i pos enough
    rw [oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder.loop1]
    by_cases inRange : i < xs.size.toUInt32
    · have lt := UInt32.lt_iff_toNat_lt.mp inRange
      have inc : (i+1).toNat = i.toNat + 1 := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change i.toNat + 1 < 2^32; omega)]
        rfl
      have pred : (i-1).toNat = i.toNat - 1 :=
        UInt32.toNat_sub_of_le i 1 (UInt32.le_iff_toNat_le.mpr pos)
      simp only [inRange, decide_true, ↓reduceIte, compare_spec, Option.pure_def, Option.bind_eq_bind, Option.bind_some, compare_ok, pred]
      by_cases good : stableRecordKey (xs.getD (i.toNat-1) 0) ≤ stableRecordKey (xs.getD i.toNat 0)
      · obtain ⟨stop, run, spec⟩ := ih (i+1) (by omega) (by omega)
        refine ⟨stop, by simpa only [good, decide_true, ↓reduceIte] using run, ?_⟩
        rw [spec, inc]
        constructor
        · intro rest j first last
          rcases Nat.eq_or_lt_of_le first with eq | later
          · simpa [← eq] using good
          · exact rest j later last
        · exact fun all j later last => all j (by omega) last
      · refine ⟨i, by simp only [good, decide_false, Bool.false_eq_true, ↓reduceIte], ?_⟩
        constructor
        · intro ge; have := UInt32.le_iff_toNat_le.mp ge; omega
        · intro all; exact False.elim (good (all i.toNat (by omega) (by omega)))
    · have ge : xs.size.toUInt32 ≤ i := UInt32.not_lt.mp inRange
      refine ⟨i, by simp [inRange], ?_⟩
      exact ⟨fun _ j start last => by have := UInt32.le_iff_toNat_le.mp ge; omega, fun _ => ge⟩

/-- The borrowed-view checker returns true exactly for records in key order. -/
theorem sort_records_sorted_spec_of_fuel (xs : Array UInt32) (fits : xs.size < 2^32)
    (fuel : Nat) (enough : xs.size < fuel) :
    ∃ b, sort_u32_records_sorted xs fuel = some b ∧ (b = true ↔ RecordsOrderedFrom xs 1) := by
  obtain ⟨stop, run, iff⟩ := scan_spec xs fits fuel 1 (by decide) (by omega)
  exact ⟨decide (xs.size.toUInt32 ≤ stop), by simp [sort_u32_records_sorted, oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder, run], by simpa using iff⟩

theorem sort_records_sorted_spec (xs : Array UInt32) (fits : xs.size < 2^32) :
    ∃ b, sort_u32_records_sorted xs (xs.size+1) = some b ∧
      (b = true ↔ RecordsOrderedFrom xs 1) :=
  sort_records_sorted_spec_of_fuel xs fits _ (by omega)

/-- Already ordered input returns in its original order, including all tie
payloads, and leaves every caller workspace element untouched. -/
theorem sort_stable_ordered (xs scratch : Array UInt32) (fits : xs.size < 2^32)
    (sorted : RecordsOrderedFrom xs 1) (need : UInt32)
    (capacity : sort_stable_scratch_len xs.size.toUInt32 (xs.size+1) = some need)
    (enough : need ≤ scratch.size.toUInt32) :
    sort_u32_stable_records xs scratch (xs.size+1) = some (.Ok xs.size.toUInt32, xs, scratch) := by
  obtain ⟨b, run, iff⟩ := sort_records_sorted_spec xs fits
  have truth := iff.mpr sorted
  subst b
  have scanned : ordered xs (xs.size+1) = some true := by simpa [sort_u32_records_sorted] using run
  have full := UInt32.not_lt.mpr enough
  simp [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder, capacity, full, scanned]

end Oak.Stdlib.SortU32
