import Oak.Stdlib.SortStableMerge

/-! The public packed-record sort through the first merge pass. -/
namespace Oak.Stdlib.SortU32

local notation "blocks" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1
local notation "passes" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop2
local notation "pairs" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop3
local notation "mergeRuns" => oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder

-- The boundary check can skip the merge entirely. Only the adjacent
-- comparison straddling the two runs needs a new ordering fact.
private theorem join_ordered (l r : List UInt32) (length : l.length = 16)
    (left : RecordsOrderedFrom l.toArray 1) (right : RecordsOrderedFrom r.toArray 1)
    (boundary : stableRecordKey ((l++r).toArray.getD 15 0) ≤ stableRecordKey ((l++r).toArray.getD 16 0)) :
    RecordsOrderedFrom (l++r).toArray 1 := by
  intro j pos bound
  have within_ : j < 16 + r.length := by simpa [length] using bound
  by_cases first : j < 16
  · have a : j-1 < l.length := by omega
    have b : j < l.length := by omega
    simpa [Array.getD_eq_getD_getElem?, List.getElem?_append, a, b] using left j pos (by simpa using b)
  · by_cases eq : j = 16
    · subst j; exact boundary
    · have prev : ¬ j-1 < 16 := by omega
      have offset : j-16-1 = j-1-16 := by omega
      simpa [Array.getD_eq_getD_getElem?, List.getElem?_append, length, prev, first, offset] using
        right (j-16) (by omega) (by simp; omega)

-- At lengths 17 through 32 the scheduler visits exactly one pair.
private theorem one_pass (l r : List UInt32) (n : UInt32) (scratch : Array UInt32)
    (ll : l.length = 16) (end_ : n.toNat = 16 + r.length)
    (live : (16 : UInt32) < n) (bounded : (n-16).toNat ≤ 16)
    (cap : r.length ≤ scratch.size)
    (left : l.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b))
    (right : r.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b))
    (f : Nat) (enough : l.length + r.length < f) :
    ∃ out space, passes (l++r).toArray scratch n 16 n (f+3) = some (out.toArray, space, n, n) ∧
      RecordsOrderedFrom out.toArray 1 ∧ out.Perm (l++r) ∧
      (∀ k, recordsWithKey k out = recordsWithKey k (l++r)) ∧
      space.toList.drop r.length = scratch.toList.drop r.length := by
  let rows := (l++r).toArray
  have endRun (fuel : Nat) : sort_stable_end 16 16 n fuel = some n := by
    have small : ¬(16 : UInt32) < n-16 := UInt32.not_lt.mpr (UInt32.le_iff_toNat_le.mpr bounded)
    simp [sort_stable_end, small]
  have finishPair (items space : Array UInt32) : pairs items space n 16 n (f+1) = some (items, space, n) := by
    rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop3]; simp
  have finishPass (items space : Array UInt32) : passes items space n n n (f+2) = some (items, space, n, n) := by
    rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop2]; simp
  obtain ⟨o, cmp, gt⟩ := sort_record_order_greater (rows.getD 15 0) (rows.getD 16 0) (f+1)
  have schedule (out space : Array UInt32)
      (step : (if o == Ordering.Greater then
        (do let (_, xs, sc) ← mergeRuns rows scratch 0 16 n (f+1); pure (xs, sc))
        else some (rows, scratch)) = some (out, space)) :
      passes rows scratch n 16 n (f+3) = some (out, space, n, n) := by
    rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop2]
    simp only [live, decide_true, ↓reduceIte]
    rw [show pairs rows scratch n 16 0 (f+2) = some (out, space, n) from by
      rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop3]
      simp only [UInt32.sub_zero, live, decide_true, ↓reduceIte, UInt32.zero_add, endRun,
        Option.bind_eq_bind, Option.bind_some, show (16-1 : UInt32).toNat = 15 by decide,
        show (16 : UInt32).toNat = 16 by decide, cmp,
        Option.pure_def] at step ⊢
      rw [step]; exact finishPair _ _]
    simp [endRun, finishPass]
  by_cases disorder : stableRecordKey (rows.getD 16 0) < stableRecordKey (rows.getD 15 0)
  · obtain ⟨out, run, order, perm, ties⟩ := sort_stable_merge_window [] l r [] scratch 0 16 n
      rfl (by simpa using ll.symm) end_ cap left right (f+1) (by omega)
    simp only [List.nil_append, List.append_nil] at run
    refine ⟨out, (r ++ scratch.toList.drop r.length).toArray, schedule _ _
      (by simp only [gt, disorder, decide_true, ↓reduceIte, rows, run, Option.bind_eq_bind, Option.bind_some]; rfl), records_ordered_of_pairwise _ order,
      perm, ties, ?_⟩
    simp
  · refine ⟨l++r, scratch, schedule _ _ (by simp only [gt, disorder, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl), ?_, .refl _, fun _ => rfl, rfl⟩
    exact join_ordered _ _ ll (records_ordered_of_pairwise _ left) (records_ordered_of_pairwise _ right)
      (UInt32.not_lt.mp disorder)

/-- For every batch of at most 32 packed records, sufficient scratch gives
a stable, sorted permutation. The public call preserves the scratch tail
beyond max(0, n-16), whether it merges or takes an ordered fast path. -/
theorem sort_stable_first_pass_spec (xs scratch : Array UInt32) (bounded : xs.size ≤ 32)
    (capacity : xs.size - 16 ≤ scratch.size.toUInt32.toNat) :
    ∃ out space, sort_u32_stable_records xs scratch (2*xs.size+4) =
        some (.Ok xs.size.toUInt32, out, space) ∧ RecordsOrderedFrom out 1 ∧
      out.toList.Perm xs.toList ∧ (∀ k, recordsWithKey k out.toList = recordsWithKey k xs.toList) ∧
      space.toList.drop (xs.size-16) = scratch.toList.drop (xs.size-16) := by
  by_cases small : xs.size ≤ 16
  · obtain ⟨out, run, order, perm, ties⟩ := sort_stable_short_spec xs scratch small
    exact ⟨out, scratch, run, order, perm, ties, rfl⟩
  let n := xs.size.toUInt32
  let f := 2*xs.size+1
  have fits : xs.size < 2^32 := by omega
  have size : n.toNat = xs.size := Nat.mod_eq_of_lt fits
  have live : (16 : UInt32) < n := UInt32.lt_iff_toNat_lt.mpr (by change 16 < n.toNat; omega)
  have tailSize : (n-16).toNat = xs.size-16 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt live)]; rw [size]; rfl
  have tailBound : ¬ (16 : UInt32) < n-16 := UInt32.not_lt.mpr
    (UInt32.le_iff_toNat_le.mpr (by change (n-16).toNat ≤ 16; omega))
  have positive : (0 : UInt32) < n-16 :=
    UInt32.lt_iff_toNat_lt.mpr (by change 0 < (n-16).toNat; omega)
  have spaceOK := UInt32.not_lt.mpr (UInt32.le_iff_toNat_le.mpr (show (n-16).toNat ≤ scratch.size.toUInt32.toNat by omega))
  have need : sort_stable_scratch_len n (f+3) = some (n-16) := by
    simp [sort_stable_scratch_len, sort_stable_scratch_len.loop1, sort_stable_block,
      UInt32.not_le.mpr live, tailBound, positive]
  obtain ⟨b, check, iff⟩ := sort_records_sorted_spec_of_fuel xs fits (f+3) (by dsimp [f]; omega)
  have scan : oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder xs (f+3) = some b := by
    simpa [sort_u32_records_sorted] using check
  change ∃ out space, sort_u32_stable_records xs scratch (f+3) = some (.Ok n, out, space) ∧ _
  cases b with
  | true =>
    refine ⟨xs, scratch, ?_, iff.mp rfl, .refl _, fun _ => rfl, rfl⟩
    simp [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder,
      ← show n = xs.size.toUInt32 from rfl, need, spaceOK, scan]
  | false =>
    let l := xs.toList.take 16
    let r := xs.toList.drop 16
    have ll : l.length = 16 := by simp [l, Nat.min_eq_left (show 16 ≤ xs.size by omega)]
    have rr : r.length = xs.size-16 := by simp [r]
    have split_ : l ++ r = xs.toList := List.take_append_drop ..
    obtain ⟨left, first, leftOrder, lp, lt⟩ := sort_stable_insert_window [] l r
      (fun empty => by simp [empty] at ll) 0 16 rfl (by simpa using ll.symm) (f+2) (by dsimp [f]; omega)
    have length : left.length = 16 := lp.length_eq.trans ll
    obtain ⟨right, second, rightOrder, rp, rt⟩ := sort_stable_insert_window left r []
      (fun empty => by simp [empty] at rr; omega) 16 n (by simp [length]) (by omega) (f+1) (by dsimp [f]; omega)
    have rightLength := rp.length_eq.trans rr
    simp only [List.nil_append, split_, Array.toArray_toList] at first
    simp only [List.append_nil] at second
    have cap : right.length ≤ scratch.size := by
      have m := Nat.mod_le scratch.size (2^32)
      change xs.size - 16 ≤ scratch.size % (2^32) at capacity
      omega
    obtain ⟨out, space, pass, order, perm, ties, unused⟩ := one_pass left right n scratch length
      (by omega) live (by omega) cap leftOrder rightOrder f (by dsimp [f]; omega)
    have starts : (0 : UInt32) < n := UInt32.lt_trans (by decide : (0 : UInt32) < 16) live
    have endFirst : sort_stable_end 0 16 n (f+2) = some 16 := by simp [sort_stable_end, live]
    have endSecond : sort_stable_end 16 16 n (f+1) = some n := by simp [sort_stable_end, tailBound]
    have stop : blocks (left++right).toArray n 16 n (f+1) = some ((left++right).toArray, n) := by
      rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1]; simp
    have block2 : blocks (left++r).toArray n 16 16 (f+2) = some ((left++right).toArray, n) := by
      rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1]
      simp only [live, decide_true, ↓reduceIte, endSecond, Option.bind_eq_bind, Option.bind_some, second, stop]
    have block1 : blocks xs n 16 0 (f+3) = some ((left++right).toArray, n) := by
      rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1]
      simp only [starts, decide_true, ↓reduceIte, endFirst, Option.bind_eq_bind, Option.bind_some, first, block2]
    refine ⟨out.toArray, space, ?_, order, ?_, ?_, by simpa only [rightLength] using unused⟩
    · simp [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder,
        ← show n = xs.size.toUInt32 from rfl, need, spaceOK, scan, sort_stable_block, block1, pass]
    · simpa only [List.toList_toArray, ← split_] using perm.trans (lp.append rp)
    · intro k
      have join : recordsWithKey k (left++right) = recordsWithKey k (l++r) := by
        unfold recordsWithKey
        rw [List.filter_append, List.filter_append, ← recordsWithKey.eq_def, ← recordsWithKey.eq_def, lt, rt]
        rfl
      simpa only [List.toList_toArray, split_] using (ties k).trans join

end Oak.Stdlib.SortU32
