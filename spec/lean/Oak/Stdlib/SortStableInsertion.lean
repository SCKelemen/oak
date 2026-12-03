import Oak.Stdlib.SortStableLaws
import Init.Data.List.Sort.Lemmas

/-! The stable sort forms insertion runs by scanning backward with one held
record. Model that scan as a merge of a singleton into the reversed prefix.
The singleton wins ties in reversed order, so its original position is last
among equal keys when the prefix is read forward. -/
namespace Oak.Stdlib.SortU32

local notation "shift" => oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder.loop2
local notation "insertLoop" => oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder.loop1
local notation "insertRun" => oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder

/-- Nonincreasing key comparison on runs read backward. -/
abbrev stableRecordDesc (a b : UInt32) : Bool := decide (stableRecordKey b ≤ stableRecordKey a)
private abbrev insertRev (x : UInt32) (acc : List UInt32) := List.merge [x] acc stableRecordDesc

/-- All full records with a given key, in their current order. -/
def recordsWithKey (key : UInt32) (records : List UInt32) : List UInt32 :=
  records.filter (fun x => stableRecordKey x == key)

private theorem ties_insert (key x : UInt32) (acc : List UInt32) :
    recordsWithKey key (insertRev x acc) = recordsWithKey key (x :: acc) := by
  induction acc with
  | nil => simp
  | cons y ys ih =>
    unfold insertRev
    rw [List.cons_merge_cons]
    split <;> rename_i cond
    · simp
    · have diff : stableRecordKey x ≠ stableRecordKey y := by
        intro eq; simp [stableRecordDesc, eq] at cond
      unfold recordsWithKey at *
      simp only [List.filter_cons]
      rw [ih]
      by_cases hx : stableRecordKey x = key <;> by_cases hy : stableRecordKey y = key <;>
        simp_all

private abbrev finish (acc rest : List UInt32) :=
  (rest.foldl (fun rev x => insertRev x rev) acc).reverse

private theorem finish_spec (rest acc : List UInt32) (sorted : acc.Pairwise (fun a b => stableRecordDesc a b = true)) :
    let out := finish acc rest
    out.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b) ∧
    out.Perm (acc.reverse ++ rest) ∧
    ∀ k, recordsWithKey k out = recordsWithKey k (acc.reverse ++ rest) := by
  induction rest generalizing acc with
  | nil =>
    simp only [finish, List.foldl_nil, List.append_nil, List.pairwise_reverse]
    exact ⟨by simpa [stableRecordDesc] using sorted, .refl _, fun _ => trivial⟩
  | cons x xs ih =>
    let next := insertRev x acc
    have nextSorted : next.Pairwise (fun a b => stableRecordDesc a b = true) := by
      apply List.pairwise_merge _ _ _ _ (by simp) sorted
      · intro a b c ab bc
        exact decide_eq_true (UInt32.le_trans (of_decide_eq_true bc) (of_decide_eq_true ab))
      · intro a b; simpa [stableRecordDesc] using UInt32.le_total (stableRecordKey b) (stableRecordKey a)
    obtain ⟨order, perm, ties⟩ := ih next nextSorted
    have p : next.Perm (x :: acc) := by simpa [next] using (List.merge_perm_append stableRecordDesc (xs := [x]) (ys := acc))
    have revPerm : next.reverse.Perm (acc.reverse ++ [x]) := by
      simpa using ((List.reverse_perm next).trans (p.trans (List.reverse_perm (x::acc)).symm))
    refine ⟨order, perm.trans (by simpa [List.append_assoc] using revPerm.append_right xs), ?_⟩
    intro k
    have eq := congrArg List.reverse (ties_insert k x acc)
    simp only [recordsWithKey, ← List.filter_reverse, List.reverse_cons] at eq
    by_cases hx : stableRecordKey x = k <;>
      simpa [recordsWithKey, next, List.filter_cons, hx, eq, List.append_assoc] using ties k

theorem record_at_split (pre tail : List UInt32) (x : UInt32) :
    (pre ++ x::tail).toArray.getD pre.length 0 = x := by
  simp [Array.getD_eq_getD_getElem?]

theorem record_set_at_split (pre tail : List UInt32) (x y : UInt32) :
    (pre ++ x::tail).toArray.setIfInBounds pre.length y = (pre ++ y::tail).toArray := by
  simp [List.set_append_right]

-- The held record is in a scalar variable. The array slot at the cursor
-- may contain either the original record or a copy left behind by a shift.
private def layout (pre acc : List UInt32) (hole : UInt32) (post : List UInt32) :=
  ((pre ++ acc.reverse) ++ hole :: post).toArray

private theorem read_cursor (pre acc : List UInt32) (hole : UInt32) (post : List UInt32) :
    (layout pre acc hole post).getD (pre.length + acc.length) 0 = hole := by
  simpa only [layout, List.length_append, List.length_reverse] using record_at_split (pre ++ acc.reverse) post hole

private theorem write_cursor (pre acc : List UInt32) (hole : UInt32) (post : List UInt32) (x : UInt32) :
    (layout pre acc hole post).setIfInBounds (pre.length + acc.length) x =
      layout pre acc x post := by
  simpa only [layout, List.length_append, List.length_reverse] using record_set_at_split (pre ++ acc.reverse) post hole x

private theorem shift_spec (acc : List UInt32) (pre : List UInt32) (lo held : UInt32)
    (base : lo.toNat = pre.length) :
    ∀ (hole : UInt32) (post : List UInt32) (j : UInt32) (fuel : Nat),
      j.toNat = pre.length + acc.length → acc.length < fuel →
      ∃ out pos, shift (layout pre acc hole post) lo held j fuel = some (out, pos) ∧
        pos ≤ j ∧ (pos = j → out = layout pre acc hole post) ∧
        out.setIfInBounds pos.toNat held = (pre ++ (insertRev held acc).reverse ++ post).toArray := by
  induction acc with
  | nil =>
    intro hole post j fuel idx enough
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have same : j = lo := UInt32.toNat_inj.mp (by simpa [base] using idx)
    subst j
    refine ⟨_, lo, ?_, UInt32.le_refl _, fun _ => rfl, ?_⟩
    · simp [oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder.loop2]
    · simp [layout, base, List.set_append_right]
  | cons y ys ih =>
    intro hole post j fuel idx enough
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    simp only [List.length_cons] at idx enough
    have live : lo < j := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have pred : (j-1).toNat = pre.length + ys.length := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ j.toNat; omega))]
      change j.toNat - 1 = _; omega
    have expose : layout pre (y::ys) hole post = layout pre ys y (hole::post) := by
      simp [layout, List.append_assoc]
    have prev : (layout pre (y::ys) hole post).getD (j-1).toNat 0 = y := by
      rw [expose, pred, read_cursor]
    obtain ⟨o, cmp, gt⟩ := sort_record_order_greater y held f
    rw [oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder.loop2]
    simp only [live, decide_true, ↓reduceIte, prev, cmp, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, gt, decide_eq_true_eq]
    by_cases move : stableRecordKey held < stableRecordKey y
    · have step : (layout pre (y::ys) hole post).setIfInBounds j.toNat y = layout pre ys y (y::post) := by
        rw [show j.toNat = pre.length + (y::ys).length from idx, write_cursor]
        simp [layout, List.append_assoc]
      obtain ⟨out, pos, run, le, _, restored⟩ := ih y (y::post) (j-1) f pred (by omega)
      have left : pos < j := UInt32.lt_iff_toNat_lt.mpr (by have := UInt32.le_iff_toNat_le.mp le; omega)
      refine ⟨out, pos, by simpa [move, step] using run, UInt32.le_of_lt left,
        fun eq => False.elim ((UInt32.ne_of_lt left) eq), ?_⟩
      have drop : ¬ stableRecordDesc held y = true := by simp [stableRecordDesc, UInt32.not_le.mpr move]
      simpa only [insertRev, List.cons_merge_cons_neg _ _ _ drop, List.reverse_cons,
        List.append_assoc, List.singleton_append] using restored
    · have stay : stableRecordDesc held y = true := decide_eq_true (UInt32.not_lt.mp move)
      refine ⟨_, j, by simp [move], UInt32.le_refl _, fun _ => rfl, ?_⟩
      rw [show j.toNat = pre.length + (y::ys).length from idx, write_cursor]
      simp [layout, insertRev, List.cons_merge_cons_pos _ _ _ stay, List.append_assoc]

-- Each completed insertion moves one held record from the unsorted suffix
-- into the prefix. Neither surrounding window participates in the scan.
private theorem insert_loop_spec (rest : List UInt32) (pre post : List UInt32) (lo hi : UInt32)
    (base : lo.toNat = pre.length) :
    ∀ (acc : List UInt32) (i : UInt32) (fuel : Nat),
      i.toNat = pre.length + acc.length → hi.toNat = i.toNat + rest.length →
      acc.length + 2 * rest.length < fuel →
      insertLoop (pre ++ acc.reverse ++ rest ++ post).toArray lo hi i fuel =
        some ((pre ++ finish acc rest ++ post).toArray, hi) := by
  induction rest with
  | nil =>
    intro acc i fuel idx bound enough
    have same : i = hi := UInt32.toNat_inj.mp (by simpa using bound.symm)
    subst i
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    simp [oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder.loop1, finish]
  | cons x xs ih =>
    intro acc i fuel idx bound enough
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    simp only [List.length_cons] at bound enough
    have live : i < hi := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have inc : (i+1).toNat = i.toNat + 1 := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by have := hi.toNat_lt; change i.toNat + 1 < 2^32; omega)]
      rfl
    have input : (pre ++ acc.reverse ++ (x::xs) ++ post).toArray = layout pre acc x (xs ++ post) := by
      simp [layout, List.append_assoc]
    rw [input]
    rw [oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder.loop1]
    have held : (layout pre acc x (xs ++ post)).getD i.toNat 0 = x := idx ▸ read_cursor pre acc x _
    obtain ⟨out, pos, run, le, stopped, restored⟩ :=
      shift_spec acc pre lo x base x (xs ++ post) i f idx (by omega)
    simp only [live, decide_true, ↓reduceIte, held, run, Option.bind_eq_bind, Option.bind_some]
    let next := insertRev x acc
    have size : next.length = acc.length + 1 := by simp [next, insertRev, Nat.add_comm]
    have remaining := ih next (i+1) f (by omega) (by omega) (by omega)
    have patch : (if pos < i then out.setIfInBounds pos.toNat x else out) =
        (pre ++ next.reverse ++ xs ++ post).toArray := by
      by_cases moved : pos < i
      · simpa only [moved, ↓reduceIte, List.append_assoc, next] using restored
      · have eq : pos = i := UInt32.le_antisymm le (UInt32.not_lt.mp moved)
        subst pos
        rw [stopped rfl, idx, write_cursor] at restored
        simpa [next, stopped rfl, List.append_assoc] using restored
    change (do
      let arr ← (if decide (pos < i) then pure (out.setIfInBounds pos.toNat x) else pure out)
      insertLoop arr lo hi (i+1) f) = _
    rw [← patch] at remaining
    by_cases moved : pos < i <;> simpa [moved, finish, next] using remaining

/-- On any nonempty window, the extracted insertion phase returns the
original prefix and suffix around a sorted permutation of the window.
Filtering that window by any key recovers its original sequence of full
records. The proof covers arbitrary payloads, including repetitions. -/
theorem sort_stable_insert_window (pre body post : List UInt32) (nonempty : body ≠ [])
    (lo hi : UInt32) (left : lo.toNat = pre.length) (right : hi.toNat = pre.length + body.length)
    (fuel : Nat) (enough : 2 * body.length < fuel) :
    ∃ sorted : List UInt32,
      insertRun (pre ++ body ++ post).toArray lo hi fuel =
        some ((), (pre ++ sorted ++ post).toArray) ∧
      sorted.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b) ∧ sorted.Perm body ∧
      ∀ k, recordsWithKey k sorted = recordsWithKey k body := by
  cases body with
  | nil => contradiction
  | cons x xs =>
    simp only [List.length_cons] at right enough
    have inc : (lo+1).toNat = lo.toNat+1 := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by have := hi.toNat_lt; change lo.toNat+1 < 2^32; omega)]
      rfl
    have run := insert_loop_spec xs pre post lo hi left [x] (lo+1) fuel
      (by simp [inc, left]) (by omega) (by simpa using (show 1+2*xs.length < fuel by omega))
    obtain ⟨sorted, perm, ties⟩ := finish_spec xs [x] (by simp)
    refine ⟨finish [x] xs, ?_, sorted, by simpa using perm, by simpa using ties⟩
    unfold oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder
    simp only [List.reverse_singleton, List.append_assoc, List.singleton_append] at run ⊢
    rw [run]; rfl

/-- Global pairwise key order implies the adjacent-key predicate used by the public sort. -/
theorem records_ordered_of_pairwise (xs : List UInt32)
    (ordered : xs.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b)) :
    RecordsOrderedFrom xs.toArray 1 := by
  intro j pos bound
  have last : j < xs.length := by simpa using bound
  have prior : j-1 < xs.length := by omega
  have pair := List.pairwise_iff_getElem.mp ordered (j-1) j prior last (by omega)
  simpa [Array.getD_eq_getD_getElem?, last, prior] using pair

local notation "blocks" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1
local notation "passes" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop2

/-- End-to-end stable sorting of an arbitrary batch through the 16-record
insertion threshold. This includes zero records, unsorted input, repeated
full words, and any initial contents or size of the scratch array. -/
theorem sort_stable_short_spec (xs scratch : Array UInt32) (short : xs.size ≤ 16) :
    ∃ out, sort_u32_stable_records xs scratch (2*xs.size+4) =
        some (.Ok xs.size.toUInt32, out, scratch) ∧ RecordsOrderedFrom out 1 ∧
      out.toList.Perm xs.toList ∧
      ∀ k, recordsWithKey k out.toList = recordsWithKey k xs.toList := by
  let n := xs.size.toUInt32
  let f := 2*xs.size+3
  have fits : xs.size < 2^32 := by omega
  have size : n.toNat = xs.size := Nat.mod_eq_of_lt fits
  have small : n ≤ 16 := UInt32.le_iff_toNat_le.mpr (by change n.toNat ≤ 16; omega)
  have noScratch : sort_stable_scratch_len n (f+1) = some 0 := by
    simp [sort_stable_scratch_len, sort_stable_block, small]
  obtain ⟨b, check, iff⟩ := sort_records_sorted_spec_of_fuel xs fits (f+1) (by dsimp [f]; omega)
  have scan : oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder xs (f+1) =
      some b := by simpa [sort_u32_records_sorted] using check
  change ∃ out, sort_u32_stable_records xs scratch (f+1) = some (.Ok n, out, scratch) ∧ _
  cases b with
  | true =>
    refine ⟨xs, ?_, iff.mp rfl, .refl _, fun _ => rfl⟩
    simp [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder,
      ← show n = xs.size.toUInt32 from rfl, noScratch, scan]
  | false =>
    have positive : 0 < xs.size := by
      by_cases empty : xs.size = 0
      · have ordered : RecordsOrderedFrom xs 1 := fun j _ bound =>
          False.elim ((Nat.not_lt_zero j) (empty ▸ bound))
        exact Bool.noConfusion (iff.mpr ordered)
      · omega
    have nonempty : xs.toList ≠ [] := by
      intro empty
      exact (Nat.ne_of_gt positive) (by simpa only [Array.length_toList, List.length_nil] using congrArg List.length empty)
    obtain ⟨sorted, ins, order, perm, ties⟩ := sort_stable_insert_window [] xs.toList [] nonempty
      0 n rfl (by simpa using size) f (by simp [f])
    simp only [List.nil_append, List.append_nil, Array.toArray_toList] at ins
    have live : 0 < n := UInt32.lt_iff_toNat_lt.mpr (by change 0 < n.toNat; omega)
    have noMerge := UInt32.not_lt.mpr small
    have endRun : sort_stable_end 0 16 n f = some n := by simp [sort_stable_end, noMerge]
    have stop : blocks sorted.toArray n 16 n f = some (sorted.toArray, n) := by
      unfold f; rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1]; simp
    have built : blocks xs n 16 0 (f+1) = some (sorted.toArray, n) := by
      rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1]
      simp only [live, decide_true, ↓reduceIte, endRun, Option.bind_eq_bind, Option.bind_some, ins, stop]
    have done_ : passes sorted.toArray scratch n 16 n (f+1) = some (sorted.toArray, scratch, 16, n) := by
      rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop2]; simp [noMerge]
    refine ⟨sorted.toArray, ?_, records_ordered_of_pairwise _ order, by simpa using perm, by simpa using ties⟩
    simp only [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder,
      ← show n = xs.size.toUInt32 from rfl, noScratch, UInt32.not_lt_zero, decide_false,
      Bool.false_eq_true, ↓reduceIte, scan, sort_stable_block, built, done_,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end Oak.Stdlib.SortU32
