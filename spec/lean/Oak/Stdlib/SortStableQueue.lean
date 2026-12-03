import Oak.Stdlib.SortStablePasses

/-! Stable sorting of Oak records with a phantom-tagged queue ID and a full
64-bit ticket. Project the record to its queue ID and one marker bit for each
nonzero ticket. Every projection follows the same comparisons and array writes.
Together the projections distinguish all records, including zero tickets. -/
namespace Oak.Stdlib.SortU32

private def mark (p : UInt64) (a : QueueEntry) : Nat := if a.ticket = p ∧ p ≠ 0 then 1 else 0
private def pack (p : UInt64) (a : QueueEntry) : UInt32 := (a.id_.raw.toNat * 256 + mark p a).toUInt32
private abbrev words (p : UInt64) (a : Array QueueEntry) := a.map (pack p)

private theorem mark_small (p : UInt64) (a : QueueEntry) : mark p a ≤ 1 := by unfold mark; split <;> decide
private theorem pack_nat (p : UInt64) (a : QueueEntry) :
    (pack p a).toNat = a.id_.raw.toNat * 256 + mark p a :=
  Nat.mod_eq_of_lt (by have := a.id_.raw.toNat_lt; have := mark_small p a; omega)

private theorem pack_key (p : UInt64) (a : QueueEntry) : stableRecordKey (pack p a) = a.id_.raw.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [stableRecordKey, UInt32.toNat_shiftRight, pack_nat]
  change (a.id_.raw.toNat * 256 + mark p a) >>> 8 = a.id_.raw.toNat
  rw [Nat.shiftRight_eq_div_pow]; have := mark_small p a; omega

private theorem pack_zero (p : UInt64) : pack p default = 0 := by
  change ((0 * 256 + (if (0 : UInt64) = p ∧ p ≠ 0 then 1 else 0)) : Nat).toUInt32 = 0
  by_cases h : p = 0
  · simp [h]
  · simp [Ne.symm h]

private theorem pack_read (p : UInt64) (xs : Array QueueEntry) (i : Nat) :
    (words p xs).getD i 0 = pack p (xs.getD i default) := by
  simp only [words, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases xs[i]? <;> simp [pack_zero]

private theorem pack_write (p : UInt64) (xs : Array QueueEntry) (i : Nat) (x : QueueEntry) :
    (words p xs).setIfInBounds i (pack p x) = words p (xs.setIfInBounds i x) :=
  Array.map_setIfInBounds.symm

private theorem pack_compare (p : UInt64) (a b : QueueEntry) (fuel : Nat) :
    sort_record_order (pack p a) (pack p b) fuel = queue_order a b fuel := by
  have cmp : (a.id_.raw.toUInt32 < b.id_.raw.toUInt32) ↔ a.id_.raw < b.id_.raw := by
    simp [UInt32.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt]
  have eq : a.id_.raw.toUInt32 = b.id_.raw.toUInt32 ↔ a.id_.raw = b.id_.raw := by
    rw [← UInt32.toNat_inj, ← UInt16.toNat_inj]; simp
  by_cases h : a.id_.raw < b.id_.raw <;>
    simp [h, sort_record_order, sort_same_group, queue_order, ← stableRecordKey.eq_def, pack_key, cmp, eq]

-- Short names for the corresponding loops in the two compiler extractions.
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_uis_usorted_uby_uQueueEntry__compare__queue_uorder renaming
  loop1 → qScan
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder renaming
  loop1 → wScan
open Oak.Stdlib.SortU32 renaming
  oak_apply__0spec_usort_uis_usorted_uby_uQueueEntry__compare__queue_uorder → qSorted,
  oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder → wSorted,
  oak_apply__0spec_usort_ustable_uinsert_uby_uQueueEntry__compare__queue_uorder → qInsertRun,
  oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder → wInsertRun,
  oak_apply__0spec_usort_ustable_umerge_uby_uQueueEntry__compare__queue_uorder → qMergeRun,
  oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder → wMergeRun,
  oak_apply__0spec_usort_ustable_uby_uQueueEntry__compare__queue_uorder → qSortAll,
  oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder → wSortAll
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_ustable_uinsert_uby_uQueueEntry__compare__queue_uorder renaming
  loop2 → qShift,
  loop1 → qInsertLoop
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_ustable_uinsert_uby_uu32__compare__sort_urecord_uorder renaming
  loop2 → wShift,
  loop1 → wInsertLoop
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_ustable_umerge_uby_uQueueEntry__compare__queue_uorder renaming
  loop1 → qCopy,
  loop2 → qMergeBack,
  loop3 → qDrain
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder renaming
  loop1 → wCopy,
  loop2 → wMergeBack,
  loop3 → wDrain
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_ustable_uby_uQueueEntry__compare__queue_uorder renaming
  loop1 → qBlocks,
  loop3 → qPairs,
  loop2 → qPasses
open Oak.Stdlib.SortU32.oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder renaming
  loop1 → wBlocks,
  loop3 → wPairs,
  loop2 → wPasses

private theorem scan_map (p : UInt64) (xs : Array QueueEntry) (fuel : Nat) (i : UInt32) :
    wScan (words p xs) i fuel = qScan xs i fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ f ih =>
    rw [wScan, qScan]
    simp only [Array.size_map, pack_read, pack_compare, ih]

private theorem sorted_map (p : UInt64) (xs : Array QueueEntry) (fuel : Nat) :
    wSorted (words p xs) fuel = qSorted xs fuel := by simp only [wSorted, qSorted, scan_map, Array.size_map]

private theorem shift_map (p : UInt64) (xs : Array QueueEntry) (lo : UInt32) (held : QueueEntry)
    (j : UInt32) (fuel : Nat) :
    wShift (words p xs) lo (pack p held) j fuel =
      (qShift xs lo held j fuel).map (fun (a, i) => (words p a, i)) := by
  induction fuel generalizing xs j with
  | zero => rfl
  | succ f ih =>
    rw [wShift, qShift]
    simp only [pack_read, pack_compare, pack_write, ih]
    simp only [Option.bind_eq_bind, Option.map_bind, Function.comp_def]
    congr 1; funext b; cases b <;> rfl

private theorem insert_loop_map (p : UInt64) (xs : Array QueueEntry) (lo hi i : UInt32) (fuel : Nat) :
    wInsertLoop (words p xs) lo hi i fuel =
      (qInsertLoop xs lo hi i fuel).map (fun (a, j) => (words p a, j)) := by
  induction fuel generalizing xs i with
  | zero => rfl
  | succ f ih =>
    rw [wInsertLoop, qInsertLoop]
    by_cases live : i < hi
    · simp only [live, decide_true, ↓reduceIte, pack_read, shift_map, Option.bind_eq_bind,
        Option.bind_map, Option.map_bind, Function.comp_def]
      congr 1; funext ⟨a, j⟩
      by_cases moved : j < i <;>
        simp only [moved, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
          Option.bind_some, pack_write, ih]
    · simp [live]

private theorem insert_map (p : UInt64) (xs : Array QueueEntry) (lo hi : UInt32) (fuel : Nat) :
    wInsertRun (words p xs) lo hi fuel =
      (qInsertRun xs lo hi fuel).map (fun (_, a) => ((), words p a)) := by
  simp only [wInsertRun, qInsertRun, insert_loop_map, Option.bind_eq_bind, Option.bind_map,
    Option.map_bind, Function.comp_def, Option.pure_def, Option.map_some]

private theorem copy_map (p : UInt64) (xs s : Array QueueEntry) (mid right j : UInt32) (fuel : Nat) :
    wCopy (words p xs) (words p s) mid right j fuel =
      (qCopy xs s mid right j fuel).map (fun (a, i) => (words p a, i)) := by
  induction fuel generalizing s j with
  | zero => rfl
  | succ f ih =>
    rw [wCopy, qCopy]
    by_cases live : j < right <;> simp only [live, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      pack_read, pack_write, ih, Option.pure_def, Option.map_some]

private theorem merge_back_map (p : UInt64) (xs s : Array QueueEntry) (lo right left dst : UInt32) (fuel : Nat) :
    wMergeBack (words p xs) (words p s) lo right left dst fuel =
      (qMergeBack xs s lo right left dst fuel).map (fun (a, r, l, d) => (words p a, r, l, d)) := by
  induction fuel generalizing xs right left dst with
  | zero => rfl
  | succ f ih =>
    rw [wMergeBack, qMergeBack]
    split <;> rename_i live
    · simp only [pack_read, pack_compare, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
      congr 1; funext o
      by_cases greater : (o == Ordering.Greater) = true <;>
        simp only [greater, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some, pack_write, ih]
    · simp

private theorem drain_map (p : UInt64) (xs s : Array QueueEntry) (right dst : UInt32) (fuel : Nat) :
    wDrain (words p xs) (words p s) right dst fuel =
      (qDrain xs s right dst fuel).map (fun (a, r, d) => (words p a, r, d)) := by
  induction fuel generalizing xs right dst with
  | zero => rfl
  | succ f ih =>
    rw [wDrain, qDrain]
    by_cases live : 0 < right <;> simp only [live, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      pack_read, pack_write, ih, Option.pure_def, Option.map_some]

private theorem merge_map (p : UInt64) (xs s : Array QueueEntry) (lo mid hi : UInt32) (fuel : Nat) :
    wMergeRun (words p xs) (words p s) lo mid hi fuel =
      (qMergeRun xs s lo mid hi fuel).map (fun (_, a, b) => ((), words p a, words p b)) := by
  simp only [wMergeRun, qMergeRun, copy_map, Option.bind_eq_bind, Option.bind_map,
    Function.comp_def, Option.map_bind, merge_back_map, drain_map, Option.pure_def, Option.map_some]

private theorem blocks_map (p : UInt64) (xs : Array QueueEntry) (n w lo : UInt32) (fuel : Nat) :
    wBlocks (words p xs) n w lo fuel =
      (qBlocks xs n w lo fuel).map (fun (a, i) => (words p a, i)) := by
  induction fuel generalizing xs lo with
  | zero => rfl
  | succ f ih =>
    rw [wBlocks, qBlocks]
    by_cases live : lo < n <;> simp only [live, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      insert_map, Option.pure_def, Option.bind_eq_bind, Option.map_some, Option.map_bind, Function.comp_def,
      Option.bind_map, ih]

private theorem pairs_map (p : UInt64) (xs s : Array QueueEntry) (n w lo : UInt32) (fuel : Nat) :
    wPairs (words p xs) (words p s) n w lo fuel =
      (qPairs xs s n w lo fuel).map (fun (a, b, i) => (words p a, words p b, i)) := by
  induction fuel generalizing xs s lo with
  | zero => rfl
  | succ f ih =>
    rw [wPairs, qPairs]
    by_cases live : w < n - lo
    · simp only [live, decide_true, ↓reduceIte, pack_read, pack_compare, Option.bind_eq_bind,
        Option.map_bind, Function.comp_def]
      congr 1; funext hi; congr 1; funext o
      by_cases greater : (o == Ordering.Greater) = true <;>
        simp only [greater, Bool.false_eq_true, ↓reduceIte, merge_map, Option.bind_map, Function.comp_def,
          Option.pure_def, Option.bind_assoc, Option.bind_some, ih]
    · simp [live]

private theorem passes_map (p : UInt64) (xs s : Array QueueEntry) (n w lo : UInt32) (fuel : Nat) :
    wPasses (words p xs) (words p s) n w lo fuel =
      (qPasses xs s n w lo fuel).map (fun (a, b, j, i) => (words p a, words p b, j, i)) := by
  induction fuel generalizing xs s w lo with
  | zero => rfl
  | succ f ih =>
    rw [wPasses, qPasses]
    by_cases live : w < n <;> simp only [live, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      pairs_map, Option.pure_def, Option.bind_eq_bind, Option.map_some, Option.map_bind, Function.comp_def,
      Option.bind_map, ih]

private theorem queue_map (p : UInt64) (xs s : Array QueueEntry) (fuel : Nat) :
    sort_u32_stable_records (words p xs) (words p s) fuel =
      (sort_queue_entries xs s fuel).map (fun (status, a, b) => (status, words p a, words p b)) := by
  simp only [sort_u32_stable_records, sort_queue_entries, wSortAll, qSortAll, Array.size_map,
    Option.pure_def, Option.bind_eq_bind, Option.bind_assoc, Option.bind_some, Option.map_bind, Function.comp_def]
  congr 1; funext need
  by_cases short : s.size.toUInt32 < need
  · simp [short]
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte, sorted_map,
      Option.bind_assoc]
    congr 1; funext ordered; cases ordered <;>
      simp only [Bool.false_eq_true, ↓reduceIte, blocks_map, passes_map, Option.bind_map, Function.comp_def,
        Option.bind_assoc, Option.bind_some, Option.map_some]

-- Equality under every marker recovers the original queue ID and ticket.
private theorem packed_ext (a b : QueueEntry) (h : ∀ p, pack p a = pack p b) : a = b := by
  have key := congrArg (fun w => (stableRecordKey w).toNat) (h 0)
  simp only [pack_key, UInt16.toNat_toUInt32] at key
  have marks (p : UInt64) : mark p a = mark p b := by
    have := congrArg UInt32.toNat (h p); simpa only [pack_nat, key, Nat.add_right_inj] using this
  have ticket : a.ticket = b.ticket := by
    by_cases zero : a.ticket = 0
    · by_cases bz : b.ticket = 0
      · exact zero.trans bz.symm
      · have m := marks b.ticket; simp [mark, zero, bz, Ne.symm bz] at m
    · by_cases equal : a.ticket = b.ticket
      · exact equal
      · have m := marks a.ticket; simp [mark, zero, Ne.symm equal] at m
  have eq := UInt16.toNat_inj.mp key
  cases a with | mk a aticket =>
    cases b with | mk b bticket =>
      cases a; cases b; congr

private theorem list_ext (a b : List QueueEntry) (h : ∀ p, a.map (pack p) = b.map (pack p)) : a = b := by
  have len := congrArg List.length (h 0)
  apply List.ext_getElem (by simpa using len)
  intro i ha hb
  apply packed_ext
  intro p
  have eq := congrArg (fun l : List UInt32 => l[i]?) (h p)
  simpa [ha, hb] using eq

private def withId (key : UInt16) (xs : List QueueEntry) := xs.filter (fun a => a.id_.raw == key)

private theorem filter_words (key : UInt16) (p : UInt64) (xs : List QueueEntry) :
    recordsWithKey key.toUInt32 (xs.map (pack p)) = (withId key xs).map (pack p) := by
  have eq (a : QueueEntry) : (stableRecordKey (pack p a) == key.toUInt32) = (a.id_.raw == key) := by
    rw [pack_key]
    by_cases h : a.id_.raw = key
    · simp [h]
    · have ne : a.id_.raw.toUInt32 ≠ key.toUInt32 := by
        intro e; exact h (UInt16.toNat_inj.mp (by simpa using congrArg UInt32.toNat e))
      rw [beq_eq_false_iff_ne.mpr ne, beq_eq_false_iff_ne.mpr h]
  simp [recordsWithKey, withId, List.filter_map, Function.comp_def, eq]

private theorem counts (xs ys : List QueueEntry) (ties : ∀ k, withId k xs = withId k ys) : xs.Perm ys := by
  letI : BEq QueueEntry := ⟨fun a b => decide (a = b)⟩
  apply List.perm_iff_count.mpr
  intro a
  simpa [withId, List.count_filter] using congrArg (List.count a) (ties a.id_.raw)

/-- Every representable batch of queue entries sorts stably by its tagged
16-bit queue ID. Equal IDs retain their entire sequence of 64-bit tickets,
including repetitions. Both sizing failure and the unused scratch tail
preserve the original records. -/
theorem sort_queue_entries_spec (xs scratch : Array QueueEntry) (fits : xs.size < 2^32)
    (fuel : Nat) (enough : 2 * xs.size + 34 ≤ fuel) :
    ∃ need, sort_stable_scratch_len xs.size.toUInt32 fuel = some need ∧
      (if scratch.size.toUInt32 < need then
        sort_queue_entries xs scratch fuel = some (.Err .ScratchTooSmall, xs, scratch)
      else ∃ out space, sort_queue_entries xs scratch fuel = some (.Ok xs.size.toUInt32, out, space) ∧
        (∀ i, 1 ≤ i → i < out.size → (out.getD (i - 1) default).id_.raw ≤ (out.getD i default).id_.raw) ∧
        out.toList.Perm xs.toList ∧
        (∀ key : UInt16, out.toList.filter (fun a => a.id_.raw == key) = xs.toList.filter (fun a => a.id_.raw == key)) ∧
        space.size = scratch.size ∧ space.toList.drop need.toNat = scratch.toList.drop need.toNat) := by
  obtain ⟨need, cap, _⟩ := sort_stable_scratch_exact xs.size.toUInt32 fuel (by omega)
  refine ⟨need, cap, ?_⟩
  split
  · rename_i short; simp [sort_queue_entries, qSortAll, cap, short]
  · rename_i room
    have spec (p : UInt64) := sort_stable_records_spec (words p xs) (words p scratch)
      (by simpa using fits) fuel (by simpa using enough)
    simp only [Array.size_map, cap, Option.some.injEq, exists_eq_left', room, ↓reduceIte, queue_map] at spec
    cases run : sort_queue_entries xs scratch fuel with
    | none => have h := spec 0; simp [run] at h
    | some result =>
      obtain ⟨status, out, space⟩ := result
      simp only [run, Option.map_some, Option.some.injEq, Prod.mk.injEq] at spec
      obtain ⟨_, _, ⟨ok, _, _⟩, _⟩ := spec 0
      subst status
      have ties (k : UInt16) : withId k out.toList = withId k xs.toList := by
        apply list_ext
        intro p
        obtain ⟨a, b, ⟨_, rfl, rfl⟩, _, _, tie, _, _⟩ := spec p
        simpa only [Array.toList_map, filter_words] using tie k.toUInt32
      refine ⟨out, space, rfl, ?_, counts _ _ ties, ties, ?_, ?_⟩
      · intro i pos bound
        obtain ⟨a, b, ⟨_, rfl, rfl⟩, sorted, _⟩ := spec 0
        have keys := sorted i pos (by simpa using bound)
        simpa only [pack_read, pack_key, UInt32.le_iff_toNat_le, UInt16.toNat_toUInt32,
          UInt16.le_iff_toNat_le] using keys
      · obtain ⟨a, b, ⟨_, rfl, rfl⟩, _, _, _, sz, _⟩ := spec 0
        simpa using sz
      · apply list_ext
        intro p
        obtain ⟨a, b, ⟨_, rfl, rfl⟩, _, _, _, _, tail⟩ := spec p
        simpa only [Array.toList_map, ← List.map_drop] using tail

end Oak.Stdlib.SortU32
