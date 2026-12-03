import Oak.Stdlib.SortStableMerge

/-! Composition of the extracted insertion blocks and bottom-up merge passes
for every representable packed-record input length. -/
namespace Oak.Stdlib.SortU32

local notation "blocks" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1
local notation "passes" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop2
local notation "pairs" => oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop3
local notation "mergeRuns" => oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder
private abbrev Sorted (xs : List UInt32) := xs.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b)

private structure Stable (out input : List UInt32) : Prop where
  perm : out.Perm input
  ties : ∀ k, recordsWithKey k out = recordsWithKey k input

private theorem Stable.refl (xs : List UInt32) : Stable xs xs := ⟨.refl _, fun _ => rfl⟩
private theorem Stable.trans (a : Stable xs ys) (b : Stable ys zs) : Stable xs zs :=
  ⟨a.perm.trans b.perm, fun k => (a.ties k).trans (b.ties k)⟩
private theorem Stable.append (a : Stable xs ys) (b : Stable us vs) : Stable (xs ++ us) (ys ++ vs) := by
  refine ⟨a.perm.append b.perm, fun k => ?_⟩
  have ha := a.ties k
  have hb := b.ties k
  simp only [recordsWithKey, List.filter_append] at *
  rw [ha, hb]

-- Each nonfinal run has exactly the current width. The final run may be
-- short or empty, including after the last complete pair in a pass.
private inductive Runs (w : Nat) : List UInt32 → Prop where
  | last (l : List UInt32) : l.length ≤ w → Sorted l → Runs w l
  | cons (l r : List UInt32) : l.length = w → Sorted l → Runs w r → Runs w (l ++ r)

private theorem Runs.finished (h : Runs w xs) (bound : xs.length ≤ w) : Sorted xs := by
  cases h with
  | last _ _ sorted => exact sorted
  | cons l r len sorted rest =>
    have zero : r.length = 0 := by simp only [List.length_append] at bound; omega
    simpa [List.length_eq_zero_iff.mp zero] using sorted

private theorem Runs.split (h : Runs w xs) : ∃ l r, xs = l ++ r ∧ l.length = min w xs.length ∧
    Sorted l ∧ Runs w r := by
  cases h with
  | last _ bound sorted =>
    exact ⟨xs, [], by simp, (Nat.min_eq_right bound).symm, sorted, .last [] (by simp) (by simp [Sorted])⟩
  | cons l r len sorted rest => exact ⟨l, r, rfl, by simp [len], sorted, rest⟩

private theorem Runs.prepend (len : l.length ≤ w) (full : r ≠ [] → l.length = w)
    (sorted : Sorted l) (rest : Runs w r) : Runs w (l ++ r) := by
  cases r with
  | nil => simpa using Runs.last l len sorted
  | cons x xs => exact .cons _ _ (full (by simp)) sorted rest

-- Only a prefix of scratch is available to the schedule. Both facts
-- compose even when each merge writes a different number of slots.
private structure Workspace (cap : Nat) (after before : Array UInt32) : Prop where
  size : after.size = before.size
  tail : after.toList.drop cap = before.toList.drop cap

private theorem Workspace.refl (cap : Nat) (a : Array UInt32) : Workspace cap a a := ⟨rfl, rfl⟩
private theorem Workspace.trans (a : Workspace cap x y) (b : Workspace cap y z) : Workspace cap x z :=
  ⟨a.size.trans b.size, a.tail.trans b.tail⟩

private theorem Workspace.copy (r : List UInt32) (s : Array UInt32) (fits : r.length ≤ cap)
    (room : cap ≤ s.size) : Workspace cap (r ++ s.toList.drop r.length).toArray s := by
  constructor
  · simp; omega
  · simp [List.drop_append, List.drop_eq_nil_of_le fits, List.drop_drop]; omega

-- A sorted boundary places all left keys before (or equal to) all right
-- keys, so a skipped merge is already globally ordered.
private theorem skipped (pre l r tail : List UInt32) (mid : UInt32)
    (middle : mid.toNat = pre.length + l.length) (lp : 0 < l.length) (rp : 0 < r.length)
    (ls : Sorted l) (rs : Sorted r)
    (boundary : let a := (pre ++ l ++ r ++ tail).toArray
      stableRecordKey (a.getD (mid - 1).toNat 0) ≤ stableRecordKey (a.getD mid.toNat 0)) :
    Sorted (l ++ r) := by
  have pred : (mid - 1).toNat = pre.length + (l.length - 1) := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ mid.toNat; omega))]
    change mid.toNat - 1 = _; omega
  have last : l.length - 1 < l.length := by omega
  have edge : stableRecordKey l[l.length - 1] ≤ stableRecordKey r[0] := by
    simpa [Array.getD_eq_getD_getElem?, List.append_assoc, List.getElem?_append, pred, middle, last,
      rp, show ¬ pre.length + l.length < pre.length by omega,
      show ¬ pre.length + (l.length - 1) < pre.length by omega] using boundary
  apply List.pairwise_append.mpr ⟨ls, rs, ?_⟩
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have lower : stableRecordKey l[i] ≤ stableRecordKey l[l.length - 1] := by
    by_cases eq : i = l.length - 1
    · simp [eq]
    · exact List.pairwise_iff_getElem.mp ls i _ hi last (by omega)
  have upper : stableRecordKey r[0] ≤ stableRecordKey r[j] := by
    by_cases eq : j = 0
    · simp [eq]
    · exact List.pairwise_iff_getElem.mp rs 0 j rp hj (by omega)
  exact UInt32.le_trans lower (UInt32.le_trans edge upper)

private theorem blocks_spec (fuel : Nat) :
    ∀ (pre xs : List UInt32) (lo n : UInt32),
      lo.toNat = pre.length → n.toNat = pre.length + xs.length → xs.length + 34 ≤ fuel →
      ∃ out, blocks (pre ++ xs).toArray n 16 lo fuel = some ((pre ++ out).toArray, n) ∧
        Runs 16 out ∧ Stable out xs := by
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro pre xs lo n base last enough
    rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop1]
    by_cases live : lo < n
    · have lt := UInt32.lt_iff_toNat_lt.mp live
      let l := xs.take 16
      let r := xs.drop 16
      have len : l.length = min 16 xs.length := by simp [l]
      have rem_ : r.length = xs.length - 16 := by simp [r]
      have split_ : l ++ r = xs := List.take_append_drop ..
      obtain ⟨hi, end_, limit⟩ := sort_stable_end_spec lo 16 n (UInt32.le_of_lt live) f
      change hi.toNat = min (lo.toNat + 16) n.toNat at limit
      obtain ⟨part, ins, sorted, perm, ties⟩ := sort_stable_insert_window pre l r
        (fun empty => by simp [empty] at len; omega) lo hi base (by omega) f (by omega)
      have plen := perm.length_eq
      have step := ih (pre ++ part) r hi n (by simp; omega) (by simp; omega) (by omega)
      obtain ⟨out, run, chunks, stable⟩ := step
      have outlen := stable.perm.length_eq
      refine ⟨part ++ out, ?_, Runs.prepend (by omega) (fun ne => by
        have := mt List.length_eq_zero_iff.mp ne; omega) sorted chunks, ?_⟩
      · simp only [List.append_assoc, split_] at ins run
        simp only [live, decide_true, ↓reduceIte, end_, Option.bind_eq_bind, Option.bind_some, ins, run]
      · rw [← split_]; exact (Stable.mk perm ties).append stable
    · have ge := UInt32.not_lt.mp live
      have eq : n = lo := UInt32.toNat_inj.mp (by have := UInt32.le_iff_toNat_le.mp ge; omega)
      have empty := List.length_eq_zero_iff.mp (show xs.length = 0 by rw [eq] at last; omega)
      subst xs
      exact ⟨[], by simp [eq], .last [] (by simp) (by simp [Sorted]), .refl _⟩

-- Execute the comparison and its selected branch at an arbitrary offset.
private theorem pair_step (pre l r tail : List UInt32) (s : Array UInt32) (cap : Nat)
    (lo mid hi : UInt32) (base : lo.toNat = pre.length) (middle : mid.toNat = pre.length + l.length)
    (last : hi.toNat = mid.toNat + r.length) (lp : 0 < l.length) (rp : 0 < r.length)
    (ls : Sorted l) (rs : Sorted r) (fits : r.length ≤ cap) (room : cap ≤ s.size)
    (fuel : Nat) (enough : l.length + r.length < fuel) :
    let rows := (pre ++ l ++ r ++ tail).toArray
    ∃ part space, (do
      let o ← sort_record_order (rows.getD (mid - 1).toNat 0) (rows.getD mid.toNat 0) fuel
      if o == Ordering.Greater then
        let (_, out, work) ← mergeRuns rows s lo mid hi fuel
        pure (out, work)
      else pure (rows, s)) = some ((pre ++ part ++ tail).toArray, space) ∧
      Sorted part ∧ Stable part (l ++ r) ∧ Workspace cap space s := by
  dsimp only
  let rows := (pre ++ l ++ r ++ tail).toArray
  obtain ⟨o, cmp, gt⟩ := sort_record_order_greater (rows.getD (mid - 1).toNat 0) (rows.getD mid.toNat 0) fuel
  by_cases disorder : stableRecordKey (rows.getD mid.toNat 0) < stableRecordKey (rows.getD (mid - 1).toNat 0)
  · obtain ⟨part, run, sorted, perm, ties⟩ := sort_stable_merge_window pre l r tail s lo mid hi base middle last
      (by omega) ls rs fuel enough
    refine ⟨part, _, ?_, sorted, ⟨perm, ties⟩, .copy _ _ fits room⟩
    simp only [cmp, gt, disorder, decide_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, rows, run, Option.pure_def]
  · refine ⟨l ++ r, s, ?_, skipped pre l r tail mid middle lp rp ls rs (UInt32.not_lt.mp disorder), .refl _, .refl _ _⟩
    simp only [← show rows = (pre ++ l ++ r ++ tail).toArray from rfl, cmp, gt, disorder, decide_false,
      Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    simp [rows, List.append_assoc]

-- Process all remaining pairs of one pass. Each completed pair becomes a
-- single run at twice the width. A lone trailing run carries over intact.
private theorem pairs_spec (fuel : Nat) (w n : UInt32) (k cap : Nat)
    (width : w.toNat = stableRunWidth k) (positive : 0 < w.toNat)
    (peak : stableRightRun n.toNat k ≤ cap) :
    ∀ (pre xs : List UInt32) (lo : UInt32) (s : Array UInt32),
      lo.toNat = pre.length → n.toNat = pre.length + xs.length → Runs w.toNat xs →
      cap ≤ s.size → xs.length + 2 ≤ fuel →
      ∃ out space stop, pairs (pre ++ xs).toArray s n w lo fuel = some ((pre ++ out).toArray, space, stop) ∧
        Runs (w.toNat + w.toNat) out ∧ Stable out xs ∧ Workspace cap space s := by
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro pre xs lo s base total chunks room enough
    have remain : (n - lo).toNat = xs.length := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; omega
    rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop3]
    by_cases live : w < n - lo
    · have lt := UInt32.lt_iff_toNat_lt.mp live
      obtain ⟨l, rest, split1, ll, ls, restRuns⟩ := chunks.split
      have size1 := congrArg List.length split1
      simp only [List.length_append] at size1
      obtain ⟨r, tail, split2, rr, rs, tailRuns⟩ := restRuns.split
      have size2 := congrArg List.length split2
      simp only [List.length_append] at size2
      let mid := lo + w
      have middle : mid.toNat = pre.length + l.length := by
        dsimp [mid]; rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]; omega
      obtain ⟨hi, end_, limit⟩ := sort_stable_end_spec mid w n (UInt32.le_iff_toNat_le.mpr (by omega)) f
      have last : hi.toNat = mid.toNat + r.length := by omega
      have fits : r.length ≤ cap := by unfold stableRightRun at peak; omega
      obtain ⟨part, work, step, order, stable, space⟩ := pair_step pre l r tail s cap lo mid hi base middle last
        (by omega) (by omega) ls rs fits room f (by omega)
      have plen := stable.perm.length_eq
      simp only [List.length_append] at plen
      obtain ⟨out, after, stop, run, outRuns, suffix, scratch⟩ :=
        ih (pre ++ part) tail hi work (by simp; omega) (by simp; omega) tailRuns
          (by rw [space.size]; exact room) (by omega)
      have olen := suffix.perm.length_eq
      refine ⟨part ++ out, after, stop, ?_, Runs.prepend (by omega) (fun ne => by
        have := mt List.length_eq_zero_iff.mp ne; omega) order outRuns, ?_, scratch.trans space⟩
      · simp only [live, decide_true, ↓reduceIte, ← show mid = lo + w from rfl, end_, Option.bind_eq_bind, Option.bind_some]
        rw [split1, split2]
        simp only [List.append_assoc] at step run ⊢
        have joined := congrArg (fun opt : Option (Array UInt32 × Array UInt32) =>
          opt.bind fun p => pairs p.1 p.2 n w hi f) step
        simpa only [Option.bind_eq_bind, Option.bind_assoc, Option.bind_some, run] using joined
      · rw [split1, split2, ← List.append_assoc]; exact stable.append suffix
    · have le := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp live)
      exact ⟨xs, s, lo, by simp [live], .last _ (by omega) (chunks.finished (by omega)), .refl _, .refl _ _⟩

-- lo is reset at the beginning of each new pass. The last pass may clamp
-- its doubled width to n; it then has one fully sorted run.
private theorem passes_spec (fuel : Nat) (n : UInt32) (cap : Nat)
    (peak : ∀ k, stableRightRun n.toNat k ≤ cap) :
    ∀ (k : Nat) (w lo : UInt32) (xs : List UInt32) (s : Array UInt32),
      n.toNat = xs.length → Runs w.toNat xs → 0 < w.toNat →
      (w < n → w.toNat = stableRunWidth k) → cap ≤ s.size →
      n.toNat + (n.toNat - w.toNat) + 3 ≤ fuel →
      ∃ out space width stop, passes xs.toArray s n w lo fuel = some (out.toArray, space, width, stop) ∧
        Sorted out ∧ Stable out xs ∧ Workspace cap space s := by
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro k w lo xs s len chunks pos scheduled room enough
    rw [oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder.loop2]
    by_cases live : w < n
    · have lt := UInt32.lt_iff_toNat_lt.mp live
      obtain ⟨mid, work, cursor, run, twice, stable, space⟩ :=
        pairs_spec f w n k cap (scheduled live) pos (peak k) [] xs 0 s rfl (by simpa using len) chunks room (by omega)
      simp only [List.nil_append] at run
      have mlen := stable.perm.length_eq
      obtain ⟨next, end_, nextSize⟩ := sort_stable_end_spec w w n (UInt32.le_of_lt live) f
      have nextRuns : Runs next.toNat mid := by
        by_cases full : w.toNat + w.toNat ≤ n.toNat
        · rwa [nextSize, Nat.min_eq_left full]
        · rw [nextSize, Nat.min_eq_right (by omega)]
          exact .last _ (by omega) (twice.finished (by omega))
      obtain ⟨out, after, width, stop, completed, order, suffix, scratch⟩ :=
        ih (k + 1) next cursor mid work (by omega) nextRuns (by omega) (fun h => by
          have := UInt32.lt_iff_toNat_lt.mp h
          rw [stableRunWidth_succ, ← scheduled live]; omega)
          (by rw [space.size]; exact room) (by omega)
      refine ⟨out, after, width, stop, ?_, order, suffix.trans stable, scratch.trans space⟩
      simp only [live, decide_true, ↓reduceIte, run, end_, Option.bind_eq_bind, Option.bind_some, completed]
    · have le := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp live)
      exact ⟨xs, s, w, lo, by simp [live], chunks.finished (by omega), .refl _, .refl _ _⟩

/-- For every representable input length, the public packed-record stable
sort terminates with the advertised workspace. Success preserves the full
sequence of records for each key, the scratch size and every slot beyond
the advertised peak. Insufficient workspace returns both original arrays.
The fuel bounds recursive depth in the extraction, not comparison count. -/
theorem sort_stable_records_spec (xs scratch : Array UInt32) (fits : xs.size < 2^32)
    (fuel : Nat) (enough : 2 * xs.size + 34 ≤ fuel) :
    ∃ need, sort_stable_scratch_len xs.size.toUInt32 fuel = some need ∧
      (if scratch.size.toUInt32 < need then
        sort_u32_stable_records xs scratch fuel = some (.Err .ScratchTooSmall, xs, scratch)
      else ∃ out space, sort_u32_stable_records xs scratch fuel = some (.Ok xs.size.toUInt32, out, space) ∧
        RecordsOrderedFrom out 1 ∧ out.toList.Perm xs.toList ∧
        (∀ k, recordsWithKey k out.toList = recordsWithKey k xs.toList) ∧
        space.size = scratch.size ∧ space.toList.drop need.toNat = scratch.toList.drop need.toNat) := by
  let n := xs.size.toUInt32
  have size : n.toNat = xs.size := Nat.mod_eq_of_lt fits
  obtain ⟨need, capacity, _, peak, _⟩ := sort_stable_scratch_exact n fuel (by omega)
  refine ⟨need, capacity, ?_⟩
  split
  · exact sort_stable_short_scratch xs scratch need fuel capacity (by assumption)
  · rename_i room
    have cap : need.toNat ≤ scratch.size := by
      have le := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp room)
      exact Nat.le_trans le (Nat.mod_le scratch.size (2^32))
    obtain ⟨b, check, iff⟩ := sort_records_sorted_spec_of_fuel xs fits fuel (by omega)
    have scan : oak_apply__0spec_usort_uis_usorted_uby_uu32__compare__sort_urecord_uorder xs fuel = some b := by
      simpa [sort_u32_records_sorted] using check
    cases b with
    | true =>
      refine ⟨xs, scratch, ?_, iff.mp rfl, .refl _, fun _ => rfl, rfl, rfl⟩
      simp only [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder,
        ← show n = xs.size.toUInt32 from rfl, capacity, room, decide_false, Bool.false_eq_true,
        ↓reduceIte, scan, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | false =>
      obtain ⟨runs, built, chunks, first⟩ := blocks_spec fuel [] xs.toList 0 n rfl (by simpa using size) (by simp; omega)
      simp only [List.nil_append, Array.toArray_toList] at built
      have len : runs.length = xs.size := by simpa using first.perm.length_eq
      obtain ⟨out, space, width, stop, run, order, stable, work⟩ :=
        passes_spec fuel n need.toNat peak 0 16 n runs scratch (by omega) chunks (by decide)
          (fun _ => rfl) cap (by omega)
      have total := stable.trans first
      refine ⟨out.toArray, space, ?_, records_ordered_of_pairwise _ order, by simpa using total.perm,
        by simpa using total.ties, work.size, work.tail⟩
      simp only [sort_u32_stable_records, oak_apply__0spec_usort_ustable_uby_uu32__compare__sort_urecord_uorder,
        ← show n = xs.size.toUInt32 from rfl, capacity, room, decide_false, Bool.false_eq_true,
        ↓reduceIte, scan, sort_stable_block, built, run, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end Oak.Stdlib.SortU32
