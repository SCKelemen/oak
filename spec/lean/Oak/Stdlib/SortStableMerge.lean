import Oak.Stdlib.SortStableInsertion

/-! The packed-record merge copies the right run to scratch and writes the
result backward. The filled suffix never overlaps an unread left record. -/
namespace Oak.Stdlib.SortU32

local notation "copyRight" => oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop1
local notation "mergeBack" => oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop2
local notation "drain" => oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop3
local notation "mergeRuns" => oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder

-- In reverse order the right run comes first, so it wins every tie.
private theorem merge_ties (k : UInt32) (rs ls : List UInt32)
    (sorted : rs.Pairwise (fun a b => stableRecordKey b ≤ stableRecordKey a)) :
    recordsWithKey k (List.merge rs ls stableRecordDesc) = recordsWithKey k rs ++ recordsWithKey k ls := by
  induction rs generalizing ls with
  | nil => simp [recordsWithKey]
  | cons r rs ihr =>
    induction ls with
    | nil => simp [recordsWithKey]
    | cons l ls ihl =>
      rw [List.cons_merge_cons]
      by_cases takeRight : stableRecordDesc r l = true
      · simp only [takeRight, ↓reduceIte]
        have tail := ihr (l::ls) sorted.tail
        by_cases hit : stableRecordKey r = k
        · simpa [recordsWithKey, List.filter_cons, hit] using congrArg (List.cons r) tail
        · simpa [recordsWithKey, List.filter_cons, hit] using tail
      · simp only [takeRight, Bool.false_eq_true, ↓reduceIte]
        by_cases hit : stableRecordKey l = k
        · have lt : stableRecordKey r < stableRecordKey l := UInt32.not_le.mp (by simpa [stableRecordDesc] using takeRight)
          have absent : recordsWithKey k (r::rs) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro x mem
            have le : stableRecordKey x ≤ stableRecordKey r := by
              rcases List.mem_cons.mp mem with rfl | tail
              · exact UInt32.le_refl _
              · exact (List.pairwise_cons.mp sorted).1 x tail
            have ne := UInt32.ne_of_lt (UInt32.lt_of_le_of_lt le lt)
            simpa [← hit] using ne
          simp [recordsWithKey, List.filter_cons, hit] at absent ihl ⊢
          simp_all
        · simpa [recordsWithKey, List.filter_cons, hit] using ihl

private theorem pred_index (i : UInt32) (n : Nat) (index : i.toNat = n+1) : (i-1).toNat = n := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ i.toNat; omega))]
  change i.toNat - 1 = n; omega

-- At cursor j, 'copied' already occupies its final position in scratch.
private theorem copy_spec (rest : List UInt32) (mid right : UInt32)
    (fits : mid.toNat + right.toNat < 2^32) :
    ∀ (src copied dirty tail post : List UInt32) (j : UInt32) (fuel : Nat),
      mid.toNat + j.toNat = src.length → j.toNat = copied.length →
      right.toNat = j.toNat + rest.length → dirty.length = rest.length → rest.length < fuel →
      copyRight (src ++ rest ++ post).toArray (copied ++ dirty ++ tail).toArray mid right j fuel =
        some ((copied ++ rest ++ tail).toArray, right) := by
  induction rest with
  | nil =>
    intro src copied dirty tail post j fuel idx pos last count enough
    have same : j = right := UInt32.toNat_inj.mp (by simpa using last.symm)
    subst j
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have clean : dirty = [] := List.length_eq_zero_iff.mp count
    simp [clean, oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop1]
  | cons x xs ih =>
    intro src copied dirty tail post j fuel idx pos last count enough
    cases dirty with
    | nil => simp at count
    | cons y ys =>
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
      simp only [List.length_cons, Nat.succ.injEq] at last count enough
      have live : j < right := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have readIndex : (mid+j).toNat = src.length := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega), idx]
      have inc : (j+1).toNat = j.toNat+1 := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change j.toNat+1 < 2^32; omega)]; rfl
      have step := ih (src ++ [x]) (copied ++ [x]) ys tail post (j+1) f
        (by simp; omega) (by simp; omega) (by omega) count (by omega)
      rw [oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop1]
      simpa only [live, decide_true, ↓reduceIte, readIndex, pos, List.append_assoc,
        List.cons_append, List.nil_append, record_at_split, record_set_at_split] using step

-- Both unread inputs are represented in cursor order (last record first).
-- The gap has one slot per remaining scratch record. Its old values can
-- be arbitrary because the merge fills it from the back.
private def layout (pre holes left post : List UInt32) :=
  (pre ++ (holes ++ left).reverse ++ post).toArray

private theorem write_last (pre holes ls post : List UInt32) (h x : UInt32) :
    (layout pre (h::holes) ls post).setIfInBounds (pre.length + ls.length + holes.length) x =
      layout pre holes ls (x::post) := by
  let before := pre ++ (holes ++ ls).reverse
  have len : before.length = pre.length + ls.length + holes.length := by simp [before]; omega
  have hwrite := record_set_at_split before post h x
  rw [len] at hwrite
  simpa only [layout, List.cons_append, List.reverse_cons, List.append_assoc, before,
    List.nil_append] using hwrite

private theorem read_left (pre holes ls post : List UInt32) (x : UInt32) :
    (layout pre holes (x::ls) post).getD (pre.length + ls.length) 0 = x := by
  simp [layout, List.append_assoc, Array.getD_eq_getD_getElem?]

private theorem read_right (rs tail : List UInt32) (x : UInt32) :
    ((x::rs).reverse ++ tail).toArray.getD rs.length 0 = x := by
  simp [List.append_assoc, Array.getD_eq_getD_getElem?]

-- Once the left run is empty, the remaining scratch prefix fills the gap.
private theorem drain_spec (rs : List UInt32) :
    ∀ (pre holes tail post : List UInt32) (right dst : UInt32) (fuel : Nat),
      right.toNat = rs.length → dst.toNat = pre.length + rs.length →
      holes.length = rs.length → rs.length < fuel →
      drain (layout pre holes [] post) (rs.reverse ++ tail).toArray right dst fuel =
        some ((pre ++ rs.reverse ++ post).toArray, 0, (pre.length).toUInt32) := by
  induction rs with
  | nil =>
    intro pre holes tail post right dst fuel ri di count enough
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    have empty := List.length_eq_zero_iff.mp count
    have rz : right = 0 := UInt32.toNat_inj.mp ri
    have d : dst = pre.length.toUInt32 := by rw [← show dst.toNat = pre.length by simpa using di]; exact UInt32.ofNat_toNat.symm
    simp [layout, empty, rz, d, oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop3]
  | cons r rs ih =>
    intro pre holes tail post right dst fuel ri di count enough
    cases holes with
    | nil => simp at count
    | cons h hs =>
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
      simp only [List.length_cons, Nat.succ.injEq] at ri di count enough
      have live : 0 < right := UInt32.lt_iff_toNat_lt.mpr (by change 0 < right.toNat; omega)
      have predR := pred_index right _ ri
      have predD := pred_index dst (pre.length + rs.length) (by omega)
      have step := ih pre hs (r::tail) (r::post) (right-1) (dst-1) f predR predD count (by omega)
      rw [oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop3]
      have write := write_last pre hs [] post h r
      simp only [List.length_nil, Nat.add_zero, count] at write
      simp only [live, decide_true, ↓reduceIte, predR, predD, read_right, write]
      simpa [List.append_assoc] using step

-- Each step moves the greater last record into the finished suffix.
-- Keeping the drain's fuel separate matches the two consecutive Oak loops.
private def finishMerge (items scratch : Array UInt32) (lo right left dst : UInt32)
    (fuel drainFuel : Nat) : Option (Array UInt32) := do
  let (items, right, _, dst) ← mergeBack items scratch lo right left dst fuel
  let (items, _, _) ← drain items scratch right dst drainFuel
  pure items

private theorem finish_spec (fuel : Nat) :
    ∀ (ls rs pre holes tail post : List UInt32) (lo right left dst : UInt32) (drainFuel : Nat),
      lo.toNat = pre.length → right.toNat = rs.length → left.toNat = pre.length + ls.length →
      dst.toNat = left.toNat + rs.length → holes.length = rs.length →
      ls.length + rs.length < fuel → rs.length < drainFuel →
      finishMerge (layout pre holes ls post) (rs.reverse ++ tail).toArray lo right left dst fuel drainFuel =
        some ((pre ++ (List.merge rs ls stableRecordDesc).reverse ++ post).toArray) := by
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro ls rs pre holes tail post lo right left dst drainFuel base ri li di count enough drainEnough
    cases rs with
    | nil =>
      have rz : right = 0 := UInt32.toNat_inj.mp ri
      have empty := List.length_eq_zero_iff.mp count
      obtain ⟨df, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show drainFuel ≠ 0 by omega)
      simp [finishMerge, layout, empty, rz,
        oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop2,
        oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop3]
    | cons r rs =>
      cases ls with
      | nil =>
        have same : left = lo := UInt32.toNat_inj.mp (by simpa [base] using li)
        have rem_ := drain_spec (r::rs) pre holes tail post right dst drainFuel ri (by simpa [base, same, ri] using di) count drainEnough
        simp [List.append_assoc] at rem_
        simp [finishMerge, same, oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop2, rem_]
      | cons l ls =>
        cases holes with
        | nil => simp at count
        | cons h hs =>
          simp only [List.length_cons, Nat.succ.injEq] at ri li di count enough drainEnough
          have hasL : lo < left := UInt32.lt_iff_toNat_lt.mpr (by omega)
          have hasR : 0 < right := UInt32.lt_iff_toNat_lt.mpr (by change 0 < right.toNat; omega)
          have pr := pred_index right _ ri
          have pl := pred_index left (pre.length + ls.length) (by omega)
          have pd := pred_index dst (left.toNat + rs.length) (by omega)
          have idx : (dst-1).toNat = pre.length + (l::ls).length + hs.length := by simp; omega
          obtain ⟨o, cmp, gt⟩ := sort_record_order_greater l r f
          unfold finishMerge
          rw [oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder.loop2]
          simp only [hasL, hasR, decide_true, Bool.and_self, ↓reduceIte, pl, pr, read_left, read_right,
            cmp, gt, Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq]
          by_cases takeLeft : stableRecordKey r < stableRecordKey l
          · have skip : ¬ stableRecordDesc r l = true := by simp [stableRecordDesc, UInt32.not_le.mpr takeLeft]
            have step := ih ls (r::rs) pre (hs ++ [l]) tail (l::post) lo right (left-1) (dst-1) drainFuel
              base ri pl (by simp; omega) (by simp [count]) (by simp; omega) drainEnough
            have recycled : layout pre (hs ++ [l]) ls (l::post) = layout pre hs (l::ls) (l::post) := by
              simp [layout, List.append_assoc]
            simpa only [takeLeft, ↓reduceIte, idx, write_last, recycled, List.cons_merge_cons_neg _ _ _ skip,
              List.reverse_cons, List.append_assoc, List.singleton_append, finishMerge,
              Option.pure_def, Option.bind_eq_bind, Option.bind_some] using step
          · have pick : stableRecordDesc r l = true := decide_eq_true (UInt32.not_lt.mp takeLeft)
            have step := ih (l::ls) rs pre hs (r::tail) (r::post) lo (right-1) left (dst-1) drainFuel
              base pr li pd count (by simp; omega) (by omega)
            simpa only [takeLeft, ↓reduceIte, idx, write_last, List.cons_merge_cons_pos _ _ _ pick,
              List.reverse_cons, List.append_assoc, List.singleton_append, finishMerge,
              Option.pure_def, Option.bind_eq_bind, Option.bind_some] using step

/-- Merging two sorted, adjacent runs at any representable offset returns a
sorted permutation of their concatenation and preserves the full sequence
for every key. The surrounding records and the unused scratch tail survive.
The used scratch prefix contains the original right run. -/
theorem sort_stable_merge_window (pre left right post : List UInt32) (scratch : Array UInt32)
    (lo mid hi : UInt32) (base : lo.toNat = pre.length)
    (middle : mid.toNat = pre.length + left.length)
    (last : hi.toNat = mid.toNat + right.length) (capacity : right.length ≤ scratch.size)
    (leftSorted : left.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b))
    (rightSorted : right.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b))
    (fuel : Nat) (enough : left.length + right.length < fuel) :
    ∃ merged : List UInt32,
      mergeRuns (pre ++ left ++ right ++ post).toArray scratch lo mid hi fuel =
        some ((), (pre ++ merged ++ post).toArray, (right ++ scratch.toList.drop right.length).toArray) ∧
      merged.Pairwise (fun a b => stableRecordKey a ≤ stableRecordKey b) ∧
      merged.Perm (left ++ right) ∧ ∀ k, recordsWithKey k merged = recordsWithKey k (left ++ right) := by
  let dirty := scratch.toList.take right.length
  let tail := scratch.toList.drop right.length
  let rev := List.merge right.reverse left.reverse stableRecordDesc
  have count : (hi-mid).toNat = right.length := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; omega
  have fits := hi.toNat_lt
  have copy := copy_spec right mid (hi-mid) (by omega) (pre ++ left) [] dirty tail post 0 fuel
    (by simpa using middle) rfl (by simpa using count)
    (by simp [dirty, List.length_take, Nat.min_eq_left capacity]) (by omega)
  have input : (dirty ++ tail).toArray = scratch := by simp [dirty, tail]
  simp only [List.nil_append, input] at copy
  have finish := finish_spec fuel left.reverse right.reverse pre right.reverse tail post
    lo (hi-mid) mid hi fuel base (by simpa using count) (by simpa using middle)
    (by simpa using last) rfl (by simpa using enough) (by simp; omega)
  simp only [layout, List.reverse_append, List.reverse_reverse, List.append_assoc] at finish
  refine ⟨rev.reverse, ?_, ?_, ?_, ?_⟩
  · have result := congrArg (Option.map (fun out => ((), out, (right ++ tail).toArray))) finish
    simp only [oak_apply__0spec_usort_ustable_umerge_uby_uu32__compare__sort_urecord_uorder, copy,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    simpa only [finishMerge, Option.bind_eq_bind, Option.pure_def, Option.map_bind,
      Option.map_some, Function.comp_def, List.append_assoc, rev, tail] using result
  · have ordered : rev.Pairwise (fun a b => stableRecordDesc a b = true) := by
      apply List.pairwise_merge
      · intro a b c ab bc
        exact decide_eq_true (UInt32.le_trans (of_decide_eq_true bc) (of_decide_eq_true ab))
      · intro a b; simpa [stableRecordDesc] using UInt32.le_total (stableRecordKey b) (stableRecordKey a)
      · simpa [List.pairwise_reverse, stableRecordDesc] using rightSorted
      · simpa [List.pairwise_reverse, stableRecordDesc] using leftSorted
    simpa [List.pairwise_reverse, stableRecordDesc] using ordered
  · have p := List.merge_perm_append stableRecordDesc (xs := right.reverse) (ys := left.reverse)
    exact (List.reverse_perm rev).trans (p.trans (by simpa using List.reverse_perm (left ++ right)))
  · intro k
    have eq := congrArg List.reverse (merge_ties k right.reverse left.reverse (by simpa [List.pairwise_reverse] using rightSorted))
    simpa [rev, recordsWithKey] using eq

end Oak.Stdlib.SortU32
