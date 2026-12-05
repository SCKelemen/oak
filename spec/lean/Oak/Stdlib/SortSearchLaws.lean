import Oak.Stdlib.SortLaws

/-! Binary search of a sorted u32 view by a u16 key. The specification uses
Lean's linear `Array.findIdx`. Each probe halves the remaining interval, so
32 probes and an exit check suffice even at Oak's largest view length. -/

namespace Oak.Stdlib.SortU32

local notation "boundLoop" => oak_apply__0spec_usort_ubound_ufrom_uu32_uu16__compare__sort_ucompare_ukey.loop1
local notation "boundFrom" => oak_apply__0spec_usort_ubound_ufrom_uu32_uu16__compare__sort_ucompare_ukey
local notation "boundBy" => oak_apply__0spec_usort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey

private theorem mid_nat (lo hi : UInt32) (h : lo ≤ hi) :
    (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
  rw [UInt32.toNat_add, UInt32.toNat_div, UInt32.toNat_sub_of_le hi lo h,
    show (2 : UInt32).toNat = 2 by rfl]
  have := hi.toNat_lt
  have := UInt32.le_iff_toNat_le.mp h
  exact Nat.mod_eq_of_lt (by omega)

private theorem ofNat_exact (n : Nat) (h : n < 2^32) : n.toUInt32.toNat = n := by
  change (UInt32.ofNat n).toNat = n
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

-- Count equality in the left partition for the upper bound. A Nat
-- threshold also represents the strict successor without machine overflow.
private def threshold (key : UInt16) (upper : Bool) : Nat :=
  key.toUInt32.toNat + (if upper then 1 else 0)

private theorem probe (xs : Array UInt32) (key : UInt16) (upper : Bool) (lo hi : UInt32)
    (h : lo < hi) (fuel : Nat) :
    let mid := lo + (hi - lo) / 2
    boundLoop xs key upper lo hi (fuel + 1) =
      if (xs.getD mid.toNat 0).toNat < threshold key upper then boundLoop xs key upper (mid+1) hi fuel
      else boundLoop xs key upper lo mid fuel := by
  dsimp only
  rw [oak_apply__0spec_usort_ubound_ufrom_uu32_uu16__compare__sort_ucompare_ukey.loop1]
  simp only [h, decide_true, ↓reduceIte, sort_compare_key, pure_bind]
  generalize xs.getD (lo + (hi - lo) / 2).toNat 0 = x
  by_cases less : x < key.toUInt32
  · have natLess := UInt32.lt_iff_toNat_lt.mp less
    simp only [UInt16.toNat_toUInt32] at natLess
    cases upper <;> simp [less, threshold, natLess, Nat.lt_succ_of_lt natLess] <;> rfl
  · have natGe := UInt32.not_lt.mp less
    have le := UInt32.le_iff_toNat_le.mp natGe
    by_cases eq : x = key.toUInt32
    · subst x
      cases upper <;> simp [threshold] <;> rfl
    · have ne := mt UInt32.toNat_inj.mp eq
      have gt : key.toUInt32.toNat < x.toNat := by omega
      simp only [UInt16.toNat_toUInt32] at le gt
      cases upper <;> simp [less, eq, threshold, Nat.not_lt.mpr le, Nat.not_lt.mpr gt] <;> rfl

private abbrev midpoint (lo hi : UInt32) := lo + (hi - lo) / 2

-- Both extracted loops keep the cut in [lo, hi]. The step contract gives
-- the predicate an in-bounds index even when the cut itself is past the end.
private theorem bisect_to (n : Nat) (cut : UInt32)
    (run : UInt32 → UInt32 → Nat → Option (UInt32 × UInt32))
    (stop : ∀ i f, run i i (f+1) = some (i, i))
    (step : ∀ lo hi f, lo < hi → (midpoint lo hi).toNat < n →
      run lo hi (f+1) = if (midpoint lo hi).toNat < cut.toNat
        then run (midpoint lo hi + 1) hi f else run lo (midpoint lo hi) f)
    (steps : Nat) (lo hi : UInt32) (left : lo.toNat ≤ cut.toNat) (right : cut.toNat ≤ hi.toNat)
    (inside : hi.toNat ≤ n) (width : hi.toNat - lo.toNat < 2^steps) :
    run lo hi (steps + 1) = some (cut, cut) := by
  induction steps generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at width
    have el : lo = cut := UInt32.toNat_inj.mp (by omega)
    have er : hi = cut := UInt32.toNat_inj.mp (by omega)
    subst lo; subst hi
    exact stop cut 0
  | succ steps ih =>
    by_cases h : lo < hi
    · have hlt := UInt32.lt_iff_toNat_lt.mp h
      have hm := mid_nat lo hi (UInt32.le_iff_toNat_le.mpr (by omega))
      change (midpoint lo hi).toNat = _ at hm
      have hmhi : (midpoint lo hi).toNat < hi.toNat := by omega
      have hs := toNat_succ (midpoint lo hi) (by have := hi.toNat_lt; omega)
      rw [Nat.pow_succ] at width
      rw [step lo hi _ h (by omega)]
      split
      · exact ih _ hi (by omega) right inside (by omega)
      · exact ih lo _ left (by omega) (by omega) (by omega)
    · rw [UInt32.lt_iff_toNat_lt] at h
      have el : lo = cut := UInt32.toNat_inj.mp (by omega)
      have er : hi = cut := UInt32.toNat_inj.mp (by omega)
      subst lo; subst hi
      exact stop cut _

private theorem bound_loop_spec (xs : Array UInt32) (key : UInt16) (upper : Bool) (cut : UInt32)
    (partition : ∀ i, i < xs.size → ((xs.getD i 0).toNat < threshold key upper ↔ i < cut.toNat))
    (steps : Nat) (lo hi : UInt32) (left : lo.toNat ≤ cut.toNat) (right : cut.toNat ≤ hi.toNat)
    (inside : hi.toNat ≤ xs.size) (width : hi.toNat - lo.toNat < 2^steps) :
    boundLoop xs key upper lo hi (steps + 1) = some (cut, cut) := by
  apply bisect_to xs.size cut (boundLoop xs key upper) _ _ steps lo hi left right inside width
  · intro i f
    simp [oak_apply__0spec_usort_ubound_ufrom_uu32_uu16__compare__sort_ucompare_ukey.loop1]
  · intro lo hi f h hm
    rw [probe xs key upper lo hi h]
    simp only [midpoint] at hm ⊢
    simp only [partition _ hm]

/-- A Boolean table represents the outcome of an arbitrary pure index
predicate. For every false prefix and true suffix, the extracted search
returns their boundary using at most 32 probes and a final loop check. -/
theorem first_true_spec (flags : Array Bool) (cut : UInt32)
    (fits : flags.size < 2^32) (bound : cut.toNat ≤ flags.size)
    (partition : ∀ i, i < flags.size → flags.getD i false = decide (cut.toNat ≤ i)) :
    sort_first_true_flags flags 33 = some cut := by
  have n := ofNat_exact flags.size fits
  have loop := bisect_to flags.size cut (oak_name__0clos_u0_usort_ufirst_utrue.loop1 flags)
    (by intro i f; simp [oak_name__0clos_u0_usort_ufirst_utrue.loop1])
    (by
      intro lo hi f h hm
      rw [oak_name__0clos_u0_usort_ufirst_utrue.loop1]
      simp only [h, decide_true, ↓reduceIte, oak_name__0clos_ulit_u0, pure_bind]
      simp only [midpoint] at hm ⊢
      rw [partition _ hm]
      by_cases before : (lo + (hi - lo) / 2).toNat < cut.toNat
      · simp only [before, Nat.not_le.mpr before, decide_false, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [before, Nat.le_of_not_gt before, decide_true, ↓reduceIte]
        rfl)
    32 0 flags.size.toUInt32 (by simp) (by omega) (by omega) (by omega)
  simp [sort_first_true_flags, oak_name__0clos_u0_usort_ufirst_utrue, loop]

/-- Linear reference index of the first element greater than or equal to the key. -/
def firstGE (xs : Array UInt32) (key : UInt16) : Nat :=
  xs.findIdx (fun x => decide (key.toUInt32 ≤ x))

/-- Linear reference index immediately after all equal elements. -/
def firstGT (xs : Array UInt32) (key : UInt16) : Nat :=
  xs.findIdx (fun x => decide (key.toUInt32 < x))

private def cutIndex (xs : Array UInt32) (key : UInt16) (upper : Bool) : Nat :=
  xs.findIdx (fun x => decide (threshold key upper ≤ x.toNat))

private theorem cut_lower (xs : Array UInt32) (key : UInt16) :
    cutIndex xs key false = firstGE xs key := by
  simp [cutIndex, firstGE, threshold, UInt32.le_iff_toNat_le]

private theorem cut_upper (xs : Array UInt32) (key : UInt16) :
    cutIndex xs key true = firstGT xs key := by
  simp [cutIndex, firstGT, threshold, UInt32.lt_iff_toNat_lt, Nat.succ_le_iff]

private theorem cut_partition (xs : Array UInt32) (key : UInt16) (upper : Bool)
    (sorted : SortedPrefix xs xs.size) (i : Nat) (hi : i < xs.size) :
    (xs.getD i 0).toNat < threshold key upper ↔ i < cutIndex xs key upper := by
  let k := cutIndex xs key upper
  constructor
  · intro before
    apply Nat.lt_of_not_ge
    intro hki
    have hk : k < xs.size := by omega
    have found := @Array.findIdx_getElem UInt32 (fun (x : UInt32) => decide (threshold key upper ≤ x.toNat)) xs hk
    have ge : threshold key upper ≤ (xs.getD k 0).toNat := by
      rw [getD_eq_getElem xs k hk]
      exact of_decide_eq_true found
    rcases Nat.eq_or_lt_of_le hki with eq | lt
    · change k = i at eq
      rw [eq] at ge
      omega
    · have := sorted k i lt hi
      omega
  · intro before
    have less := Array.not_of_lt_findIdx before
    rw [getD_eq_getElem xs i hi]
    exact Nat.lt_of_not_ge (of_decide_eq_false less)

private theorem firstGE_partition (xs : Array UInt32) (key : UInt16)
    (sorted : SortedPrefix xs xs.size) (i : Nat) (hi : i < xs.size) :
    xs.getD i 0 < key.toUInt32 ↔ i < firstGE xs key := by
  simpa [threshold, cut_lower, UInt32.lt_iff_toNat_lt] using cut_partition xs key false sorted i hi

private theorem bound_from_spec (xs : Array UInt32) (key : UInt16) (upper : Bool) (start : UInt32)
    (fits : xs.size < 2^32) (sorted : SortedPrefix xs xs.size)
    (before : start.toNat ≤ cutIndex xs key upper) :
    boundFrom xs key start upper 33 = some (cutIndex xs key upper).toUInt32 := by
  let k := cutIndex xs key upper
  have hk : k ≤ xs.size := Array.findIdx_le_size
  have kn := ofNat_exact k (by omega)
  have sn := ofNat_exact xs.size fits
  have loop := bound_loop_spec xs key upper k.toUInt32
    (fun i hi => by rw [kn]; exact cut_partition xs key upper sorted i hi)
    32 start xs.size.toUInt32 (by rw [kn]; exact before) (by omega) (by omega) (by omega)
  unfold oak_apply__0spec_usort_ubound_ufrom_uu32_uu16__compare__sort_ucompare_ukey
  dsimp only
  rw [loop]
  rfl

/-- The insertion position agrees with linear search, including past the end. -/
theorem sort_lower_bound_by_spec (xs : Array UInt32) (key : UInt16)
    (fits : xs.size < 2^32) (sorted : SortedPrefix xs xs.size) :
    sort_u32_lower_bound_by xs key 33 = some (firstGE xs key).toUInt32 := by
  simp [sort_u32_lower_bound_by, oak_apply__0spec_usort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey, bound_from_spec xs key false 0 fits sorted (by simp), cut_lower]

/-- The upper insertion position is the first strictly greater element. -/
theorem sort_upper_bound_by_spec (xs : Array UInt32) (key : UInt16)
    (fits : xs.size < 2^32) (sorted : SortedPrefix xs xs.size) :
    sort_u32_upper_bound_by xs key 33 = some (firstGT xs key).toUInt32 := by
  simp [sort_u32_upper_bound_by, oak_apply__0spec_usort_uupper_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey, bound_from_spec xs key true 0 fits sorted (by simp), cut_upper]

/-- A hit is the first equal record. The end sentinel and a greater record
both produce None. -/
theorem sort_search_by_spec (xs : Array UInt32) (key : UInt16)
    (fits : xs.size < 2^32) (sorted : SortedPrefix xs xs.size) :
    sort_u32_search_by xs key 33 = some
      (if firstGE xs key < xs.size ∧ xs.getD (firstGE xs key) 0 = key.toUInt32
       then Option_u32.Some (firstGE xs key).toUInt32 else Option_u32.None) := by
  have hk : firstGE xs key ≤ xs.size := Array.findIdx_le_size
  have kn := ofNat_exact (firstGE xs key) (by omega)
  have sn := ofNat_exact xs.size fits
  have bound : boundBy xs key 33 = some (firstGE xs key).toUInt32 := by
    simpa [sort_u32_lower_bound_by] using sort_lower_bound_by_spec xs key fits sorted
  unfold sort_u32_search_by oak_apply__0spec_usort_usearch_uby_uu32_uu16__compare__sort_ucompare_ukey
  rw [bound]
  by_cases inside : firstGE xs key < xs.size
  · have guard := UInt32.lt_iff_toNat_lt.mpr (show (firstGE xs key).toUInt32.toNat < xs.size.toUInt32.toNat by omega)
    have ge := firstGE_partition xs key sorted (firstGE xs key) inside
    have after : ¬xs.getD (firstGE xs key) 0 < key.toUInt32 := fun h => Nat.lt_irrefl _ (ge.mp h)
    rw [getD_eq_getElem xs _ inside] at after ⊢
    by_cases eq : xs[firstGE xs key] = key.toUInt32 <;>
      simp [guard, inside, kn, sort_compare_key, after, eq] <;> rfl
  · have guard : ¬(firstGE xs key).toUInt32 < xs.size.toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt, kn, sn]; exact inside
    simp [guard, inside]

private theorem firstGT_partition (xs : Array UInt32) (key : UInt16)
    (sorted : SortedPrefix xs xs.size) (i : Nat) (hi : i < xs.size) :
    xs.getD i 0 ≤ key.toUInt32 ↔ i < firstGT xs key := by
  simpa [threshold, cut_upper, UInt32.le_iff_toNat_le, Nat.lt_succ_iff] using
    cut_partition xs key true sorted i hi

/-- An in-bounds index belongs to the half-open interval exactly when its key matches. -/
theorem equal_range_membership (xs : Array UInt32) (key : UInt16)
    (sorted : SortedPrefix xs xs.size) (i : Nat) (hi : i < xs.size) :
    xs.getD i 0 = key.toUInt32 ↔ firstGE xs key ≤ i ∧ i < firstGT xs key := by
  have lower := firstGE_partition xs key sorted i hi
  have upper := firstGT_partition xs key sorted i hi
  rw [UInt32.lt_iff_toNat_lt] at lower
  rw [UInt32.le_iff_toNat_le] at upper
  rw [← UInt32.toNat_inj]
  omega

private theorem range_ordered (xs : Array UInt32) (key : UInt16) (sorted : SortedPrefix xs xs.size) :
    firstGE xs key ≤ firstGT xs key := by
  apply Nat.le_of_not_gt
  intro reversed
  have inside : firstGT xs key < xs.size := Nat.lt_of_lt_of_le reversed Array.findIdx_le_size
  have less := (firstGE_partition xs key sorted _ inside).mpr reversed
  have contradiction := (firstGT_partition xs key sorted _ inside).mp (UInt32.le_iff_toNat_le.mpr
    (Nat.le_of_lt (UInt32.lt_iff_toNat_lt.mp less)))
  exact Nat.lt_irrefl _ contradiction

private theorem compare_equal (x : UInt32) (key : UInt16) (fuel : Nat) :
    (do let order ← sort_compare_key x key fuel
        pure (order == Ordering.Equal)) = some (decide (x = key.toUInt32)) := by
  by_cases h : x = key.toUInt32
  · subst x; simp [sort_compare_key]; rfl
  · by_cases lt : x < key.toUInt32 <;> simp [sort_compare_key, h, lt] <;> rfl

local notation "scanLoop" => oak_apply__0spec_usort_uequal_urange_uby_uu32_uu16__compare__sort_ucompare_ukey.loop1

-- After lower_bound, scanning to the local limit stops at min(limit, upper_bound).
private theorem scan_spec (xs : Array UInt32) (key : UInt16) (sorted : SortedPrefix xs xs.size)
    (limit stop : UInt32) (inside : limit.toNat ≤ xs.size)
    (target : stop.toNat = min limit.toNat (firstGT xs key))
    (fuel : Nat) (i : UInt32) (left : firstGE xs key ≤ i.toNat) (right : i.toNat ≤ stop.toNat)
    (budget : stop.toNat - i.toNat < fuel) : scanLoop xs key i limit fuel = some stop := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [oak_apply__0spec_usort_uequal_urange_uby_uu32_uu16__compare__sort_ucompare_ukey.loop1]
    by_cases inWindow : i < limit
    · have pos := UInt32.lt_iff_toNat_lt.mp inWindow
      have member := equal_range_membership xs key sorted i.toNat (by omega)
      simp only [inWindow, decide_true, ↓reduceIte, compare_equal]
      by_cases member' : xs.getD i.toNat 0 = key.toUInt32
      · have := (member.mp member').2
        have step := toNat_succ i (by have := limit.toNat_lt; omega)
        simp only [member', decide_true]
        exact ih (i+1) (by omega) (by omega) (by omega)
      · have := mt member.mpr member'
        have eq : i = stop := UInt32.toNat_inj.mp (by omega)
        simp only [member', decide_false]
        subst i
        rfl
    · have := mt UInt32.lt_iff_toNat_lt.mpr inWindow
      have eq : i = stop := UInt32.toNat_inj.mp (by omega)
      simp only [inWindow, decide_false, Bool.false_eq_true, ↓reduceIte]
      subst i
      rfl

/-- The extracted range agrees at both endpoints with independent linear searches,
including for misses, singletons and runs that extend beyond the short scan. -/
theorem sort_equal_range_by_spec (xs : Array UInt32) (key : UInt16)
    (fits : xs.size < 2^32) (sorted : SortedPrefix xs xs.size) :
    sort_u32_equal_range_by xs key 33 =
      some ⟨(firstGE xs key).toUInt32, (firstGT xs key).toUInt32⟩ := by
  let a := firstGE xs key
  let b := firstGT xs key
  have ab : a ≤ b := range_ordered xs key sorted
  have bn : b ≤ xs.size := Array.findIdx_le_size
  have an := ofNat_exact a (by omega)
  have sn := ofNat_exact xs.size fits
  let limit := if decide (xs.size.toUInt32 - a.toUInt32 ≤ 8) then xs.size.toUInt32 else a.toUInt32 + 8
  have ln : limit.toNat = min xs.size (a + 8) := by
    have diff := UInt32.toNat_sub_of_le xs.size.toUInt32 a.toUInt32 (UInt32.le_iff_toNat_le.mpr (by omega))
    dsimp only [limit]
    split
    · rename_i h
      have le := UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)
      change _ ≤ 8 at le
      omega
    · rename_i h
      have gt := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp (fun le => h (decide_eq_true le)))
      change 8 < _ at gt
      rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 by rfl, Nat.mod_eq_of_lt (by omega)]
      omega
  let stop := (min limit.toNat b).toUInt32
  have st : stop.toNat = min limit.toNat b := ofNat_exact _ (by omega)
  have lower : boundBy xs key 33 = some a.toUInt32 := by
    simpa [sort_u32_lower_bound_by] using sort_lower_bound_by_spec xs key fits sorted
  have scan := scan_spec xs key sorted limit stop (by omega) st 33 a.toUInt32
    (by rw [an]; exact Nat.le_refl _) (by omega) (by omega)
  unfold sort_u32_equal_range_by oak_apply__0spec_usort_uequal_urange_uby_uu32_uu16__compare__sort_ucompare_ukey
  dsimp only [limit] at scan
  simp only [lower, Bind.bind, Option.bind, scan]
  by_cases more : stop = limit ∧ stop < xs.size.toUInt32
  · have finish := bound_from_spec xs key true stop fits sorted (by rw [cut_upper]; change _ ≤ b; omega)
    rw [cut_upper] at finish
    have guard : ((stop == limit) && decide (stop < xs.size.toUInt32)) = true := by
      simp [more.1, more.1 ▸ more.2]
    dsimp only [limit] at guard
    simp only [guard, ↓reduceIte, finish]
    rfl
  · have hit : stop.toNat = b := by
      apply Classical.byContradiction
      intro ne
      have eq : stop = limit := UInt32.toNat_inj.mp (by omega)
      exact more ⟨eq, UInt32.lt_iff_toNat_lt.mpr (by omega)⟩
    have same : stop = b.toUInt32 := UInt32.toNat_inj.mp (by rw [hit, ofNat_exact b (by omega)])
    have guard : ((stop == limit) && decide (stop < xs.size.toUInt32)) = false := by
      simpa [Bool.and_eq_false_iff] using more
    dsimp only [limit] at guard
    simp only [guard, Bool.false_eq_true, ↓reduceIte]
    rw [same]
    rfl

end Oak.Stdlib.SortU32
