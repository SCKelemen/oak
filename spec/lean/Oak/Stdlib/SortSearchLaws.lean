import Oak.Stdlib.SortLaws

/-! Binary search of a sorted u32 view by a u16 key. The specification uses
Lean's linear `Array.findIdx`. Each probe halves the remaining interval, so
32 probes and an exit check suffice even at Oak's largest view length. -/

namespace Oak.Stdlib.SortU32

local notation "boundLoop" => oak_apply__sort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey.loop1
local notation "boundBy" => oak_apply__sort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey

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

private theorem probe (xs : Array UInt32) (key : UInt16) (lo hi : UInt32)
    (h : lo < hi) (fuel : Nat) :
    let mid := lo + (hi - lo) / 2
    boundLoop xs key lo hi (fuel + 1) =
      if xs.getD mid.toNat 0 < key.toUInt32 then boundLoop xs key (mid+1) hi fuel
      else boundLoop xs key lo mid fuel := by
  dsimp only
  rw [oak_apply__sort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey.loop1]
  by_cases before : xs.getD (lo + (hi-lo)/2).toNat 0 < key.toUInt32
  · simp only [h, sort_compare_key, before, decide_true, ↓reduceIte]
    rfl
  · by_cases eq : xs.getD (lo + (hi-lo)/2).toNat 0 = key.toUInt32 <;>
      simp only [h, sort_compare_key, before, eq, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq, beq_self_eq_true, UInt32.lt_irrefl] <;> rfl

private theorem bound_loop_spec (xs : Array UInt32) (key : UInt16) (cut : UInt32)
    (partition : ∀ i, i < xs.size → (xs.getD i 0 < key.toUInt32 ↔ i < cut.toNat))
    (steps : Nat) (lo hi : UInt32) (left : lo.toNat ≤ cut.toNat) (right : cut.toNat ≤ hi.toNat)
    (inside : hi.toNat ≤ xs.size) (width : hi.toNat - lo.toNat < 2^steps) :
    boundLoop xs key lo hi (steps + 1) = some (cut, cut) := by
  induction steps generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at width
    have el : lo = cut := UInt32.toNat_inj.mp (by omega)
    have er : hi = cut := UInt32.toNat_inj.mp (by omega)
    subst lo; subst hi
    simp [oak_apply__sort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey.loop1]
  | succ steps ih =>
    by_cases h : lo < hi
    · let mid := lo + (hi - lo) / 2
      have hlt := UInt32.lt_iff_toNat_lt.mp h
      have hm : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 :=
        mid_nat lo hi (UInt32.le_iff_toNat_le.mpr (by omega))
      have hmhi : mid.toNat < hi.toNat := by omega
      have hp := partition mid.toNat (by omega)
      have hs := toNat_succ mid (by have := hi.toNat_lt; omega)
      rw [Nat.pow_succ] at width
      rw [probe xs key lo hi h]
      change (if xs.getD mid.toNat 0 < key.toUInt32 then _ else _) = _
      split
      · rename_i before
        have := hp.mp before
        exact ih (mid+1) hi (by omega) right inside (by omega)
      · rename_i after
        have := mt hp.mpr after
        exact ih lo mid left (by omega) (by omega) (by omega)
    · rw [UInt32.lt_iff_toNat_lt] at h
      have el : lo = cut := UInt32.toNat_inj.mp (by omega)
      have er : hi = cut := UInt32.toNat_inj.mp (by omega)
      subst lo; subst hi
      simp [oak_apply__sort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey.loop1]

/-- Linear reference index of the first element greater than or equal to the key. -/
def firstGE (xs : Array UInt32) (key : UInt16) : Nat :=
  xs.findIdx (fun x => decide (key.toUInt32 ≤ x))

private theorem firstGE_partition (xs : Array UInt32) (key : UInt16)
    (sorted : SortedPrefix xs xs.size) (i : Nat) (hi : i < xs.size) :
    xs.getD i 0 < key.toUInt32 ↔ i < firstGE xs key := by
  let k := firstGE xs key
  constructor
  · intro before
    apply Nat.lt_of_not_ge
    intro hki
    have hk : k < xs.size := by omega
    have found := @Array.findIdx_getElem _ (fun x => decide (key.toUInt32 ≤ x)) xs hk
    have ge : key.toUInt32 ≤ xs.getD k 0 := by
      rw [getD_eq_getElem xs k hk]
      exact of_decide_eq_true found
    have le : (xs.getD k 0).toNat ≤ (xs.getD i 0).toNat := by
      rcases Nat.eq_or_lt_of_le hki with eq | lt
      · change firstGE xs key = i at eq
        simp [k, eq]
      · exact sorted k i lt hi
    have := UInt32.lt_iff_toNat_lt.mp before
    have := UInt32.le_iff_toNat_le.mp ge
    omega
  · intro before
    have less := Array.not_of_lt_findIdx before
    rw [getD_eq_getElem xs i hi]
    exact UInt32.not_le.mp (of_decide_eq_false less)

/-- The insertion position agrees with linear search, including past the end. -/
theorem sort_lower_bound_by_spec (xs : Array UInt32) (key : UInt16)
    (fits : xs.size < 2^32) (sorted : SortedPrefix xs xs.size) :
    sort_u32_lower_bound_by xs key 33 = some (firstGE xs key).toUInt32 := by
  let k := firstGE xs key
  have hk : k ≤ xs.size := Array.findIdx_le_size
  have kn := ofNat_exact k (by omega)
  have sn := ofNat_exact xs.size fits
  have loop := bound_loop_spec xs key k.toUInt32
    (fun i hi => by rw [kn]; exact firstGE_partition xs key sorted i hi)
    32 0 xs.size.toUInt32 (by simp) (by omega)
    (by omega) (by simpa [sn] using fits)
  unfold sort_u32_lower_bound_by oak_apply__sort_ulower_ubound_uby_uu32_uu16__compare__sort_ucompare_ukey
  dsimp only
  rw [loop]
  rfl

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
  unfold sort_u32_search_by oak_apply__sort_usearch_uby_uu32_uu16__compare__sort_ucompare_ukey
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

end Oak.Stdlib.SortU32
