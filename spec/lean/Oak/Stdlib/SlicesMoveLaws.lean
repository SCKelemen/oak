import Oak.Stdlib.SlicesU32Extracted
import Oak.Stdlib.BytesLaws

namespace Oak.Stdlib.SlicesU32

/-- Copy positions [lo, hi) of the requested move from the original array.
Both the source reads and the endpoints are independent of the loop order. -/
def moveImage (a : Array UInt32) (d s lo hi : Nat) : Array UInt32 :=
  Array.ofFn fun j : Fin a.size =>
    if d + lo ≤ j.val ∧ j.val < d + hi then a.getD (s + (j.val - d)) 0 else a[j]

private theorem image_empty (a : Array UInt32) (d s k : Nat) : moveImage a d s k k = a := by
  apply Array.ext (by simp [moveImage])
  intro i _ _
  simp [moveImage, show ¬(d+k ≤ i ∧ i < d+k) by omega]

private theorem image_self (a : Array UInt32) (d n : Nat) : moveImage a d d 0 n = a := by
  apply Array.ext (by simp [moveImage])
  intro i _ hi
  simp only [moveImage, Array.getElem_ofFn, Nat.add_zero]
  split
  · have h : d + (i - d) = i := by omega
    simp [h, Array.getD_eq_getD_getElem?, hi]
  · rfl

private theorem write_step (a : Array UInt32) (d s lo hi lo' hi' i : Nat)
    (srcBound : s+i < a.size) (unread : ¬(d+lo ≤ s+i ∧ s+i < d+hi))
    (extend : ∀ j, (d+lo' ≤ j ∧ j < d+hi') ↔ j = d+i ∨ (d+lo ≤ j ∧ j < d+hi)) :
    (moveImage a d s lo hi).setIfInBounds (d+i) ((moveImage a d s lo hi).getD (s+i) 0) =
      moveImage a d s lo' hi' := by
  have read : (moveImage a d s lo hi).getD (s+i) 0 = a.getD (s+i) 0 := by
    simp [moveImage, Array.getD_eq_getD_getElem?, srcBound, unread]
  rw [read]
  apply Array.ext (by simp [moveImage])
  intro j hj _
  by_cases atWrite : j = d+i
  · subst j
    have inNew := (extend (d+i)).mpr (.inl rfl)
    simp [moveImage, inNew]
  · have ne := Ne.symm atWrite
    have keep := (extend j).trans (or_iff_right atWrite)
    rw [Array.getElem_setIfInBounds_ne (by simpa using hj) ne]
    simp [moveImage, keep]

private theorem nat_add (a b : UInt32) (bounded : a.toNat + b.toNat < 2^32) :
    (a+b).toNat = a.toNat+b.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt bounded

private theorem forward (a : Array UInt32) (dst src count : UInt32)
    (fits : a.size < 2^32) (db : dst.toNat + count.toNat ≤ a.size)
    (sb : src.toNat + count.toNat ≤ a.size) (dir : dst < src)
    (fuel : Nat) (i : UInt32) (bound : i ≤ count) (enough : count.toNat-i.toNat < fuel) :
    move_elements_u32.loop1 (moveImage a dst.toNat src.toNat 0 i.toNat) dst src count i fuel =
    some (moveImage a dst.toNat src.toNat 0 count.toNat, count) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [move_elements_u32.loop1]
    by_cases eq : i = count
    · simp [eq]
    · have lt := UInt32.lt_of_le_of_ne bound eq
      have ilt := UInt32.lt_iff_toNat_lt.mp lt
      have next : (i+1).toNat = i.toNat+1 := nat_add i 1 (by change i.toNat+1 < 2^32; omega)
      have order := UInt32.lt_iff_toNat_lt.mp dir
      have write := write_step a dst.toNat src.toNat 0 i.toNat 0 (i.toNat+1) i.toNat
        (by omega) (by omega) (by intro j; omega)
      simp only [lt, decide_true, ↓reduceIte, nat_add dst i (by omega), nat_add src i (by omega), write]
      rw [← next]
      exact ih (i+1) (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)

private theorem backward (a : Array UInt32) (dst src count : UInt32)
    (fits : a.size < 2^32) (db : dst.toNat + count.toNat ≤ a.size)
    (_sb : src.toNat + count.toNat ≤ a.size) (dir : src < dst)
    (fuel : Nat) (i : UInt32) (bound : i ≤ count) (enough : i.toNat < fuel) :
    move_elements_u32.loop2 (moveImage a dst.toNat src.toNat i.toNat count.toNat) dst src i fuel =
    some (moveImage a dst.toNat src.toNat 0 count.toNat, 0) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [move_elements_u32.loop2]
    by_cases z : i = 0
    · simp [z]
    · have pos : 0 < i.toNat := Nat.pos_of_ne_zero (fun hz => z (UInt32.toNat_inj.mp hz))
      have gt : (0 : UInt32) < i := UInt32.lt_iff_toNat_lt.mpr pos
      have prev : (i-1).toNat = i.toNat-1 := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr pos)
      have order := UInt32.lt_iff_toNat_lt.mp dir
      have le := UInt32.le_iff_toNat_le.mp bound
      have write := write_step a dst.toNat src.toNat i.toNat count.toNat (i.toNat-1) count.toNat (i.toNat-1)
        (by omega) (by omega) (by intro j; omega)
      simp only [gt, decide_true, ↓reduceIte, nat_add dst (i-1) (by omega), nat_add src (i-1) (by omega), prev, write]
      rw [← prev]
      exact ih (i-1) (UInt32.le_iff_toNat_le.mpr (by omega)) (by omega)

private theorem range_decide (a : Array UInt32) (pos n : UInt32) (fuel : Nat) (fits : a.size < 2^32) :
    index_range_fits a.size.toUInt32 pos n fuel = some (decide (pos.toNat+n.toNat ≤ a.size)) := by
  have spec := Bytes.index_range_fits_success_iff a.size.toUInt32 pos n fuel
  rw [Bytes.toUInt32_toNat_of_lt _ fits] at spec
  obtain ⟨b, run⟩ := Bytes.index_range_fits_total a.size.toUInt32 pos n fuel
  change index_range_fits a.size.toUInt32 pos n fuel = some b at run
  by_cases h : pos.toNat + n.toNat ≤ a.size
  · simp only [h, decide_true]
    exact spec.mpr h
  · cases b with
    | false => simpa [h] using run
    | true => exact (h (spec.mp run)).elim

/-- Every valid move copies from the original source, including either order
of overlap. Every invalid move returns the original span, at any fuel. -/
theorem move_within_spec (a : Array UInt32) (dst src count : UInt32) (fuel : Nat)
    (fits : a.size < 2^32)
    (enough : dst.toNat + count.toNat ≤ a.size → src.toNat + count.toNat ≤ a.size →
      dst ≠ src → count ≠ 0 → count.toNat < fuel) :
    move_within_u32 a dst src count fuel = some
      (if dst.toNat + count.toNat ≤ a.size ∧ src.toNat + count.toNat ≤ a.size then
        (.Ok count, moveImage a dst.toNat src.toNat 0 count.toNat)
       else (.Err .OutOfBounds, a)) := by
  have d := range_decide a dst count fuel fits
  have s := range_decide a src count fuel fits
  by_cases db : dst.toNat + count.toNat ≤ a.size
  · by_cases sb : src.toNat + count.toNat ≤ a.size
    · by_cases self : dst = src
      · subst dst
        simp [move_within_u32, s, sb, image_self]
      · by_cases empty : count = 0
        · subst count
          simp_all [move_within_u32, image_empty]
        · have hf := enough db sb self empty
          by_cases dir : dst < src
          · have run := forward a dst src count fits db sb dir fuel 0 UInt32.zero_le (by simpa using hf)
            simp [image_empty] at run
            simp [move_within_u32, move_elements_u32, d, s, db, sb, self, empty, dir, run]
          · have rev : src < dst := UInt32.lt_iff_toNat_lt.mpr (by
              have ne : dst.toNat ≠ src.toNat := fun h => self (UInt32.toNat_inj.mp h)
              rw [UInt32.lt_iff_toNat_lt] at dir
              omega)
            have run := backward a dst src count fits db sb rev fuel count (UInt32.le_refl _) hf
            rw [image_empty] at run
            simp [move_within_u32, move_elements_u32, d, s, db, sb, self, empty, dir, run]
    · simp [move_within_u32, d, s, db, sb]
  · simp [move_within_u32, d, s, db]

end Oak.Stdlib.SlicesU32
