import Oak.Stdlib.SlicesLaws

namespace Oak.Stdlib.SlicesU32

/-- The destination after copying n source elements starting at off. -/
def copyImage (dst src : Array UInt32) (off n : Nat) : Array UInt32 :=
  Array.ofFn fun j : Fin dst.size =>
    if off ≤ j.val ∧ j.val < off+n then src.getD (j.val-off) 0 else dst[j]

private theorem empty_image (dst src : Array UInt32) (off : Nat) :
    copyImage dst src off 0 = dst := by
  apply Array.ext (by simp [copyImage])
  intro i _ _
  simp [copyImage, show ¬(off ≤ i ∧ i < off) by omega]

private theorem write_next (dst src : Array UInt32) (off i : Nat) :
    (copyImage dst src off i).setIfInBounds (off+i) (src.getD i 0) =
    copyImage dst src off (i+1) := by
  apply Array.ext (by simp [copyImage])
  intro j hj _
  by_cases eq : off+i = j
  · subst j
    simp [copyImage, show off+i < off+(i+1) by omega]
  · rw [Array.getElem_setIfInBounds_ne (by simpa using hj) eq]
    have keep : (off ≤ j ∧ j < off+(i+1)) ↔ (off ≤ j ∧ j < off+i) := by omega
    simp [copyImage, keep]

private theorem advance (i : UInt32) (bound : i.toNat+1 < 2^32) :
    (i+1).toNat = i.toNat+1 := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt bound

private theorem finish (dst src : Array UInt32) (off n : Nat)
    (hd : dst.size < 2^32) (hs : src.size < 2^32) (sn : n ≤ src.size) (dn : off+n ≤ dst.size)
    (stop : n = src.size ∨ off+n = dst.size)
    (fuel : Nat) (r w : UInt32) (cursor : w.toNat = off+r.toNat) (le : r.toNat ≤ n)
    (enough : n-r.toNat < fuel) :
    copy_available_u32.loop1 (copyImage dst src off r.toNat) src r w fuel =
    some (copyImage dst src off n, n.toUInt32, (off+n).toUInt32) := by
  induction fuel generalizing r w with
  | zero => omega
  | succ f ih =>
    rw [copy_available_u32.loop1]
    have size : (copyImage dst src off r.toNat).size = dst.size := by simp [copyImage]
    have dw := Bytes.toUInt32_toNat_of_lt _ hd
    have sw := Bytes.toUInt32_toNat_of_lt _ hs
    by_cases end_ : r.toNat = n
    · have done_ : ¬(r < src.size.toUInt32 ∧ w < dst.size.toUInt32) := by
        simp only [UInt32.lt_iff_toNat_lt, dw, sw]
        omega
      have rlast : n.toUInt32 = r := by rw [← end_]; simp
      have wlast : (off+n).toUInt32 = w := by rw [← end_, ← cursor]; simp
      simp only [size, Bool.and_eq_true, decide_eq_true_eq, done_, if_false]
      rw [end_, rlast, wlast]
      rfl
    · have read : r < src.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have write : w < dst.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have rn := advance r (by omega)
      have wn := advance w (by omega)
      simp only [size, read, write, decide_true, Bool.and_self, ↓reduceIte, cursor, write_next]
      rw [← rn]
      exact ih (r+1) (w+1) (by omega) (by omega) (by omega)

private theorem available (dst src : Array UInt32) (off : UInt32) (n fuel : Nat)
    (hd : dst.size < 2^32) (hs : src.size < 2^32) (sn : n ≤ src.size) (dn : off.toNat+n ≤ dst.size)
    (stop : n = src.size ∨ off.toNat+n = dst.size) (enough : n < fuel) :
    copy_available_u32 dst off src fuel = some (n.toUInt32, copyImage dst src off.toNat n) := by
  have run := finish dst src off.toNat n hd hs sn dn stop fuel 0 off (by simp) (by simp) (by simpa using enough)
  simp [empty_image] at run
  simp [copy_available_u32, run]

/-- The partial copy writes the shorter length and preserves the destination tail. -/
theorem copy_prefix_spec (dst src : Array UInt32) (fuel : Nat)
    (hd : dst.size < 2^32) (hs : src.size < 2^32) (enough : min dst.size src.size < fuel) :
    copy_prefix_u32 dst src fuel = some ((min dst.size src.size).toUInt32,
      copyImage dst src 0 (min dst.size src.size)) := by
  have run := available dst src 0 (min dst.size src.size) fuel hd hs (Nat.min_le_right ..)
    (by simpa using Nat.min_le_left dst.size src.size)
    (by change _ = _ ∨ 0 + _ = _; omega) enough
  simp [copy_prefix_u32, run]

/-- The complete copy writes precisely the requested interval or returns
an error and the original destination. Failure requires no loop fuel. -/
theorem copy_at_spec (dst src : Array UInt32) (off : UInt32) (fuel : Nat)
    (hd : dst.size < 2^32) (hs : src.size < 2^32)
    (enough : off.toNat + src.size ≤ dst.size → src.size < fuel) :
    copy_at_u32 dst off src fuel = some
      (if off.toNat + src.size ≤ dst.size then
        (.Ok src.size.toUInt32, copyImage dst src off.toNat src.size)
       else (.Err .OutOfBounds, dst)) := by
  have range := range_decide dst off src.size.toUInt32 fuel hd
  rw [Bytes.toUInt32_toNat_of_lt _ hs] at range
  by_cases fits : off.toNat + src.size ≤ dst.size
  · have run := available dst src off src.size fuel hd hs (Nat.le_refl _) fits (.inl rfl) (enough fits)
    simp [copy_at_u32, range, fits, run]
  · simp [copy_at_u32, range, fits]

theorem copy_into_spec (dst src : Array UInt32) (fuel : Nat)
    (hd : dst.size < 2^32) (hs : src.size < 2^32) (enough : src.size ≤ dst.size → src.size < fuel) :
    copy_into_u32 dst src fuel = some
      (if src.size ≤ dst.size then (.Ok src.size.toUInt32, copyImage dst src 0 src.size)
       else (.Err .OutOfBounds, dst)) := by
  have run := copy_at_spec dst src 0 fuel hd hs (by simpa using enough)
  by_cases fits : src.size ≤ dst.size <;> simp [copy_into_u32, run, fits]

end Oak.Stdlib.SlicesU32
