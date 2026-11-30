import Oak.Stdlib.SlicesLaws

namespace Oak.Stdlib.SlicesU32

private theorem fill_from (dst : Array UInt32) (value i : UInt32) (fuel : Nat)
    (fits : dst.size < 2^32) (cursor : i.toNat ≤ dst.size)
    (written : ∀ j (h : j < dst.size), j < i.toNat → dst[j] = value)
    (enough : dst.size - i.toNat < fuel) :
    fill_u32.loop1 dst value i fuel = some (Array.replicate dst.size value, dst.size.toUInt32) := by
  induction fuel generalizing dst i with
  | zero => omega
  | succ fuel ih =>
    rw [fill_u32.loop1]
    have size := Bytes.toUInt32_toNat_of_lt _ fits
    by_cases done_ : i = dst.size.toUInt32
    · have filled : dst = Array.replicate dst.size value := by
        apply Array.ext (by simp)
        intro j hj _
        simpa using written j hj (by simpa [done_, size] using hj)
      simp only [done_, UInt32.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun a => some (a, dst.size.toUInt32)) filled
    · have lt : i < dst.size.toUInt32 :=
        UInt32.lt_of_le_of_ne (UInt32.le_iff_toNat_le.mpr (by omega)) done_
      have room : i.toNat < dst.size := by simpa only [size] using UInt32.lt_iff_toNat_lt.mp lt
      have next : (i+1).toNat = i.toNat+1 := by
        rw [UInt32.toNat_add]
        change (i.toNat + 1) % 2^32 = i.toNat + 1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [lt, decide_true, ↓reduceIte]
      have run := ih (dst.setIfInBounds i.toNat value) (i+1)
        (by simpa using fits)
        (by rw [Array.size_setIfInBounds, next]; omega)
        (by
          intro j hj before
          by_cases eq : i.toNat = j
          · subst j; simp
          · rw [Array.getElem_setIfInBounds_ne (by simpa using hj) eq]
            exact written _ (by simpa using hj) (by omega))
        (by rw [Array.size_setIfInBounds, next]; omega)
      simpa using run

/-- Every element of the supplied span takes the value. -/
theorem fill_spec (dst : Array UInt32) (value : UInt32) (fuel : Nat)
    (fits : dst.size < 2^32) (enough : dst.size < fuel) :
    fill_u32 dst value fuel = some ((), Array.replicate dst.size value) := by
  have run := fill_from dst value 0 fuel fits (by simp) (by simp) (by simpa using enough)
  simp [fill_u32, run]

/-- Success retains the original prefix and suffix around exactly count
copies of the value. Rejection returns the input span for any fuel. -/
theorem fill_at_spec (dst : Array UInt32) (off count value : UInt32) (fuel : Nat)
    (fits : dst.size < 2^32)
    (enough : off.toNat + count.toNat ≤ dst.size → count.toNat < fuel) :
    fill_at_u32 dst off count value fuel = some
      (if off.toNat + count.toNat ≤ dst.size then
        (.Ok count, dst.extract 0 off.toNat ++ Array.replicate count.toNat value ++
          dst.extract (off.toNat + count.toNat) dst.size)
       else (.Err .OutOfBounds, dst)) := by
  have range := range_decide dst off count fuel fits
  by_cases ok : off.toNat + count.toNat ≤ dst.size
  · have width : (dst.extract off.toNat (off.toNat + count.toNat)).size = count.toNat := by
      rw [Array.size_extract]; omega
    have run := fill_spec (dst.extract off.toNat (off.toNat + count.toNat)) value fuel
      (by omega) (by rw [width]; exact enough ok)
    rw [width] at run
    simp [fill_at_u32, range, ok, run]
  · simp [fill_at_u32, range, ok]

end Oak.Stdlib.SlicesU32
