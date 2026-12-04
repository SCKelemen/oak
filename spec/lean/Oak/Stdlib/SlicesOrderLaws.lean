import Oak.Stdlib.SlicesLaws
import Init.Data.Ord.Array
import Init.Data.Order.FactoriesExtra

namespace Oak.Stdlib.SlicesU32

/-- Translate Lean's standard three-way result into Oak's core Ordering. -/
def fromLeanOrder : _root_.Ordering → Ordering
  | .lt => .Less
  | .eq => .Equal
  | .gt => .Greater

private theorem word_order (x y : UInt32) (fuel : Nat) :
    length_order x y fuel = some (fromLeanOrder (compare x y)) := by
  by_cases lt : x < y
  · simp [length_order, lt, Std.compare_eq_lt.mpr lt, fromLeanOrder]
  · by_cases eq : x = y
    · subst y; simp [length_order, Std.ReflOrd.compare_self, fromLeanOrder]
    · have gt : y < x := UInt32.lt_of_le_of_ne (by simpa [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] using lt) (Ne.symm eq)
      simp [length_order, lt, eq, Std.compare_eq_gt.mpr gt, fromLeanOrder]

private theorem eq_test (r : Ordering) : (r == .Equal) = decide (r = .Equal) := by
  cases r <;> decide

attribute [local simp] eq_test

private abbrev byLoop := oak_apply__0spec_uorder_uby_uu32_uu32__compare__length_uorder.loop1

-- Read the answer from each loop's returned state, exactly as its public caller does.
private def atIndex (a b : Array UInt32) (i : UInt32) (fuel : Nat) : Option Ordering :=
  if i < a.size.toUInt32 ∧ i < b.size.toUInt32 then
    some (if a.getD i.toNat 0 < b.getD i.toNat 0 then .Less else .Greater)
  else length_order a.size.toUInt32 b.size.toUInt32 fuel

private def atResult (a b : Array UInt32) (r : UInt32 × Ordering) (fuel : Nat) : Option Ordering :=
  if r.2 == .Equal then length_order a.size.toUInt32 b.size.toUInt32 fuel else some r.2

private def tailOrder (a b : Array UInt32) (i : Nat) : _root_.Ordering :=
  compare (a.toList.drop i) (b.toList.drop i)

private theorem tail_step (a b : Array UInt32) (i : Nat) :
    tailOrder a b i = if ha : i < a.size then
      if hb : i < b.size then (compare a[i] b[i]).then (tailOrder a b (i+1)) else .gt
    else if i < b.size then .lt else .eq := by
  by_cases ha : i < a.size <;> by_cases hb : i < b.size
  all_goals simp only [tailOrder, ha, hb, ↓reduceDIte, ↓reduceIte]
  · rw [List.drop_eq_getElem_cons (l := a.toList) (by simpa using ha),
        List.drop_eq_getElem_cons (l := b.toList) (by simpa using hb), List.compare_cons_cons]
    rfl
  · rw [List.drop_eq_getElem_cons (l := a.toList) (by simpa using ha),
        List.drop_eq_nil_of_le (as := b.toList) (by simpa using Nat.le_of_not_lt hb), List.compare_cons_nil]
  · rw [List.drop_eq_nil_of_le (as := a.toList) (by simpa using Nat.le_of_not_lt ha),
        List.drop_eq_getElem_cons (l := b.toList) (by simpa using hb), List.compare_nil_cons]
  · rw [List.drop_eq_nil_of_le (as := a.toList) (by simpa using Nat.le_of_not_lt ha),
        List.drop_eq_nil_of_le (as := b.toList) (by simpa using Nat.le_of_not_lt hb)]; rfl

private theorem scans (a b : Array UInt32) (ha : a.size < 2^32) (hb : b.size < 2^32)
    (fuel : Nat) (i : UInt32) (ia : i.toNat ≤ a.size) (ib : i.toNat ≤ b.size)
    (hf : min a.size b.size - i.toNat < fuel) :
    let answer := some (fromLeanOrder (tailOrder a b i.toNat))
    ((matching_prefix_len_u32.loop1 a b b.size.toUInt32 i fuel).bind (fun j => atIndex a b j fuel) = answer) ∧
    ((byLoop a b i .Equal fuel).bind (fun r => atResult a b r fuel) = answer) := by
  dsimp only
  have aw := Bytes.toUInt32_toNat_of_lt _ ha
  have bw := Bytes.toUInt32_toNat_of_lt _ hb
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [matching_prefix_len_u32.loop1, byLoop, oak_apply__0spec_uorder_uby_uu32_uu32__compare__length_uorder.loop1,
      tail_step]
    by_cases la : i.toNat < a.size <;> by_cases lb : i.toNat < b.size
    · have ra : i < a.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have rb : i < b.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have next : (i+1).toNat = i.toNat+1 := by
        rw [UInt32.toNat_add]
        exact Nat.mod_eq_of_lt (by change i.toNat + 1 < 2^32; omega)
      have advance := ih (i+1) (by omega) (by omega) (by omega)
      have ga : a.getD i.toNat 0 = a[i.toNat] := by simp [Array.getD_eq_getD_getElem?, la]
      have gb : b.getD i.toNat 0 = b[i.toNat] := by simp [Array.getD_eq_getD_getElem?, lb]
      simp only [ra, rb, decide_true, Bool.and_self, Bool.true_and,
        la, lb, ↓reduceDIte, ga, gb, word_order]
      by_cases eq : a[i.toNat] = b[i.toNat]
      · simpa [eq, Std.ReflOrd.compare_self, fromLeanOrder, next, atIndex, atResult, length_order, byLoop]
          using advance
      · cases f with
        | zero => omega
        | succ f =>
          by_cases lt : a[i.toNat] < b[i.toNat]
          · simp [eq, lt, Std.compare_eq_lt.mpr lt, fromLeanOrder,
              oak_apply__0spec_uorder_uby_uu32_uu32__compare__length_uorder.loop1,
              atIndex, atResult, ra, rb, Array.getD_eq_getD_getElem?, la, lb]
          · have gt := UInt32.lt_of_le_of_ne (by simpa [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] using lt) (Ne.symm eq)
            simp [eq, lt, Std.compare_eq_gt.mpr gt, fromLeanOrder,
              oak_apply__0spec_uorder_uby_uu32_uu32__compare__length_uorder.loop1,
              atIndex, atResult, ra, rb, Array.getD_eq_getD_getElem?, la, lb]
    · have endB : b.size = i.toNat := by omega
      have lt : b.size.toUInt32 < a.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have ra : i < a.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have rb : ¬ i < b.size.toUInt32 := by simpa [UInt32.lt_iff_toNat_lt, bw] using lb
      simp [ra, rb, la, lb, atIndex, atResult, word_order, Std.compare_eq_gt.mpr lt, fromLeanOrder]
    · have endA : a.size = i.toNat := by omega
      have lt : a.size.toUInt32 < b.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have ra : ¬ i < a.size.toUInt32 := by simpa [UInt32.lt_iff_toNat_lt, aw] using la
      simp [ra, la, lb, atIndex, atResult, word_order, Std.compare_eq_lt.mpr lt, fromLeanOrder]
    · have eq : a.size = b.size := by omega
      have ra : ¬ i < a.size.toUInt32 := by simpa [UInt32.lt_iff_toNat_lt, aw] using la
      have rb : ¬ i < b.size.toUInt32 := by simpa [eq] using ra
      simp [rb, lb, atIndex, atResult, word_order, eq, Std.ReflOrd.compare_self, fromLeanOrder]

/-- The default u32 operation and the callback operation instantiated with an
unsigned word comparator both implement Lean's lexicographic array order. -/
theorem order_spec (a b : Array UInt32) (fuel : Nat)
    (ha : a.size < 2^32) (hb : b.size < 2^32) (hf : min a.size b.size < fuel) :
    order_u32 a b fuel = some (fromLeanOrder (compare a b)) ∧
    slices_order_by_word a b fuel = some (fromLeanOrder (compare a b)) := by
  have run := scans a b ha hb fuel 0 (by simp) (by simp) (by simpa using hf)
  simpa [order_u32, matching_prefix_len_u32, slices_order_by_word,
    oak_apply__0spec_uorder_uby_uu32_uu32__compare__length_uorder, atIndex, atResult, byLoop,
    tailOrder, Array.compare_eq_compare_toList, Option.bind_assoc] using run

end Oak.Stdlib.SlicesU32
