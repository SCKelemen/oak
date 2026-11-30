import Oak.Stdlib.SlicesU32Extracted
import Oak.Stdlib.BytesLaws

namespace Oak.Stdlib.SlicesU32

/-- The first equal element terminates both forward operations. A match-free
view stops at the logical length and yields absence and false respectively. -/
theorem find_contains_at_stop (src : Array UInt32) (value k : UInt32) (fuel : Nat)
    (bound : k ≤ src.size.toUInt32)
    (prefix_ : ∀ i < k, src.getD i.toNat 0 ≠ value)
    (stop : k = src.size.toUInt32 ∨ src.getD k.toNat 0 = value)
    (enough : k.toNat < fuel) :
    find_u32 src value fuel = some (if k == src.size.toUInt32 then .None else .Some k) ∧
    contains_u32 src value fuel = some (decide (k < src.size.toUInt32)) := by
  have run := Bytes.scan_to (first_offset_u32.loop1 src value)
    (fun i => decide (i < src.size.toUInt32) && (src.getD i.toNat 0 != value))
    (fun _ _ => rfl) k (fun i lt => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (UInt32.lt_of_lt_of_le lt bound), bne_iff_ne.mpr (prefix_ i lt)⟩)
    (by rcases stop with h | h <;> simp [h])
    fuel 0 UInt32.zero_le (by simpa using enough)
  simp [find_u32, contains_u32, first_offset_u32, run]

/-- On every representable view, the public forward operations agree with
Lean's first finite index and membership operations. -/
theorem find_contains_spec (src : Array UInt32) (value : UInt32) (fuel : Nat)
    (fits : src.size < 2^32) (enough : src.size < fuel) :
    find_u32 src value fuel = some (match src.finIdxOf? value with
      | none => .None | some at_ => .Some at_.val.toUInt32) ∧
    contains_u32 src value fuel = some (src.contains value) := by
  have size := Bytes.toUInt32_toNat_of_lt _ fits
  cases found : src.finIdxOf? value with
  | none =>
    have absent := Array.finIdxOf?_eq_none_iff.mp found
    have run := find_contains_at_stop src value src.size.toUInt32 fuel (by exact UInt32.le_refl _)
      (fun j hj eq => by
        have inRange : j.toNat < src.size := by simpa [UInt32.lt_iff_toNat_lt, size] using hj
        exact absent (Array.mem_of_getElem (by
          simpa [Array.getD_eq_getD_getElem?, inRange] using eq : src[j.toNat] = value)))
      (.inl rfl) (by omega)
    simpa [absent] using run
  | some at_ =>
    obtain ⟨hit, before⟩ := Array.finIdxOf?_eq_some_iff.mp found
    have limit := at_.isLt
    have index := Bytes.toUInt32_toNat_of_lt at_.val (by omega)
    have lt : at_.val.toUInt32 < src.size.toUInt32 :=
      UInt32.lt_iff_toNat_lt.mpr (by omega)
    have run := find_contains_at_stop src value at_.val.toUInt32 fuel (UInt32.le_of_lt lt)
      (fun j hj eq => by
        have prior : j.toNat < at_.val := by simpa [UInt32.lt_iff_toNat_lt, index] using hj
        exact before ⟨j.toNat, Nat.lt_trans prior limit⟩ prior (by simpa [Array.getD_eq_getD_getElem?, Nat.lt_trans prior limit] using eq))
      (.inr (by simpa [index, Array.getD_eq_getD_getElem?, limit] using hit)) (by omega)
    have present : value ∈ src := Array.mem_of_getElem hit
    simpa [present, lt, UInt32.ne_of_lt lt] using run

/-- The one-based rightmost position among the first n elements, or zero.
This specification grows the prefix from left to right. -/
def lastPosition (src : Array UInt32) (value : UInt32) : Nat → Nat
  | 0 => 0
  | n+1 => if src.getD n 0 = value then n+1 else lastPosition src value n

private theorem last_loop (src : Array UInt32) (value end_ : UInt32)
    (fuel : Nat) (enough : end_.toNat < fuel) :
    find_last_u32.loop1 src value end_ fuel =
      some (lastPosition src value end_.toNat).toUInt32 := by
  induction fuel generalizing end_ with
  | zero => omega
  | succ fuel ih =>
    rw [find_last_u32.loop1]
    cases hn : end_.toNat with
    | zero =>
      have z : end_ = 0 := UInt32.toNat_inj.mp hn
      simp [z, lastPosition]
    | succ n =>
      have pos : (0 : UInt32) < end_ := UInt32.lt_iff_toNat_lt.mpr (by change 0 < end_.toNat; omega)
      have one : (1 : UInt32) ≤ end_ := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ end_.toNat; omega)
      have prev : (end_ - 1).toNat = n := by rw [UInt32.toNat_sub_of_le _ _ one, hn]; rfl
      by_cases hit : src.getD n 0 = value
      · simp only [Array.getD_eq_getD_getElem?] at hit
        simp [pos, prev, lastPosition, hit, ← hn]
      · have step := ih (end_ - 1) (by omega)
        simp [prev] at step
        simp only [Array.getD_eq_getD_getElem?] at hit
        simp [pos, prev, hit, lastPosition, step]

/-- Reverse search agrees with a forward pass that remembers its most
recent match, including when the view is empty or the value is absent. -/
theorem find_last_spec (src : Array UInt32) (value : UInt32) (fuel : Nat)
    (fits : src.size < 2^32) (enough : src.size < fuel) :
    find_last_u32 src value fuel = some (match lastPosition src value src.size with
      | 0 => .None
      | n+1 => .Some n.toUInt32) := by
  have size := Bytes.toUInt32_toNat_of_lt _ fits
  have run := last_loop src value src.size.toUInt32 fuel (by omega)
  rw [size] at run
  have le (n : Nat) : lastPosition src value n ≤ n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih => simp only [lastPosition]; split <;> omega
  have bound := le src.size
  cases hk : lastPosition src value src.size with
  | zero => simp [find_last_u32, run, hk]
  | succ n =>
    have small := Bytes.toUInt32_toNat_of_lt (n+1) (by omega)
    have ne : (n+1).toUInt32 ≠ 0 := by intro z; simp [z] at small
    simp [find_last_u32, run, hk]
    simpa using ne

end Oak.Stdlib.SlicesU32
