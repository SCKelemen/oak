import Oak.Stdlib.EqualRangeCheckExtracted
import Oak.Stdlib.BytesLaws

/-! For a given key the law observes one Ordering per row. We check the
extracted diagnostic on every representable sequence of these observations,
including sequences that no valid range could describe. -/
namespace Oak.Stdlib.EqualRangeCheck

def expected (b : SortRange) (i : Nat) : Ordering :=
  if i < b.start.toNat then .Less else if i < b.end_.toNat then .Equal else .Greater

def wellFormed (b : SortRange) (n : Nat) : Prop :=
  b.start.toNat ≤ b.end_.toNat ∧ b.end_.toNat ≤ n

instance (b : SortRange) (n : Nat) : Decidable (wellFormed b n) := by
  unfold wellFormed; infer_instance

/-- Index of the first disagreement, or the view length when every row agrees. -/
def firstMismatch (xs : Array Ordering) (b : SortRange) : Nat :=
  (List.range xs.size).findIdx (fun i => decide (xs.getD i default ≠ expected b i))

private theorem firstMismatch_le_size (xs : Array Ordering) (b : SortRange) :
    firstMismatch xs b ≤ xs.size := by
  unfold firstMismatch
  exact Nat.le_trans List.findIdx_le_length (Nat.le_of_eq List.length_range)

local notation "scan" => oak_apply__0spec_ucheck_uequal_urange_uOrdering_uu8__compare__observed_uorder.loop1

private theorem beq_correct (x y : Ordering) : (x == y) = decide (x = y) := by
  cases x <;> cases y <;> rfl

private theorem scan_step (xs : Array Ordering) (b : SortRange) (i : UInt32) (f : Nat)
    (size : xs.size.toUInt32.toNat = xs.size) :
    scan xs 0 b i (f+1) =
      if decide (i.toNat < xs.size ∧ xs.getD i.toNat default = expected b i.toNat)
      then scan xs 0 b (i+1) f else some i := by
  rw [oak_apply__0spec_ucheck_uequal_urange_uOrdering_uu8__compare__observed_uorder.loop1]
  by_cases h : i.toNat < xs.size
  · have inView := UInt32.lt_iff_toNat_lt.mpr (show i.toNat < xs.size.toUInt32.toNat by omega)
    simp only [inView, h, true_and, decide_true, ↓reduceIte, observed_order, range_order,
      pure_bind, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, expected, beq_correct]
    rfl
  · have past : ¬i < xs.size.toUInt32 := by rw [UInt32.lt_iff_toNat_lt, size]; exact h
    simp [past, h]

/-- Malformed bounds are diagnosed even with zero scan fuel. For well-formed
bounds the checker reports the first mismatch at its full u32 index. -/
theorem check_orders_spec (xs : Array Ordering) (b : SortRange) (fuel : Nat)
    (fits : xs.size < 2^32) (enough : wellFormed b xs.size → firstMismatch xs b < fuel) :
    check_orders xs b fuel = some (if wellFormed b xs.size then
      if firstMismatch xs b = xs.size then .Valid else .Mismatch (firstMismatch xs b).toUInt32
      else .InvalidBounds) := by
  have size := Bytes.toUInt32_toNat_of_lt _ fits
  unfold check_orders oak_apply__0spec_ucheck_uequal_urange_uOrdering_uu8__compare__observed_uorder
  by_cases wf : wellFormed b xs.size
  · have ordered := wf.1
    have inside := wf.2
    have good₁ : ¬b.start > b.end_ := by intro h; have := UInt32.lt_iff_toNat_lt.mp h; omega
    have good₂ : ¬b.end_ > xs.size.toUInt32 := by intro h; have := UInt32.lt_iff_toNat_lt.mp h; omega
    let k := firstMismatch xs b
    have atMost : k ≤ xs.size := firstMismatch_le_size xs b
    have kn := Bytes.toUInt32_toNat_of_lt k (by omega)
    have yes : ∀ j : UInt32, j < k.toUInt32 →
        decide (j.toNat < xs.size ∧ xs.getD j.toNat default = expected b j.toNat) = true := by
      intro j before
      have lt : j.toNat < firstMismatch xs b := by
        change j.toNat < k; simpa only [UInt32.lt_iff_toNat_lt, kn] using before
      have ok := List.not_of_lt_findIdx lt
      apply decide_eq_true
      exact ⟨Nat.lt_of_lt_of_le lt atMost, by simpa using ok⟩
    have no : decide (k.toUInt32.toNat < xs.size ∧ xs.getD k.toUInt32.toNat default = expected b k.toUInt32.toNat) = false := by
      rw [kn]
      by_cases atEnd : k = xs.size
      · simp [atEnd]
      · have h : k < (List.range xs.size).length := by simp; omega
        have bad := @List.findIdx_getElem Nat (fun i => decide (xs.getD i default ≠ expected b i)) (List.range xs.size) h
        have mismatch : xs.getD k default ≠ expected b k := by simpa [k, firstMismatch] using bad
        exact decide_eq_false (fun h => mismatch h.2)
    have run := Bytes.scan_to (scan xs 0 b) _ (fun j f => scan_step xs b j f size)
      k.toUInt32 yes no fuel 0 UInt32.zero_le (by simpa only [UInt32.toNat_zero, Nat.sub_zero, kn] using enough wf)
    have atEnd : (k.toUInt32 == xs.size.toUInt32) = decide (k = xs.size) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt32.toNat_inj, kn, size]
    simp only [wf, good₁, good₂, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, run]
    change some (if (k.toUInt32 == xs.size.toUInt32) then _ else _) = _
    rw [atEnd]
    simp only [decide_eq_true_eq]
    rfl
  · have bad : (decide (b.start > b.end_) || decide (b.end_ > xs.size.toUInt32)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, size]
      unfold wellFormed at wf
      omega
    simp [wf, bad]

/-- Passing is equivalent to ordered, in-bounds endpoints and a match at
every row with its declared Less, Equal or Greater region. -/
theorem valid_iff (xs : Array Ordering) (b : SortRange) (fuel : Nat)
    (fits : xs.size < 2^32) (enough : xs.size < fuel) :
    check_orders xs b fuel = some .Valid ↔ wellFormed b xs.size ∧
      ∀ i, i < xs.size → xs.getD i default = expected b i := by
  have bound := firstMismatch_le_size xs b
  rw [check_orders_spec xs b fuel fits (fun _ => by omega)]
  by_cases wf : wellFormed b xs.size
  · have same : firstMismatch xs b = xs.size ↔ ∀ i, i < xs.size → xs.getD i default = expected b i := by
      unfold firstMismatch
      simpa using (List.findIdx_eq_length (xs := List.range xs.size) (p := fun i => decide (xs.getD i default ≠ expected b i)))
    simp only [wf, ↓reduceIte, true_and, ← same]
    by_cases done_ : firstMismatch xs b = xs.size <;> simp [done_]
  · simp [wf]

end Oak.Stdlib.EqualRangeCheck
