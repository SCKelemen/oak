import Oak.Stdlib.FirstTrueCheckExtracted
import Oak.Stdlib.BytesLaws
import Oak.Stdlib.SortSearchLaws

namespace Oak.Stdlib.FirstTrueCheck

-- Index of the first observation inconsistent with the proposed cut, or
-- the domain size if every index agrees.
def firstMismatch (xs : Array Bool) (cut : UInt32) : Nat :=
  (List.range xs.size).findIdx fun i => xs.getD i false != decide (cut.toNat ≤ i)

local notation "scan" => oak_name__0clos_u0_ucheck_ufirst_utrue.loop1

private theorem scan_step (xs : Array Bool) (cut i : UInt32) (fuel : Nat)
    (size : xs.size.toUInt32.toNat = xs.size) :
    scan xs.size.toUInt32 cut xs i (fuel + 1) =
      if decide (i.toNat < xs.size ∧ xs.getD i.toNat false = decide (cut.toNat ≤ i.toNat))
      then scan xs.size.toUInt32 cut xs (i+1) fuel else some i := by
  rw [oak_name__0clos_u0_ucheck_ufirst_utrue.loop1]
  by_cases inside : i < xs.size.toUInt32
  · have lt := UInt32.lt_iff_toNat_lt.mp inside
    rw [size] at lt
    simp [inside, lt, oak_name__0clos_ulit_u0, UInt32.le_iff_toNat_le]
  · have past : ¬ i.toNat < xs.size := by simpa [UInt32.lt_iff_toNat_lt, size] using inside
    simp [inside, past]

/-- Invalid bounds take no scan fuel. Otherwise the checker stops exactly
at the first mismatch. The extracted predicate fails if called out of bounds. -/
theorem check_flags_spec (xs : Array Bool) (cut : UInt32) (fuel : Nat)
    (fits : xs.size < 2^32) (enough : cut.toNat ≤ xs.size → firstMismatch xs cut < fuel) :
    check_flags xs cut fuel = some (if xs.size < cut.toNat then .InvalidBounds
      else if firstMismatch xs cut = xs.size then .Valid else .Mismatch (firstMismatch xs cut).toUInt32) := by
  have size := Bytes.toUInt32_toNat_of_lt _ fits
  unfold check_flags oak_name__0clos_u0_ucheck_ufirst_utrue
  by_cases out : xs.size < cut.toNat
  · have bad := UInt32.lt_iff_toNat_lt.mpr (show xs.size.toUInt32.toNat < cut.toNat by omega)
    simp [out, bad]
  · have good : ¬ cut > xs.size.toUInt32 := by simpa [UInt32.lt_iff_toNat_lt, size] using out
    let k := firstMismatch xs cut
    have kn : k ≤ xs.size := Nat.le_trans List.findIdx_le_length (Nat.le_of_eq List.length_range)
    have word := Bytes.toUInt32_toNat_of_lt k (by omega)
    have prefixOK : ∀ j : UInt32, j < k.toUInt32 →
        decide (j.toNat < xs.size ∧ xs.getD j.toNat false = decide (cut.toNat ≤ j.toNat)) = true := by
      intro j before
      have earlier : j.toNat < k := by simpa [UInt32.lt_iff_toNat_lt, word] using before
      have ok := List.not_of_lt_findIdx (show j.toNat < firstMismatch xs cut from earlier)
      exact decide_eq_true ⟨by omega, by simpa using ok⟩
    have stop : decide (k.toUInt32.toNat < xs.size ∧
        xs.getD k.toUInt32.toNat false = decide (cut.toNat ≤ k.toUInt32.toNat)) = false := by
      rw [word]
      by_cases last : k = xs.size
      · simp [last]
      · have hk : k < (List.range xs.size).length := by simp; omega
        have bad := @List.findIdx_getElem Nat (fun i => xs.getD i false != decide (cut.toNat ≤ i))
          (List.range xs.size) hk
        exact decide_eq_false (fun h => (show xs.getD k false ≠ decide (cut.toNat ≤ k) by
          simpa [k, firstMismatch] using bad) h.2)
    have run := Bytes.scan_to (scan xs.size.toUInt32 cut xs) _ (fun j f => scan_step xs cut j f size)
      k.toUInt32 prefixOK stop fuel 0 UInt32.zero_le (by simpa [word] using enough (by omega))
    have endTest : (k.toUInt32 == xs.size.toUInt32) = decide (k = xs.size) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt32.toNat_inj, word, size]
    simp only [out, good, decide_false, Bool.false_eq_true, ↓reduceIte, run]
    change some (if (k.toUInt32 == xs.size.toUInt32) then _ else _) = _
    rw [endTest]
    simp only [decide_eq_true_eq]
    rfl

/-- Acceptance is equivalent to a false prefix and a true suffix meeting at cut. -/
theorem valid_iff (xs : Array Bool) (cut : UInt32) (fuel : Nat)
    (fits : xs.size < 2^32) (enough : xs.size < fuel) :
    check_flags xs cut fuel = some .Valid ↔ cut.toNat ≤ xs.size ∧
      ∀ i, i < xs.size → xs.getD i false = decide (cut.toNat ≤ i) := by
  have bound : firstMismatch xs cut ≤ xs.size :=
    Nat.le_trans List.findIdx_le_length (Nat.le_of_eq List.length_range)
  rw [check_flags_spec xs cut fuel fits (fun _ => by omega)]
  have ok : firstMismatch xs cut = xs.size ↔
      ∀ i, i < xs.size → xs.getD i false = decide (cut.toNat ≤ i) := by
    unfold firstMismatch
    simpa using (List.findIdx_eq_length (xs := List.range xs.size)
      (p := fun i => xs.getD i false != decide (cut.toNat ≤ i)))
  rw [← ok]
  by_cases out : xs.size < cut.toNat
  · simp [out, Nat.not_le.mpr out]
  · by_cases done_ : firstMismatch xs cut = xs.size <;> simp [out, Nat.le_of_not_gt out, done_]

/-- Every boundary accepted by the linear oracle is returned by the
extracted binary search with its fixed 32-probe budget. -/
theorem valid_implies_search (xs : Array Bool) (cut : UInt32) (fuel : Nat)
    (fits : xs.size < 2^32) (enough : xs.size < fuel)
    (valid : check_flags xs cut fuel = some .Valid) :
    SortU32.sort_first_true_flags xs 33 = some cut := by
  obtain ⟨bound, partition⟩ := (valid_iff xs cut fuel fits enough).mp valid
  exact SortU32.first_true_spec xs cut fits bound partition

end Oak.Stdlib.FirstTrueCheck
