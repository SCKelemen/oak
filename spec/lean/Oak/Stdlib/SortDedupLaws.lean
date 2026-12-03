import Oak.Stdlib.SortLaws

/-! Stable run compaction on the extracted Oak code. In this instantiation the
high 24 bits identify a run. The low byte is payload, so equality of the
output prefix checks which representative survived. -/
namespace Oak.Stdlib.SortU32

local notation "scan" => oak_apply__0spec_usort_udedup_uby_uu32__same__sort_usame_ugroup.loop1
local notation "move" => oak_apply__0spec_usort_udedup_uby_uu32__same__sort_usame_ugroup.loop2

private def groupAt (xs : Array UInt32) (i : Nat) := xs.getD i 0 >>> (8 : UInt32)

/-- Append exactly the original elements that start runs, in input order. -/
def runHeads (xs : Array UInt32) : Nat → Array UInt32
  | 0 => #[]
  | i + 1 =>
    let heads := runHeads xs i
    if i = 0 ∨ groupAt xs (i-1) ≠ groupAt xs i then heads.push (xs.getD i 0) else heads

private theorem inc_exact (x n : UInt32) (h : x.toNat < n.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  have := n.toNat_lt
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt (by change x.toNat + 1 < 2^32; omega)

private theorem pred_exact (x : UInt32) (h : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 :=
  UInt32.toNat_sub_of_le x 1 (UInt32.le_iff_toNat_le.mpr h)

private theorem start_prefix (xs : Array UInt32) (h : 0 < xs.size) :
    xs.extract 0 1 = runHeads xs 1 := by
  rw [Array.extract_succ_right (by decide : 0 < 0 + 1) h]
  simp [runHeads, getD_eq_getElem xs 0 h]

private theorem append_at (xs : Array UInt32) (k : Nat) (v : UInt32) (hk : k < xs.size) :
    (xs.setIfInBounds k v).extract 0 (k+1) = (xs.extract 0 k).push v := by
  rw [Array.setIfInBounds_def, dif_pos hk, Array.extract_succ_right (by omega) (by simpa using hk)]
  simp [Array.extract_set, Nat.min_eq_left (Nat.le_of_lt hk)]

-- The first loop changes no array. It stops at the end or the first duplicate.
private theorem scan_spec (xs : Array UInt32) (n : UInt32) (sz : n.toNat = xs.size)
    (fuel : Nat) : ∀ (k : UInt32), 0 < k.toNat → k.toNat ≤ n.toNat →
    xs.extract 0 k.toNat = runHeads xs k.toNat → n.toNat - k.toNat < fuel →
    ∃ cut, scan xs n k fuel = some cut ∧ k.toNat ≤ cut.toNat ∧ cut.toNat ≤ n.toNat ∧
      xs.extract 0 cut.toNat = runHeads xs cut.toNat ∧
      (cut < n → groupAt xs (cut.toNat-1) = groupAt xs cut.toNat) := by
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro k pos bounded keptPrefix enough
    rw [oak_apply__0spec_usort_udedup_uby_uu32__same__sort_usame_ugroup.loop1]
    simp only [sort_same_group, pure_bind, pred_exact k pos, ← groupAt.eq_def]
    by_cases inRange : k < n
    · have lt := UInt32.lt_iff_toNat_lt.mp inRange
      by_cases eq : groupAt xs (k.toNat-1) = groupAt xs k.toNat
      · exact ⟨k, by simp [inRange, eq], by omega, bounded, keptPrefix, fun _ => eq⟩
      · have inc := inc_exact k n lt
        have nextPrefix : xs.extract 0 (k+1).toNat = runHeads xs (k+1).toNat := by
          rw [inc, Array.extract_succ_right (by omega) (by omega), runHeads]
          simp [eq, keptPrefix, getD_eq_getElem xs k.toNat (by omega)]
        obtain ⟨cut, run, le, rest⟩ := ih (k+1) (by omega) (by omega) nextPrefix (by omega)
        exact ⟨cut, by simpa [inRange, eq] using run, by omega, rest⟩
    · exact ⟨k, by simp [inRange], by omega, bounded, keptPrefix, fun h => (inRange h).elim⟩

-- The gap k < i protects the previous input and the entire unread suffix.
private theorem move_spec (xs : Array UInt32) (n : UInt32) (sz : n.toNat = xs.size)
    (fuel : Nat) : ∀ (work : Array UInt32) (k i : UInt32), work.size = xs.size →
    k.toNat < i.toNat → i.toNat ≤ n.toNat →
    work.extract 0 k.toNat = runHeads xs i.toNat →
    (∀ j, i.toNat - 1 ≤ j → work.getD j 0 = xs.getD j 0) →
    n.toNat - i.toNat < fuel →
    ∃ out count finalIndex, move work n k i fuel = some (out, count, finalIndex) ∧
      count.toNat ≤ n.toNat ∧ out.size = xs.size ∧
      out.extract 0 count.toNat = runHeads xs xs.size := by
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro work k i size gap bounded keptPrefix tail enough
    rw [oak_apply__0spec_usort_udedup_uby_uu32__same__sort_usame_ugroup.loop2]
    by_cases inRange : i < n
    · have lt := UInt32.lt_iff_toNat_lt.mp inRange
      have inc := inc_exact i n lt
      have incK := inc_exact k n (by omega)
      have pred := pred_exact i (by omega)
      have atI := tail i.toNat (by omega)
      simp only [inRange, decide_true, ↓reduceIte, sort_same_group, pure_bind, pred,
        tail _ (Nat.le_refl _), atI, ← groupAt.eq_def]
      by_cases eq : groupAt xs (i.toNat-1) = groupAt xs i.toNat
      · simp only [eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
        apply ih work k (i+1) size (by omega) (by omega)
        · simpa [inc, runHeads, eq, show i.toNat ≠ 0 by omega] using keptPrefix
        · intro j hj; exact tail j (by omega)
        · omega
      · simp only [beq_eq_false_iff_ne.mpr eq, Bool.not_false, ↓reduceIte, pure_bind]
        apply ih _ (k+1) (i+1) (by simpa using size) (by omega) (by omega)
        · rw [incK, inc, append_at _ _ _ (by omega), keptPrefix, runHeads]
          simp [eq]
        · intro j hj
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg (by omega : k.toNat ≠ j)]
          rw [← Array.getD_eq_getD_getElem?]
          exact tail j (by omega)
        · omega
    · have doneAt : i.toNat = xs.size := by
        have := mt UInt32.lt_iff_toNat_lt.mpr inRange
        omega
      exact ⟨work, k, i, by simp [inRange], by omega, size, doneAt ▸ keptPrefix⟩

/-- For every representable span, the compiled specialization's extraction
returns the exact first records of all adjacent runs. A linear fuel budget
suffices for both loops, including the end checks. -/
theorem sort_u32_dedup_by_group_spec (xs : Array UInt32) (fits : xs.size < 2^32) :
    ∃ k out, sort_u32_dedup_by_group xs (xs.size + 1) = some (k, out) ∧
      k.toNat ≤ xs.size ∧ out.size = xs.size ∧ out.extract 0 k.toNat = runHeads xs xs.size := by
  let n := xs.size.toUInt32
  have sz : n.toNat = xs.size := Nat.mod_eq_of_lt fits
  unfold sort_u32_dedup_by_group oak_apply__0spec_usort_udedup_uby_uu32__same__sort_usame_ugroup
  by_cases small : n < 2
  · have h := UInt32.lt_iff_toNat_lt.mp small
    change n.toNat < 2 at h
    refine ⟨n, xs, by simp [n] at small; simp [n, small], by omega, rfl, ?_⟩
    rw [sz]
    have cases' : xs.size = 0 ∨ xs.size = 1 := by omega
    rcases cases' with zero | one
    · simp [zero, runHeads]
    · rw [one]; exact start_prefix xs (by omega)
  · have notSmall := mt UInt32.lt_iff_toNat_lt.mpr small
    change ¬n.toNat < 2 at notSmall
    have nonempty : 0 < xs.size := by omega
    obtain ⟨cut, hscan, one, bound, heads, stop⟩ :=
      scan_spec xs n sz (xs.size+1) 1 (by decide) (by change 1 ≤ n.toNat; omega)
        (start_prefix xs nonempty) (by change n.toNat - 1 < xs.size + 1; omega)
    change 1 ≤ cut.toNat at one
    by_cases atEnd : cut = n
    · subst cut
      refine ⟨n, xs, ?_, by omega, rfl, sz ▸ heads⟩
      simp only [← show n = xs.size.toUInt32 from rfl, small, decide_false, Bool.false_eq_true,
        ↓reduceIte, hscan, Option.pure_def, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true]
    · have lt : cut.toNat < n.toNat := by have := mt UInt32.toNat_inj.mp atEnd; omega
      have inc := inc_exact cut n lt
      have dup := stop (UInt32.lt_iff_toNat_lt.mpr lt)
      have nextHeads : xs.extract 0 cut.toNat = runHeads xs (cut+1).toNat := by
        simpa [inc, runHeads, dup, show cut.toNat ≠ 0 by omega] using heads
      obtain ⟨out, k, i, run, le, size, kept⟩ :=
        move_spec xs n sz (xs.size+1) xs cut (cut+1) rfl (by omega) (by omega)
          nextHeads (by intros; rfl) (by omega)
      refine ⟨k, out, ?_, by omega, size, kept⟩
      simp [← show n = xs.size.toUInt32 from rfl, small, hscan, atEnd, run]

-- With distinct neighbors the scalar fast path reaches the end in its
-- read-only scan. No compaction loop runs, even once.
private theorem scalar_scan_distinct (xs : Array UInt32) (n : UInt32) (sz : n.toNat = xs.size)
    (distinct : ∀ j, 0 < j → j < xs.size → xs.getD (j-1) 0 ≠ xs.getD j 0)
    (fuel : Nat) : ∀ k : UInt32, 0 < k.toNat → k.toNat ≤ n.toNat →
    n.toNat - k.toNat < fuel → sort_dedup_u32.loop1 xs n k fuel = some n := by
  induction fuel with
  | zero => intros; omega
  | succ f ih =>
    intro k pos bounded enough
    rw [sort_dedup_u32.loop1]
    by_cases inRange : k < n
    · have lt := UInt32.lt_iff_toNat_lt.mp inRange
      have inc := inc_exact k n lt
      have ne := distinct k.toNat pos (by omega)
      have natNe := mt UInt32.toNat_inj.mp ne
      have order : xs.getD (k.toNat-1) 0 < xs.getD k.toNat 0 ∨
          xs.getD k.toNat 0 < xs.getD (k.toNat-1) 0 := by
        simp only [UInt32.lt_iff_toNat_lt]; omega
      simp only [pred_exact k pos, sort_equivalent_u32, pure_bind]
      rcases order with h | h <;>
        simp only [inRange, h, decide_true, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.not_false, Bool.and_self, ↓reduceIte] <;>
        exact ih (k+1) (by omega) (by omega) (by omega)
    · have eq : k = n := UInt32.toNat_inj.mp (by have := mt UInt32.lt_iff_toNat_lt.mpr inRange; omega)
      subst k
      simp [sort_equivalent_u32]

/-- Every representable u32 span with distinct neighbors returns its full
length and original array, including the empty span. -/
theorem sort_u32_dedup_distinct (xs : Array UInt32) (fits : xs.size < 2^32)
    (distinct : ∀ j, 0 < j → j < xs.size → xs.getD (j-1) 0 ≠ xs.getD j 0) :
    sort_u32_dedup xs (xs.size+1) = some (xs.size.toUInt32, xs) := by
  let n := xs.size.toUInt32
  have sz : n.toNat = xs.size := Nat.mod_eq_of_lt fits
  unfold sort_u32_dedup sort_dedup_u32
  by_cases small : n < 2
  · simp [n] at small
    simp [small]
  · have ge := mt UInt32.lt_iff_toNat_lt.mpr small
    change ¬n.toNat < 2 at ge
    have scanEnd := scalar_scan_distinct xs n sz distinct (xs.size+1) 1
      (by decide) (by change 1 ≤ n.toNat; omega) (by change n.toNat - 1 < xs.size+1; omega)
    simp [← show n = xs.size.toUInt32 from rfl, small, scanEnd]

end Oak.Stdlib.SortU32
