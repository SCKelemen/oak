import Oak.Stdlib.SortU32Extracted
import Lean.Elab.Tactic.Omega

/-! Exact workspace for the extracted bottom-up stable sort. At each width,
the first pair has the longest right run. On later pairs the right run can
only shrink as its start approaches the end of the span. -/
namespace Oak.Stdlib.SortU32

/-- Pass zero merges adjacent 16-record insertion runs. -/
def stableRunWidth (pass : Nat) : Nat := 16 * 2^pass

/-- Length of the first right run, or zero when there is no pair to merge. -/
def stableRightRun (n pass : Nat) : Nat :=
  min (stableRunWidth pass) (n - stableRunWidth pass)

theorem stableRunWidth_succ (pass : Nat) :
    stableRunWidth (pass+1) = stableRunWidth pass + stableRunWidth pass := by
  simp [stableRunWidth, Nat.pow_succ]; omega

private theorem width_mono {a b : Nat} (h : a ≤ b) : stableRunWidth a ≤ stableRunWidth b :=
  Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) h)

private theorem width_ge (k : Nat) : 16 ≤ stableRunWidth k := width_mono (Nat.zero_le k)

private def previousWidth : Nat → Nat
  | 0 => 0
  | k+1 => stableRunWidth k

-- At the final width the right run is the remaining tail. Every earlier
-- pass fits a full right run, and the penultimate pass has the largest one.
private theorem peak_at_last (n k : Nat) (live : stableRunWidth k < n)
    (last : n ≤ stableRunWidth (k+1)) :
    let peak := max (previousWidth k) (n - stableRunWidth k)
    peak ≤ n / 2 ∧ (∀ j, stableRightRun n j ≤ peak) ∧ ∃ j, stableRightRun n j = peak := by
  dsimp only
  have double := stableRunWidth_succ k
  have atLast : stableRightRun n k = n - stableRunWidth k := by
    unfold stableRightRun; omega
  have earlier (j : Nat) (before : j < k) : stableRunWidth j ≤ previousWidth k := by
    cases k with
    | zero => omega
    | succ p => exact width_mono (by omega)
  have past (j : Nat) (after : k < j) : stableRightRun n j = 0 := by
    have := width_mono (show k+1 ≤ j by omega)
    simp [stableRightRun, Nat.sub_eq_zero_of_le (by omega : n ≤ stableRunWidth j)]
  refine ⟨?_, ?_, ?_⟩
  · cases k with
    | zero => simp only [previousWidth, Nat.zero_max]; omega
    | succ p => have := stableRunWidth_succ p; simp only [previousWidth]; omega
  · intro j
    rcases Nat.lt_trichotomy j k with small | eq | large
    · have := earlier j small
      unfold stableRightRun
      omega
    · subst j; omega
    · rw [past j large]; omega
  · cases k with
    | zero => exact ⟨0, by simpa [previousWidth] using atLast⟩
    | succ p =>
      have prior : stableRightRun n p = stableRunWidth p := by
        have := stableRunWidth_succ p
        unfold stableRightRun; omega
      simp only [previousWidth]
      by_cases tail : stableRunWidth p ≤ n - stableRunWidth (p+1)
      · exact ⟨p+1, by omega⟩
      · exact ⟨p, by omega⟩

private theorem last_width (n : UInt32) (fuel : Nat) :
    ∀ (k : Nat) (w : UInt32), w.toNat = stableRunWidth k → w < n → 28 ≤ k + fuel →
      ∃ (j : Nat) (last : UInt32),
        sort_stable_scratch_len.loop1 n w fuel = some last ∧ last.toNat = stableRunWidth j ∧
        stableRunWidth j < n.toNat ∧ n.toNat ≤ stableRunWidth (j+1) := by
  induction fuel with
  | zero =>
    intro k w width live enough
    have := width_mono (show 28 ≤ k by omega)
    have bound : stableRunWidth 28 = 2^32 := by decide
    have := w.toNat_lt
    omega
  | succ f ih =>
    intro k w width live enough
    have lt := UInt32.lt_iff_toNat_lt.mp live
    have sub := UInt32.toNat_sub_of_le n w (UInt32.le_of_lt live)
    rw [sort_stable_scratch_len.loop1]
    by_cases grow : w < n - w
    · have := UInt32.lt_iff_toNat_lt.mp grow
      have inc : (w+w).toNat = w.toNat + w.toNat := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
      simp only [grow, decide_true, ↓reduceIte]
      apply ih (k+1) (w+w)
      · rw [stableRunWidth_succ, inc, width]
      · exact UInt32.lt_iff_toNat_lt.mpr (by omega)
      · omega
    · have := mt UInt32.lt_iff_toNat_lt.mpr grow
      exact ⟨k, w, by simp [grow], width, by omega, by rw [stableRunWidth_succ]; omega⟩

/-- For every u32 span length the helper returns the exact maximum right
run across all passes. At least one pass attains it, and half the input
length always suffices. The sizing loop needs at most 28 guard checks. -/
theorem sort_stable_scratch_exact (n : UInt32) (fuel : Nat) (enough : 28 ≤ fuel) :
    ∃ cap, sort_stable_scratch_len n fuel = some cap ∧ cap.toNat ≤ n.toNat / 2 ∧
      (∀ pass, stableRightRun n.toNat pass ≤ cap.toNat) ∧
      ∃ pass, stableRightRun n.toNat pass = cap.toNat := by
  by_cases small : n ≤ 16
  · have bound := UInt32.le_iff_toNat_le.mp small
    change n.toNat ≤ 16 at bound
    have empty (pass : Nat) : stableRightRun n.toNat pass = 0 := by
      have := width_ge pass
      simp [stableRightRun, Nat.sub_eq_zero_of_le (by omega : n.toNat ≤ stableRunWidth pass)]
    refine ⟨0, by simp [sort_stable_scratch_len, sort_stable_block, small], by simp, ?_, ?_⟩
    · intro pass; simp [empty]
    · exact ⟨0, empty 0⟩
  · have live : (16 : UInt32) < n := UInt32.not_le.mp small
    obtain ⟨k, w, run, width, lo, hi⟩ := last_width n fuel 0 16 rfl live (by omega)
    have sub := UInt32.toNat_sub_of_le n w (UInt32.le_iff_toNat_le.mpr (by omega))
    let previous : UInt32 := if w == 16 then 0 else w/2
    have prevExact : previous.toNat = previousWidth k := by
      cases k with
      | zero =>
        have eq : w = 16 := UInt32.toNat_inj.mp width
        simp [previous, eq, previousWidth]
      | succ p =>
        have twice := stableRunWidth_succ p
        have := width_ge p
        have ne : w ≠ 16 := by
          intro h; have := UInt32.toNat_inj.mpr h; change w.toNat = 16 at this; omega
        simp [previous, ne, previousWidth, UInt32.toNat_div]; omega
    let cap := if previous < n-w then n-w else previous
    have value : cap.toNat = max (previousWidth k) (n.toNat - stableRunWidth k) := by
      unfold cap
      split <;> rename_i cond
      · have := UInt32.lt_iff_toNat_lt.mp cond; omega
      · have := mt UInt32.lt_iff_toNat_lt.mpr cond; omega
    refine ⟨cap, ?_, ?_⟩
    · simp only [sort_stable_scratch_len, sort_stable_block, small, decide_false,
        Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, run, Option.bind_some]
      change some (if decide (previous < n-w) then n-w else previous) = some cap
      by_cases h : previous < n-w <;> simp [cap, h]
    · rw [value]
      exact peak_at_last n.toNat k lo hi

/-- Sizing once for a maximum batch length covers every shorter batch. -/
theorem sort_stable_scratch_mono (a b : UInt32) (bounded : a ≤ b) (fuel : Nat)
    (enough : 28 ≤ fuel) :
    ∃ small large, sort_stable_scratch_len a fuel = some small ∧
      sort_stable_scratch_len b fuel = some large ∧ small ≤ large := by
  obtain ⟨small, aRun, _, _, k, atPeak⟩ := sort_stable_scratch_exact a fuel enough
  obtain ⟨large, bRun, _, bounds, _⟩ := sort_stable_scratch_exact b fuel enough
  have upper := bounds k
  have le := UInt32.le_iff_toNat_le.mp bounded
  unfold stableRightRun at atPeak upper
  exact ⟨small, large, aRun, bRun, UInt32.le_iff_toNat_le.mpr (by omega)⟩

end Oak.Stdlib.SortU32
