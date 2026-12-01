import Std

/-!
Arithmetic used by `problem_variables_valid` in `prove/solver/bdd.oak`.
Each of the 1024 scratch words supplies 32 bitmap bits. The exclusive
ID ceiling is `CNF_VAR_KEY` (2^30), including when the last legal ID occurs.
-/
namespace Oak.ProblemVariableWindows

/-- The window offset determines an in-bounds word and bit, which reconstruct it. -/
theorem bitmap_coordinates (offset : UInt32) (inside : offset < 32768) :
    (offset / 32).toNat < 1024 ∧ (offset % 32).toNat < 32 ∧
    (offset / 32).toNat * 32 + (offset % 32).toNat = offset.toNat := by
  rw [UInt32.lt_iff_toNat_lt] at inside
  simp only [UInt32.toNat_div, UInt32.toNat_mod]
  change offset.toNat < 32768 at inside
  change offset.toNat / 32 < 1024 ∧ offset.toNat % 32 < 32 ∧
    offset.toNat / 32 * 32 + offset.toNat % 32 = offset.toNat
  omega

private theorem mask_overlap : ∀ a b : Fin 32,
    (((1 : UInt32) <<< UInt32.ofNat a.val) &&& (1 <<< UInt32.ofNat b.val)) ≠ 0 ↔
    a.val = b.val := by decide +kernel

/-- Two offsets share a bit precisely when the validator should report a duplicate. -/
theorem bitmap_identity (x y : UInt32) :
    (x / 32 = y / 32 ∧ (((1 : UInt32) <<< (x % 32)) &&& (1 <<< (y % 32))) ≠ 0) ↔ x = y := by
  have bound (v : UInt32) : (v % 32).toNat < 32 := by
    rw [UInt32.toNat_mod]
    exact Nat.mod_lt _ (by decide : 0 < 32)
  have masks := mask_overlap ⟨_, bound x⟩ ⟨_, bound y⟩
  simp only [UInt32.ofNat_toNat] at masks
  rw [masks, ← UInt32.toNat_inj (a := x / 32), ← UInt32.toNat_inj (a := x)]
  simp only [UInt32.toNat_div, UInt32.toNat_mod]
  change (x.toNat / 32 = y.toNat / 32 ∧ x.toNat % 32 = y.toNat % 32) ↔ x.toNat = y.toNat
  omega

/-- Both comparisons use the validator's UInt32 subtraction guard. -/
def InWindow (start width v : UInt32) : Prop := start ≤ v ∧ v - start < width

private theorem inWindow_iff (start width v : UInt32) :
    InWindow start width v ↔ start.toNat ≤ v.toNat ∧ v.toNat < start.toNat + width.toNat := by
  unfold InWindow
  constructor
  · rintro ⟨h, hsub⟩
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ h] at hsub
    rw [UInt32.le_iff_toNat_le] at h
    omega
  · rintro ⟨h, hend⟩
    have hle : start ≤ v := UInt32.le_iff_toNat_le.mpr h
    refine ⟨hle, ?_⟩
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ hle]
    omega

/-- Splitting an admitted range covers exactly its original IDs, each in one child.
The upper child's width subtracts the lower child's width, retaining the odd tail. -/
theorem split_exact (start width v : UInt32) (admitted : start.toNat + width.toNat ≤ 2^30) :
    let left := width / 2
    let middle := start + left
    let right := width - left
    (InWindow start width v ↔ InWindow start left v ∨ InWindow middle right v) ∧
    ¬(InWindow start left v ∧ InWindow middle right v) := by
  dsimp only
  have hleft : (width / 2).toNat = width.toNat / 2 := UInt32.toNat_div _ _
  have hle : width / 2 ≤ width := by rw [UInt32.le_iff_toNat_le, hleft]; omega
  have hmid : (start + width / 2).toNat = start.toNat + width.toNat / 2 := by
    rw [UInt32.toNat_add, hleft, Nat.mod_eq_of_lt]
    change start.toNat + width.toNat / 2 < 4294967296
    omega
  simp only [inWindow_iff, hmid, UInt32.toNat_sub_of_le _ _ hle, hleft]
  omega

/-- A direction flag survives the first scan precisely while each high ID
    improves its running extreme. While the flag survives, that extreme
    is the most recently visited high ID. -/
def records (before : UInt32 → UInt32 → Prop) [DecidableRel before]
    (extreme : UInt32) : List UInt32 → Bool
  | [] => true
  | x :: xs => decide (before extreme x) && records before x xs

private theorem records_pairwise {r : UInt32 → UInt32 → Prop} [DecidableRel r]
    (trans : ∀ a b c, r a b → r b c → r a c) (bound : UInt32) (xs : List UInt32)
    (h : records r bound xs = true) : (bound :: xs).Pairwise r := by
  induction xs generalizing bound with
  | nil => simp
  | cons x xs ih =>
    simp only [records, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := ih x h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_, tail⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact trans _ _ _ h.1 (List.rel_of_pairwise_cons tail hy)

/-- The upper IDs are distinct when either flag survives, including when
    low-window IDs intervened and were checked separately in the bitmap. -/
theorem ordered_high_ids_nodup (high : List UInt32)
    (h : records (· < ·) 0 high = true ∨ records (· > ·) (2^30) high = true) :
    high.Nodup := by
  rcases h with up | down
  · have all := records_pairwise (r := (· < ·)) (fun _ _ _ => UInt32.lt_trans) _ _ up
    exact (List.pairwise_cons.mp all).2.imp UInt32.ne_of_lt
  · have all := records_pairwise (r := (· > ·)) (fun _ _ _ h₁ h₂ => UInt32.lt_trans h₂ h₁) _ _ down
    exact (List.pairwise_cons.mp all).2.imp (fun h => (UInt32.ne_of_lt h).symm)

end Oak.ProblemVariableWindows
