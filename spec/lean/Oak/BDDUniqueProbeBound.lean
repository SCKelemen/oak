import Oak.BDDUniqueARM64Miss

/-! A represented unique table always has a vacant bucket. The linear probe
visits it within one traversal, unless an earlier bucket matches the key. -/
namespace Oak.BDDUnique.ProbeBound

open Oak.CNFEmission
open ARM64Probe (successor)
open ARM64Miss (Rejections)

theorem vacancy {l old a} (s : State l old a) : ∃ h ≤ l.umask, entry l a h = 0 := by
  obtain ⟨used,_,short,covers⟩ := s.occupiedSlots
  apply Classical.byContradiction
  intro full
  have subset : List.range (l.umask.toNat + 1) ⊆ used := by
    intro i mem
    have le : i ≤ l.umask.toNat := Nat.le_of_lt_succ (List.mem_range.mp mem)
    have small : i < 4294967296 := Nat.lt_of_le_of_lt le l.umask.toNat_lt
    let h := UInt32.ofNat i
    have index : h.toNat = i := Nat.mod_eq_of_lt small
    have valid : h ≤ l.umask := UInt32.le_iff_toNat_le.mpr (index ▸ le)
    have live : entry l a h ≠ 0 := fun empty => full ⟨h,valid,empty⟩
    exact index ▸ covers h valid (mt (s.empty valid).mpr live)
  have length := List.nodup_range.length_le_of_subset subset
  simp only [List.length_range] at length
  omega

/-- The production admission and layout functions produce a low-bit mask,
including the one-slot table at zero node capacity. -/
theorem allocation_mask {cap terms variants : UInt32} {fuel : Nat} {l : Layout}
    (admit : bdd_allocation_fits cap terms variants fuel = some true)
    (built : layout_for cap terms fuel = some l) :
    ∃ k, l.umask.toNat + 1 = 2^k ∧ 2^k < 4294967296 := by
  obtain ⟨small,_,_,u,run,_⟩ := Oak.SolverAllocation.bdd_admitted _ _ _ _ admit
  have room : (cap*2).toNat ≤ 2147483648 := by change (cap.toNat*2)%4294967296 ≤ _; omega
  obtain ⟨⟨k,power⟩,_⟩ := next_pow2_size room run
  have mask : l.umask = u-1 := by
    simp only [layout_for,run,Option.pure_def,Bind.bind,Option.bind,Option.some.injEq] at built
    subst l; rfl
  have pos := Nat.two_pow_pos k
  have one : (1:UInt32) ≤ u := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ u.toNat; omega)
  rw [mask,UInt32.toNat_sub_of_le _ _ one]
  exact ⟨k,by change u.toNat - 1 + 1 = _; omega, power ▸ u.toNat_lt⟩

private theorem next_index {l : Layout} {k : Nat} (mask : l.umask.toNat + 1 = 2^k)
    (room : 2^k < 4294967296) {h : UInt32} (idx : h ≤ l.umask) :
    (successor l h).toNat = if h = l.umask then 0 else h.toNat + 1 := by
  have le := UInt32.le_iff_toNat_le.mp idx
  have m : l.umask.toNat = 2^k-1 := by omega
  change (((h.toNat+1)%4294967296) &&& l.umask.toNat) = _
  rw [Nat.mod_eq_of_lt (by omega),m,Nat.and_two_pow_sub_one_eq_mod]
  split <;> rename_i eq
  · rw [eq,mask,Nat.mod_self]
  · have ne := mt UInt32.toNat_inj.mp eq
    exact Nat.mod_eq_of_lt (by omega)

/-- A finite prefix of actual occupied misses leads to the first match or
an empty bucket. The bound counts misses before that final inspection. -/
theorem bounded_path {l old a} (s : State l old a) {k : Nat} (mask : l.umask.toNat + 1 = 2^k)
    (room : 2^k < 4294967296) (v lo hi start : UInt32) (idx : start ≤ l.umask) :
    ∃ n last, n ≤ l.umask.toNat ∧ Rejections l a (hashWord v lo hi) v lo hi n start last ∧
      (entry l a last = 0 ∨ ARM64Hit.Match l a last (hashWord v lo hi) v lo hi) := by
  obtain ⟨hole,valid,empty⟩ := vacancy s
  let distance (h : UInt32) :=
    if h ≤ hole then hole.toNat - h.toNat else l.umask.toNat + 1 - h.toNat + hole.toNat
  have inRange := UInt32.le_iff_toNat_le.mp valid
  suffices search : ∀ d h, distance h = d → h ≤ l.umask →
      ∃ n last, n ≤ d ∧ Rejections l a (hashWord v lo hi) v lo hi n h last ∧
        (entry l a last = 0 ∨ ARM64Hit.Match l a last (hashWord v lo hi) v lo hi) by
    obtain ⟨n,last,bound,rest⟩ := search _ start rfl idx
    refine ⟨n,last,Nat.le_trans bound ?_,rest⟩
    dsimp [distance]; split <;> simp_all only [UInt32.le_iff_toNat_le] <;> omega
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h dist bound
    by_cases vacant : entry l old h = 0
    · exact ⟨0,h,Nat.zero_le _,.stop _,Or.inl ((s.empty bound).mpr vacant)⟩
    let node := entry l old h-1
    by_cases found : readCell l old (.var node)=v ∧ readCell l old (.low node)=lo ∧ readCell l old (.high node)=hi
    · exact ⟨0,h,Nat.zero_le _,.stop _,Or.inr (ARM64Hit.Match.of_state s bound vacant found.1 found.2.1 found.2.2)⟩
    have ne : h ≠ hole := fun eq => vacant ((s.empty bound).mp (eq ▸ empty))
    have step := next_index mask room bound
    have remaining : distance (successor l h) + 1 = d := by
      subst d
      have neNat := mt UInt32.toNat_inj.mp ne
      have limit := UInt32.le_iff_toNat_le.mp bound
      split at step <;> rename_i edge
      · subst h; simp only [distance,UInt32.le_iff_toNat_le,step,Nat.zero_le,if_true,Nat.sub_zero]
        split <;> omega
      · have interior := mt UInt32.toNat_inj.mp edge
        simp only [distance,UInt32.le_iff_toNat_le,step]
        split <;> split <;> omega
    obtain ⟨n,last,len,path,done⟩ := ih (distance (successor l h)) (by omega) (successor l h) rfl UInt32.and_le_right
    exact ⟨n+1,last,by omega,.next (ARM64Miss.Miss.of_state s bound vacant found) path,done⟩

/-- The caller needs a represented arena and a successful production
allocation, with no supplied vacancy or sequence of rejected buckets. -/
theorem allocation_path {cap terms variants : UInt32} {fuel : Nat} {l old a}
    (admit : bdd_allocation_fits cap terms variants fuel = some true)
    (built : layout_for cap terms fuel = some l) (s : State l old a) (v lo hi : UInt32) :
    ∃ n last, n ≤ l.umask.toNat ∧ Rejections l a (hashWord v lo hi) v lo hi n
      (hashWord v lo hi &&& l.umask) last ∧
      (entry l a last = 0 ∨ ARM64Hit.Match l a last (hashWord v lo hi) v lo hi) := by
  obtain ⟨k,mask,room⟩ := allocation_mask admit built
  exact bounded_path s mask room _ _ _ _ UInt32.and_le_right

end Oak.BDDUnique.ProbeBound
