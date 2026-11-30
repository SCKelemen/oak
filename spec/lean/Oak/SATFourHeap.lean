import Oak.SATHeap

/-! The four-child decision heap uses the same activity/ID order and the
same held-variable stores as the binary heap. -/
namespace Oak.SATHeap.Four

/-- Only the occupied prefix of the four consecutive child positions participates. -/
def first (i : Nat) := 4*i+1
def limit (n : Nat) := (n+2)/4
def Child (i j : Nat) := first i ≤ j ∧ j < first i + 4

/-- Scan consecutive positions in increasing order, retaining the incumbent
on equal ranks. The incumbent and following positions all belong to one heap. -/
def scan (before : Nat → Nat → Bool) (s : State) (best j : Nat) : Nat → Nat
  | 0 => best
  | left+1 => scan before s (if before (s.heap j) (s.heap best) then j else best) (j+1) left

def bestChild (before : Nat → Nat → Bool) (size i : Nat) (s : State) :=
  scan before s (first i) (first i+1) (min 3 (size-(first i+1)))

theorem child_gt {i j} (h : Child i j) : i < j := by unfold Child first at h; omega
theorem parent_unique {p q j} (ep : Child p j) (eq : Child q j) : p=q := by unfold Child first at *; omega

theorem scan_bounds (before : Nat → Nat → Bool) (s : State) (best j left : Nat) :
    scan before s best j left = best ∨ (j ≤ scan before s best j left ∧ scan before s best j left < j+left) := by
  induction left generalizing best j with
  | zero => exact .inl rfl
  | succ left ih =>
    rw [scan]
    generalize e : (if before (s.heap j) (s.heap best) then j else best) = k
    rcases ih k (j+1) with eq | bounds
    · rw [eq,← e]; split <;> omega
    · exact .inr (by omega)

theorem child_bounds (before : Nat → Nat → Bool) (size i : Nat) (s : State) (live : i < limit size) :
    i < bestChild before size i s ∧ bestChild before size i s < size := by
  have le := scan_bounds before s (first i) (first i+1) (min 3 (size-(first i+1)))
  unfold bestChild
  unfold limit at live
  unfold first at *
  omega

theorem best_is_child (before : Nat → Nat → Bool) (size i : Nat) (s : State) :
    Child i (bestChild before size i s) := by
  have le := scan_bounds before s (first i) (first i+1) (min 3 (size-(first i+1)))
  unfold Child bestChild
  omega

theorem bestChild_congr {before other : Nat → Nat → Bool} {s t : State} {size i : Nat} (live : i < limit size)
    (agree : ∀ j k, j < size → k < size → before (s.heap j) (s.heap k) = other (t.heap j) (t.heap k)) :
    bestChild before size i s = bestChild other size i t := by
  have go (best j left : Nat) (hb : best < size) (suffix_ : j+left ≤ size) :
      scan before s best j left = scan other t best j left := by
    induction left generalizing best j with
    | zero => rfl
    | succ left ih =>
      rw [scan,scan,agree _ _ (by omega) hb]
      apply ih
      · split <;> omega
      · omega
  unfold bestChild
  unfold limit at live
  apply go <;> unfold first <;> omega

private theorem scan_heap_eq {before : Nat → Nat → Bool} {s t : State} (best j left : Nat)
    (same : s.heap best = t.heap best) (suffix_ : ∀ k, j ≤ k → k < j+left → s.heap k = t.heap k) :
    scan before s best j left = scan before t best j left := by
  induction left generalizing best j with
  | zero => rfl
  | succ left ih =>
    rw [scan,scan,same,suffix_ j (by omega) (by omega)]
    apply ih
    · split <;> first | exact same | exact suffix_ j (by omega) (by omega)
    · intro k hk hi; exact suffix_ k (by omega) (by omega)

theorem bestChild_fill (before : Nat → Nat → Bool) (size i held : Nat) (s : State) :
    bestChild before size i (fill s i held) = bestChild before size i s := by
  apply scan_heap_eq
  · exact fill_heap_ne _ _ _ _ (by unfold first; omega)
  · intro k lo _; exact fill_heap_ne _ _ _ _ (by unfold first at lo; omega)

private theorem maximum (activity : Nat → Nat) (s : State) (best j left : Nat) :
    let out := scan (satBefore activity) s best j left
    Dominates activity (s.heap out) (s.heap best) ∧
      ∀ k, j ≤ k → k < j+left → Dominates activity (s.heap out) (s.heap k) := by
  induction left generalizing best j with
  | zero => exact ⟨dominates_refl _ _,by intros; omega⟩
  | succ left ih =>
    simp only [scan]
    let head := if satBefore activity (s.heap j) (s.heap best) then j else best
    obtain ⟨winner,tail⟩ := ih head (j+1)
    have beats : Dominates activity (s.heap head) (s.heap best) ∧ Dominates activity (s.heap head) (s.heap j) := by
      dsimp only [head]; split
      next win => exact ⟨dominates_of_win win,dominates_refl _ _⟩
      next lose => exact ⟨dominates_refl _ _,by simpa [Dominates] using lose⟩
    refine ⟨dominates_trans winner beats.1,?_⟩
    intro k lo hi
    by_cases eq : k=j
    · subst k; exact dominates_trans winner beats.2
    · exact tail _ (by omega) (by omega)

theorem best_dominates (activity : Nat → Nat) (size i : Nat) (s : State) {k : Nat}
    (edge : Child i k) (active : k < size) : Dominates activity (s.heap (bestChild (satBefore activity) size i s)) (s.heap k) := by
  obtain ⟨inc,tail⟩ := maximum activity s (first i) (first i+1) (min 3 (size-(first i+1)))
  by_cases head : k=first i
  · subst k; exact inc
  · unfold Child at edge
    exact tail _ (by omega) (by omega)

/-- Production computes (n+2)/4 and first+4 with UInt32 arithmetic. -/
theorem guard_word (n : UInt32) (room : n.toNat + 2 < 2^32) :
    ((n+2)/4).toNat = limit n.toNat := by
  simp only [UInt32.toNat_div,UInt32.toNat_add,show (2:UInt32).toNat=2 by rfl,Nat.mod_eq_of_lt room]
  rfl

theorem first_word (i n : UInt32) (room : n.toNat+3 < 2^32) (live : i.toNat < limit n.toNat) :
    (i*4+1).toNat = first i.toNat ∧ first i.toNat + 4 < 2^32 := by
  unfold limit at live
  unfold first
  simp (disch := omega) only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_one,show (4:UInt32).toNat=4 by rfl,
    Nat.mod_eq_of_lt]
  omega

/-- Reference downward sift, swapping the selected child with the parent. -/
def swapDown (before : Nat → Nat → Bool) (size i : Nat) (s : State) : State :=
  if _internal : i < limit size then
    let c := bestChild before size i s
    if before (s.heap c) (s.heap i) then swapDown before size c (swap s i c) else s
  else s
termination_by size - i
decreasing_by
  have := child_bounds before size i s _internal
  omega

/-- Every swap keeps the inverse array exact; inactive and empty calls are no-ops. -/
theorem swapDown_positions (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (size i : Nat) (s : State) (inv : Positions size s) :
    Positions size (swapDown before size i s) := by
  rw [swapDown]
  split
  next internal =>
    generalize hc : bestChild before size i s = c
    have bounds := child_bounds before size i s internal
    rw [hc] at bounds
    dsimp only
    split
    next win =>
      exact swapDown_positions before strict size c _ (swap_positions size s inv i c
        (by omega) bounds.2 (winning_distinct strict win).symm)
    next => exact inv
  next => exact inv
termination_by size - i
decreasing_by omega

/-- Membership in the subtree rooted at `root`, including the root itself. -/
inductive Below (root : Nat) : Nat → Prop
  | root : Below root root
  | step {p c} : Below root p → Child p c → Below root c

private theorem below_le {r i : Nat} (h : Below r i) : r ≤ i := by
  induction h with
  | root => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (Nat.le_of_lt (child_gt e))

private theorem below_child {r p : Nat} (h : Below r p) (ne : p ≠ r) :
    ∃ c, Child r c ∧ Below c p := by
  induction h with
  | root => contradiction
  | @step p q hp edge ih =>
    by_cases e : p = r
    · subst p; exact ⟨q, edge, .root⟩
    · obtain ⟨c, ec, hc⟩ := ih e
      exact ⟨c, ec, .step hc edge⟩

def OrderedChildren (activity : Nat → Nat) (size : Nat) (s : State) (p : Nat) : Prop :=
  ∀ c, Child p c → c < size → Dominates activity (s.heap p) (s.heap c)

def OrderedSubtree (activity : Nat → Nat) (size : Nat) (s : State) (root : Nat) : Prop :=
  ∀ p, Below root p → OrderedChildren activity size s p

-- Away from the moving item all edges are ordered. When that item has a
-- parent in the subtree, the parent also dominates the item's children, so
-- any winning child can be promoted without breaking order above the hole.
private structure SiftGap (activity : Nat → Nat) (size root i : Nat) (s : State) : Prop where
  other : ∀ p, Below root p → p ≠ i → OrderedChildren activity size s p
  above : ∀ p, Below root p → Child p i → ∀ c, Child i c → c < size →
    Dominates activity (s.heap p) (s.heap c)

private theorem move_gap {act : Nat → Nat} {n r i c : Nat} {s : State}
    (hi : Below r i) (internal : i < limit n)
    (best : c = bestChild (satBefore act) n i s)
    (wins : satBefore act (s.heap c) (s.heap i) = true) (gap : SiftGap act n r i s) :
    SiftGap act n r c (swap s i c) := by
  have edge : Child i c := best ▸ best_is_child _ _ _ _
  have lt := child_gt edge
  have active : c < n := best ▸ (child_bounds _ _ _ _ internal).2
  have hc : Below r c := .step hi edge
  constructor
  · intro p hp pc k ek live
    by_cases pi : p = i
    · subst p
      rw [swap_here s (Nat.ne_of_lt lt)]
      by_cases kc : k = c
      · subst k; rw [swap_there]; exact dominates_of_win wins
      · rw [swap_else s (Nat.ne_of_gt (child_gt ek)) kc, best]
        exact best_dominates _ _ _ _ ek live
    · rw [swap_else s pi pc]
      have kc : k ≠ c := by
        rintro rfl
        exact pi (parent_unique ek edge)
      by_cases ki : k = i
      · subst k; rw [swap_here s (Nat.ne_of_lt lt)]
        exact gap.above p hp ek c edge active
      · rw [swap_else s ki kc]
        exact gap.other p hp pi k ek live
  · intro p _ ep k ek live
    have hp := parent_unique ep edge
    subst p
    have ck := child_gt ek
    have ki : k ≠ i := by omega
    have kc : k ≠ c := Nat.ne_of_gt ck
    simpa [swap_here s (Nat.ne_of_lt lt), swap_else s ki kc]
      using gap.other c hc (Nat.ne_of_gt lt) k ek live

private theorem close_gap {act : Nat → Nat} {n r i : Nat} {s : State}
    (gap : SiftGap act n r i s) (atNode : OrderedChildren act n s i) : OrderedSubtree act n s r := by
  intro p hp
  by_cases e : p = i
  · simpa [e] using atNode
  · exact gap.other p hp e

private theorem repair_gap (activity : Nat → Nat) (size root i : Nat) (s : State)
    (inside : Below root i) (gap : SiftGap activity size root i s) :
    OrderedSubtree activity size (swapDown (satBefore activity) size i s) root := by
  rw [swapDown]
  split
  next internal =>
    generalize best : bestChild (satBefore activity) size i s = c
    have ec : Child i c := best ▸ best_is_child _ _ _ _
    have bounds := child_bounds (satBefore activity) size i s internal
    rw [best] at bounds
    dsimp only
    split
    next wins =>
      exact repair_gap activity size root c _ (.step inside ec)
        (move_gap inside internal best.symm wins gap)
    next stop =>
      apply close_gap gap
      intro k ek live
      have top := best_dominates activity size i s ek live
      rw [best] at top
      exact dominates_trans (by simpa [Dominates] using stop) top
  next leaf =>
    apply close_gap gap
    intro c ec live
    unfold Child first at ec; unfold limit at leaf; omega
termination_by size - i
decreasing_by omega

/-- Sifting repairs the root of already ordered child subheaps.
    The starting variable may violate the ordering with any of its children. -/
theorem swapDown_repairs (activity : Nat → Nat) (size root : Nat) (s : State)
    (children : ∀ c, Child root c → c < size → OrderedSubtree activity size s c) :
    OrderedSubtree activity size (swapDown (satBefore activity) size root s) root := by
  apply repair_gap _ _ _ _ _ .root
  constructor
  · intro p hp notRoot k ek live
    obtain ⟨c, ec, cp⟩ := below_child hp notRoot
    have hcp := below_le cp
    have hpk := child_gt ek
    exact children c ec (by omega) p cp k ek live
  · intro p hp back
    have h := below_le hp
    have lt := child_gt back
    omega


end Oak.SATHeap.Four
