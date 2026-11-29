import Std

/-! The two representations of upward and downward sifting in `prove/solver/sat.oak`.
Heap positions are zero-based and the inverse array records position plus one.
The two functions here model the separate, in-bounds word regions of the SAT
layout. Equality of a `State` includes every entry of both regions. -/
namespace Oak.SATHeap

@[ext] structure State where
  heap : Nat → Nat
  pos : Nat → Nat

private def put (f : Nat → Nat) (at_ value : Nat) (j : Nat) : Nat :=
  if j = at_ then value else f j

/-- The four ordered stores of `sat_heap_swap`. -/
def swap (s : State) (i p : Nat) : State :=
  let x := s.heap i
  let y := s.heap p
  ⟨put (put s.heap i y) p x, put (put s.pos x (p+1)) y (i+1)⟩

/-- Move the neighboring entry to the hole and publish its new inverse position. -/
def slide (s : State) (i p : Nat) : State :=
  let parent := s.heap p
  ⟨put s.heap i parent, put s.pos parent (i+1)⟩

/-- Fill the remaining hole and publish the held variable's inverse position. -/
def fill (s : State) (i held : Nat) : State :=
  ⟨put s.heap i held, put s.pos held (i+1)⟩

/-- Pairwise-swap reference. The binary case remains the default for the
    earlier heap. The current source uses four children per parent. -/
def swapUp (before : Nat → Nat → Bool) (at_ : Nat) (s : State) (arity : Nat := 2) : State :=
  match at_ with
  | 0 => s
  | i+1 =>
    let p := i / arity
    if before (s.heap (i+1)) (s.heap p) then swapUp before p (swap s (i+1) p) arity else s
termination_by at_
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- Remaining iterations after the first parent move. A hole already exists,
    so both stopping branches publish the held variable. -/
def holeUp (before : Nat → Nat → Bool) (held at_ : Nat) (s : State) (arity : Nat := 2) : State :=
  match at_ with
  | 0 => fill s 0 held
  | i+1 =>
    let p := i / arity
    if before held (s.heap p) then holeUp before held p (slide s (i+1) p) arity
    else fill s (i+1) held
termination_by at_
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- Omit publication when no move occurred, including at the root. -/
def heldUp (before : Nat → Nat → Bool) (at_ : Nat) (s : State) (arity : Nat := 2) : State :=
  match at_ with
  | 0 => s
  | i+1 =>
    let held := s.heap (i+1)
    let p := i / arity
    if before held (s.heap p) then holeUp before held p (slide s (i+1) p) arity else s

theorem winning_distinct {before : Nat → Nat → Bool} (strict : ∀ v, before v v = false)
    {a b : Nat} (win : before a b = true) : a ≠ b := by
  rintro rfl
  simp [strict] at win

theorem swap_first (s : State) (i p : Nat) (diff : s.heap i ≠ s.heap p) :
    swap s i p = fill (slide s i p) p (s.heap i) := by
  apply State.ext
  · rfl
  · funext v
    by_cases hx : v = s.heap i <;> by_cases hy : v = s.heap p <;>
      simp_all [swap, slide, fill, put]

theorem swap_hole (s : State) (i p held : Nat) (other : p ≠ i)
    (diff : held ≠ s.heap p) :
    swap (fill s i held) i p = fill (slide s i p) p held := by
  apply State.ext
  · funext k
    by_cases a : k = i <;> by_cases b : k = p <;> simp_all [swap, slide, fill, put]
  · funext v
    by_cases a : v = held <;> by_cases b : v = s.heap p <;> simp_all [swap, slide, fill, put]

/-- Filling the active hole recovers the state of the old loop on every
    iteration. In particular both loops compare the same child and parent. -/
private theorem hole_agrees (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (held at_ : Nat) (s : State) (arity : Nat) :
    swapUp before at_ (fill s at_ held) arity = holeUp before held at_ s arity := by
  induction at_ using Nat.strongRecOn generalizing s with
  | ind at_ ih =>
    cases at_ with
    | zero => rw [swapUp, holeUp]
    | succ i =>
      have lt := Nat.lt_succ_of_le (Nat.div_le_self i arity)
      have other : i / arity ≠ i+1 := Nat.ne_of_lt lt
      rw [swapUp, holeUp]
      have child : (fill s (i+1) held).heap (i+1) = held := by simp [fill, put]
      have parent : (fill s (i+1) held).heap (i/arity) = s.heap (i/arity) := by simp [fill, put, other]
      simp only [child, parent]
      split
      next win =>
        rw [swap_hole s (i+1) (i/arity) held other (winning_distinct strict win), ih _ lt]
      next => rfl

/-- Dynamic sift equivalence on all entries of both arrays. Strict comparison
    makes the two variables of every actual move distinct. No extra global
    heap-order or inverse-map invariant is required for this equality. -/
theorem sift_agrees (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (at_ : Nat) (s : State) (arity : Nat := 2) : swapUp before at_ s arity = heldUp before at_ s arity := by
  cases at_ with
  | zero => rw [swapUp, heldUp]
  | succ i =>
    rw [swapUp, heldUp]
    split
    next win =>
      rw [swap_first s (i+1) (i/arity) (winning_distinct strict win), hole_agrees before strict]
    next => rfl

/-- The source's word arithmetic gives the modeled parent at every guarded
    step, and the one-based inverse position at every in-bounds heap slot. -/
theorem parent_word (i : UInt32) (positive : 0 < i.toNat) (arity : UInt32 := 2) :
    ((i - 1) / arity).toNat = (i.toNat - 1) / arity.toNat := by
  have one : (1 : UInt32) ≤ i := UInt32.le_iff_toNat_le.mpr positive
  rw [UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ one]
  rfl

theorem position_word (i : UInt32) (within : i.toNat + 1 < 2^32) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt within]

theorem fill_heap_eq (s : State) (at_ held : Nat) : (fill s at_ held).heap at_ = held := by simp [fill,put]

theorem fill_heap_ne (s : State) (at_ held k : Nat) (other : k ≠ at_) :
    (fill s at_ held).heap k = s.heap k := by simp [fill,put,other]

/-- The production activity ordering breaks ties in favor of the lower variable ID. -/
def satBefore (activity : Nat → Nat) (a b : Nat) : Bool :=
  decide (activity a > activity b ∨ (activity a = activity b ∧ a < b))

/-- A single unsigned comparison can combine activity with the reversed variable ID. -/
def packedRank (score id : UInt32) : UInt64 :=
  (score.toUInt64 <<< 32) ||| ((0xffffffff : UInt32) - id).toUInt64

private theorem packedRank_toNat (score id : UInt32) :
    (packedRank score id).toNat = score.toNat * 2^32 + (0xffffffff - id.toNat) := by
  have scoreBound : score.toNat < 2^32 := score.toNat_lt
  have idBound : id.toNat < 2^32 := id.toNat_lt
  have idLe : id ≤ (0xffffffff : UInt32) := UInt32.le_iff_toNat_le.mpr (by
    change id.toNat ≤ 0xffffffff
    omega)
  rw [packedRank, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64, UInt32.toNat_sub_of_le _ _ idLe]
  change ((score.toNat <<< 32) % 2^64 ||| (0xffffffff - id.toNat)) = _
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

/-- For all four input words the rank compares exactly as the source's two comparisons. -/
theorem packedRank_gt_iff (sa a sb b : UInt32) :
    packedRank sa a > packedRank sb b ↔ sa > sb ∨ (sa = sb ∧ a < b) := by
  change packedRank sb b < packedRank sa a ↔ sb < sa ∨ (sa = sb ∧ a < b)
  rw [UInt64.lt_iff_toNat_lt, packedRank_toNat, packedRank_toNat,
    UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
  have aBound : a.toNat < 2^32 := a.toNat_lt
  have bBound : b.toNat < 2^32 := b.toNat_lt
  omega

/-- Connect each packed machine comparison to the comparator in the sift proofs
    when the activity lookup supplies the two score words. -/
theorem packedRank_satBefore (activity : Nat → Nat) (sa a sb b : UInt32)
    (ha : activity a.toNat = sa.toNat) (hb : activity b.toNat = sb.toNat) :
    decide (packedRank sa a > packedRank sb b) = satBefore activity a.toNat b.toNat := by
  simp only [packedRank_gt_iff, satBefore, ha, hb, UInt32.lt_iff_toNat_lt,
    UInt32.toNat_inj]

theorem sat_sift_agrees (activity : Nat → Nat) (at_ : Nat) (s : State) (arity : Nat := 2) :
    swapUp (satBefore activity) at_ s arity = heldUp (satBefore activity) at_ s arity :=
  sift_agrees _ (by intro v; simp [satBefore]) at_ s arity

/-- An active slot names a distinct variable and stores its one-based
    position. A variable outside the heap has inverse position zero. -/
def Positions (size : Nat) (s : State) : Prop :=
  ∀ v j, s.pos v = j+1 ↔ j < size ∧ s.heap j = v

theorem swap_positions (size : Nat) (s : State) (inv : Positions size s)
    (i p : Nat) (hi : i < size) (hp : p < size) (diff : s.heap i ≠ s.heap p) :
    Positions size (swap s i p) := by
  intro v j
  have old := inv v j
  have xi := (inv (s.heap i) i).2 ⟨hi, rfl⟩
  have yp := (inv (s.heap p) p).2 ⟨hp, rfl⟩
  by_cases vi : v = s.heap i <;> by_cases vp : v = s.heap p <;>
    by_cases ji : j = i <;> by_cases jp : j = p <;>
    simp_all [swap, put] <;> omega

private theorem swapUp_positions (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (size at_ : Nat) (s : State) (within : at_ < size) (inv : Positions size s) (arity : Nat) :
    Positions size (swapUp before at_ s arity) := by
  induction at_ using Nat.strongRecOn generalizing s with
  | ind at_ ih =>
    cases at_ with
    | zero => rwa [swapUp]
    | succ i =>
      have smaller := Nat.lt_succ_of_le (Nat.div_le_self i arity)
      rw [swapUp]
      split
      next win =>
        exact ih _ (by omega) _ (by omega)
          (swap_positions size s inv _ _ within (by omega) (winning_distinct strict win))
      next => exact inv

theorem heldUp_positions (activity : Nat → Nat) (size at_ : Nat) (s : State)
    (within : at_ < size) (inv : Positions size s) (arity : Nat := 2) :
    Positions size (heldUp (satBefore activity) at_ s arity) := by
  rw [← sat_sift_agrees activity at_ s arity]
  exact swapUp_positions _ (by intro v; simp [satBefore]) _ _ _ within inv arity

/-- The source takes the left child unless the right child exists and outranks it. -/
def bestChild (before : Nat → Nat → Bool) (size i : Nat) (s : State) : Nat :=
  let left := 2*i + 1
  let right := left + 1
  if right < size ∧ before (s.heap right) (s.heap left) = true then right else left

private theorem child_bounds (before : Nat → Nat → Bool) (size i : Nat) (s : State)
    (internal : i < size / 2) :
    i < bestChild before size i s ∧ bestChild before size i s < size := by
  simp only [bestChild]
  split <;> omega

private theorem bestChild_fill (before : Nat → Nat → Bool) (size i held : Nat) (s : State) :
    bestChild before size i (fill s i held) = bestChild before size i s := by
  simp [bestChild, fill, put, show 2*i+1 ≠ i by omega, show 2*i+1+1 ≠ i by omega]

/-- Reference downward sift, swapping the selected child with the parent. -/
def swapDown (before : Nat → Nat → Bool) (size i : Nat) (s : State) : State :=
  if _internal : i < size / 2 then
    let c := bestChild before size i s
    if before (s.heap c) (s.heap i) then swapDown before size c (swap s i c) else s
  else s
termination_by size - i
decreasing_by
  have := child_bounds before size i s _internal
  omega

/-- Continue after a child has moved up, publishing the held entry at the final hole. -/
def holeDown (before : Nat → Nat → Bool) (size held i : Nat) (s : State) : State :=
  if _internal : i < size / 2 then
    let c := bestChild before size i s
    if before (s.heap c) held then holeDown before size held c (slide s i c) else fill s i held
  else fill s i held
termination_by size - i
decreasing_by
  have := child_bounds before size i s _internal
  omega

/-- A leaf, empty heap or already-correct root incurs no stores. -/
def heldDown (before : Nat → Nat → Bool) (size i : Nat) (s : State) : State :=
  if i < size / 2 then
    let c := bestChild before size i s
    if before (s.heap c) (s.heap i) then holeDown before size (s.heap i) c (slide s i c) else s
  else s

private theorem holeDown_agrees (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (size held i : Nat) (s : State) :
    swapDown before size i (fill s i held) = holeDown before size held i s := by
  rw [swapDown, holeDown]
  by_cases internal : i < size / 2
  · simp only [dif_pos internal, bestChild_fill]
    generalize hc : bestChild before size i s = c
    have bounds := child_bounds before size i s internal
    rw [hc] at bounds
    have parent : (fill s i held).heap i = held := by simp [fill, put]
    have child : (fill s i held).heap c = s.heap c := by simp [fill, put, Nat.ne_of_gt bounds.1]
    simp only [parent, child]
    split
    next win =>
      rw [swap_hole s i c held (Nat.ne_of_gt bounds.1) (winning_distinct strict win).symm,
          holeDown_agrees before strict size held c (slide s i c)]
    next => rfl
  · simp [internal]
termination_by size - i
decreasing_by omega

/-- Exact equality of both arrays, including inactive slots and absent variables.
    Strictness is enough; a heap-order assumption is unnecessary for equivalence. -/
theorem siftDown_agrees (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (size i : Nat) (s : State) : swapDown before size i s = heldDown before size i s := by
  rw [swapDown, heldDown]
  by_cases internal : i < size / 2
  · simp only [dif_pos internal, if_pos internal]
    split
    next win => rw [swap_first _ _ _ (winning_distinct strict win).symm, holeDown_agrees before strict]
    next => rfl
  · simp [internal]

theorem sat_siftDown_agrees (activity : Nat → Nat) (size i : Nat) (s : State) :
    swapDown (satBefore activity) size i s = heldDown (satBefore activity) size i s :=
  siftDown_agrees _ (by intro v; simp [satBefore]) size i s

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

theorem heldDown_positions (activity : Nat → Nat) (size i : Nat) (s : State)
    (inv : Positions size s) : Positions size (heldDown (satBefore activity) size i s) := by
  rw [← sat_siftDown_agrees]
  exact swapDown_positions _ (by intro v; simp [satBefore]) size i s inv

/-- For a live iteration, both child computations fit the source's UInt32
    arithmetic, including computing a missing right child's index for the test. -/
theorem children_word (i size : UInt32) (internal : i.toNat < size.toNat / 2) :
    (i*2+1).toNat = 2*i.toNat+1 ∧ (i*2+1+1).toNat = 2*i.toNat+2 := by
  have limit := size.toNat_lt
  have h0 : i.toNat * 2 < 2^32 := by omega
  have h1 : i.toNat * 2 + 1 < 2^32 := by omega
  have h2 : i.toNat * 2 + 1 + 1 < 2^32 := by omega
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_one, show (2 : UInt32).toNat = 2 by rfl,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega


/-- The edges of the zero-based binary heap. -/
def Child (p c : Nat) : Prop := c = 2*p + 1 ∨ c = 2*p + 2

private theorem child_gt {p c : Nat} (edge : Child p c) : p < c := by
  rcases edge with h | h <;> omega

private theorem parent_unique {p q c : Nat} (ep : Child p c) (eq : Child q c) : p = q := by
  rcases ep with h | h <;> rcases eq with k | k <;> omega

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

/-- Higher activity dominates lower activity, with lower IDs winning ties. -/
def Dominates (activity : Nat → Nat) (a b : Nat) : Prop := satBefore activity b a = false

theorem dominates_refl (activity : Nat → Nat) (v : Nat) : Dominates activity v v := by
  simp [Dominates, satBefore]

theorem dominates_trans {activity : Nat → Nat} {a b c : Nat}
    (ab : Dominates activity a b) (bc : Dominates activity b c) : Dominates activity a c := by
  simp [Dominates, satBefore] at *
  omega

theorem dominates_of_win {activity : Nat → Nat} {a b : Nat}
    (h : satBefore activity a b = true) : Dominates activity a b := by
  simp [Dominates, satBefore] at *
  omega

private theorem best_is_child (before : Nat → Nat → Bool) (size i : Nat) (s : State) :
    Child i (bestChild before size i s) := by
  simp only [bestChild, Child]
  split <;> omega

private theorem best_dominates (activity : Nat → Nat) (size i : Nat) (s : State)
    {k : Nat} (ek : Child i k) (lk : k < size) :
    Dominates activity (s.heap (bestChild (satBefore activity) size i s)) (s.heap k) := by
  simp only [bestChild]
  split
  next right =>
    rcases ek with rfl | rfl
    · exact dominates_of_win right.2
    · exact dominates_refl _ _
  next left =>
    rcases ek with rfl | rfl
    · exact dominates_refl _ _
    · simpa [Dominates] using (show ¬ satBefore activity (s.heap (2*i+2)) (s.heap (2*i+1)) = true
        from fun wins => left ⟨lk, wins⟩)

theorem swap_here (s : State) {i c : Nat} (ne : i ≠ c) :
    (swap s i c).heap i = s.heap c := by simp [swap, put, ne]

theorem swap_there (s : State) (i c : Nat) : (swap s i c).heap c = s.heap i := by
  simp [swap, put]

theorem swap_else (s : State) {i c k : Nat} (hi : k ≠ i) (hc : k ≠ c) :
    (swap s i c).heap k = s.heap k := by simp [swap, put, hi, hc]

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
    (hi : Below r i) (internal : i < n/2)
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
    rcases ec with eq | eq <;> omega
termination_by size - i
decreasing_by omega

/-- Sifting repairs the root of two already ordered child subheaps.
    No relation between the starting variable and either child is assumed. -/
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

theorem heldDown_repairs (activity : Nat → Nat) (size root : Nat) (s : State)
    (children : ∀ c, Child root c → c < size → OrderedSubtree activity size s c) :
    OrderedSubtree activity size (heldDown (satBefore activity) size root s) root := by
  rw [← sat_siftDown_agrees]
  exact swapDown_repairs _ _ _ _ children


/-- The exact path visited by the reference sift. The child is visited only
    when it outranks the parent, in the state after their swap. -/
inductive Visited (before : Nat → Nat → Bool) (size : Nat) : Nat → State → Nat → Prop
  | here (i s) : Visited before size i s i
  | descend {i s c k} (active : i < size/2) (chosen : c = bestChild before size i s)
      (wins : before (s.heap c) (s.heap i) = true)
      (rest : Visited before size c (swap s i c) k) : Visited before size i s k

/-- Every off-path slot retains its variable; every variable absent from the
    path retains its original inverse-map entry, even outside the live heap. -/
theorem swapDown_frame (before : Nat → Nat → Bool) (size i : Nat) (s : State) (j v : Nat) :
    (¬ Visited before size i s j → (swapDown before size i s).heap j = s.heap j) ∧
    ((∀ k, Visited before size i s k → s.heap k ≠ v) →
      (swapDown before size i s).pos v = s.pos v) := by
  rw [swapDown]
  split
  next active =>
    generalize best : bestChild before size i s = c
    have bounds := child_bounds before size i s active
    rw [best] at bounds
    dsimp only
    split
    next wins =>
      have follow := fun {k} (hk : Visited before size c (swap s i c) k) =>
        Visited.descend active best.symm wins hk
      have visitsC := follow (.here c (swap s i c))
      have ih := swapDown_frame before size c (swap s i c) j v
      constructor
      · intro off
        apply (ih.1 (fun hj => off (follow hj))).trans
        have ji : j ≠ i := by rintro rfl; exact off (.here _ _)
        have jc : j ≠ c := by rintro rfl; exact off visitsC
        exact swap_else s ji jc
      · intro off
        have iv := off i (.here i s)
        have cv := off c visitsC
        rw [ih.2]
        · simp [swap, put, Ne.symm iv, Ne.symm cv]
        · intro k hk
          by_cases ki : k = i
          · subst k; rwa [swap_here _ (Nat.ne_of_lt bounds.1)]
          by_cases kc : k = c
          · subst k; rwa [swap_there]
          · rw [swap_else _ ki kc]
            exact off k (follow hk)
    next => exact ⟨fun _ => rfl, fun _ => rfl⟩
  next => exact ⟨fun _ => rfl, fun _ => rfl⟩
termination_by size - i
decreasing_by omega

theorem heldDown_frame (activity : Nat → Nat) (size i : Nat) (s : State) (j v : Nat) :
    (¬ Visited (satBefore activity) size i s j →
      (heldDown (satBefore activity) size i s).heap j = s.heap j) ∧
    ((∀ k, Visited (satBefore activity) size i s k → s.heap k ≠ v) →
      (heldDown (satBefore activity) size i s).pos v = s.pos v) := by
  rw [← sat_siftDown_agrees]
  exact swapDown_frame _ _ _ _ _ _


/-- All live children follow their parent's priority for the given branching factor. -/
def HeapOrdered (activity : Nat → Nat) (arity size : Nat) (s : State) : Prop :=
  ∀ k, 0 < k → k < size → Dominates activity (s.heap ((k-1)/arity)) (s.heap k)

private theorem upParent_lt (arity k : Nat) (positive : 0 < k) : (k-1)/arity < k :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

/-- Only the edge entering the moving node may be unordered. Its parent can
    safely slide down because it dominates every child of the moving node. -/
private structure UpGap (act : Nat → Nat) (arity size i : Nat) (s : State) : Prop where
  other : ∀ k, 0 < k → k < size → k ≠ i → Dominates act (s.heap ((k-1)/arity)) (s.heap k)
  bridge : ∀ k, 0 < i → 0 < k → k < size → (k-1)/arity = i →
    Dominates act (s.heap ((i-1)/arity)) (s.heap k)

private theorem move_up_gap {act : Nat → Nat} {d n i : Nat} {s : State}
    (live : i < n) (positive : 0 < i) (gap : UpGap act d n i s)
    (wins : satBefore act (s.heap i) (s.heap ((i-1)/d)) = true) :
    UpGap act d n ((i-1)/d) (swap s i ((i-1)/d)) := by
  let p := (i-1)/d
  have pi : p < i := upParent_lt d i positive
  have ip : i ≠ p := Nat.ne_of_gt pi
  have higher := dominates_of_win wins
  change UpGap act d n p (swap s i p)
  constructor
  · intro k hk alive kp
    by_cases ki : k = i
    · subst k
      change Dominates act ((swap s i p).heap p) ((swap s i p).heap i)
      simpa only [swap_there, swap_here s ip] using higher
    rw [swap_else s ki kp]
    by_cases parentI : (k-1)/d = i
    · rw [parentI, swap_here s ip]
      exact gap.bridge k positive hk alive parentI
    by_cases parentP : (k-1)/d = p
    · rw [parentP, swap_there]
      have ord := gap.other k hk alive ki
      rw [parentP] at ord
      exact dominates_trans higher ord
    · rw [swap_else s parentI parentP]
      exact gap.other k hk alive ki
  · intro k hp hk alive pk
    have grand : (p-1)/d < p := upParent_lt d p hp
    rw [swap_else s (Nat.ne_of_lt (Nat.lt_trans grand pi)) (Nat.ne_of_lt grand)]
    have ordered := gap.other p hp (by omega) (Nat.ne_of_lt pi)
    by_cases ki : k = i
    · subst k
      rwa [swap_here s ip]
    · have kp : k ≠ p := by have := upParent_lt d k hk; omega
      rw [swap_else s ki kp]
      exact dominates_trans ordered (pk ▸ gap.other k hk alive ki)

private theorem swapUp_closes_gap (act : Nat → Nat) (d n i : Nat) (s : State)
    (live : i < n) (gap : UpGap act d n i s) :
    HeapOrdered act d n (swapUp (satBefore act) i s d) := by
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    cases i with
    | zero =>
      rw [swapUp]
      exact fun k hk alive => gap.other k hk alive (Nat.ne_of_gt hk)
    | succ i =>
      rw [swapUp]
      split
      next wins =>
        have smaller := Nat.lt_succ_of_le (Nat.div_le_self i d)
        exact ih _ smaller _ (Nat.lt_trans smaller live) (move_up_gap live (by omega) gap wins)
      next stops =>
        intro k hk alive
        by_cases ki : k = i+1
        · subst k
          simpa [Dominates] using stops
        · exact gap.other k hk alive ki

/-- Appending a variable to an ordered heap and sifting it up restores the
    priority order on every live edge, including ties in activity. -/
theorem heldUp_insert_ordered (activity : Nat → Nat) (arity size : Nat) (s : State)
    (ordered : HeapOrdered activity arity size s) :
    HeapOrdered activity arity (size+1) (heldUp (satBefore activity) size s arity) := by
  rw [← sat_sift_agrees activity size s arity]
  apply swapUp_closes_gap _ _ _ _ _ (by omega)
  constructor
  · intro k positive live other
    exact ordered k positive (by omega)
  · intro k _ positive live parent
    have := upParent_lt arity k positive
    omega

/-- Following parent edges to the root bounds every live variable by that root. -/
theorem HeapOrdered.root_dominates {activity : Nat → Nat} {arity size : Nat} {s : State}
    (ordered : HeapOrdered activity arity size s) (k : Nat) (live : k < size) :
    Dominates activity (s.heap 0) (s.heap k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases zero : k = 0
    · subst k
      exact dominates_refl _ _
    · have positive : 0 < k := by omega
      have parent := upParent_lt arity k positive
      exact dominates_trans (ih _ parent (by omega)) (ordered k positive live)

/-- Two nonempty ordered heaps over the same variables choose the same root.
    Their arities, sizes, and physical slot orders may differ. -/
theorem root_eq_of_same_members {activity : Nat → Nat} {d e n m : Nat} {s t : State}
    (left : HeapOrdered activity d n s) (right : HeapOrdered activity e m t)
    (nonempty : 0 < n)
    (members : ∀ v, (∃ i, i < n ∧ s.heap i = v) ↔ (∃ j, j < m ∧ t.heap j = v)) :
    s.heap 0 = t.heap 0 := by
  obtain ⟨j, hj, ej⟩ := (members (s.heap 0)).mp ⟨0, nonempty, rfl⟩
  obtain ⟨i, hi, ei⟩ := (members (t.heap 0)).mpr ⟨0, by omega, rfl⟩
  have lr := left.root_dominates i hi
  have rl := right.root_dominates j hj
  rw [ei] at lr
  rw [ej] at rl
  simp [Dominates, satBefore] at lr rl
  omega

end Oak.SATHeap
