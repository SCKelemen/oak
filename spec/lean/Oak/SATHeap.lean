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

/-- Old loop, comparing the live child and parent entries at each step. -/
def swapUp (before : Nat → Nat → Bool) : Nat → State → State
  | 0, s => s
  | i+1, s =>
    let p := i / 2
    if before (s.heap (i+1)) (s.heap p) then swapUp before p (swap s (i+1) p) else s
termination_by at_ _ => at_
decreasing_by omega

/-- Remaining iterations after the first parent move. A hole already exists,
    so both stopping branches publish the held variable. -/
def holeUp (before : Nat → Nat → Bool) (held : Nat) : Nat → State → State
  | 0, s => fill s 0 held
  | i+1, s =>
    let p := i / 2
    if before held (s.heap p) then holeUp before held p (slide s (i+1) p)
    else fill s (i+1) held
termination_by at_ _ => at_
decreasing_by omega

/-- The new loop omits publication when no move occurred, including `at = 0`. -/
def heldUp (before : Nat → Nat → Bool) : Nat → State → State
  | 0, s => s
  | i+1, s =>
    let held := s.heap (i+1)
    let p := i / 2
    if before held (s.heap p) then holeUp before held p (slide s (i+1) p) else s

private theorem winning_distinct {before : Nat → Nat → Bool} (strict : ∀ v, before v v = false)
    {a b : Nat} (win : before a b = true) : a ≠ b := by
  rintro rfl
  simp [strict] at win

private theorem swap_first (s : State) (i p : Nat) (diff : s.heap i ≠ s.heap p) :
    swap s i p = fill (slide s i p) p (s.heap i) := by
  apply State.ext
  · rfl
  · funext v
    by_cases hx : v = s.heap i <;> by_cases hy : v = s.heap p <;>
      simp_all [swap, slide, fill, put]

private theorem swap_hole (s : State) (i p held : Nat) (other : p ≠ i)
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
    (held at_ : Nat) (s : State) : swapUp before at_ (fill s at_ held) = holeUp before held at_ s := by
  induction at_ using Nat.strongRecOn generalizing s with
  | ind at_ ih =>
    cases at_ with
    | zero => rw [swapUp, holeUp]
    | succ i =>
      have lt : i / 2 < i+1 := by omega
      have other : i / 2 ≠ i+1 := by omega
      rw [swapUp, holeUp]
      have child : (fill s (i+1) held).heap (i+1) = held := by simp [fill, put]
      have parent : (fill s (i+1) held).heap (i/2) = s.heap (i/2) := by simp [fill, put, other]
      simp only [child, parent]
      split
      next win =>
        rw [swap_hole s (i+1) (i/2) held other (winning_distinct strict win), ih _ lt]
      next => rfl

/-- Dynamic sift equivalence on all entries of both arrays. Strict comparison
    makes the two variables of every actual move distinct. No extra global
    heap-order or inverse-map invariant is required for this equality. -/
theorem sift_agrees (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (at_ : Nat) (s : State) : swapUp before at_ s = heldUp before at_ s := by
  cases at_ with
  | zero => rw [swapUp, heldUp]
  | succ i =>
    rw [swapUp, heldUp]
    split
    next win =>
      rw [swap_first s (i+1) (i/2) (winning_distinct strict win), hole_agrees before strict]
    next => rfl

/-- The source's word arithmetic gives the modeled parent at every guarded
    step, and the one-based inverse position at every in-bounds heap slot. -/
theorem parent_word (i : UInt32) (positive : 0 < i.toNat) :
    ((i - 1) / 2).toNat = (i.toNat - 1) / 2 := by
  have one : (1 : UInt32) ≤ i := UInt32.le_iff_toNat_le.mpr positive
  rw [UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ one]
  rfl

theorem position_word (i : UInt32) (within : i.toNat + 1 < 2^32) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt within]

/-- The production activity ordering breaks ties in favor of the lower variable ID. -/
def satBefore (activity : Nat → Nat) (a b : Nat) : Bool :=
  decide (activity a > activity b ∨ (activity a = activity b ∧ a < b))

theorem sat_sift_agrees (activity : Nat → Nat) (at_ : Nat) (s : State) :
    swapUp (satBefore activity) at_ s = heldUp (satBefore activity) at_ s :=
  sift_agrees _ (by intro v; simp [satBefore]) at_ s

/-- An active slot names a distinct variable and stores its one-based
    position. A variable outside the heap has inverse position zero. -/
def Positions (size : Nat) (s : State) : Prop :=
  ∀ v j, s.pos v = j+1 ↔ j < size ∧ s.heap j = v

private theorem swap_positions (size : Nat) (s : State) (inv : Positions size s)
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
    (size at_ : Nat) (s : State) (within : at_ < size) (inv : Positions size s) :
    Positions size (swapUp before at_ s) := by
  induction at_ using Nat.strongRecOn generalizing s with
  | ind at_ ih =>
    cases at_ with
    | zero => rwa [swapUp]
    | succ i =>
      rw [swapUp]
      split
      next win =>
        exact ih _ (by omega) _ (by omega)
          (swap_positions size s inv _ _ within (by omega) (winning_distinct strict win))
      next => exact inv

theorem heldUp_positions (activity : Nat → Nat) (size at_ : Nat) (s : State)
    (within : at_ < size) (inv : Positions size s) :
    Positions size (heldUp (satBefore activity) at_ s) := by
  rw [← sat_sift_agrees]
  exact swapUp_positions _ (by intro v; simp [satBefore]) _ _ _ within inv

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

end Oak.SATHeap
