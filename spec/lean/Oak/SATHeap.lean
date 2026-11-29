import Std

/-! The two representations of `sat_heap_up` in `prove/solver/sat.oak`.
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

/-- Move the parent to the child slot and publish its new inverse position. -/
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

end Oak.SATHeap
