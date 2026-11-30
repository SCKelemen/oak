import Oak.SATBacktrack
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.Backtrack Oak.SATPropagation.WatchVisit.Semantics

-- Four equal-priority variables. The extracted upward sift moves variable 1
-- from slot 3 straight to slot 0 and updates only the two inverse entries.
private def siftArena : Array UInt32 := #[0,0,0,0,0,0, 5,4,2,1, 0,4,3,0,2,1]
example : sat_heap_up siftArena 6 10 0 3 3 =
    some ((), #[0,0,0,0,0,0, 1,4,2,5, 0,1,3,0,2,4]) := by decide +kernel
example : sat_heap_up siftArena 6 10 0 3 1 = none := by decide +kernel

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 5, clause_cap := 2, store_cap := 7,
    level_at := 5, reason_at := 10, phase_at := 15, activity_at := 20,
    heap_at := 25, heap_pos_at := 30, trail_at := 35, lim_at := 40,
    starts_at := 45, lengths_at := 47, store_at := 49, state_at := 56 }

private def before : Array UInt32 :=
  #[2,2,1,2,0,                     -- assignments of variables 0 through 4
    0,1,2,3,0,                     -- levels
    SAT_NONE,0,1,SAT_NONE,SAT_NONE, -- reasons: x1 is implied by x0
    1,1,1,0,0,                     -- old saved phases
    0,2,1,10,5,                    -- activities
    4,2,0,0,0,                     -- heap of two, then unused slots
    0,0,2,0,1,                     -- inverse positions
    1,3,4,7,0,                     -- trail: x0, x1, ¬x2, x3
    1,2,3,4,0,                     -- decision boundaries
    0,2, 2,2,                      -- starts, lengths
    0,3,2,4,0,0,0,                 -- clauses [¬x0,x1] and [¬x1,¬x2]
    0,0,0,4,1,3,0,0,0,0,           -- count, qhead, current level
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0] -- heap length at +34

private def after : Array UInt32 := Id.run do
  -- x3 was absent, so it moves ahead of x4; x2 already had a heap position.
  let a := (((before.setIfInBounds 25 3).setIfInBounds 27 4).setIfInBounds 33 1).setIfInBounds 34 3
  let a := (((a.setIfInBounds 3 0).setIfInBounds 18 1).setIfInBounds 2 0).setIfInBounds 17 0
  let a := (a.setIfInBounds 12 SAT_NONE).setIfInBounds 90 3
  return ((a.setIfInBounds 59 2).setIfInBounds 60 2).setIfInBounds 61 1

private theorem four {p : Nat → Prop} (z : p 0) (one : p 1) (two : p 2) (three : p 3) (i : Nat) (hi : i < 4) : p i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

private theorem ready : Ready l before 1 := by
  constructor
  · constructor <;> first | (constructor <;> decide +kernel) | decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · constructor
    · decide +kernel
    · exact four (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro i j hi hj
      change i < 4 at hi; change j < 4 at hj
      have x : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have y : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases x with rfl | rfl | rfl | rfl <;> rcases y with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro i hi
    change i.toNat < 2 at hi
    have x : i.toNat = 0 ∨ i.toNat = 1 := by omega
    rcases x with z | z
    · obtain rfl : i = 0 := UInt32.toNat_inj.mp z; decide +kernel
    · obtain rfl : i = 1 := UInt32.toNat_inj.mp z; decide +kernel
  · decide +kernel

private theorem run : sat_backtrack l before 1 6 = some ((), after) := by decide +kernel

example : sat_backtrack l before 3 0 = some ((), before) := by decide +kernel
example : sat_backtrack l before 4 0 = some ((), before) := by decide +kernel
example : sat_backtrack l before 1 1 = none := by decide +kernel

-- Dropping no entries while lowering the level still resets qhead to the limit.
private def emptyCut := before.setIfInBounds 42 4
example : sat_backtrack l emptyCut 2 1 = some ((), (emptyCut.setIfInBounds 60 4).setIfInBounds 61 2) := by decide +kernel

private theorem rollback : Backtracked l before after 1 := active ready (by decide +kernel) run

example : SATEnqueue.trail l after = [1,3] := trail_prefix ready rollback

private theorem covered : TrailCovers l before := by
  intro v hv live
  change v < 5 at hv
  have alternatives : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨3, by decide, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬(value l before 4 = 1 ∨ value l before 4 = 2)) live)

example : TrailCovers l after := trail_covers ready rollback covered

-- When all variables already have heap positions, a full heap needs zero
-- free slots. Both discarded variables follow the no-insertion branch.
private def fullHeap : Array UInt32 := Id.run do
  let a := ((((before.setIfInBounds 25 3).setIfInBounds 26 4).setIfInBounds 27 2).setIfInBounds 28 0).setIfInBounds 29 1
  let a := (((a.setIfInBounds 30 4).setIfInBounds 31 5).setIfInBounds 32 3).setIfInBounds 33 1
  return (a.setIfInBounds 34 2).setIfInBounds 90 5

example : needed l fullHeap 2 2 = 0 ∧ (heapCount l fullHeap).toNat = 5 := by decide +kernel
example : sat_backtrack l fullHeap 1 3 = some ((), Id.run do
    let a := (((fullHeap.setIfInBounds 3 0).setIfInBounds 18 1).setIfInBounds 2 0).setIfInBounds 17 0
    let a := (a.setIfInBounds 12 SAT_NONE).setIfInBounds 59 2
    return (a.setIfInBounds 60 2).setIfInBounds 61 1) := by decide +kernel

private theorem ordered : ReasonsOrdered l before := by
  apply four <;> dsimp only
  · intro why; exact False.elim (why rfl)
  · intro _
    change ClauseFits l before 0 ∧ SATModel.literal 3 ∈ clauseAt l before 0 ∧
      ∀ x ∈ clauseAt l before 0, x ≠ SATModel.literal 3 →
        ∃ j, j < 1 ∧ SATModel.literal (entry l before j) = RupCheck.negate x
    rw [show clauseAt l before 0 = [SATModel.literal 0, SATModel.literal 3] by decide +kernel]
    refine ⟨by constructor <;> decide +kernel, by simp, ?_⟩
    intro x mem ne
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨0, by decide, by decide +kernel⟩
    · exact False.elim (ne (List.mem_singleton.mp tail))
  · intro _
    change ClauseFits l before 1 ∧ SATModel.literal 4 ∈ clauseAt l before 1 ∧
      ∀ x ∈ clauseAt l before 1, x ≠ SATModel.literal 4 →
        ∃ j, j < 2 ∧ SATModel.literal (entry l before j) = RupCheck.negate x
    rw [show clauseAt l before 1 = [SATModel.literal 2, SATModel.literal 4] by decide +kernel]
    refine ⟨by constructor <;> decide +kernel, by simp, ?_⟩
    intro x mem ne
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨1, by decide, by decide +kernel⟩
    · exact False.elim (ne (List.mem_singleton.mp tail))
  · intro why; exact False.elim (why rfl)

example : ReasonsOrdered l after := reasons_ordered ready rollback ordered

run_cmd do
  for name in [``Backtrack.insert, ``insert_total, ``inactive, ``active, ``completes, ``trail_prefix, ``trail_covers, ``retained_variable, ``reasons_ordered] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
