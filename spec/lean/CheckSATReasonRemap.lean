import Oak.SATReasonRemap
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.Backtrack Oak.SATPropagation.WatchVisit.Semantics
open Oak.SATPropagation.ReasonRemap

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 4, clause_cap := 3, store_cap := 5,
    reason_at := 4, phase_at := 8, heap_at := 12, heap_pos_at := 16, trail_at := 20,
    lim_at := 24, starts_at := 28, lengths_at := 31, store_at := 34,
    literal_state_at := 39, remap_at := 47, state_at := 50 }

private def put (a : Array UInt32) (base : UInt32) (off : Nat) (v : UInt32) :=
  a.setIfInBounds (base.toNat + off) v

-- x0 is a decision; old clause 2 implies x1 from x0, and old clause 1
-- implies x2 from x1. Variable 3 is off the trail and has a canary reason.
private def historic : Array UInt32 :=
  #[2,2,2,0, SAT_NONE,2,1,19, 0,0,0,0, 0,0,0,0, 0,0,0,0,
    1,3,5,0, 0,0,0,0, 0,1,3, 1,2,2, 7,2,5,0,3, 2,1,2,1,2,1,0,0, 0,0,0,
    0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

-- Clause 0 was deleted, 1 moved to 0, and 2 moved to 1.
private def compacted : Array UInt32 :=
  #[2,2,2,0, SAT_NONE,2,1,19, 0,0,0,0, 0,0,0,0, 0,0,0,0,
    1,3,5,0, 0,0,0,0, 0,2,3, 2,2,2, 2,5,0,3,3, 2,1,2,1,2,1,0,0, SAT_NONE,0,1,
    0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def finalArena := put (put compacted l.reason_at 1 1) l.reason_at 2 0

private theorem three {p : Nat → Prop} (a : p 0) (b : p 1) (c : p 2) (i : Nat) (hi : i < 3) : p i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

private theorem ready : ReasonRemap.Ready l compacted 3 := by
  constructor
  · constructor
    · constructor <;> first | (constructor <;> decide +kernel) | decide +kernel
    all_goals decide +kernel
  · constructor
    · decide +kernel
    · apply three <;> decide +kernel
    · intro i j hi hj
      change i < 3 at hi; change j < 3 at hj
      have a : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have b : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> decide +kernel
  · apply three <;> decide +kernel

private theorem run : sat_remap_reasons_pass l compacted 3 4 = some ((), finalArena) := by decide +kernel

example : sat_remap_reasons_pass l compacted 3 3 = none := by decide +kernel
example : sat_remap_reasons_pass l compacted 0 1 = some ((), compacted) := by decide +kernel

-- A live reason that names a deleted clause becomes the sentinel, and a
-- zero-valued reason is looked up as an ordinary clause index.
private def deleted := put compacted l.reason_at 1 0
example : sat_remap_reasons_pass l deleted 3 4 =
    some ((), put (put deleted l.reason_at 1 SAT_NONE) l.reason_at 2 0) := by decide +kernel

-- Repeating the same variable remaps its reason 2 -> 1 -> 0. Uniqueness
-- of trail variables is needed for the input-snapshot law.
private def repeated := put compacted l.trail_at 2 3
example : sat_remap_reasons_pass l repeated 3 4 = some ((), put repeated l.reason_at 1 0) := by decide +kernel

private theorem result : Remapped l compacted finalArena 3 := by
  obtain ⟨out, exec, h⟩ := ReasonRemap.completes ready 4 (by decide)
  rw [run] at exec
  cases exec
  exact h

example : SATEnqueue.trail l finalArena = [1,3,5] := trail_unchanged ready result
example : finalArena.getD (l.reason_at.toNat+3) 0 = 19 := by decide +kernel

private theorem kept : KeptReasons l historic compacted 3 := by
  constructor
  · decide +kernel
  · decide +kernel
  · apply three <;> decide +kernel
  · apply three <;> decide +kernel
  · apply three
    · exact fun h => False.elim (h rfl)
    all_goals
      intro _
      exact ⟨by decide +kernel, ⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

private theorem ordered : ReasonsOrdered l historic := by
  apply three <;> dsimp only
  · exact fun h => False.elim (h rfl)
  · intro _
    change ClauseFits l historic 2 ∧ SATModel.literal 3 ∈ clauseAt l historic 2 ∧
      ∀ x ∈ clauseAt l historic 2, x ≠ SATModel.literal 3 →
        ∃ j, j < 1 ∧ SATModel.literal (entry l historic j) = RupCheck.negate x
    rw [show clauseAt l historic 2 = [SATModel.literal 0, SATModel.literal 3] by decide +kernel]
    refine ⟨⟨by decide +kernel, by decide +kernel⟩, by simp, ?_⟩
    intro x member other
    rcases List.mem_cons.mp member with rfl | last
    · exact ⟨0, by decide, by decide +kernel⟩
    · exact False.elim (other (List.mem_singleton.mp last))
  · intro _
    change ClauseFits l historic 1 ∧ SATModel.literal 5 ∈ clauseAt l historic 1 ∧
      ∀ x ∈ clauseAt l historic 1, x ≠ SATModel.literal 5 →
        ∃ j, j < 2 ∧ SATModel.literal (entry l historic j) = RupCheck.negate x
    rw [show clauseAt l historic 1 = [SATModel.literal 2, SATModel.literal 5] by decide +kernel]
    refine ⟨⟨by decide +kernel, by decide +kernel⟩, by simp, ?_⟩
    intro x member other
    rcases List.mem_cons.mp member with rfl | last
    · exact ⟨1, by decide, by decide +kernel⟩
    · exact False.elim (other (List.mem_singleton.mp last))

example : reason l finalArena 1 ≠ SAT_NONE ∧ ClauseFits l finalArena (reason l finalArena 1) ∧
    clauseAt l finalArena (reason l finalArena 1) = clauseAt l historic 2 :=
  retained_clause ready result kept 1 (by decide) (by decide +kernel)

example : ReasonsOrdered l finalArena := ReasonRemap.reasons_ordered ready result kept ordered

run_cmd do
  for name in [``ReasonRemap.allocated, ``saved_count, ``ReasonRemap.completes, ``live_reason,
      ``trail_unchanged, ``retained_clause, ``ReasonRemap.reasons_ordered] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
