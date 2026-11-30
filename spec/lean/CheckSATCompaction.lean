import Oak.SATCompaction
import Lean

set_option maxRecDepth 2048

open Oak Oak.SATPropagation Oak.SATPropagation.Backtrack Oak.SATPropagation.WatchVisit.Semantics
open Oak.SATPropagation.Compaction

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 3, clause_cap := 5, store_cap := 15,
    reason_at := 3, phase_at := 6, heap_at := 9, heap_pos_at := 12,
    trail_at := 15, lim_at := 18, starts_at := 24, lengths_at := 29, ids_at := 34,
    store_at := 39, literal_state_at := 54, remap_at := 60, lock_at := 65, cact_at := 70, state_at := 75 }

-- Clause 1 implies x1 from x0, and clause 4 implies x2 from x1.
-- Clauses 0 and 3 are eligible for reduction, with activities 0 and 20.
private def original : Array UInt32 :=
  #[2,2,2, SAT_NONE,1,4, 0,0,0, 0,0,0, 0,0,0, 1,3,5, 0,0,0,0,0,0,
    0,3,9,10,13, 3,5,0,3,2, 10,121,39,78,9,
    5,2,1,0,3,0,0,0,71,72,1,3,4,2,5, -- literal store, with gaps at 8 and 9
    2,1,2,1,2,1, -- signed states for the three assigned variables
    80,81,82,83,84, 0,0,0,0,0, 0,9,8,20,13,
    5,15,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def marked := ((original.setIfInBounds 65 2).setIfInBounds 66 1).setIfInBounds 69 1

-- The first move overlaps: [3,8) moves to [0,5). The empty kept row
-- retains certificate ID 39. The old literal-store tail is left intact.
private def expected : Array UInt32 :=
  #[2,2,2, SAT_NONE,1,4, 0,0,0, 0,0,0, 0,0,0, 1,3,5, 0,0,0,0,0,0,
    0,5,5,8,13, 5,0,3,2,2, 121,39,78,9,9,
    0,3,0,0,0,1,3,4,2,5,1,3,4,2,5,
    2,1,2,1,2,1,
    SAT_NONE,0,1,2,3, 2,1,0,0,1, 4,4,10,6,13,
    4,10,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private theorem five {p : Nat → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4)
    (i : Nat) (hi : i<5) : p i := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem three {p : Nat → Prop} (a : p 0) (b : p 1) (c : p 2) (i : Nat) (hi : i<3) : p i := by
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> assumption

private theorem layout : Backtrack.Layout l := by
  constructor <;> first | (constructor <;> decide +kernel) | decide +kernel

private theorem locksReady : ReduceLocks.Ready l original := by
  constructor
  · exact ⟨layout,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · constructor
    · decide +kernel
    · apply three <;> decide +kernel
    · intro i j hi hj
      change i<3 at hi; change j<3 at hj
      have a : i=0 ∨ i=1 ∨ i=2 := by omega
      have b : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> decide +kernel
  · apply three <;> decide +kernel

private theorem markRun : sat_reduce_marks l original 6=some ((),marked) := by decide +kernel

private theorem policy : ReduceLocks.Protected l original marked := by
  obtain ⟨a,h,p⟩ := ReduceLocks.completes locksReady 6 (by decide +kernel)
  rw [markRun] at h; cases h; exact p

private theorem ready : Compaction.Ready l marked 5 := by
  constructor
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · apply five <;> decide +kernel
  · intro i hi
    change i+1<5 at hi
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem compactRun : sat_compact_clauses_pass l marked 5 21=some ((),expected) := by decide +kernel

private theorem rows : Compacted l marked expected 5 := by
  obtain ⟨a,h,p⟩ := compact ready 21 (by decide +kernel)
  rw [compactRun] at h; cases h; exact p

-- Insufficient fuel is observable inside the overlapping copy, even
-- though there are just five clause rows in total.
example : sat_compact_clauses_pass l marked 5 6=none := by decide +kernel

example : ReasonRemap.KeptReasons l original expected 3 :=
  protected_reasons locksReady policy ⟨fun _ _ => rfl,rfl⟩ ready rows

-- The reason table itself is remapped only by the following extracted loop.
private def finalArena := (expected.setIfInBounds 4 0).setIfInBounds 5 3
private theorem remapRun : sat_remap_reasons_pass l expected 3 4=some ((),finalArena) := by decide +kernel

private theorem ordered : ReasonsOrdered l original := by
  apply three <;> dsimp only
  · exact fun h => False.elim (h rfl)
  · intro _
    change ClauseFits l original 1 ∧ SATModel.literal 3 ∈ clauseAt l original 1 ∧
      ∀ x ∈ clauseAt l original 1, x ≠ SATModel.literal 3 → ∃ j, j < 1 ∧
        SATModel.literal (entry l original j)=RupCheck.negate x
    rw [show clauseAt l original 1 = [SATModel.literal 0,SATModel.literal 3,SATModel.literal 0,
      SATModel.literal 0,SATModel.literal 0] by decide +kernel]
    refine ⟨⟨by decide +kernel,by decide +kernel⟩,by simp,?_⟩
    intro x member other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    have same : x=SATModel.literal 0 := by rcases member with h|h|h|h|h <;> first | exact h | contradiction
    subst x; exact ⟨0,by decide,by decide +kernel⟩
  · intro _
    change ClauseFits l original 4 ∧ SATModel.literal 5 ∈ clauseAt l original 4 ∧
      ∀ x ∈ clauseAt l original 4, x ≠ SATModel.literal 5 → ∃ j, j < 2 ∧
        SATModel.literal (entry l original j)=RupCheck.negate x
    rw [show clauseAt l original 4 = [SATModel.literal 2,SATModel.literal 5] by decide +kernel]
    refine ⟨⟨by decide +kernel,by decide +kernel⟩,by simp,?_⟩
    intro x member other; rcases List.mem_cons.mp member with rfl|last
    · exact ⟨1,by decide,by decide +kernel⟩
    · exact False.elim (other (List.mem_singleton.mp last))

example : ReasonsOrdered l finalArena := by
  obtain ⟨a,h,_,p⟩ := protected_ordered locksReady policy ⟨fun _ _ => rfl,rfl⟩ ready rows ordered 4 (by decide +kernel)
  rw [show SATEnqueue.trailCount l original=3 by decide +kernel,remapRun] at h
  cases h; exact p

-- A zero-clause pass publishes zero sizes. A single surviving clause at
-- offset zero copies onto itself and retains its certificate ID.
example : sat_compact_clauses_pass l original 0 1 =
    some ((),(original.setIfInBounds 75 0).setIfInBounds 76 0) := by decide +kernel
example : (sat_compact_clauses_pass l original 1 5).map (fun v =>
    (read l v.2 .ids 0, read l v.2 .literals 0, state l v.2 0, state l v.2 1)) = some (10,5,1,3) := by decide +kernel

-- A running solver with pending clause zero retains the original rows. The
-- same arena admits preprocessing once the pending slot holds SAT_NONE.
example : sat_preprocessing_open l original 0 = some (false, original) := by decide +kernel
example : let clear := original.setIfInBounds 77 SAT_NONE
          sat_preprocessing_open l clear 0 = some (true, clear) := by decide +kernel
example : let stopped := (original.setIfInBounds 77 SAT_NONE).setIfInBounds 83 1
          sat_preprocessing_open l stopped 0 = some (false, stopped) := by decide +kernel

run_cmd do
  for name in [``preprocessing_guard, ``pending_preserves_arena, ``Compaction.allocated, ``copy_loop, ``compact, ``survivor, ``kept_reasons, ``protected_reasons, ``protected_ordered] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
