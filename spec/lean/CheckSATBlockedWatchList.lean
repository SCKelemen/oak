import Oak.SATBlockedWatchList
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.BlockedWatchList
open Oak.SATPropagation.WatchVisit Oak.SATPropagation.WatchVisit.Semantics
open Oak.SATPropagation.WatchSearch.Relocation

namespace Checks

private def layout : SatLayout :=
  { (default : SatLayout) with
    vars := 4, clause_cap := 3, store_cap := 7, level_at := 5, reason_at := 10, trail_at := 15,
    starts_at := 20, lengths_at := 23, store_at := 26, watch_head_at := 33, watch_next_at := 43,
    watch_block_at := 49, remap_at := 55, state_at := 58 }

/-- Three watches on ¬x0. Their blockers are x1, x1, x2. The middle clause
also contains free x3. The queue holds x0 followed by x2, whose list is empty. -/
private def input : Array UInt32 :=
  #[2,2,2,0,0,                                 -- assignments
    0,0,0,0,0, 0,0,0,0,0,                    -- levels and reasons
    3,1,5,0,0,                                -- physical trail
    0,2,5, 2,3,2,                             -- starts and widths
    0,3, 0,3,7, 0,5,                          -- clause slots
    0,SAT_NONE,SAT_NONE,1,SAT_NONE,5,
    SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,      -- watch heads
    2,3,4,SAT_NONE,SAT_NONE,SAT_NONE,         -- next links
    3,0,3,0,5,0, 2,2,2,                       -- blockers and cursors
    0,0,0,3,1,0,0,0,0,0,                     -- state words 0..9
    0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,4294967294,4294967293,1,0]   -- visits, hits, wide-input flag

private def nodes : List UInt32 := [0,2,4]

private theorem nodeCases {p : UInt32 → Prop} (h0 : p 0) (h2 : p 2) (h4 : p 4) :
    ∀ n ∈ nodes, p n := by
  intro n hn
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> assumption

private theorem belowThree {i width : UInt32} (small : width ≤ 3) (inside : i < width) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  have a := UInt32.le_iff_toNat_le.mp small
  have b := UInt32.lt_iff_toNat_lt.mp inside
  change width.toNat ≤ 3 at a
  have h : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  exact h.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp)

private theorem physical (n : UInt32) (bound : n.toNat < 6) : Physical layout input n true := by
  refine ⟨bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (unfold Fits; decide +kernel) | (intro; unfold Fits; decide +kernel)

private theorem firstList : Admitted layout input true 0 nodes := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp only [Represents, nodes, Chain, Pointer.valid, Pointer.read, Pointer.addr]; decide +kernel
  · apply nodeCases <;> unfold Hit <;> decide +kernel
  · apply nodeCases <;> refine ⟨physical _ (by decide), ?_, by decide +kernel⟩
    all_goals
      refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro i inside
      rcases belowThree (by decide +kernel) inside with rfl | rfl | rfl <;> decide +kernel

private theorem covered : Covered layout input true 1 [nodes, []] := by
  refine ⟨by decide +kernel, firstList, by decide +kernel, ?_, by unfold Covered; decide +kernel⟩
  refine ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩, by simp, by simp⟩

-- Exercise the theorem's hypotheses on the actual arena, including the
-- available suffix slot. The visit count wraps to one and the hit count to zero.
example : sat_propagate layout input 6 =
    some (SAT_NONE, ((input.setIfInBounds 62 3).setIfInBounds 94 1).setIfInBounds 95 0) := by
  exact propagate [nodes, []] 6 (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel) covered (by decide)

example (a : RupCheck.Assignment) (ext : Extends layout input a) :
    RupCheck.SatisfiesClause a (clauseAt layout input 1) :=
  covered.satisfied ext nodes (by simp) 2 (by simp [nodes])

-- Making the third blocker false exposes its conflicting binary clause.
-- The two preceding hits are retained. The second queue entry is unvisited.
private def miss := (input.setIfInBounds 2 1).setIfInBounds 17 4
example : sat_propagate layout miss 6 =
    some (2, ((miss.setIfInBounds 62 2).setIfInBounds 94 1).setIfInBounds 95 4294967295) := by decide +kernel

-- A stale cache can skip a false clause; the representation premise detects it.
private def stale := miss.setIfInBounds 53 3
example : Hit layout stale true 4 := by unfold Hit; decide +kernel
example : ¬ Represented layout stale (readWatch layout stale true 4) 0 := fun h =>
  (by decide +kernel : ¬((5 : UInt32) = 3)) h.cached

example : Queue.watchList layout true (Queue.initial layout stale) 4 =
    some (stale, SAT_NONE, 1, 0, 4, SAT_NONE) := by decide +kernel
example (a : RupCheck.Assignment) (x0 : a 0 = true) (x2 : a 2 = false) :
    ¬ RupCheck.SatisfiesClause a (clauseAt layout stale 2) := by
  change ¬ RupCheck.SatisfiesClause a [SATModel.literal 0, SATModel.literal 5]
  rintro ⟨lit, mem, holds⟩
  rcases List.mem_cons.mp mem with rfl | tail
  · change a 0 = false at holds; simp [x0] at holds
  · have same := List.mem_singleton.mp tail
    subst lit; change a 2 = true at holds; simp [x2] at holds

-- An extracted run with fuel for exactly the three visits lacks the final
-- sentinel iteration. One further step succeeds with no arena writes.
example : Queue.watchList layout true (Queue.initial layout input) 3 = none := by decide +kernel
example : Queue.watchList layout true (Queue.initial layout input) 4 =
    some (input, SAT_NONE, 1, 0, 4, SAT_NONE) := by decide +kernel

end Checks

run_cmd do
  for name in [``blocker_satisfies, ``skip_prefix, ``queue_list, ``Covered.satisfied, ``propagate] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
