import Oak.SATFirstWatchMiss
import Oak.SATSignedFixture
import Lean

set_option maxRecDepth 8192

open Oak Oak.SATPropagation Oak.SATPropagation.BlockedWatchList
open Oak.SATPropagation.WatchVisit Oak.SATPropagation.WatchVisit.Semantics
open Oak.SATPropagation.WatchSearch.Relocation

namespace Checks

private def layout : SatLayout :=
  { (default : SatLayout) with
    vars := 4, clause_cap := 3, store_cap := 7, level_at := 5, reason_at := 10, trail_at := 15,
    starts_at := 20, lengths_at := 23, store_at := 26, watch_head_at := 33, watch_next_at := 43,
    watch_block_at := 49, literal_state_at := 55, remap_at := 63, state_at := 66 }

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
    3,0,3,0,5,0,                               -- blockers
    2,1,2,1,2,1,0,0, 2,2,2,                   -- signed literals and cursors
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
      refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, SignedLookup.of_checks (by decide +kernel)⟩
      intro i inside
      rcases belowThree (by decide +kernel) inside with rfl | rfl | rfl <;> decide +kernel

private theorem covered : Covered layout input true 1 [nodes, []] := by
  refine ⟨by decide +kernel, firstList, by decide +kernel, ?_, by unfold Covered; decide +kernel⟩
  refine ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩, by simp, by simp⟩

-- Exercise the theorem's hypotheses on the actual arena, including the
-- available suffix slot. The visit count wraps to one and the hit count to zero.
example : sat_propagate layout input 6 =
    some (SAT_NONE, ((input.setIfInBounds 70 3).setIfInBounds 102 1).setIfInBounds 103 0) := by
  exact propagate [nodes, []] 6 (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel) covered (by decide)

example (a : RupCheck.Assignment) (ext : Extends layout input a) :
    RupCheck.SatisfiesClause a (clauseAt layout input 1) :=
  covered.satisfied ext nodes (by simp) 2 (by simp [nodes])

-- Making the third blocker false exposes its conflicting binary clause.
-- The two preceding hits are retained. The second queue entry is unvisited.
private def miss := SignedLookup.fixture layout ((input.setIfInBounds 2 1).setIfInBounds 17 4)
example : sat_propagate layout miss 6 =
    some (2, ((miss.setIfInBounds 70 2).setIfInBounds 102 1).setIfInBounds 103 4294967295) := by decide +kernel

-- Flipping a signed entry without changing its assignment breaks coherence.
example : ¬ SignedLookup.Coherent layout (input.setIfInBounds 60 2) := by
  intro h
  exact (by decide +kernel : SignedLookup.read layout (input.setIfInBounds 60 2) 5 ≠
    SignedLookup.encode 2 5) (h 5 (by decide +kernel))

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

-- Add two unwatched slots to the third clause, preserving the order of the
-- physical regions. Its circular cursor begins at slot three, so exhaustion
-- must visit slots three and two while leaving the two preceding hits intact.
private def wideLayout : SatLayout :=
  { layout with
    store_cap := 9, watch_head_at := 35, watch_next_at := 45, watch_block_at := 51, literal_state_at := 57, remap_at := 65, state_at := 68 }

private def wide (x2 : UInt32) : Array UInt32 :=
  SignedLookup.fixture wideLayout #[2,2,x2,1,0,                                -- assignments
    0,0,0,0,0, 0,0,0,0,0,                     -- levels and reasons
    3,1,6,4,0,                                 -- x2 is on the trail only in the conflict case
    0,2,5, 2,3,4,                              -- starts and widths
    0,3, 0,3,7, 0,5,2,7,                       -- widening the last clause shifts the watch tables
    0,SAT_NONE,SAT_NONE,1,SAT_NONE,5,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,
    2,3,4,SAT_NONE,SAT_NONE,SAT_NONE,
    3,0,3,0,5,0,                               -- blockers
    0,0,0,0,0,0,0,0, 2,2,3,                   -- signed slots filled by fixture; last cursor is 3
    0,0,0,(if x2 = 0 then 3 else 4),1,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,4294967294,4294967293,1,0]

private def missed (x2 : UInt32) : Watch := ⟨2,0,SAT_NONE,5,x2,5,4,3⟩
private def q (x2 : UInt32) := Queue.initial wideLayout (wide x2)

private theorem fourSlots {i : UInt32} (bound : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : i.toNat < 4 := UInt32.lt_iff_toNat_lt.mp bound
  have v : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 := by omega
  exact v.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp))

private theorem atMiss (x2 : UInt32) (value : x2 = 0 ∨ x2 = 1) :
    FirstWatchMiss.Reached wideLayout (q x2) true [0,2] 4 (missed x2) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr (by change (2 : UInt32) ≤ 3 ∧ (3 : UInt32) < 4; decide), ?_⟩
  · rcases value with rfl | rfl <;> decide +kernel
  · rcases value with rfl | rfl <;> constructor <;> decide +kernel
  · rcases value with rfl | rfl <;> decide +kernel
  · refine ⟨[], ?_⟩
    change Represents wideLayout _ _ [0,2,4]
    rcases value with rfl | rfl <;> simp only [Represents, Chain, Pointer.valid, Pointer.read, Pointer.addr] <;> decide +kernel
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rcases value with rfl | rfl <;> unfold Hit <;> decide +kernel
  · rcases value with rfl | rfl <;> refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (unfold Fits; decide +kernel) | (intro; unfold Fits; decide +kernel)
  · rcases value with rfl | rfl <;> rfl
  · rcases value with rfl | rfl <;> refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, SignedLookup.of_checks (by decide +kernel)⟩
    all_goals intro i hi; rcases fourSlots hi with rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases value with rfl | rfl <;> decide

private theorem scanned (x2 : UInt32) (value : x2 = 0 ∨ x2 = 1) :
    FirstWatchMiss.NoMove wideLayout (wide x2) 0 2 4 (missed x2) 3 := by
  refine ⟨wide x2, 0, 3, ?_⟩
  rcases value with rfl | rfl <;> decide +kernel

-- A binary clause has an empty suffix, and the one stopping iteration suffices.
example : Exhausted layout miss (readWatch layout miss true 4) := by
  exact (FirstWatchMiss.scan_exhausted (Or.inl (by decide +kernel))
    (show FirstWatchMiss.NoMove layout miss 0 2 4 (readWatch layout miss true 4) 1 from
      ⟨miss, 0, 2, by decide +kernel⟩)).1

-- The public result is an actual conflict at clause two, with x3 and x2
-- still queued. The other branch appends x2 and records the same clause.
example : sat_propagate wideLayout (wide 1) 7 =
    some (2, (((wide 1).setIfInBounds 72 2).setIfInBounds 104 1).setIfInBounds 105 4294967295) :=
  (FirstWatchMiss.propagate_conflict (atMiss 1 (.inr rfl)) (by decide +kernel)
    (scanned 1 (.inr rfl)) (by decide)).2

example (a : RupCheck.Assignment) (ext : Extends wideLayout (wide 1) a) :
    ¬ RupCheck.SatisfiesClause a (clauseAt wideLayout (wide 1) 2) :=
  (FirstWatchMiss.conflict (atMiss 1 (.inr rfl)) (scanned 1 (.inr rfl)) (by decide)).1 a ext

example : ∃ out, SATEnqueue.Enqueued wideLayout (wide 0) out 5 2 ∧
    (∀ a, Extends wideLayout out a ↔ Extends wideLayout (wide 0) a ∧
      RupCheck.SatisfiesClause a (clauseAt wideLayout (wide 0) 2)) ∧
    Queue.watchList wideLayout true (q 0) 6 = some (out, SAT_NONE, 1, 4294967295, 4, SAT_NONE) := by
  obtain ⟨_, out, enqueued, forced, _, next⟩ := FirstWatchMiss.unit (atMiss 0 (.inl rfl)) (scanned 0 (.inl rfl))
    (by rfl) (by constructor <;> decide +kernel)
  have count : (q 0).visits + 2 + 1 = 1 := by decide +kernel
  have hits : (q 0).hits + 2 = 4294967295 := by decide +kernel
  exact ⟨out, enqueued, forced, by simpa [sat_propagate.loop2, missed, count, hits] using next⟩

-- A run with two units of fuel cannot certify exhaustion of two suffix slots.
-- Freeing x3 instead gives the real scan an available replacement at slot three.
example : ¬ FirstWatchMiss.NoMove wideLayout (wide 0) 0 2 4 (missed 0) 2 := by
  intro seen
  have enough := (FirstWatchMiss.scan_exhausted (w := missed 0) (Or.inr (by decide)) seen).2
  exact (by decide : ¬ (4 - 2 < 2)) enough

example : ¬ FirstWatchMiss.NoMove wideLayout (SignedLookup.fixture wideLayout ((wide 0).setIfInBounds 3 0)) 0 2 4 (missed 0) 3 := by
  intro seen
  have falseSlot := (FirstWatchMiss.scan_exhausted (w := missed 0) (Or.inr (by decide)) seen).1.unavailable
    3 (by decide) (by decide)
  exact (by decide +kernel : ¬ (WatchSearch.available wideLayout (SignedLookup.fixture wideLayout ((wide 0).setIfInBounds 3 0)) 5 3 = false)) falseSlot

end Checks

run_cmd do
  for name in [``blocker_satisfies, ``skip_prefix, ``queue_list, ``Covered.satisfied, ``propagate,
      ``WatchSearch.unmoved, ``FirstWatchMiss.scan_exhausted, ``FirstWatchMiss.unit,
      ``FirstWatchMiss.conflict, ``FirstWatchMiss.propagate_conflict] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
