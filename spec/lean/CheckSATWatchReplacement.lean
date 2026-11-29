import Oak.SATWatchReplacement
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.WatchVisit
open Oak.SATPropagation.WatchVisit.Semantics Oak.SATPropagation.WatchSearch
open Oak.SATPropagation.WatchSearch.Relocation

namespace Checks

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 4, clause_cap := 3, store_cap := 9, level_at := 5, reason_at := 10, trail_at := 15,
    starts_at := 20, lengths_at := 23, store_at := 26, watch_head_at := 35, watch_next_at := 45,
    watch_block_at := 51, learnt_at := 57, remap_at := 57, state_at := 60 }

/-- Node 0 hits. Node 2 moves from the middle of [0,2,4] to the empty list
for literal 7. Node 4 is another hit and must still be visited. -/
private def input : Array UInt32 :=
  #[2,2,2,0,0,                                -- assignments
    0,0,0,0,0, 0,0,0,0,0,
    3,1,5,0,0,                                -- trail with x0 first pending
    0,2,6, 2,4,3,                             -- clause starts and widths
    0,3, 0,4,2,7, 0,5,2,                      -- middle clause is [¬x0,¬x2,¬x1,x3]
    0,SAT_NONE,SAT_NONE,1,3,5,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,
    2,SAT_NONE,4,SAT_NONE,SAT_NONE,SAT_NONE,   -- next links
    3,0,4,0,5,0, 2,3,2,                       -- blockers and cursors
    0,0,0,3,1,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,4294967294,4294967293,1,0]

private def s := Queue.initial l input
private def w : Watch := ⟨1,0,4,4,2,2,4,3⟩

private theorem reached : FirstWatchMiss.Reached l s true [0] 2 w := by
  refine ⟨rfl,by decide +kernel,by constructor <;> decide +kernel,by decide +kernel,?_,?_,?_,rfl,?_,
    Or.inr (by decide),by decide⟩
  · refine ⟨[4], ?_⟩
    change Represents l input 0 [0,2,4]
    simp only [Represents,Chain,Pointer.valid,Pointer.read,Pointer.addr]; decide +kernel
  · intro n hn
    have eq := List.mem_singleton.mp hn; subst n; unfold BlockedWatchList.Hit; decide +kernel
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (unfold Fits; decide +kernel) | (intro; unfold Fits; decide +kernel)
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro i hi
    have bound : i.toNat < 4 := UInt32.lt_iff_toNat_lt.mp hi
    have split : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 := by omega
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      split.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp))
    rcases indices with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem layout : WatchReplacement.Layout l input := by
  refine ⟨?_,by decide,by decide,by decide,?_⟩ <;> constructor <;> decide +kernel

private def moved : Array UInt32 := Id.run do
  let m := ((input.setIfInBounds 31 0).setIfInBounds 28 7).setIfInBounds 54 7
  return ((m.setIfInBounds 45 4).setIfInBounds 47 SAT_NONE).setIfInBounds 42 2

private def after := moved.setIfInBounds 58 2

-- The first attempt succeeds with less fuel than a complete two-slot circuit.
private theorem scan : sat_propagate.loop3 l input 0 0 2 4 false 0 2 4 2 3 2 = some (moved,true,1,2) := by
  decide +kernel

example (a : RupCheck.Assignment) :
    RupCheck.SatisfiesClause a (clauseAt l after 1) ↔ RupCheck.SatisfiesClause a (clauseAt l input 1) :=
  (WatchReplacement.replacement reached layout scan).2.1 a

example : Queue.watchList l true s 4 = some (after, SAT_NONE, 1, 4294967295, 4, SAT_NONE) := by
  have saw := (WatchReplacement.replacement reached layout scan).2.2
  exact saw.trans (by decide +kernel)

example : Represents l after 0 [0,4] ∧ Represents l after 7 [2] := by
  simp only [Represents, Chain, Pointer.valid, Pointer.read, Pointer.addr]; decide +kernel

-- Following the moved node's freshly written next pointer would lose node 4
-- and its hit. The legal continuation uses its pre-move successor instead.
example : sat_propagate.loop2 l after SAT_NONE 0 4294967294 true 0 0
    (after.getD 47 0) 2 = some (after, SAT_NONE, 0, 4294967294, 0, SAT_NONE) := by decide +kernel

-- When x3 is false as well, neither suffix literal is available.
private def unavailable := input.setIfInBounds 3 1
example : sat_propagate.loop3 l unavailable 0 0 2 4 false 0 2 4 2 3 3 =
    some (unavailable,false,0,3) := by decide +kernel

end Checks

run_cmd do
  for name in [``WatchSearch.moved_result, ``WatchReplacement.replacement] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
