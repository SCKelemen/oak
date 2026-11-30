import Oak.SATPropagationTrail
import Oak.SATSignedFixture
import Lean

set_option maxRecDepth 8192

open Oak Oak.SATPropagation Oak.SATPropagation.WatchVisit
open Oak.SATPropagation.WatchVisit.Semantics Oak.SATPropagation.WatchSearch
open Oak.SATPropagation.WatchSearch.Relocation

namespace Checks

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 4, clause_cap := 3, store_cap := 9, level_at := 5, reason_at := 10, trail_at := 15,
    starts_at := 20, lengths_at := 23, store_at := 26, watch_head_at := 35, watch_next_at := 45,
    watch_block_at := 51, learnt_at := 57, literal_state_at := 57, remap_at := 65, state_at := 68 }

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
    3,0,4,0,5,0,                               -- blockers
    2,1,2,1,2,1,0,0, 2,3,2,                   -- signed literals and cursors
    3,0,0,3,1,0,0,0,0,0,                      -- three live clauses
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
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, SignedLookup.of_checks (by decide +kernel)⟩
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

private def after := moved.setIfInBounds 66 2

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
private def unavailable := SignedLookup.fixture l (input.setIfInBounds 3 1)
example : sat_propagate.loop3 l unavailable 0 0 2 4 false 0 2 4 2 3 3 =
    some (unavailable,false,0,3) := by decide +kernel

private theorem physicalDB : ActiveDB.Layout l input := by
  refine ⟨layout, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem three {c : UInt32} (hc : c.toNat < 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  have cases : c.toNat = 0 ∨ c.toNat = 1 ∨ c.toNat = 2 := by omega
  exact cases.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp)

private theorem database : ActiveDB.RepresentedDB l input := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro c hc
    rcases three hc with rfl | rfl | rfl <;> decide +kernel
  · intro c d hc hd ne
    rcases three hc with rfl | rfl | rfl <;> rcases three hd with rfl | rfl | rfl <;>
      first | contradiction | decide +kernel

-- The next pending literal is x2. Its list contains the sibling watch for
-- clause 1. After the replacement the cached opposite watch x3 is free while
-- both suffix slots are false, so this actual visit enqueues x3.
private def nextState : Queue.State := { s with mem := after, head := 2 }
private def sibling : Watch := ⟨1,1,SAT_NONE,7,0,2,4,2⟩

private theorem siblingReached : FirstWatchMiss.Reached l nextState true [] 3 sibling := by
  refine ⟨rfl,by decide +kernel,by constructor <;> decide +kernel,by decide +kernel,?_,by simp,?_,?_,?_,
    Or.inr (by decide),by decide⟩
  · refine ⟨[],?_⟩
    rw [show Queue.literal l nextState ^^^ 1 = 4 by decide +kernel]
    simp only [List.nil_append,Represents,Chain,Pointer.valid,Pointer.read,Pointer.addr]; decide +kernel
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (unfold Fits; decide +kernel) | (intro; unfold Fits; decide +kernel)
  · unfold readWatch sibling; rw [Watch.mk.injEq]; decide +kernel
  · refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,SignedLookup.of_checks (by decide +kernel)⟩
    intro i hi
    have bound : i.toNat < 4 := UInt32.lt_iff_toNat_lt.mp hi
    by_cases last : i.toNat = 3
    · have : i = 3 := UInt32.toNat_inj.mp last; subst i; decide +kernel
    · rcases three (c := i) (by omega) with rfl | rfl | rfl <;> decide +kernel

private theorem closed : FirstWatchMiss.NoMove l after 4 SAT_NONE 3 sibling 3 :=
  ⟨after,0,2,by decide +kernel⟩
private theorem room : SATEnqueue.Ready l after 7 := by constructor <;> decide +kernel
private def enqueued :=
  let assigned := ((after.setIfInBounds 3 2).setIfInBounds 64 1).setIfInBounds 63 2
  ((assigned.setIfInBounds 13 1).setIfInBounds 18 7).setIfInBounds 71 4
private theorem runEnqueue : sat_enqueue l after 7 1 3 = some ((),enqueued) := by decide +kernel

private theorem twoSteps : ActiveDB.Steps l input enqueued :=
  .snoc (.snoc .nil (.replacement reached (by decide +kernel) scan))
    (.unit siblingReached (by decide +kernel) closed rfl room runEnqueue)

example (a : RupCheck.Assignment) : ActiveDB.Completes l enqueued a ↔ ActiveDB.Completes l input a :=
  (twoSteps.preserves physicalDB database).2.2 a

private theorem coherent : PropagationTrail.Coherent l input := by
  have entries : SATEnqueue.trail l input = [3,1,5] := by decide +kernel
  refine ⟨by decide +kernel,?_,?_,?_⟩
  all_goals
    intro w hw
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl <;> decide +kernel

private theorem storage : PropagationTrail.Storage l input.size := by
  constructor <;> decide +kernel

-- The two observed visits carry each older reason through to a full trail.
example : PropagationTrail.Coherent l enqueued := (coherent.steps physicalDB storage database twoSteps).1

example : ∃ out, sat_enqueue l after 7 1 3 = some ((),out) ∧ PropagationTrail.Coherent l out := by
  have move : ActiveDB.Steps l input after := .snoc .nil (.replacement reached (by decide +kernel) scan)
  obtain ⟨h,sz⟩ := coherent.steps physicalDB storage database move
  obtain ⟨physical,db,_⟩ := move.preserves physicalDB database
  have st : PropagationTrail.Storage l after.size := by rw [sz]; exact storage
  have live : sibling.clause.toNat < ActiveDB.count l nextState.mem := by decide +kernel
  obtain ⟨out,ran,ok,_,_⟩ := PropagationTrail.unit_visit siblingReached physical st db h live closed rfl
  exact ⟨out,ran,ok⟩

example : PropagationTrail.Coherent l (Queue.publish l ⟨enqueued,SAT_NONE,4,2,4294967295⟩) := by
  obtain ⟨h,sz⟩ := coherent.steps physicalDB storage database twoSteps
  have st : PropagationTrail.Storage l enqueued.size := by rw [sz]; exact storage
  exact h.published (s := ⟨enqueued,SAT_NONE,4,2,4294967295⟩) (twoSteps.preserves physicalDB database).1 st

-- A stale reason, a disagreement with the assignment, and two polarities
-- for a variable each invalidate a different part of the invariant.
example : ¬ PropagationTrail.Coherent l (input.setIfInBounds 11 3) := by
  intro h
  exact (by decide +kernel : ¬ (3 : Nat) < 3) (h.live 3 (by decide +kernel) (by decide +kernel))

example : ¬ PropagationTrail.Coherent l (input.setIfInBounds 1 1) := by
  intro h
  exact (by decide +kernel : (1 : UInt32) ≠ 2) (h.assigned 3 (by decide +kernel))

example : ¬ PropagationTrail.Coherent l (input.setIfInBounds 16 2) := by
  intro h
  exact (by decide +kernel : ¬ (PropagationTrail.variables l (input.setIfInBounds 16 2)).Nodup) h.distinct

-- Both steps occur in a single invocation, including its final queue head and counters.
example : sat_propagate l input 10 = some (SAT_NONE,Queue.publish l ⟨enqueued,SAT_NONE,4,2,4294967295⟩) := by
  decide +kernel

-- A descriptor that aliases the chosen replacement slot breaks the whole
-- CNF result for the all-true assignment, even though the actual move still
-- succeeds and the watched clause still has exactly its original literals.
private def aliasBefore := (input.setIfInBounds 22 5).setIfInBounds 25 1
private def aliasMoved := (moved.setIfInBounds 22 5).setIfInBounds 25 1
private def aliasAfter := aliasMoved.setIfInBounds 66 2

example : sat_propagate.loop3 l aliasBefore 0 0 2 4 false 0 2 4 2 3 2 =
    some (aliasMoved,true,1,2) := by decide +kernel

example : ¬ ActiveDB.RepresentedDB l aliasBefore := by
  intro r
  have apart := r.disjoint 1 2 (by decide +kernel) (by decide +kernel) (by decide)
  exact (by decide +kernel : ¬ (_ ∨ _)) apart

example : ActiveDB.Models l aliasBefore (fun _ => true) ∧ ¬ ActiveDB.Models l aliasAfter (fun _ => true) := by
  constructor
  · intro c hc
    rcases three hc with rfl | rfl | rfl
    · exact ⟨⟨1,true⟩,by decide +kernel,rfl⟩
    · exact ⟨⟨3,true⟩,by decide +kernel,rfl⟩
    · exact ⟨⟨3,true⟩,by decide +kernel,rfl⟩
  · intro all
    obtain ⟨lit,member,truth⟩ := all 2 (by decide +kernel)
    rw [show clauseAt l aliasAfter 2 = [⟨0,false⟩] by decide +kernel,List.mem_singleton] at member
    subst lit; exact Bool.noConfusion truth

-- A descriptor can still fit in the tables after its clause has left the
-- active prefix. Using such a reason here would remove a satisfying completion.
private def inactive := after.setIfInBounds 68 1
private def inactiveOut := enqueued.setIfInBounds 68 1
private def threeTrue (v : Nat) := decide (v < 3)

example : sat_propagate.loop3 l inactive 4 SAT_NONE 3 SAT_NONE false 1 2 4 2 2 3 =
    some (inactive,false,0,2) ∧ sat_enqueue l inactive 7 1 3 = some ((),inactiveOut) := by decide +kernel

example : ActiveDB.Completes l inactive threeTrue ∧ ¬ ActiveDB.Completes l inactiveOut threeTrue := by
  constructor
  · constructor
    · intro v hv
      change v < 4 at hv
      have cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel
    · intro c hc
      rw [show ActiveDB.count l inactive = 1 by decide +kernel] at hc
      have zero : c = 0 := UInt32.toNat_inj.mp (by change c.toNat = 0; omega)
      subst c; exact ⟨⟨1,true⟩,by decide +kernel,rfl⟩
  · intro completes
    exact Bool.noConfusion ((completes.1 3 (by decide)).2 (by decide +kernel))

end Checks

run_cmd do
  for name in [``WatchSearch.moved_result, ``WatchReplacement.replacement,
      ``ActiveDB.allocated, ``ActiveDB.of_compaction_ready, ``ActiveDB.replacement, ``ActiveDB.unit, ``ActiveDB.Steps.preserves,
      ``PropagationTrail.allocated, ``PropagationTrail.Coherent.ready, ``PropagationTrail.unit_visit,
      ``PropagationTrail.Coherent.dequeued, ``PropagationTrail.Coherent.steps, ``PropagationTrail.Coherent.published, ``PropagationTrail.Coherent.reduceReady] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
