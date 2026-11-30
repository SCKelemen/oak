import Oak.SATLoadedPropagation
import Lean

open Oak Oak.SATPropagation WatchLoad WatchVisit.Semantics WatchReachability

namespace SATLoadedPropagationChecks

private def arena := (sat_layout 5 5 9 25 0).get!
private def dirty := Array.replicate arena.total.toNat (77 : UInt32)
private def fuel := 256

-- The first row is tautological. The penultimate row repeats its first
-- literal. The final unit falsifies literal 1 in all three stored wide rows.
private def frame (neighbor : UInt32) : Array UInt32 :=
  #[LRAT_MAGIC,5,5,17,0,0,0,0, 2,0,1, 2,1,neighbor, 4,1,4,6,8, 3,1,1,2, 1,0]

private def load (neighbor : UInt32) := sat_load_formula_pass arena dirty (frame neighbor) 84 false fuel
private def memory (neighbor : UInt32) := (load neighbor).get!.2
private def run (neighbor : UInt32) := sat_propagate arena (memory neighbor) 8
private def result (neighbor : UInt32) := (run neighbor).get!.2

private theorem admitted : CNFEmission.sat_allocation_fits 5 5 9 25 0 = some true := by decide +kernel
private theorem made : sat_layout 5 5 9 25 0 = some arena := by decide +kernel
private theorem room : arena.total.toNat ≤ dirty.size := by simp [dirty]

-- Project the status for kernel evaluation without comparing whole arenas.
private theorem replay {α : Type} [Inhabited α] {r : Option (α × Array UInt32)} {x : α}
    (status : r.map Prod.fst = some x) : r = some (x,r.get!.2) := by
  cases r with
  | none => contradiction
  | some pair => rcases pair with ⟨a,b⟩; cases status; rfl

private theorem loadHit : load 2 = some (true,memory 2) := replay (by decide +kernel)
private theorem loadConflict : load 3 = some (true,memory 3) := replay (by decide +kernel)
private theorem hit : run 2 = some (SAT_NONE,result 2) := replay (by decide +kernel)
private theorem conflict : run 3 = some (0,result 3) := replay (by decide +kernel)

-- The tautology consumes no descriptor. Original row IDs survive the skip.
-- The duplicate is removed before its watch pair is threaded onto head 1.
example : ActiveDB.count arena (memory 2) = 4 ∧
    ([0,1,2,3].map (get arena (memory 2) .ids)) = [2,3,4,5] ∧
    ([0,1,2,3].map (get arena (memory 2) .lengths)) = [2,4,2,1] ∧
    Queue.word arena (memory 2) ST_STORE_USED = 9 ∧
    Queue.word arena (memory 2) ST_WIDE_INPUT = 1 ∧
    get arena (memory 2) .heads 1 = 4 ∧
    ([4,2,0].map (get arena (memory 2) .links)) = [2,0,SAT_NONE] ∧
    Queue.word arena (memory 2) ST_TRAIL_LEN = 1 ∧
    get arena (memory 2) .trail 0 = 0 ∧ get arena (memory 2) .reason 0 = 3 := by decide +kernel

-- Node 4 enqueues literal 2. The middle node 2 moves to literal 6.
-- The remaining node 0 then observes a true blocker or the conflict.
private def middleMoved (out : Array UInt32) : Bool :=
  get arena out .heads 1 == 4 && get arena out .links 4 == 0 &&
  get arena out .heads 6 == 2 && get arena out .links 2 == SAT_NONE &&
  get arena out .blockers 3 == 6 && get arena out .cursors 1 == 3 &&
  get arena out .store 2 == 6 && get arena out .store 4 == 1 &&
  get arena out .trail 1 == 2 && get arena out .reason 1 == 2

example : middleMoved (result 2) = true ∧ Queue.word arena (result 2) ST_WATCH_VISITS = 3 ∧
    Queue.word arena (result 2) ST_BLOCK_HITS = 1 ∧ Queue.word arena (result 2) ST_QHEAD = 2 ∧
    Queue.word arena (result 2) ST_TRAIL_LEN = 2 := by decide +kernel

example : middleMoved (result 3) = true ∧ Queue.word arena (result 3) ST_WATCH_VISITS = 3 ∧
    Queue.word arena (result 3) ST_BLOCK_HITS = 0 ∧ Queue.word arena (result 3) ST_QHEAD = 1 ∧
    Queue.word arena (result 3) ST_TRAIL_LEN = 2 := by decide +kernel

-- The extracted loader constructs both signed words for every variable on
-- every accepted frame, including skipped tautologies and repeated literals.
example {v c s r f l initial words budget quiet fuel out}
    (admit : CNFEmission.sat_allocation_fits v c s r f = some true)
    (made : sat_layout v c s r f = some l) (fits : l.total.toNat ≤ initial.size)
    (loadedFrame : sat_load_formula_pass l initial words budget quiet fuel = some (true,out)) :
    SignedLookup.Coherent l out := (loaded admit made fits loadedFrame).world.signed

example : ([0,1,2,3].map (SignedLookup.read arena (memory 2))) = [1,2,0,0] ∧
    ([0,1,2,3].map (SignedLookup.read arena (result 2))) = [1,2,1,2] ∧
    ([0,1,2,3].map (SignedLookup.read arena (result 3))) = [1,2,1,2] := by decide +kernel

example : LoaderState arena (memory 2) := loaded admitted made room loadHit

example : World arena (result 2) ∧ Queue.Extends arena (memory 2) (result 2) ∧
    (∀ a, ActiveDB.Completes arena (result 2) a ↔ ActiveDB.Completes arena (memory 2) a) := by
  obtain ⟨state,trail,same,_⟩ := propagate_after_loading admitted made room loadHit hit
  exact ⟨state,trail,same⟩

example : Queue.word arena (result 2) ST_QHEAD = Queue.word arena (result 2) ST_TRAIL_LEN :=
  drains_after_loading admitted made room loadHit hit

private theorem falseClause : 0 < ActiveDB.count arena (result 3) ∧
    ∀ a, Extends arena (result 3) a → ¬ RupCheck.SatisfiesClause a (clauseAt arena (result 3) 0) :=
  (propagate_after_loading admitted made room loadConflict conflict).2.2.2 (by decide +kernel)

-- The neighboring input with the opposite blocker has no completing assignment
-- even before propagation. The certificate refers to the same loaded array.
example : ¬ ∃ a, ActiveDB.Completes arena (memory 3) a := by
  obtain ⟨_,_,same,_⟩ := propagate_after_loading admitted made room loadConflict conflict
  rintro ⟨a,model⟩
  have final := (same a).mpr model
  exact falseClause.2 a final.1 (final.2 0 falseClause.1)

-- The capacity-derived bound for this arena is 25. This replay obtains
-- termination from the loader proof before inspecting the actual return value.
example : ∃ out, sat_propagate arena (memory 2) 25 = some (SAT_NONE,out) ∧
    Queue.word arena out ST_QHEAD = Queue.word arena out ST_TRAIL_LEN := by
  obtain ⟨c,out,ran,_,_,_,success | rejected⟩ := loaded_outcome admitted made room loadHit
    (fuel:=25) (by decide +kernel)
  · exact ⟨out,success.1 ▸ ran,success.2⟩
  · have code : (sat_propagate arena (memory 2) 25).map Prod.fst = some SAT_NONE := by decide +kernel
    rw [ran] at code
    exact (rejected.1 (Option.some.inj code)).elim

run_cmd do
  for name in [``WatchReachability.loaded, ``WatchReachability.propagate_after_loading,
      ``WatchReachability.drains_after_loading, ``WatchReachability.loaded_outcome, ``WatchReachability.World.reachable] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"

end SATLoadedPropagationChecks
