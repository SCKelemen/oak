import Oak.SATLoadInitialization
import Lean

open Oak Oak.SATPropagation Oak.SATPropagation.LoadInitialization

namespace SATLoadInitializationChecks

private def arena (capacity : UInt32) := (sat_layout 3 3 8 capacity 0).get!
private def dirty (l : SatLayout) := Array.replicate l.total.toNat (77 : UInt32)
-- Header and a single unit clause with literal word 2.
private def frame : Array UInt32 := #[LRAT_MAGIC,3,1,2,0,0,0,0,1,2]
private def fuel := 256
private def seed (l : SatLayout) := (prepare l (dirty l) frame 84 false fuel).get!
private def loaded (l : SatLayout) := (sat_load_formula_pass l (dirty l) frame 84 false fuel).get!

private theorem physical : Physical (arena 10) (dirty (arena 10)).size := by
  exact allocated (vars := 3) (clauses := 3) (store := 8) (record := 10) (fuel := 0)
    (by decide +kernel) (by decide +kernel) (by simp [dirty])

example : Seed (arena 10) (dirty (arena 10)) (seed (arena 10)) frame := by
  exact prepare_seed physical (budget := 84) (quiet := false) (fuel := fuel) (by decide +kernel)

-- The accepted outer call ran the real row loop from that seed. In the
-- returned arena the unit is on the trail and has the newly installed reason.
example : (loaded (arena 10)).1 = true ∧ Queue.word (arena 10) (loaded (arena 10)).2 ST_TRAIL_LEN = 1 ∧
    (loaded (arena 10)).2.getD ((arena 10).assign_at.toNat+1) 0 = 1 ∧
    (loaded (arena 10)).2.getD ((arena 10).reason_at.toNat+1) 0 = 0 := by decide +kernel
example : ∃ first c, Seed (arena 10) (dirty (arena 10)) first frame ∧ WatchLoad.LoaderState (arena 10) first ∧
    sat_load_formula_pass.loop8 (arena 10) first frame true 1 LRAT_HEADER_WORDS 10 0 fuel =
      some ((loaded (arena 10)).2,true,10,c) := by
  exact (accepted_state (vars := 3) (clauses := 3) (store := 8) (record := 10) (allocationFuel := 0)
    (l := arena 10) (initial := dirty (arena 10)) (words := frame) (budget := 84) (quiet := false) (fuel := fuel)
    (out := (loaded (arena 10)).2) (by decide +kernel) (by decide +kernel) (by simp [dirty]) (by decide +kernel)).2

-- Both ends of an enabled copy and its flags are visible before loading rows.
example : Queue.word (arena 10) (seed (arena 10)) ST_RECORD_ON = 1 ∧
    Queue.word (arena 10) (seed (arena 10)) ST_RECORD_USED = 10 ∧
    (seed (arena 10)).getD (arena 10).record_at.toNat 0 = LRAT_MAGIC ∧
    (seed (arena 10)).getD ((arena 10).record_at.toNat+9) 0 = 2 ∧
    Queue.word (arena 10) (seed (arena 10)) ST_PRINT = 1 ∧ Queue.word (arena 10) (seed (arena 10)) ST_BUDGET = 84 := by
  decide +kernel

-- One missing record word disables copying. The nonempty clause still loads.
example : (loaded (arena 9)).1 = true ∧ Queue.word (arena 9) (seed (arena 9)) ST_RECORD_ON = 0 ∧
    Queue.word (arena 9) (seed (arena 9)) ST_RECORD_USED = 0 ∧
    (seed (arena 9)).getD (arena 9).record_at.toNat 0 = 77 := by decide +kernel

-- An invalid frame and a fuel-exhausted sweep cannot reach acceptance.
example : (sat_load_formula_pass (arena 10) (dirty (arena 10)) (frame.setIfInBounds 0 0) 84 true fuel).map Prod.fst
    = some false := by decide +kernel
example : sat_load_formula_pass (arena 10) (dirty (arena 10)) frame 84 true 1 = none := by decide +kernel

open Lean Elab Command
run_cmd do
  for name in [``LoadInitialization.allocated, ``LoadInitialization.split,
      ``LoadInitialization.prepare_seed, ``LoadInitialization.accepted, ``LoadInitialization.Seed.loaderState,
      ``LoadInitialization.accepted_state] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"

end SATLoadInitializationChecks
