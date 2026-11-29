import Oak.SATWatchSearch
import Lean

open Oak.SATPropagation Oak.SATPropagation.WatchSearch

private def layout : SatLayout :=
  { (default : SatLayout) with
    assign_at := 6, watch_head_at := 12, watch_next_at := 22, watch_block_at := 27 }

private def initial : Array UInt32 := Id.run do
  let m := Array.replicate 30 (0 : UInt32)
  let m := (((m.setIfInBounds 0 5).setIfInBounds 1 6).setIfInBounds 2 7).setIfInBounds 3 8
  let m := (m.setIfInBounds 4 2).setIfInBounds 7 2
  return ((m.setIfInBounds 19 11).setIfInBounds 22 8).setIfInBounds 28 6

private def moved (link : Nat) : Array UInt32 := Id.run do
  let m := (initial.setIfInBounds 2 5).setIfInBounds 0 7
  let m := (m.setIfInBounds 28 7).setIfInBounds link 8
  return (m.setIfInBounds 22 11).setIfInBounds 19 0

-- Slot 4 is false. Slot 2 is the first available replacement after wrapping.
-- The incoming link resides in the head table or the previous watch node.
example : visits 5 4 3 = [(4,2), (2,1), (3,0)] := by decide
example : sat_propagate.loop3 layout initial 5 SAT_NONE 0 8 false 0 0 5 3 4 4 =
    some (moved 17, true, 1, 3) := by decide +kernel
example : sat_propagate.loop3 layout initial 5 2 0 8 false 0 0 5 3 4 4 =
    some (moved 24, true, 1, 3) := by decide +kernel

-- Falsify both other candidates and check the entire arena on exhaustion.
private def blocked := (initial.setIfInBounds 9 1).setIfInBounds 10 2
example : sat_propagate.loop3 layout blocked 5 SAT_NONE 0 8 false 0 0 5 3 4 4 =
    some (blocked, false, 0, 4) := by decide +kernel

run_cmd do
  for name in [``first_available, ``visits_suffix, ``visits_nodup, ``exhausts_iff, ``binary_clause, ``relocate_frame] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
