import Oak.SATWatchVisit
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

-- A binary clause with no successor. The free literal is assigned at level 4,
-- then the same clause conflicts when the literal already has the opposite value.
private def binaryLayout : SatLayout :=
  { (default : SatLayout) with
    vars := 3, level_at := 3, reason_at := 6, trail_at := 9,
    starts_at := 12, lengths_at := 13, store_at := 14, watch_head_at := 17,
    watch_next_at := 26, watch_block_at := 30, remap_at := 32, state_at := 33 }

private def binaryInput : Array UInt32 := Id.run do
  let m := Array.replicate 40 (0 : UInt32)
  let m := ((m.setIfInBounds 0 2).setIfInBounds 7 SAT_NONE).setIfInBounds 13 2
  let m := (m.setIfInBounds 15 3).setIfInBounds 26 SAT_NONE
  return (m.setIfInBounds 30 3).setIfInBounds 38 4

private def unitResult : Array UInt32 := Id.run do
  let m := ((binaryInput.setIfInBounds 1 2).setIfInBounds 4 4).setIfInBounds 7 0
  return (m.setIfInBounds 9 3).setIfInBounds 36 1

example : sat_propagate.loop2 binaryLayout binaryInput SAT_NONE 5 2 false 0 SAT_NONE 0 3 =
    some (unitResult, SAT_NONE, 6, 2, 0, SAT_NONE) := by decide +kernel

private def conflictingInput := binaryInput.setIfInBounds 1 1
example : sat_propagate.loop2 binaryLayout conflictingInput SAT_NONE 5 2 false 0 SAT_NONE 0 3 =
    some (conflictingInput, 0, 6, 2, 0, SAT_NONE) := by decide +kernel

run_cmd do
  for name in [``first_available, ``visits_suffix, ``visits_nodup, ``exhausts_iff, ``binary_clause, ``relocate_frame,
      ``WatchVisit.blocked, ``WatchVisit.moved, ``WatchVisit.unit, ``WatchVisit.conflict] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
