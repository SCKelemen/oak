import Oak.SATSignedFixture
import Oak.SATWatchVisit
import Oak.SATWatchLists
import Lean

open Oak.SATPropagation Oak.SATPropagation.WatchSearch

private def layout : SatLayout :=
  { (default : SatLayout) with
    vars := 5, literal_state_at := 30, assign_at := 6, watch_head_at := 12, watch_next_at := 22, watch_block_at := 27 }

private def initial : Array UInt32 := Id.run do
  let m := Array.replicate 40 (0 : UInt32)
  let m := (((m.setIfInBounds 0 5).setIfInBounds 1 6).setIfInBounds 2 7).setIfInBounds 3 8
  let m := (m.setIfInBounds 4 2).setIfInBounds 7 2
  return SignedLookup.fixture layout (((m.setIfInBounds 19 11).setIfInBounds 22 8).setIfInBounds 28 6)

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
private def blocked := SignedLookup.fixture layout ((initial.setIfInBounds 9 1).setIfInBounds 10 2)
example : sat_propagate.loop3 layout blocked 5 SAT_NONE 0 8 false 0 0 5 3 4 4 =
    some (blocked, false, 0, 4) := by decide +kernel

-- The only unwatched slot holds literal 7. Its known-false assignment
-- suppresses the move. With the initial free assignment it moves to the head.
private def ternaryFree := SignedLookup.fixture layout (initial.setIfInBounds 9 0)
private def ternaryFalse := SignedLookup.fixture layout (initial.setIfInBounds 9 1)

example : sat_propagate.loop3 layout ternaryFree 5 SAT_NONE 0 8 false 0 0 3 1 2 2 =
    some (relocate layout ternaryFree 5 SAT_NONE 0 8 0 0 2, true, 0, 2) := by decide +kernel
example : sat_propagate.loop3 layout ternaryFalse 5 SAT_NONE 0 8 false 0 0 3 1 2 2 =
    some (ternaryFalse, false, 0, 2) := by decide +kernel

-- A binary clause with no successor. The free literal is assigned at level 4,
-- then the same clause conflicts when the literal already has the opposite value.
private def binaryLayout : SatLayout :=
  { (default : SatLayout) with
    vars := 3, level_at := 3, reason_at := 6, trail_at := 9,
    starts_at := 12, lengths_at := 13, store_at := 14, watch_head_at := 17,
    watch_next_at := 26, watch_block_at := 30, remap_at := 32, literal_state_at := 40, state_at := 33 }

private def binaryInput : Array UInt32 := Id.run do
  let m := Array.replicate 46 (0 : UInt32)
  let m := ((m.setIfInBounds 0 2).setIfInBounds 7 SAT_NONE).setIfInBounds 13 2
  let m := (m.setIfInBounds 15 3).setIfInBounds 26 SAT_NONE
  return SignedLookup.fixture binaryLayout ((m.setIfInBounds 30 3).setIfInBounds 38 4)

private def unitResult : Array UInt32 := Id.run do
  let m := ((binaryInput.setIfInBounds 1 2).setIfInBounds 4 4).setIfInBounds 7 0
  return SignedLookup.fixture binaryLayout ((m.setIfInBounds 9 3).setIfInBounds 36 1)

example : sat_propagate.loop2 binaryLayout binaryInput SAT_NONE 5 2 false 0 SAT_NONE 0 3 =
    some (unitResult, SAT_NONE, 6, 2, 0, SAT_NONE) := by decide +kernel

private def conflictingInput := SignedLookup.fixture binaryLayout (binaryInput.setIfInBounds 1 1)
example : sat_propagate.loop2 binaryLayout conflictingInput SAT_NONE 5 2 false 0 SAT_NONE 0 3 =
    some (conflictingInput, 0, 6, 2, 0, SAT_NONE) := by decide +kernel

namespace RelocationCheck

private def arena : SatLayout :=
  { (default : SatLayout) with
    vars := 6, clause_cap := 2, store_cap := 10, store_at := 10,
    watch_head_at := 20, watch_next_at := 34, watch_block_at := 38, learnt_at := 42 }

private def before : Array UInt32 := Id.run do
  let m := Array.replicate 20 (0 : UInt32) ++ Array.replicate 18 SAT_NONE ++ Array.replicate 4 0
  let m := (m.setIfInBounds 2 1).setIfInBounds 3 2
  -- Clause 0 at offset 2 is [5, 6, 8, 7, 4]. Clause 1 at offset 7 is [7, 6].
  let m := ((((m.setIfInBounds 12 5).setIfInBounds 13 6).setIfInBounds 14 8).setIfInBounds 15 7).setIfInBounds 16 4
  let m := (m.setIfInBounds 17 7).setIfInBounds 18 6
  -- Literal 5 watches node 0. Literal 6 watches nodes 3,1. Literal 7 watches node 2.
  let m := ((m.setIfInBounds 25 0).setIfInBounds 26 3).setIfInBounds 27 2
  let m := (((m.setIfInBounds 34 SAT_NONE).setIfInBounds 35 SAT_NONE).setIfInBounds 36 SAT_NONE).setIfInBounds 37 1
  return (((m.setIfInBounds 38 6).setIfInBounds 39 5).setIfInBounds 40 6).setIfInBounds 41 7

example : Relocation.Regions arena before := by constructor <;> decide +kernel
example : Relocation.Admitted arena before 5 SAT_NONE 0 2 5 3 := by constructor <;> decide +kernel
example : Relocation.Admitted arena before 6 3 1 2 5 3 := by constructor <;> decide +kernel

-- Move the first watched slot from the old list head. Node 1 now caches 7.
private def fromHead : Array UInt32 := Id.run do
  let m := ((before.setIfInBounds 12 7).setIfInBounds 15 5).setIfInBounds 39 7
  return ((m.setIfInBounds 25 SAT_NONE).setIfInBounds 34 2).setIfInBounds 27 0

example : sat_propagate.loop3 arena before 5 SAT_NONE 0 SAT_NONE false 0 2 5 1 3 2 =
    some (fromHead, true, 0, 4) := by decide +kernel

-- Move the second watched slot by unlinking node 1 through node 3. Node 0 now caches 7.
private def fromInterior : Array UInt32 := Id.run do
  let m := ((before.setIfInBounds 13 7).setIfInBounds 15 6).setIfInBounds 38 7
  return ((m.setIfInBounds 37 SAT_NONE).setIfInBounds 35 2).setIfInBounds 27 1

example : sat_propagate.loop3 arena before 6 3 1 SAT_NONE false 1 2 5 1 3 2 =
    some (fromInterior, true, 0, 4) := by decide +kernel

-- Follow the physical pointers through the sentinel. Fuel bounds a damaged cycle.
private def follow (m : Array UInt32) (node : UInt32) : Nat → Option (List UInt32)
  | 0 => none
  | n + 1 => if node = SAT_NONE then some [] else
      (follow m ((Relocation.Pointer.link node).read arena m) n).map (node :: ·)

private def members (m : Array UInt32) (lit : UInt32) : Option (List UInt32) :=
  follow m ((Relocation.Pointer.head lit).read arena m) 5

example : (members before 5, members before 6, members before 7) =
    (some [0], some [3, 1], some [2]) := by decide +kernel
example : let after := relocate arena before 5 SAT_NONE 0 SAT_NONE 0 2 3
    (members after 5, members after 6, members after 7) =
      (some [], some [3, 1], some [0, 2]) := by decide +kernel
example : let after := relocate arena before 6 3 1 SAT_NONE 1 2 3
    (members after 5, members after 6, members after 7) =
      (some [0], some [3], some [1, 2]) := by decide +kernel
example : members (fromInterior.setIfInBounds 35 1) 7 = none := by decide +kernel

end RelocationCheck

run_cmd do
  for name in [``Oak.SATEnqueue.enqueue, ``SignedLookup.enqueue, ``SignedLookup.encode_true,
      ``SignedLookup.open_iff, ``SignedLookup.decode_encode, ``SignedLookup.decode_zero,
      ``SignedLookup.decode_satisfied, ``first_available, ``visits_suffix, ``visits_nodup, ``exhausts_iff, ``binary_clause, ``ternary_clause, ``relocate_frame,
      ``Relocation.store_words, ``Relocation.blocker_words, ``Relocation.clause_swap,
      ``Relocation.pointer_after, ``Relocation.RemoveAt.contents, ``Relocation.replacement_ne, ``Relocation.lists_after,
      ``Relocation.satisfies_iff, ``Relocation.blockers_agree, ``WatchVisit.blocked, ``WatchVisit.moved, ``WatchVisit.unit, ``WatchVisit.conflict] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
