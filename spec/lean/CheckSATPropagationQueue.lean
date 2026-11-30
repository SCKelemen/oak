import Oak.SATSignedFixture
import Oak.SATPropagationQueue
import Lean

open Oak.SATPropagation

-- Two binary implications, x0 → x1 and x1 → x2. Only x0 is initially on the trail.
private def layout : SatLayout :=
  { (default : SatLayout) with
    vars := 3, assign_at := 0, level_at := 4, reason_at := 8, trail_at := 12,
    starts_at := 16, lengths_at := 18, store_at := 20, watch_head_at := 24,
    watch_next_at := 32, watch_block_at := 36, remap_at := 40, literal_state_at := 84, state_at := 44 }

private def initial : Array UInt32 := Id.run do
  let mut m := Array.replicate 90 (0 : UInt32)
  for (slot, value) in [(0,2), (4,1), (8,SAT_NONE), (9,SAT_NONE), (10,SAT_NONE),
      (12,1), (17,2), (18,2), (19,2), (20,0), (21,3), (22,2), (23,5),
      (24,0), (25,SAT_NONE), (26,2), (27,1), (28,SAT_NONE), (29,3),
      (32,SAT_NONE), (33,SAT_NONE), (34,SAT_NONE), (35,SAT_NONE),
      (36,3), (37,0), (38,5), (39,2), (40,2), (41,2),
      (47,1), (49,1), (80,11), (81,7)] do
    m := m.setIfInBounds slot value
  return SignedLookup.fixture layout m

private def complete : Array UInt32 := Id.run do
  let mut m := initial
  for (slot, value) in [(1,2), (2,2), (5,1), (6,1), (9,0), (10,1), (13,3), (14,5),
      (47,3), (48,3), (80,13)] do
    m := m.setIfInBounds slot value
  return SignedLookup.fixture layout m

-- The queue grows twice during propagation. A second run on the drained trail is a no-op.
example : sat_propagate layout initial 8 = some (SAT_NONE, complete) := by decide +kernel
example : sat_propagate layout complete 1 = some (SAT_NONE, complete) := by decide +kernel
example : sat_propagate layout initial 2 = none := by decide +kernel

-- The head advances past x0 on conflict, leaving the second queued literal unvisited.
private def inconsistent : Array UInt32 :=
  SignedLookup.fixture layout ((((initial.setIfInBounds 1 1).setIfInBounds 5 1).setIfInBounds 13 2).setIfInBounds 47 2)
example : sat_propagate layout inconsistent 4 =
    some (0, (inconsistent.setIfInBounds 48 1).setIfInBounds 80 12) := by decide +kernel

run_cmd do
  for name in [``Queue.trace_iff, ``Queue.positions, ``Queue.stopped, ``Queue.Extends.enqueued,
      ``Queue.Extends.relocated, ``Queue.preserved, ``Queue.drains, ``Queue.publish_frame,
      ``Queue.published_words, ``Queue.propagation_iff] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
