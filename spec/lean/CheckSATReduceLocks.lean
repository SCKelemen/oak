import Oak.SATReduceLocks
import Lean

open Oak.SATPropagation Oak.SATPropagation.ReduceLocks

private def layout : SatLayout := (sat_layout 5 6 18 12 0).getD default

-- The first two trail entries share learned reason 1. The third is a decision
-- and the fourth has original reason 0. All old lock words begin as garbage.
private def arena (activity : List UInt32) : Array UInt32 := Id.run do
  let l := layout
  let mut m : Array UInt32 := Array.replicate l.total.toNat 77
  m := m.setIfInBounds (l.state_at+ST_CLAUSES).toNat 5
  m := m.setIfInBounds (l.state_at+ST_INITIAL).toNat 1
  m := m.setIfInBounds (l.state_at+ST_TRAIL_LEN).toNat 4
  for (reason,index) in [1,1,SAT_NONE,0].zipIdx do
    m := m.setIfInBounds (l.reason_at.toNat+index) reason
    m := m.setIfInBounds (l.trail_at.toNat+index) (UInt32.ofNat (2*index))
  for (value,c) in activity.zipIdx do
    m := m.setIfInBounds (l.cact_at.toNat+c) value
    m := m.setIfInBounds (l.lengths_at.toNat+c) 3
  return m

private def marked (a : Array UInt32) (marks : List UInt32) : Array UInt32 :=
  marks.zipIdx.foldl (fun m (v,c) => m.setIfInBounds (layout.lock_at.toNat+c) v) a

-- Clause 1 has below-mean activity but remains locked. Unlocked clause 4
-- is the only one whose activity falls below the candidates' actual mean.
private def uneven := arena [0,0,100,100,0]
example : sat_reduce_marks layout uneven 6 =
    some ((),marked uneven [1,1,0,0,2]) := by decide +kernel

-- With all activities equal the fallback visits locked clause 1 before it
-- deletes oldest eligible clause 2 to meet the quota.
private def equal := arena [0,0,0,0,0]
example : sat_reduce_marks layout equal 6 =
    some ((),marked equal [1,1,2,0,0]) := by decide +kernel

example : sat_reduce_marks layout equal 5 = none := by decide +kernel

run_cmd do
  for name in [``ReduceLocks.allocated, ``ReduceLocks.completes, ``ReduceLocks.successful, ``ReduceLocks.live_reason] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
