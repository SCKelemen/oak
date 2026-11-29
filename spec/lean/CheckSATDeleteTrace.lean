import Oak.SATDeleteTrace
import Lean

open Oak.SATPropagation

private def layout (cap : UInt32) : SatLayout := (sat_layout 3 5 12 cap 0).getD default

-- Keep the untouched words distinguishable from empty certificate slots.
private def arena (l : SatLayout) (recordOn printing : UInt32) : Array UInt32 := Id.run do
  let mut m : Array UInt32 := Array.replicate l.total.toNat 71
  m := m.setIfInBounds (l.state_at+ST_CLAUSES).toNat 3
  m := m.setIfInBounds (l.state_at+ST_TRAIL_LEN).toNat 2
  m := m.setIfInBounds (l.state_at+ST_RECORD_USED).toNat 1
  m := m.setIfInBounds (l.state_at+ST_RECORD_ON).toNat recordOn
  m := m.setIfInBounds (l.state_at+ST_RECORD_OVERFLOW).toNat 0
  m := m.setIfInBounds (l.state_at+ST_PRINT).toNat printing
  m := m.setIfInBounds (l.state_at+ST_NEXT_ID).toNat 42
  for (flag,i) in [2,1,2].zipIdx do
    m := m.setIfInBounds (l.lock_at.toNat+i) flag
    m := m.setIfInBounds (l.ids_at.toNat+i) (UInt32.ofNat (100+i))
  return m

private def appended (l : SatLayout) (m : Array UInt32) (words : List UInt32) :=
  (words.zipIdx.foldl (fun a (w,i) => a.setIfInBounds (l.record_at.toNat+1+i) w) m).setIfInBounds
    (l.state_at+ST_RECORD_USED).toNat (UInt32.ofNat (1+words.length))

-- Type 1, prior ID 41, two marked clauses, then their stable IDs 100 and 102.
example : let l := layout 8; let m := arena l 1 0
    sat_delete_binary_trace l m 4 = some (false,appended l m [1,41,2,100,102]) := by decide +kernel

-- Only the first marked ID fits. The final attempt disables recording and
-- raises overflow. The trail, descriptors, lock table and print flag survive.
example : let l := layout 5; let m := arena l 1 0
    sat_delete_binary_trace l m 4 = some (false,
      ((appended l m [1,41,2,100]).setIfInBounds (l.state_at+ST_RECORD_ON).toNat 0).setIfInBounds
        (l.state_at+ST_RECORD_OVERFLOW).toNat 1) := by decide +kernel

example : let l := layout 8; let m := arena l 0 0
    sat_delete_binary_trace l m 4 = some (false,m) := by decide +kernel

-- The projection reports that execution would enter host printing.
example : let l := layout 8; let m := arena l 0 1
    sat_delete_binary_trace l m 4 = some (true,m) := by decide +kernel

run_cmd do
  for name in [``DeleteTrace.allocated, ``DeleteTrace.Frame.compaction, ``DeleteTrace.completes, ``DeleteTrace.handoff, ``DeleteTrace.binary] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
