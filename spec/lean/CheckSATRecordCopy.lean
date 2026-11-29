import Oak.SATRecordCopy
import Lean

open Oak.SATPropagation Oak.SATPropagation.RecordCopy

private def layout (capacity : UInt32) : SatLayout :=
  { (default : SatLayout) with record_at := 7, record_cap := capacity, state_at := 12 }

private def initial (cursor : UInt32) : Array UInt32 := Id.run do
  let m := Array.replicate 44 (91 : UInt32)
  let m := (((m.setIfInBounds 1 31).setIfInBounds 2 32).setIfInBounds 3 33).setIfInBounds 4 34
  let m := ((m.setIfInBounds 7 71).setIfInBounds 8 72).setIfInBounds 9 73
  return ((m.setIfInBounds 38 cursor).setIfInBounds 39 7).setIfInBounds 42 9

private def copied : Array UInt32 := (((initial 2).setIfInBounds 9 31).setIfInBounds 10 32).setIfInBounds 38 4
private def overflow (m : Array UInt32) := (m.setIfInBounds 39 0).setIfInBounds 42 1

-- Existing noncanonical flag words are preserved on success. The exact fit
-- needs two writes and one final loop guard evaluation.
example : Ready (layout 4) (initial 2) 1 2 := by constructor <;> decide +kernel
example : sat_record_words (layout 4) (initial 2) 1 2 3 = some ((), copied) := by decide +kernel
example : sat_record_words (layout 4) (initial 2) 1 2 2 = none := by decide +kernel

-- All 44 words are compared after a partial write and a further scalar overflow.
example : Ready (layout 4) (initial 2) 1 4 := by constructor <;> decide +kernel
example : sat_record_words (layout 4) (initial 2) 1 4 3 = some ((), overflow copied) := by decide +kernel
example : scalarFold (layout 4) (initial 2) 1 0 4 = some ((), overflow copied) := by decide +kernel

-- Requesting no words from a full record keeps both flags. Requesting one
-- word from a full record publishes overflow without changing its prefix.
example : sat_record_words (layout 2) (initial 2) 1 0 1 = some ((), initial 2) := by decide +kernel
example : sat_record_words (layout 2) (initial 2) 1 1 1 = some ((), overflow (initial 2)) := by decide +kernel
example : sat_record_words (layout 0) (initial 0) 1 0 1 = some ((), initial 0) := by decide +kernel
example : sat_record_words (layout 0) (initial 0) 1 1 1 = some ((), overflow (initial 0)) := by decide +kernel

example : (words (overflow copied) 7 4, (overflow copied).getD 42 0 == 1) =
    Oak.SolverLaws.recordWords 4 [71, 72] false [31, 32, 33, 34] := by decide +kernel

run_cmd do
  for name in [``bulk, ``published, ``bulk_eq_scalar, ``refines_recordWords] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
