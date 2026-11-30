import Oak.SATEliminationExtend
import Lean

namespace EliminationExtendChecks
open Oak.SATPropagation Oak.SATPropagation.EliminationExtend

private def l : SatLayout := { (default : SatLayout) with
  vars := 3, assign_at := 0, elim_at := 8, store_cap := 32, state_at := 40 }

/-- Word rows are followed by signed pivot and length, exactly as the
source writer records them. Slot 63 holds ST_ELIM_USED. -/
private def arena (a b : UInt32) (rows : List UInt32) : Array UInt32 :=
  let payload : Array UInt32 := #[a,b,0,71,72,73,74,75] ++ rows.toArray
  (payload ++ Array.replicate (64-payload.size) 77).setIfInBounds 63 rows.length.toUInt32

private def full := arena 3 3 [1,2,1,2, 0,3,0,2, 3,3,1, 2,0,2,2]
private def compact := arena 3 3 [1,2,1,2, 3,3,1]

-- Replay the entire checked source routine on two distinct pivots.
-- The old and new stack lengths and footers genuinely differ.
private def values (m : Array UInt32) := (List.range 3).map (fun i => m.getD i 0)
example : (sat_extend l full 32).map (fun p => values p.2) = some [2,2,1] ∧
    (sat_extend l compact 32).map (fun p => values p.2) = some [2,2,1] ∧
    full.getD 63 0 = 15 ∧ compact.getD 63 0 = 7 := by decide +kernel

private def before := arena 2 1 [3,3,1, 2,0,2,2, 2,2,1]
private theorem suffix : ParentSuffix l before 3 2 16 10 2 :=
  .push (.push .empty (stop:=7) (width:=2) (by constructor <;> decide +kernel) (by decide))
    (width:=1) (by constructor <;> decide +kernel) (by decide)

-- Skipping both negative entries returns precisely the same physical
-- arena and final cursor, including the earlier positive unit's update.
example : sat_extend.loop2 l before 10 18 = sat_extend.loop2 l before 3 16 :=
  skip_negative_suffix suffix (by decide) (by decide +kernel)
example : (sat_extend.loop2 l before 10 18).map (fun p => (values p.1,p.2)) = some ([2,2,0],0) := by
  decide +kernel

-- A pivot already assigned true violates the hypothesis: an active negative
-- unit changes it to false, while jumping to the empty prefix keeps it true.
private def wrong := arena 2 2 [2,2,1]
example : (sat_extend.loop2 l wrong 3 8).map (fun p => p.1.getD 1 0) = some 1 ∧
    (sat_extend.loop2 l wrong 0 7).map (fun p => p.1.getD 1 0) = some 2 := by decide +kernel

run_cmd do
  for n in [``initialize_frame,``eliminated_starts_false,``Entry.scan_addresses,``skip_negative_entry,
      ``skip_negative_suffix,``initialized_skip] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end EliminationExtendChecks
