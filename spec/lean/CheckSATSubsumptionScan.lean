import Oak.SATSubsumptionScan
import Lean

open Oak.SATPropagation Oak.SATPropagation.Subsumption

namespace SubsumptionScanChecks

private def layout : SatLayout := { (default : SatLayout) with
  vars := 6, seen_at := 0, store_at := 8, lock_at := 16, state_at := 25, store_cap := 15, clause_cap := 3 }

-- Source clause marks represent [0,3,4]. The initial arrays, lock and
-- subsumption counter are visible to the shared post-scan dispatcher.
private def arena (lits : List UInt32) : Array UInt32 :=
  #[1,2,1,0,0,0,0,0] ++ lits.toArray ++ Array.replicate (55-lits.length) 0

private def fast (lits : List UInt32) (need : UInt32) (fuel : Nat) :=
  sat_scan_candidate.loop1 layout (arena lits) 0 lits.length.toUInt32 need 0 0 0 0 fuel

private def full (lits : List UInt32) (fuel : Nat) :=
  sat_full_candidate.loop1 layout (arena lits) 0 lits.length.toUInt32 0 0 0 0 fuel

-- On the third miss the actual fast loop exits. Its full-scan counterpart
-- finds two later hits; neither hit count admits an action.
example : fast [6,8,10,0,3] 4 6 = some (0,0,0,5) ∧ full [6,8,10,0,3] 6 = some (2,0,0,5) := by decide +kernel

-- The complete loop needs six frames and the optimized path takes four.
example : fast [6,8,10,0,3] 4 4 = some (0,0,0,5) ∧ full [6,8,10,0,3] 4 = none := by decide +kernel

private def recordCall : Strengthen := fun _ a d c pivot fuel =>
  some ((),(((a.setIfInBounds 58 d).setIfInBounds 59 c).setIfInBounds 60 pivot).setIfInBounds 61 fuel.toUInt32)

private def observe (lits : List UInt32) (need work : UInt32) (closed flagged : Bool) :=
  let a := arena lits
  let a := if closed then a.setIfInBounds 25 3 else a
  let q := sat_scan_candidate.loop1 layout a 0 lits.length.toUInt32 need 0 0 0 0 6
  (execute q recordCall layout a 1 2 need lits.length.toUInt32 work flagged 6).map fun (w,changed,b) =>
    (w,changed,[b.getD 17 0,b.getD 57 0,b.getD 58 0,b.getD 59 0,b.getD 60 0,b.getD 61 0])

example : observe [0,3,4] 3 4294967295 false false = some (2,true,[2,1,0,0,0,0]) := by decide +kernel
example : observe [0,2,4] 3 0 false false = some (3,true,[0,0,1,2,2,6]) := by decide +kernel
example : observe [0,2,4] 3 0 true false = some (3,false,[0,0,0,0,0,0]) := by decide +kernel
example : observe [6,8,10,0,3] 4 0 false true = some (5,true,[0,0,0,0,0,0]) := by decide +kernel
example : execute (fast [0,2,4] 3 6) (fun _ _ _ _ _ _ => none) layout (arena [0,2,4]) 1 2 3 3 0 false 6 = none :=
  by decide +kernel

run_cmd do
  for n in [``classification,``charge,``action_eq,``execution] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end SubsumptionScanChecks
