import Oak.SATEliminationPush
import Lean

namespace EliminationPushChecks

open Oak.SATPropagation EliminationSpace EliminationPush

private def l := (sat_layout 4 2 8 0 0).get!
private def before : Array UInt32 := Id.run do
  let mut a := Array.replicate l.total.toNat 97
  a := a.setIfInBounds (l.starts_at+1).toNat 2
  a := a.setIfInBounds (l.lengths_at+1).toNat 3
  a := a.setIfInBounds (l.store_at+2).toNat 5
  a := a.setIfInBounds (l.store_at+3).toNat 1
  a := a.setIfInBounds (l.store_at+4).toNat 5
  a := a.setIfInBounds (l.lock_at+1).toNat 0
  a := a.setIfInBounds (l.occ_list_at+2).toNat 1
  a := a.setIfInBounds l.elim_at.toNat 101
  a := a.setIfInBounds (l.elim_at+1).toNat 102
  a := a.setIfInBounds (l.elim_at+2).toNat 103
  return a.setIfInBounds (cursorAt l) 3

private def result := ((sat_push_eliminated l before 1 1 4).get!).2

private theorem physical : Physical l before.size :=
  allocated (v:=4) (c:=2) (s:=8) (r:=0) (f:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem pushed : Appended l before result 1 1 :=
  of_run (f:=4) physical (by decide +kernel) (by decide +kernel)

-- The destination exactly fills capacity. Preserve the prior prefix,
-- duplicate literal, intervening signed word, pivot and final length.
example : (List.range 8).map (fun i => result.getD (l.elim_at.toNat+i) 0) = [101,102,103,5,1,5,1,3] ∧
    used l result=8 ∧ parentAt l result 2=1 ∧ lengthAt l result 1=3 ∧
    lockAt l result 1=0 ∧ startAt l result 1=2 := by decide +kernel

example : result.getD (l.elim_at.toNat+1) 0 = before.getD (l.elim_at.toNat+1) 0 :=
  pushed.old_stack physical 1 (by decide +kernel)

-- Short by one word: the original arena and its published prefix survive.
private def short := before.setIfInBounds (cursorAt l) 4
example : sat_push_eliminated l short 1 1 4 = some (false,short) :=
  push_declined l short 1 1 4 (by decide +kernel)
example : sat_push_eliminated l before 1 1 3 = none := by decide +kernel

run_cmd do
  for n in [``EliminationPush.allocated,``of_run,``append_reserved,``Appended.before_stack,
      ``Appended.old_stack,``Appended.planner_reads,``Appended.planned_lengths] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"

end EliminationPushChecks
