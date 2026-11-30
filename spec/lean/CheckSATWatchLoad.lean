import Oak.SATLoadState
import Lean
open Oak.SATPropagation Oak.SATPropagation.WatchLoad

namespace WatchLoadChecks

private def l : SatLayout := { (default : SatLayout) with
  vars := 3, clause_cap := 2, store_cap := 6, seen_at := 0, starts_at := 3, lengths_at := 5,
  ids_at := 7, store_at := 9, watch_head_at := 15, watch_next_at := 23, watch_block_at := 27,
  learnt_at := 31, remap_at := 35, lock_at := 37, cact_at := 39, state_at := 41 }
private def m : Array UInt32 :=
  let a := (Array.replicate 85 0).setIfInBounds 17 SAT_NONE
  let a := a.setIfInBounds 19 SAT_NONE
  let a := a.setIfInBounds 31 2
  let a := a.setIfInBounds 32 4
  a.setIfInBounds 35 99
private def obs (m : Array UInt32) : List UInt32 :=
  [row l m,used l m,get l m .starts 0,get l m .lengths 0,get l m .ids 0,get l m .store 0,
   get l m .store 1,get l m .heads 2,get l m .heads 4,get l m .blockers 0,get l m .blockers 1,get l m .cursors 0]

example : (sat_add_learnt l m 0 9 1).map (fun p => (p.1,obs p.2)) =
  some (0,[1,0,0,0,9,0,0,SAT_NONE,SAT_NONE,0,0,99]) := by decide +kernel
example : (sat_add_learnt l m 1 9 2).map (fun p => (p.1,obs p.2)) =
  some (0,[1,1,0,1,9,2,0,SAT_NONE,SAT_NONE,0,0,99]) := by decide +kernel
example : (sat_add_learnt l m 2 9 3).map (fun p => (p.1,obs p.2)) =
  some (0,[1,2,0,2,9,2,4,0,1,4,2,2]) := by decide +kernel
example : sat_add_learnt l m 2 9 2 = none := by decide +kernel
example : (sat_add_learnt l m 7 9 10).map (fun p => (p.1,get l p.2 .state 8,row l p.2)) =
  some (SAT_NONE,SAT_EXCEEDED_STORE,0) := by decide +kernel

example : (sat_read_clause l m #[2,2,4] 0 3 4).map (fun p => (p.1,get l p.2 .scratch 0,get l p.2 .scratch 1)) =
  some (2,2,4) := by decide +kernel
example : (sat_read_clause l m #[2,3] 0 2 3).map (fun p => (p.1,get l p.2 .state 8)) =
  some (SAT_NONE,0) := by decide +kernel
example : (sat_read_clause l m #[2,3,6] 0 3 4).map (fun p => (p.1,get l p.2 .state 8)) =
  some (SAT_NONE,SAT_MALFORMED) := by decide +kernel

-- Eight raw words, although the physical scratch holds four. Duplicates
-- leave exactly three distinct variables; pre-existing trailing scratch and
-- seen words are checked explicitly as well.
example : (sat_read_clause l m #[2,2,4,0,2,4,4,0] 0 8 9).map (fun p =>
    (p.1, [get l p.2 .scratch 0,get l p.2 .scratch 1,get l p.2 .scratch 2,
      get l p.2 .seen 0,get l p.2 .seen 1,get l p.2 .seen 2])) =
  some (3,[2,4,0,0,0,0]) := by decide +kernel
example : (sat_read_clause l m #[2,2,2,3,2,2,2,2] 0 8 9).map (fun p =>
    (p.1,get l p.2 .state 8,get l p.2 .seen 1)) = some (SAT_NONE,0,0) := by decide +kernel

-- A genuine allocation, two equally watched rows, a live clause reason,
-- and a final empty row. The second pair must link back to the first pair.
private def chained : Option (List UInt32) := do
  let l ← sat_layout 3 3 4 0 10
  let m := Array.replicate l.total.toNat (0 : UInt32)
  let m := (List.range (cap l .heads)).foldl (fun a i => put l a .heads i SAT_NONE) m
  let m := put l (put l m .scratch 0 2) .scratch 1 4
  let (first,m) ← sat_add_learnt l m 2 11 3
  let (_,m) ← sat_enqueue l m 2 first 3
  let (second,m) ← sat_add_learnt l m 2 12 3
  let (third,m) ← sat_add_learnt l m 0 13 1
  let (refused,m) ← sat_add_learnt l m 0 14 1
  pure [first,second,third,refused,row l m,used l m,
    get l m .assign 1,get l m .reason 1,get l m .trail 0,get l m .state 3,get l m .state 4,
    get l m .heads 2,get l m .heads 4,get l m .links 2,get l m .links 3,
    get l m .blockers 0,get l m .blockers 1,get l m .blockers 2,get l m .blockers 3,
    get l m .cursors 0,get l m .cursors 1,get l m .scratch 0,get l m .scratch 1]

example : chained = some [0,1,2,SAT_NONE,3,4,1,0,2,1,0,2,3,0,1,4,2,4,2,2,2,2,4] := by decide +kernel

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``allocated, ``copy_loop, ``publish_read, ``Oak.SATPropagation.WatchLoad.insert, ``input_valid, ``read_frame, ``retained, ``nonmalformed_frame,
      ``appended, ``Appended.represented, ``Appended.installed, ``LoaderState.admitted, ``LoaderState.insert] do
    let axioms ← collectAxioms theoremName
    for a in axioms do
      unless allowed.contains a do throwError "{theoremName} depends on {a}"

end WatchLoadChecks
