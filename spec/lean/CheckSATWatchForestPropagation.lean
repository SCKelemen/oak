import Oak.SATSignedFixture
import Oak.SATWatchForestPropagation
import Lean

set_option maxRecDepth 2048

open Oak Oak.SATPropagation Oak.SATPropagation.WatchVisit Oak.SATPropagation.WatchVisit.Semantics
open Oak.SATPropagation.WatchSearch Oak.SATPropagation.WatchSearch.Relocation
open Oak.SATPropagation.WatchInstallLists Oak.SATPropagation.WatchForestPropagation

namespace WatchForestPropagationChecks

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 3, clause_cap := 1, store_cap := 3, level_at := 4, reason_at := 8, trail_at := 12,
    starts_at := 16, lengths_at := 17, store_at := 18, watch_head_at := 21, watch_next_at := 29,
    watch_block_at := 31, learnt_at := 33, literal_state_at := 33, remap_at := 39, state_at := 40 }

-- The clause [0,2,4] is active. The queued word 1 falsifies the watch on 0.
private def initial : Array UInt32 :=
  SignedLookup.reserve l (#[2,0,0,0, 0,0,0,0, 0,0,0,0, 1,0,0,0, 0,3, 0,2,4,
    SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,
    99,99, 99,99, 0, 1,0,0,1,0,0])

private def first := (((initial.setIfInBounds 39 2).setIfInBounds 29 SAT_NONE).setIfInBounds 21 0).setIfInBounds 31 2
private def input := ((first.setIfInBounds 30 SAT_NONE).setIfInBounds 23 1).setIfInBounds 32 0
private def lists := push (push (fun _ => []) 0 0) 2 1
private def installed (q : UInt32) := q = 1 ∨ q = 0 ∨ False
private theorem layout : ActiveDB.Layout l initial := by
  constructor
  · refine ⟨?_,by decide,by decide,by decide,?_⟩ <;> constructor <;> decide +kernel
  all_goals decide +kernel

private theorem db {m : Array UInt32} (count : ActiveDB.count l m = 1)
    (row : ActiveDB.start l m 0 = 0 ∧ ActiveDB.width l m 0 = 3) : ActiveDB.RepresentedDB l m := by
  have only (q : UInt32) (active : q.toNat < ActiveDB.count l m) : q = 0 := by
    rw [count] at active; exact UInt32.toNat_inj.mp (show q.toNat = 0 by omega)
  refine ⟨by rw [count]; decide,?_,?_⟩
  · intro c hc; rw [only c hc,row.1,row.2]; decide
  · intro a b ha hb ne; exact (ne ((only a ha).trans (only b hb).symm)).elim

private theorem forest : State l input installed lists := by
  have empty : State l initial (fun _ => False) (fun _ => []) := by
    apply State.empty; intro f valid
    have h : f.toNat < 8 := valid
    have all : ∀ i : Fin 8, (Pointer.head i.val.toUInt32).read l initial = SAT_NONE := by decide +kernel
    exact (show f.toNat.toUInt32 = f from UInt32.ofNat_toNat).symm ▸ all ⟨_,h⟩
  have a : sat_watch l initial 0 0 1 = some ((),first) := by decide +kernel
  have b : sat_watch l first 0 1 1 = some ((),input) := by decide +kernel
  exact empty.installPair layout (db rfl (by decide +kernel)) (by decide) (by decide)
    (by unfold Pointer.valid; decide) (by unfold Pointer.valid; decide) (by decide) (by decide) a b

private def s := Queue.initial l input
private def w : Watch := ⟨0,0,SAT_NONE,2,0,0,3,2⟩
private theorem reached : FirstWatchMiss.Reached l s false [] 0 w := by
  refine ⟨rfl,by decide +kernel,by constructor <;> decide +kernel,by decide +kernel,?_,by simp,?_,rfl,?_,
    Or.inr (by decide),by decide⟩
  · exact ⟨[],forest.physical 0 (by unfold Pointer.valid; decide)⟩
  · constructor <;> first | decide +kernel | (intro; unfold Fits; decide +kernel) | (unfold Fits; decide +kernel)
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, SignedLookup.of_checks (by decide +kernel)⟩
    intro i hi
    have bound : i.toNat < 3 := UInt32.lt_iff_toNat_lt.mp hi
    have split : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
    have words : i = 0 ∨ i = 1 ∨ i = 2 := split.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp)
    rcases words with rfl | rfl | rfl <;> decide +kernel

private def moved := (((((input.setIfInBounds 20 0).setIfInBounds 18 4).setIfInBounds 32 4).setIfInBounds
  21 SAT_NONE).setIfInBounds 29 SAT_NONE).setIfInBounds 25 0
private def after := moved.setIfInBounds 39 2
private theorem scan : sat_propagate.loop3 l input 0 SAT_NONE 0 SAT_NONE false 0 0 3 1 2 2 =
    some (moved,true,0,2) := by decide +kernel
private theorem relocated : State l after installed (rekey lists 0 4 0 []) := by
  obtain ⟨j,t,tail,found,source,_,_,newState,_⟩ := replacement forest reached
    (layout.of_size (by decide +kernel)) (db rfl (by decide +kernel)) scan
  change some ((2:UInt32),0) = some (j,t) at found
  cases Option.some.inj found
  change [0] = 0 :: tail at source
  cases List.cons.inj source |>.2
  exact newState

-- The extracted scan removes the old source occurrence, links the destination
-- and leaves the actual sibling untouched. An implementation which kept the
-- moved node on its old list would violate this check.
example : Represents l after 0 [] ∧ Represents l after 2 [1] ∧ Represents l after 4 [0] ∧
    ¬Represents l after 0 [0] := by
  refine ⟨relocated.physical 0 (by unfold Pointer.valid; decide),relocated.physical 2 (by unfold Pointer.valid; decide),
    relocated.physical 4 (by unfold Pointer.valid; decide),?_⟩
  intro also
  have impossible := represents_unique (relocated.physical 0 (by unfold Pointer.valid; decide)) also
  contradiction

private def enqueued := SignedLookup.fixture l ((((after.setIfInBounds 2 1).setIfInBounds 10 0).setIfInBounds 13 4).setIfInBounds 43 2)
example : State l enqueued installed (rekey lists 0 4 0 []) := by
  have ran : sat_enqueue l after 4 0 2 = some ((),enqueued) := by decide +kernel
  exact enqueue relocated (layout.of_size (by decide +kernel)) (db rfl (by decide +kernel))
    (by constructor <;> decide +kernel) ran

run_cmd do
  for name in [``separate,``moveState,``represents_unique,``replacement,``enqueue] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{name} depends on nonstandard axiom {ax}"

end WatchForestPropagationChecks
