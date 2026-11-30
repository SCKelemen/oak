import Oak.SATSignedFixture
import Oak.SATWatchRebuild
import Lean

open Oak.SATPropagation Oak.SATPropagation.WatchCache Oak.SATPropagation.WatchInstallLists
open Oak.SATPropagation.WatchRebuild Oak.SATPropagation.WatchSearch.Relocation

namespace WatchRebuildChecks

private def l : SatLayout := { (default : SatLayout) with
  vars := 3, clause_cap := 4, store_cap := 6, trail_at := 3, starts_at := 6, lengths_at := 10,
  store_at := 14, watch_head_at := 20, watch_next_at := 28, watch_block_at := 36,
  learnt_at := 44, literal_state_at := 44, remap_at := 50, state_at := 54 }

/-- The active rows are [], [0,2], [5], and [2,2,4]. All incoming heads,
links, blockers and cursors contain junk. Literal 2 must receive three nodes. -/
private def input : Array UInt32 :=
  SignedLookup.reserve l (#[0,0,0,0,0,0, 0,0,2,3, 0,2,1,3, 0,2,5,2,2,4] ++
  Array.replicate 28 77 ++ #[4,77,77,77,77,77,77,77])

private theorem inRange {i : UInt32} {n : Nat} (h : i.toNat < n) :
    i ∈ (List.range n).map Nat.toUInt32 :=
  List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr h,by simp⟩

private theorem four {i : UInt32} (h : i.toNat < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have mem : i ∈ ([0,1,2,3] : List UInt32) := inRange h
  simpa using mem

private theorem ready : Ready l input := by
  have layout : ActiveDB.Layout l input := by
    constructor
    · refine ⟨?_, by decide, by decide, by decide, ?_⟩ <;> constructor <;> decide +kernel
    all_goals decide +kernel
  have db : ActiveDB.RepresentedDB l input := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro c live; rcases four live with rfl | rfl | rfl | rfl <;> decide +kernel
    · intro c d hc hd ne
      rcases four hc with rfl | rfl | rfl | rfl <;> rcases four hd with rfl | rfl | rfl | rfl <;>
        first | contradiction | decide +kernel
  refine ⟨layout,db,?_⟩
  intro q w
  have mem : q ∈ ([0,1,2,3,4,5,6,7] : List UInt32) := inRange (n := 8) (boundedNode db w)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def rebuiltMem := (sat_rebuild_watches_pass l input 4 9).get!.2

-- The theorem applies to the physical run from the dirty arena.
example : Frame l input rebuiltMem ∧ Rebuilt l rebuiltMem := by
  obtain ⟨out,ran,fr,done⟩ := rebuilt ready (kept := 4) (fuel := 9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [rebuiltMem,ran,Option.get!_some] using And.intro fr done

-- Check the concrete list order and sentinel, including two slots of one
-- clause prepended to the same list and the former head of the other row.
example : Represents l rebuiltMem 0 [2] ∧ Represents l rebuiltMem 2 [7,6,3] ∧
    Represents l rebuiltMem 5 [] := by
  simp only [Represents, Chain, Pointer.valid, Pointer.read, Pointer.addr]
  decide +kernel
example : ([2,3,6,7] : List UInt32).map (cached l rebuiltMem) = [2,0,2,2] := by decide +kernel
example : ([0,1,2,3] : List UInt32).map (cursorAt l rebuiltMem) = [77,2,77,2] := by decide +kernel
example : rebuiltMem.getD 36 0 = 77 ∧ rebuiltMem.getD 40 0 = 77 ∧ rebuiltMem.getD 55 0 = 77 := by decide +kernel

-- Both extracted loops require a stop step after their final iteration.
example : sat_rebuild_watches_pass l input 4 8 = none := by decide +kernel
example : sat_rebuild_watches_pass.loop2 l input 4 0 4 = none := by decide +kernel

-- A header literal outside the allocated region cannot satisfy the boundary.
example : ¬ Ready l (input.setIfInBounds 14 8) := by
  intro r
  have h := r.heads 2 (by unfold Watched; decide +kernel)
  exact (by decide +kernel : ¬ (watched l (input.setIfInBounds 14 8) 2).toNat < headCount l) h

open Lean Elab Command
run_cmd do
  for name in [``WatchRebuild.clear, ``WatchRebuild.rows, ``WatchRebuild.rebuild,
      ``WatchRebuild.Frame.headers, ``WatchRebuild.Frame.ready, ``WatchRebuild.rebuilt] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"

end WatchRebuildChecks
