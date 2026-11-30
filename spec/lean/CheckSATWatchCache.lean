import Oak.SATSignedFixture
import Oak.SATWatchCache
import Lean

set_option maxRecDepth 2048

open Oak Oak.SATPropagation Oak.SATPropagation.WatchVisit Oak.SATPropagation.WatchVisit.Semantics
open Oak.SATPropagation.WatchSearch.Relocation Oak.SATPropagation.WatchCache

namespace WatchCacheChecks

private def l : SatLayout :=
  { (default : SatLayout) with
    vars := 3, clause_cap := 3, store_cap := 6, level_at := 4, reason_at := 8, trail_at := 12,
    starts_at := 16, lengths_at := 19, store_at := 22, watch_head_at := 28, watch_next_at := 36,
    watch_block_at := 42, learnt_at := 48, literal_state_at := 48, remap_at := 54, state_at := 57 }

/-- The first clause [0,2,4] has an intentionally incorrect sibling cache
(3). A disjoint binary clause has both caches correct, and the unit clause
has no installed watches. The only pending literal is 1. -/
private def input : Array UInt32 :=
  SignedLookup.reserve l (#[2,0,0,0, 0,0,0,0, 0,0,0,0, 1,0,0,0,
    0,3,5, 3,2,1, 0,2,4,2,5,0,
    0,SAT_NONE,1,SAT_NONE,SAT_NONE,3,SAT_NONE,SAT_NONE,
    SAT_NONE,2,SAT_NONE,SAT_NONE,SAT_NONE,SAT_NONE,
    2,3,5,2,77,88, 2,2,2, 3,0,0,1,0,0])

private def s := Queue.initial l input
private def w : Watch := ⟨0,0,SAT_NONE,2,0,0,3,2⟩

private theorem reached : FirstWatchMiss.Reached l s false [] 0 w := by
  refine ⟨rfl,by decide +kernel,by constructor <;> decide +kernel,by decide +kernel,?_,by simp,?_,rfl,?_,
    Or.inr (by decide),by decide⟩
  · refine ⟨[],?_⟩
    simp only [List.nil_append, Represents, Chain, Pointer.valid, Pointer.read, Pointer.addr]; decide +kernel
  · constructor <;> first | decide +kernel | (intro; unfold Fits; decide +kernel) | (unfold Fits; decide +kernel)
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, SignedLookup.of_checks (by decide +kernel)⟩
    intro i hi
    have bound : i.toNat < 3 := UInt32.lt_iff_toNat_lt.mp hi
    have split : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
    have words : i = 0 ∨ i = 1 ∨ i = 2 := split.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp)
    rcases words with rfl | rfl | rfl <;> decide +kernel

private theorem layout : ActiveDB.Layout l input := by
  constructor
  · refine ⟨?_,by decide,by decide,by decide,?_⟩ <;> constructor <;> decide +kernel
  all_goals decide +kernel

private theorem three {i : UInt32} (h : i.toNat < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have cases : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  exact cases.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp)

private theorem db : ActiveDB.RepresentedDB l input := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro i h; rcases three h with rfl | rfl | rfl <;> decide +kernel
  · intro i j hi hj ne
    rcases three hi with rfl | rfl | rfl <;> rcases three hj with rfl | rfl | rfl <;>
      first | contradiction | decide +kernel

private def moved := (((((input.setIfInBounds 24 0).setIfInBounds 22 4).setIfInBounds 43 4).setIfInBounds
  28 SAT_NONE).setIfInBounds 36 SAT_NONE).setIfInBounds 32 0
private def after := moved.setIfInBounds 54 2
private theorem scan : sat_propagate.loop3 l input 0 SAT_NONE 0 SAT_NONE false 0 0 3 1 2 2 =
    some (moved,true,0,2) := by decide +kernel

-- The stale sibling is repaired. Both nodes of the other watched clause
-- retain their old words, and even the unused cache of the unit row is framed.
example : cached l input 1 ≠ opposite l input 1 ∧
    cached l after 1 = opposite l after 1 ∧ cached l after 2 = 5 ∧ cached l after 3 = 2 ∧
    cached l after 4 = 77 ∧ ¬ Watched l after 4 := by unfold Watched; decide +kernel

example : Exact l after := by
  obtain ⟨_,_,_,u⟩ := replacement reached layout db (by decide +kernel) scan
  apply u.preserves db
  intro q active ne
  have cap := active.1
  have size := active.2
  have owns : (owner q).toNat < 3 := cap
  have firstOrSecond : owner q = 0 ∨ owner q = 1 := by
    rcases three owns with h | h | h
    · exact .inl h
    · exact .inr h
    · rw [h] at size; exact False.elim ((by decide +kernel : ¬ 2 ≤ ActiveDB.width l s.mem 2) size)
  have half : (owner q).toNat = q.toNat / 2 := by
    simp only [owner, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have small : (owner q).toNat ≤ 1 := firstOrSecond.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  have nums : q.toNat = 0 ∨ q.toNat = 1 ∨ q.toNat = 2 ∨ q.toNat = 3 := by omega
  have n : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := nums.imp UInt32.toNat_inj.mp
    (Or.imp UInt32.toNat_inj.mp (Or.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp))
  rcases n with rfl | rfl | rfl | rfl <;> first | exact (ne rfl).elim | decide +kernel

-- A wrong cache on the untouched binary clause survives the actual scan.
-- Without a precondition for that node the global conclusion is false.
private def bad := input.setIfInBounds 44 0
private def badMoved := moved.setIfInBounds 44 0
example : sat_propagate.loop3 l bad 0 SAT_NONE 0 SAT_NONE false 0 0 3 1 2 2 =
    some (badMoved,true,0,2) ∧ cached l (badMoved.setIfInBounds 54 2) 2 ≠
      opposite l (badMoved.setIfInBounds 54 2) 2 := by decide +kernel

-- Enqueue touches an assignment, a trail entry, and its state; the wrong
-- sibling cache in the input stays wrong and the other pair stays exact.
private def enqueued := SignedLookup.fixture l ((((input.setIfInBounds 2 1).setIfInBounds 10 1).setIfInBounds 13 4).setIfInBounds 60 2)
private theorem enq : sat_enqueue l input 4 1 2 = some ((),enqueued) := by decide +kernel
private theorem room : SATEnqueue.Ready l input 4 := by constructor <;> decide +kernel
example : cached l enqueued 2 = opposite l enqueued 2 ∧ cached l enqueued 1 ≠ opposite l enqueued 1 := by
  obtain ⟨_,cache,words⟩ := enqueue_frame layout db room enq
  have a : Watched l input 2 := by unfold Watched; decide +kernel
  have b : Watched l input 1 := by unfold Watched; decide +kernel
  rw [cache 2 (by decide),words 2 a,cache 1 (by decide),words 1 b]
  decide +kernel

-- Row 0 initially has no installed nodes and both cache words are bad.
-- Inserting watch 1 links it ahead of the existing node 2 on literal 2.
private def fresh := (((input.setIfInBounds 28 SAT_NONE).setIfInBounds 30 2).setIfInBounds 42 99).setIfInBounds 43 99
private def first := (((fresh.setIfInBounds 54 2).setIfInBounds 36 SAT_NONE).setIfInBounds 28 0).setIfInBounds 42 2
private def both := ((first.setIfInBounds 37 2).setIfInBounds 30 1).setIfInBounds 43 0
private theorem firstRun : sat_watch l fresh 0 0 1 = some ((),first) := by decide +kernel
private theorem secondRun : sat_watch l first 0 1 1 = some ((),both) := by decide +kernel

example : cached l fresh 0 ≠ opposite l fresh 0 ∧ cached l fresh 1 ≠ opposite l fresh 1 ∧
    cached l first 0 = opposite l first 0 ∧ cached l first 1 ≠ opposite l first 1 ∧
    cached l both 0 = opposite l both 0 ∧ cached l both 1 = opposite l both 1 ∧
    cached l both 2 = cached l fresh 2 := by decide +kernel

-- Apply the abstract two-installation result directly to the two runs.
example : Exact l both := by
  have roomLayout (m : Array UInt32) (same : m.size = input.size) : ActiveDB.Layout l m :=
    layout.of_size same
  have fl := roomLayout fresh (by decide +kernel)
  have il := roomLayout first (by decide +kernel)
  have fd : ActiveDB.RepresentedDB l fresh := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro i h; rcases three h with rfl | rfl | rfl <;> decide +kernel
    · intro i j hi hj ne
      rcases three hi with rfl | rfl | rfl <;> rcases three hj with rfl | rfl | rfl <;>
        first | contradiction | decide +kernel
  have a := install fl fd (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) firstRun
  have b := install il (a.headers.transport fd) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) secondRun
  apply a.pair b fd
  intro q ⟨live,wide⟩ ne0 ne1
  have h := three (i := owner q) live
  have half : (owner q).toNat = q.toNat / 2 := by
    simp only [owner,UInt32.toNat_shiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have eq0 : q.toNat ≠ 0 := fun eq => ne0 (UInt32.toNat_inj.mp eq)
  have eq1 : q.toNat ≠ 1 := fun eq => ne1 (UInt32.toNat_inj.mp eq)
  rcases h with h | h | h
  · rw [h] at half
    change 0 = _ at half; omega
  · rw [h] at half
    change 1 = _ at half
    have nums : q.toNat = 2 ∨ q.toNat = 3 := by omega
    have cases : q = 2 ∨ q = 3 := nums.imp UInt32.toNat_inj.mp UInt32.toNat_inj.mp
    rcases cases with rfl | rfl <;> decide +kernel
  · rw [h] at wide
    exact False.elim ((by decide +kernel : ¬2 ≤ ActiveDB.width l fresh 2) wide)

run_cmd do
  for n in [``Exact.read,``Update.agreement,``Update.preserves,``replacement,``replacement_preserves,
      ``enqueue_frame,``enqueue_exact_iff,``steps_preserve,``Installation.pair,``install] do
    for axiomName in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "{n} depends on nonstandard axiom {axiomName}"

end WatchCacheChecks
