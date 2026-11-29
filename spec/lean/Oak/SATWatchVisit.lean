import Oak.SATEnqueue
import Oak.SATWatchSearch

/-! One step of the production watch-list loop. The four branches use the cached
other literal and the current assignment words. Interpreting those words as
a SAT valuation requires their agreement with the clause database and trail. -/

namespace Oak.SATPropagation.WatchVisit

open WatchSearch

structure Watch where
  clause : UInt32
  slot : UInt32
  next : UInt32
  other : UInt32
  value : UInt32
  start : UInt32
  width : UInt32
  cursor : UInt32

def readWatch (l : SatLayout) (mem : Array UInt32) (circular : Bool) (node : UInt32) : Watch :=
  let c := node >>> (1 : UInt32)
  let other := mem.getD (l.watch_block_at + node).toNat 0
  { clause := c, slot := node &&& 1, next := mem.getD (l.watch_next_at + node).toNat 0,
    other := other, value := mem.getD (l.assign_at + (other >>> (1 : UInt32))).toNat 0,
    start := mem.getD (l.starts_at + c).toNat 0, width := mem.getD (l.lengths_at + c).toNat 0,
    cursor := if circular then mem.getD (l.remap_at + c).toNat 0 else 2 }

/-- The two watched slots are present. Every unwatched candidate has been
falsified and the policy-selected cursor lies inside a nonempty suffix. -/
structure Exhausted (l : SatLayout) (mem : Array UInt32) (w : Watch) : Prop where
  admitted : w.width = 2 ∨ (2 ≤ w.cursor ∧ w.cursor < w.width)
  unavailable : ∀ i, 2 ≤ i → i < w.width → available l mem w.start i = false

private theorem exhausted_run (l : SatLayout) (m : Array UInt32) (f prev node : UInt32)
    (w : Watch) (fuel : Nat) (closed : Exhausted l m w) (enough : w.width.toNat - 2 < fuel) :
    sat_propagate.loop3 l m f prev node w.next false w.slot w.start w.width (w.width - 2) w.cursor fuel =
      some (m, false, 0, finish w.width w.cursor (w.width.toNat - 2)) := by
  rcases closed.admitted with two | ⟨lo, hi⟩
  · cases fuel with
    | zero => omega
    | succ fuel => simp [two, finish, binary_clause]
  · exact (exhausts_iff _ _ _ _ _ _ _ _ _ _ _ lo hi enough).mpr closed.unavailable

/-- A true blocker skips the clause and records a hit. -/
theorem blocked (l : SatLayout) (m : Array UInt32) (visits hits f prev node : UInt32)
    (circular : Bool) (fuel : Nat) (live : node ≠ SAT_NONE)
    (w : Watch) (read : readWatch l m circular node = w)
    (satisfied : w.value = 1 + (w.other &&& 1)) :
    sat_propagate.loop2 l m SAT_NONE visits hits circular f prev node (fuel + 1) =
      sat_propagate.loop2 l m SAT_NONE (visits + 1) (hits + 1) circular f node w.next fuel := by
  subst w
  simp [readWatch] at satisfied
  rw [sat_propagate.loop2]
  simp [readWatch, live, sat_lit_true, satisfied]

/-- A replacement moves the watch, saves the next search cursor and continues
with the predecessor of the removed node. -/
theorem moved (l : SatLayout) (m : Array UInt32) (count hits f prev node : UInt32)
    (circular : Bool) (fuel : Nat) (live : node ≠ SAT_NONE)
    (w : Watch) (read : readWatch l m circular node = w)
    (unsatisfied : w.value ≠ 1 + (w.other &&& 1)) (enough : (w.width - 2).toNat < fuel)
    (slot : UInt32) (left : Nat)
    (first : (visits w.width w.cursor (w.width - 2).toNat).find?
        (fun entry => available l m w.start entry.1) = some (slot, left)) :
    let out := relocate l m f prev node w.next w.slot w.start slot
    sat_propagate.loop2 l m SAT_NONE count hits circular f prev node (fuel + 1) =
      sat_propagate.loop2 l (out.setIfInBounds (l.remap_at + w.clause).toNat (advance w.width slot))
        SAT_NONE (count + 1) hits circular f prev w.next fuel := by
  have scan := first_available l m f prev node w.next w.slot w.start w.width w.cursor (w.width - 2) fuel enough
  rw [first] at scan
  subst w
  simp [readWatch] at scan unsatisfied
  rw [sat_propagate.loop2]
  simp [readWatch, live, sat_lit_true, unsatisfied, scan]

/-- The watch-list loop resumes at its saved successor with the exact arena
returned by the extracted enqueue. -/
theorem unit_of_run {out : Array UInt32} (l : SatLayout) (m : Array UInt32) (visits hits f prev node : UInt32)
    (circular : Bool) (fuel : Nat) (live : node ≠ SAT_NONE)
    (w : Watch) (read : readWatch l m circular node = w)
    (closed : Exhausted l m w) (enough : w.width.toNat - 2 < fuel)
    (unassigned : w.value = 0) (added : sat_enqueue l m w.other w.clause fuel = some ((),out)) :
    sat_propagate.loop2 l m SAT_NONE visits hits circular f prev node (fuel + 1) =
      sat_propagate.loop2 l out SAT_NONE (visits + 1) hits circular f node w.next fuel := by
  have doneScan := exhausted_run l m f prev node w fuel closed enough
  have miss (lit : UInt32) : (0 : UInt32) ≠ 1 + (lit &&& 1) := by
    have code := (Oak.SATEnqueue.literal_true lit 0).1
    change some (1 + (lit &&& 1)) = some _ at code
    rw [Option.some.inj code]
    unfold Oak.SATEnqueue.assignedValue
    split <;> decide
  subst w
  simp [readWatch] at doneScan added unassigned
  rw [sat_propagate.loop2]
  simp [readWatch, live, sat_lit_true, miss, doneScan, unassigned, added]

/-- A unit watch enqueues its other literal, then continues at the saved
successor. The enqueue theorem gives the exact trail, reason and memory frame. -/
theorem unit (l : SatLayout) (m : Array UInt32) (visits hits f prev node : UInt32)
    (circular : Bool) (fuel : Nat) (live : node ≠ SAT_NONE)
    (w : Watch) (read : readWatch l m circular node = w)
    (closed : Exhausted l m w) (enough : w.width.toNat - 2 < fuel)
    (unassigned : w.value = 0) (ready : Oak.SATEnqueue.Ready l m w.other) :
    ∃ out, Oak.SATEnqueue.Enqueued l m out w.other w.clause ∧
      sat_propagate.loop2 l m SAT_NONE visits hits circular f prev node (fuel + 1) =
        sat_propagate.loop2 l out SAT_NONE (visits + 1) hits circular f node w.next fuel := by
  obtain ⟨out, added, writes⟩ := Oak.SATEnqueue.enqueue l m w.other w.clause fuel ready
  exact ⟨out, writes, unit_of_run l m visits hits f prev node circular fuel live w read closed enough unassigned added⟩

/-- The watch-node encoding cannot produce the no-conflict sentinel as its clause index. -/
theorem clause_index_ne_none (node : UInt32) : node >>> (1 : UInt32) ≠ SAT_NONE := by
  intro eq
  have bound := node.toNat_lt
  have sentinel := congrArg UInt32.toNat eq
  simp [SAT_NONE, Nat.shiftRight_eq_div_pow] at sentinel
  omega

/-- A conflicting watch returns the clause in this iteration. Earlier visits
to the list contribute their existing counters and the arena stays intact. -/
theorem conflict (l : SatLayout) (m : Array UInt32) (visits hits f prev node : UInt32)
    (circular : Bool) (fuel : Nat) (live : node ≠ SAT_NONE)
    (w : Watch) (read : readWatch l m circular node = w)
    (closed : Exhausted l m w) (enough : w.width.toNat - 2 < fuel)
    (assigned : w.value ≠ 0) (unsatisfied : w.value ≠ 1 + (w.other &&& 1)) :
    sat_propagate.loop2 l m SAT_NONE visits hits circular f prev node (fuel + 1) =
      some (m, w.clause, visits + 1, hits, node, w.next) := by
  have doneScan := exhausted_run l m f prev node w fuel closed enough
  cases fuel with
  | zero => omega
  | succ fuel =>
    subst w
    simp [readWatch] at doneScan assigned unsatisfied
    rw [sat_propagate.loop2]
    simp [readWatch, live, sat_lit_true, unsatisfied, assigned, doneScan, sat_propagate.loop2, clause_index_ne_none]

end Oak.SATPropagation.WatchVisit
