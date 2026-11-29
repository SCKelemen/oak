import Oak.SATEnqueue
import Oak.SATWatchSearch

/-! Queue handling in the extracted SAT propagator. Each dequeue uses the
current trail and invokes the production watch-list loop for the negation of
that literal. Fuel bounds the extracted run, independently of the SAT budget. -/

namespace Oak.SATPropagation.Queue

structure State where
  mem : Array UInt32
  conflict : UInt32
  head : UInt32
  visits : UInt32
  hits : UInt32

def State.result (s : State) := (s.mem, s.conflict, s.head, s.visits, s.hits)

def word (l : SatLayout) (mem : Array UInt32) (k : UInt32) : UInt32 :=
  mem.getD (l.state_at + k).toNat 0

def length (l : SatLayout) (s : State) := word l s.mem ST_TRAIL_LEN

def literal (l : SatLayout) (s : State) := s.mem.getD (l.trail_at + s.head).toNat 0

def watchList (l : SatLayout) (circular : Bool) (s : State) (fuel : Nat) :=
  let falsified := literal l s ^^^ 1
  let node := s.mem.getD (l.watch_head_at + falsified).toNat 0
  sat_propagate.loop2 l s.mem s.conflict s.visits s.hits circular falsified SAT_NONE node fuel

private def run (l : SatLayout) (circular : Bool) (s : State) (fuel : Nat) :=
  sat_propagate.loop1 l s.mem s.conflict s.head (l.state_at + ST_TRAIL_LEN) s.visits s.hits circular fuel

/-- Each entry pairs its zero-based trail index with the word read at that
time. A watch-list visit can append entries before the next dequeue. -/
inductive Trace (l : SatLayout) (circular : Bool) :
    Nat → State → List (Nat × UInt32) → State → Prop where
  | stop {fuel s} (end_ : s.conflict ≠ SAT_NONE ∨ length l s ≤ s.head) :
      Trace l circular (fuel + 1) s [] s
  | visit {fuel s out entries mem conflict visits hits prev node}
      (live : s.conflict = SAT_NONE) (inside : s.head < length l s)
      (visited : watchList l circular s fuel = some (mem, conflict, visits, hits, prev, node))
      (rest : Trace l circular fuel ⟨mem, conflict, s.head + 1, visits, hits⟩ entries out) :
      Trace l circular (fuel + 1) s ((s.head.toNat, literal l s) :: entries) out

private theorem run_succ (l : SatLayout) (circular : Bool) (s : State) (fuel : Nat) :
    run l circular s (fuel + 1) =
      if s.head < length l s ∧ s.conflict = SAT_NONE then do
        let (mem, conflict, visits, hits, _, _) ← watchList l circular s fuel
        run l circular ⟨mem, conflict, s.head + 1, visits, hits⟩ fuel
      else some s.result := by
  simp [run, sat_propagate.loop1, word, length, watchList, literal, State.result]

/-- Successful runs are precisely the legal queue traces at that fuel. -/
theorem trace_iff (l : SatLayout) (circular : Bool) (s out : State) (fuel : Nat) :
    sat_propagate.loop1 l s.mem s.conflict s.head (l.state_at + ST_TRAIL_LEN)
        s.visits s.hits circular fuel = some out.result ↔
      ∃ entries, Trace l circular fuel s entries out := by
  change run l circular s fuel = some out.result ↔ _
  constructor
  · induction fuel generalizing s with
    | zero => simp [run, sat_propagate.loop1]
    | succ fuel ih =>
      rw [run_succ]
      split
      · rename_i active
        cases seen : watchList l circular s fuel with
        | none => simp
        | some v =>
          obtain ⟨mem, conflict, visits, hits, prev, node⟩ := v
          intro executed
          obtain ⟨entries, later⟩ := ih ⟨mem, conflict, s.head + 1, visits, hits⟩ (by simpa using executed)
          exact ⟨_, .visit active.2 active.1 seen later⟩
      · rename_i inactive
        intro ended
        have eq : s = out := by
          cases s; cases out
          simpa [State.result] using ended
        subst out
        refine ⟨[], .stop ?_⟩
        by_cases live : s.conflict = SAT_NONE
        · exact Or.inr (UInt32.not_lt.mp (fun h => inactive ⟨h, live⟩))
        · exact Or.inl live
  · rintro ⟨_, trace⟩
    induction trace with
    | stop end_ =>
      rw [run_succ]
      rcases end_ with conflict | empty
      · simp [conflict]
      · simp [UInt32.not_lt.mpr empty]
    | visit live inside visited rest ih =>
      rw [run_succ]
      simpa [inside, live, visited] using ih

private theorem head_next {head len : UInt32} (inside : head < len) :
    (head + 1).toNat = head.toNat + 1 := by
  have := len.toNat_lt
  rw [UInt32.lt_iff_toNat_lt] at inside
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by simp only [UInt32.toNat_one]; omega)]
  rfl

/-- The saved head advances exactly once for every entry, without wrapping.
The indices form a contiguous range even when a visit changes the trail length. -/
theorem positions {l circular fuel s entries out} (t : Trace l circular fuel s entries out) :
    entries.map Prod.fst = List.range' s.head.toNat entries.length ∧
      out.head.toNat = s.head.toNat + entries.length := by
  induction t with
  | stop => simp
  | visit live inside visited rest ih =>
    obtain ⟨indices, count⟩ := ih
    have inc := head_next inside
    simp only [List.map_cons, List.length_cons, List.range'_succ]
    simp only at indices count
    rw [inc] at indices count
    exact ⟨by simp [indices], by omega⟩

theorem stopped {l circular fuel s entries out} (t : Trace l circular fuel s entries out) :
    out.conflict ≠ SAT_NONE ∨ length l out ≤ out.head := by
  induction t with
  | stop end_ => exact end_
  | visit _ _ _ _ ih => exact ih

/-- A visit preserves every existing literal and may append new literals. -/
structure Extends (l : SatLayout) (before after : Array UInt32) : Prop where
  count : word l before ST_TRAIL_LEN ≤ word l after ST_TRAIL_LEN
  oldEntry : ∀ i : UInt32, i < word l before ST_TRAIL_LEN →
    after.getD (l.trail_at + i).toNat 0 = before.getD (l.trail_at + i).toNat 0

theorem Extends.refl (l : SatLayout) (m : Array UInt32) : Extends l m m :=
  ⟨UInt32.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {l a b c} (ab : Extends l a b) (bc : Extends l b c) : Extends l a c :=
  ⟨UInt32.le_trans ab.count bc.count, fun i hi =>
    (bc.oldEntry i (UInt32.lt_of_lt_of_le hi ab.count)).trans (ab.oldEntry i hi)⟩

/-- An admitted unit enqueue meets the queue's extension contract. -/
theorem Extends.enqueued {l before after lit reason} (ready : Oak.SATEnqueue.Ready l before lit)
    (written : Oak.SATEnqueue.Enqueued l before after lit reason) : Extends l before after := by
  have stateRoom := ready.stateNoWrap
  change l.state_at.toNat + 5 < 2 ^ 32 at stateRoom
  have countAddr : (l.state_at + ST_TRAIL_LEN).toNat = Oak.SATEnqueue.countSlot l := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change l.state_at.toNat + 3 < 2 ^ 32; omega)]
  have counted (m : Array UInt32) : word l m ST_TRAIL_LEN = Oak.SATEnqueue.trailCount l m := by
    simp only [word, countAddr, Oak.SATEnqueue.trailCount]
  constructor
  · simp only [counted, UInt32.le_iff_toNat_le, written.count]
    omega
  · intro i inside
    rw [counted, UInt32.lt_iff_toNat_lt] at inside
    have room := ready.trailRoom
    have separated := ready.trailBeforeState
    have addr : (l.trail_at + i).toNat = l.trail_at.toNat + i.toNat := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
    simpa only [addr] using written.priorTrail i.toNat inside

/-- For a watch relocation the protected words are the count and live trail.
The cursor write follows the six watch updates in the extracted code. -/
theorem Extends.relocated (l : SatLayout) (m : Array UInt32)
    (f prev node next k start slot clause cursor : UInt32)
    (separate : ∀ i, i = (l.state_at + ST_TRAIL_LEN).toNat ∨
        (∃ t : UInt32, t < word l m ST_TRAIL_LEN ∧ i = (l.trail_at + t).toNat) →
      i ≠ (l.remap_at + clause).toNat ∧ i ∉ WatchSearch.writeSlots l m f prev node k start slot) :
    Extends l m ((WatchSearch.relocate l m f prev node next k start slot).setIfInBounds
      (l.remap_at + clause).toNat cursor) := by
  have keeps (i : Nat) (protectedWord) := by
    have ⟨other, outside⟩ := separate i protectedWord
    exact (Array.getElem?_setIfInBounds_ne (xs := WatchSearch.relocate l m f prev node next k start slot)
      (a := cursor) other.symm).trans (WatchSearch.relocate_frame l m f prev node next k start slot i outside)
  constructor
  · simp only [word, Array.getD_eq_getD_getElem?, keeps _ (Or.inl rfl), UInt32.le_refl]
  · intro t inside
    simp only [Array.getD_eq_getD_getElem?, keeps _ (Or.inr ⟨t, inside, rfl⟩)]

/-- This is the interface for lifting a representation invariant across the queue.
It concerns a single completed watch-list traversal on an admitted arena. -/
def PreservesTrail (l : SatLayout) (circular : Bool) (admitted : Array UInt32 → Prop) : Prop :=
  ∀ (s : State) fuel mem conflict visits hits prev node, admitted s.mem → s.conflict = SAT_NONE →
    s.head < length l s → watchList l circular s fuel = some (mem, conflict, visits, hits, prev, node) →
    admitted mem ∧ Extends l s.mem mem

/-- Under the per-list trail invariant, all dequeued literals agree with their
slots in the final trail, including literals appended by earlier visits. -/
theorem preserved {l circular fuel s entries out} (trace : Trace l circular fuel s entries out)
    {admitted : Array UInt32 → Prop} (step : PreservesTrail l circular admitted)
    (valid : admitted s.mem) (headFits : s.head ≤ length l s) :
    admitted out.mem ∧ Extends l s.mem out.mem ∧ out.head ≤ length l out ∧
    ∀ entry ∈ entries, out.mem.getD (l.trail_at + UInt32.ofNat entry.1).toNat 0 = entry.2 := by
  induction trace with
  | stop => exact ⟨valid, .refl _ _, headFits, by simp⟩
  | @visit fuel s out entries mem conflict visits hits prev node live inside visited rest ih =>
    obtain ⟨validNext, extended⟩ := step s fuel mem conflict visits hits prev node valid live inside visited
    have nextFits : s.head + 1 ≤ word l mem ST_TRAIL_LEN := by
      have inc := head_next inside
      have higher := UInt32.le_iff_toNat_le.mp extended.count
      change s.head < word l s.mem ST_TRAIL_LEN at inside
      have lt := UInt32.lt_iff_toNat_lt.mp inside
      apply UInt32.le_iff_toNat_le.mpr
      omega
    obtain ⟨finalValid, tailExtends, endFits, tailReads⟩ := ih validNext nextFits
    have allWrites := extended.trans tailExtends
    refine ⟨finalValid, allWrites, endFits, ?_⟩
    intro entry member
    rcases List.mem_cons.mp member with rfl | later
    · simpa [literal] using allWrites.oldEntry s.head inside
    · exact tailReads entry later

theorem drains {l circular fuel s entries out} (trace : Trace l circular fuel s entries out)
    {admitted : Array UInt32 → Prop} (step : PreservesTrail l circular admitted)
    (valid : admitted s.mem) (headFits : s.head ≤ length l s) (noConflict : out.conflict = SAT_NONE) :
    out.head = length l out := by
  have fits := (preserved trace step valid headFits).2.2.1
  exact UInt32.le_antisymm fits ((stopped trace).resolve_left (fun ne => ne noConflict))

def initial (l : SatLayout) (m : Array UInt32) : State :=
  ⟨m, SAT_NONE, word l m ST_QHEAD, word l m ST_WATCH_VISITS, word l m ST_BLOCK_HITS⟩

def publish (l : SatLayout) (s : State) : Array UInt32 :=
  let m := s.mem.setIfInBounds (l.state_at + ST_QHEAD).toNat s.head
  let m := m.setIfInBounds (l.state_at + ST_WATCH_VISITS).toNat s.visits
  m.setIfInBounds (l.state_at + ST_BLOCK_HITS).toNat s.hits

theorem publish_frame (l : SatLayout) (s : State) (i : Nat)
    (head : i ≠ (l.state_at + ST_QHEAD).toNat)
    (visits : i ≠ (l.state_at + ST_WATCH_VISITS).toNat)
    (hits : i ≠ (l.state_at + ST_BLOCK_HITS).toNat) : (publish l s)[i]? = s.mem[i]? := by
  simp only [publish, Array.getElem?_setIfInBounds_ne hits.symm,
    Array.getElem?_setIfInBounds_ne visits.symm, Array.getElem?_setIfInBounds_ne head.symm]

/-- The three final writes publish all counters on an admitted state block. -/
theorem published_words (l : SatLayout) (s : State)
    (fits : l.state_at.toNat + ST_BLOCK_HITS.toNat < s.mem.size)
    (noWrap : l.state_at.toNat + ST_BLOCK_HITS.toNat < 2 ^ 32) :
    word l (publish l s) ST_QHEAD = s.head ∧
    word l (publish l s) ST_WATCH_VISITS = s.visits ∧
    word l (publish l s) ST_BLOCK_HITS = s.hits := by
  change l.state_at.toNat + 37 < _ at fits noWrap
  have addr (k : UInt32) (hk : k.toNat ≤ 37) :
      (l.state_at + k).toNat = l.state_at.toNat + k.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp only [word, publish, addr ST_QHEAD (by decide), addr ST_WATCH_VISITS (by decide),
    addr ST_BLOCK_HITS (by decide), Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds]
  change l.state_at.toNat + 37 < s.mem.size at fits
  have head : l.state_at.toNat + 4 < s.mem.size := by omega
  have visits : l.state_at.toNat + 36 < s.mem.size := by omega
  simp [ST_QHEAD, ST_WATCH_VISITS, ST_BLOCK_HITS, head, visits, fits]

/-- Results of the public propagator consist of exactly a queue run and the
three final state-word writes, including when the run returned a conflict. -/
theorem propagation_iff (l : SatLayout) (m after : Array UInt32) (conflict : UInt32) (fuel : Nat) :
    sat_propagate l m fuel = some (conflict, after) ↔ ∃ entries out,
      Trace l (word l m ST_WIDE_INPUT != 0) fuel (initial l m) entries out ∧
      conflict = out.conflict ∧ after = publish l out := by
  let circ := word l m ST_WIDE_INPUT != 0
  have exec : sat_propagate l m fuel = (run l circ (initial l m) fuel).map
      (fun (mem, c, head, visits, hits) => (c, publish l ⟨mem, c, head, visits, hits⟩)) := by
    unfold sat_propagate sat_state sat_set run circ initial word publish
    simp only [pure_bind, bind_pure_comp]
    cases sat_propagate.loop1 l m SAT_NONE (m.getD (l.state_at + ST_QHEAD).toNat 0)
        (l.state_at + ST_TRAIL_LEN) (m.getD (l.state_at + ST_WATCH_VISITS).toNat 0)
        (m.getD (l.state_at + ST_BLOCK_HITS).toNat 0) (m.getD (l.state_at + ST_WIDE_INPUT).toNat 0 != 0) fuel
    · rfl
    · rfl
  rw [exec]
  constructor
  · intro returned
    obtain ⟨⟨mem, c, head, visits, hits⟩, hrun, eq⟩ := Option.map_eq_some_iff.mp returned
    let out : State := ⟨mem, c, head, visits, hits⟩
    obtain ⟨entries, ht⟩ := (trace_iff l circ (initial l m) out fuel).mp hrun
    exact ⟨entries, out, ht, (congrArg Prod.fst eq).symm, (congrArg Prod.snd eq).symm⟩
  · rintro ⟨entries, out, ht, rfl, rfl⟩
    have hr := (trace_iff l circ (initial l m) out fuel).mpr ⟨entries, ht⟩
    change run l circ (initial l m) fuel = some out.result at hr
    rw [hr]
    rfl

end Oak.SATPropagation.Queue
