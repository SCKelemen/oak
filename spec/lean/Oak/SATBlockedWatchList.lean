import Oak.SATWatchSemantics
import Oak.SATWatchLists
import Oak.SATPropagationQueue

/-! Traversing satisfied blockers in the extracted SAT propagator. The list and
its links are decoded independently of the machine-width reads made by loop2. -/

namespace Oak.SATPropagation.BlockedWatchList

open WatchSearch.Relocation WatchVisit WatchVisit.Semantics

/-- The actual conditional used by the production visit. -/
def Hit (l : SatLayout) (m : Array UInt32) (circ : Bool) (n : UInt32) : Prop :=
  let w := readWatch l m circ n
  w.value = 1 + (w.other &&& 1)

private theorem address {m : Array UInt32} {base : UInt32} {cap : Nat} (fit : Fits m base cap)
    {n : UInt32} (inside : n.toNat < cap) : (base + n).toNat = base.toNat + n.toNat := by
  have := fit.2
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- Consume exactly the given chain of hits, leaving the remaining fuel and
arena for the original loop at its saved successor. The predecessor is the
last visited node, and both UInt32 counters advance modulo their width. -/
theorem skip_prefix {l m circ} (f prev stop visits hits : UInt32) (nodes : List UInt32) (fuel : Nat)
    (links : Fits m l.watch_next_at (2 * l.clause_cap.toNat))
    (chain : Chain l m stop nodes) (blocked : ∀ n ∈ nodes, Hit l m circ n) :
    sat_propagate.loop2 l m SAT_NONE visits hits circ f prev (nodes.headD stop) (fuel + nodes.length) =
      sat_propagate.loop2 l m SAT_NONE (visits + nodes.length.toUInt32) (hits + nodes.length.toUInt32)
        circ f (nodes.getLastD prev) stop fuel := by
  induction nodes generalizing prev visits hits with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨valid, live, succ, rest⟩ := chain
    have next : (readWatch l m circ n).next = ns.headD stop := by
      simpa only [readWatch, address links valid, Pointer.read, Pointer.addr] using succ
    simp only [List.headD_cons, List.length_cons, Nat.add_succ]
    rw [WatchVisit.blocked l m visits hits f prev n circ _ live _ rfl (blocked n (by simp)), next,
      ih n (visits+1) (hits+1) rest (fun k hk => blocked k (by simp [hk]))]
    rw [List.getLastD_cons]
    simp [Nat.toUInt32, UInt32.add_assoc, UInt32.add_comm]

/-- The header, link chain, and physical watched slots of one triggered list. -/
structure Admitted (l : SatLayout) (m : Array UInt32) (circ : Bool) (f : UInt32) (nodes : List UInt32) : Prop where
  inHeads : f.toNat < 2 * (l.vars.toNat + 1)
  list : Represents l m f nodes
  blocked : ∀ n ∈ nodes, Hit l m circ n
  clause : ∀ n ∈ nodes, let w := readWatch l m circ n
    Physical l m n circ ∧ Represented l m w f ∧ 2 ≤ w.width

theorem Admitted.satisfied {l m circ f nodes} (ok : Admitted l m circ f nodes)
    {a : Oak.RupCheck.Assignment} (ext : Extends l m a) {n : UInt32} (hn : n ∈ nodes) :
    Oak.RupCheck.SatisfiesClause a (clauseAt l m (n >>> (1 : UInt32))) := by
  obtain ⟨physical, stored, wide⟩ := ok.clause n hn
  exact blocker_satisfies physical rfl stored wide (ok.blocked n hn) ext

/-- On a complete hit list the queue's call returns the unmodified arena and no
conflict. Each visited clause has an actual satisfying literal in every
completion, even when other literals in it are unassigned. -/
theorem queue_list (l : SatLayout) (s : Queue.State) (circ : Bool) (f : UInt32) (nodes : List UInt32)
    (fuel : Nat) (live : s.conflict = SAT_NONE) (trigger : Queue.literal l s ^^^ 1 = f)
    (heads : Fits s.mem l.watch_head_at (2 * (l.vars.toNat + 1)))
    (links : Fits s.mem l.watch_next_at (2 * l.clause_cap.toNat))
    (aList : Admitted l s.mem circ f nodes) :
    Queue.watchList l circ s (fuel + 1 + nodes.length) =
        some (s.mem, SAT_NONE, s.visits + nodes.length.toUInt32, s.hits + nodes.length.toUInt32,
          nodes.getLastD SAT_NONE, SAT_NONE) ∧
      ∀ a, Extends l s.mem a → ∀ n ∈ nodes,
        Oak.RupCheck.SatisfiesClause a (clauseAt l s.mem (n >>> (1 : UInt32))) := by
  constructor
  · have head : s.mem.getD (l.watch_head_at + f).toNat 0 = nodes.headD SAT_NONE := by
      simpa only [address heads aList.inHeads, Pointer.read, Pointer.addr] using aList.list.1
    simp only [Queue.watchList, trigger, live, head]
    rw [skip_prefix f SAT_NONE SAT_NONE s.visits s.hits nodes (fuel+1) links aList.list.2 aList.blocked]
    simp [sat_propagate.loop2]
  · exact fun _ ext _ hn => aList.satisfied ext hn

/-- Read a physical state slot at an ordinary natural address. -/
def stateWord (l : SatLayout) (m : Array UInt32) (k : UInt32) : UInt32 :=
  m.getD (l.state_at.toNat + k.toNat) 0

private theorem word_eq {l m k} (state : Fits m l.state_at ST_WORDS.toNat)
    (field : k.toNat < ST_WORDS.toNat) : Queue.word l m k = stateWord l m k := by
  simp only [Queue.word, stateWord, address state field]

/-- Each list is indexed by the negation of its actual queued literal. The
empty suffix requires the queue head to equal the stored trail length. -/
def Covered (l : SatLayout) (m : Array UInt32) (circ : Bool) (head : UInt32) : List (List UInt32) → Prop
  | [] => head = stateWord l m ST_TRAIL_LEN
  | nodes :: rest =>
    head < stateWord l m ST_TRAIL_LEN ∧
    Admitted l m circ (m.getD (l.trail_at.toNat + head.toNat) 0 ^^^ 1) nodes ∧
    Covered l m circ (head + 1) rest

/-- Every clause skipped across the whole queue is already satisfied by each
Boolean completion of this arena's assignment entries. -/
theorem Covered.satisfied {l m circ head rows} (covered : Covered l m circ head rows)
    {a : Oak.RupCheck.Assignment} (ext : Extends l m a) :
    ∀ nodes ∈ rows, ∀ n ∈ nodes, Oak.RupCheck.SatisfiesClause a (clauseAt l m (n >>> (1 : UInt32))) := by
  induction rows generalizing head with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨_, first, tail⟩ := covered
    intro nodes member n hn
    rcases List.mem_cons.mp member with rfl | later
    · exact first.satisfied ext hn
    · exact ih tail nodes later n hn

/-- Number of watched nodes across the pending trail entries. -/
def visits : List (List UInt32) → Nat
  | [] => 0
  | nodes :: rest => nodes.length + visits rest

private theorem traversal {l m circ} (state : Fits m l.state_at ST_WORDS.toNat)
    (trail : Fits m l.trail_at (stateWord l m ST_TRAIL_LEN).toNat) (heads : Fits m l.watch_head_at (2 * (l.vars.toNat + 1)))
    (links : Fits m l.watch_next_at (2 * l.clause_cap.toNat)) (rows : List (List UInt32))
    (head count hits : UInt32) (fuel : Nat) (covered : Covered l m circ head rows)
    (enough : rows.length + visits rows < fuel) :
    ∃ entries, Queue.Trace l circ fuel ⟨m, SAT_NONE, head, count, hits⟩ entries
      ⟨m, SAT_NONE, stateWord l m ST_TRAIL_LEN, count + (visits rows).toUInt32, hits + (visits rows).toUInt32⟩ := by
  induction rows generalizing head count hits fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      change head = stateWord l m ST_TRAIL_LEN at covered
      subst head
      exact ⟨[], by simpa [visits] using
        (Queue.Trace.stop (l := l) (circular := circ) (fuel := fuel)
          (s := ⟨m, SAT_NONE, stateWord l m ST_TRAIL_LEN, count, hits⟩)
          (.inr (by simp [Queue.length, word_eq state (k := ST_TRAIL_LEN) (by decide)])))⟩
  | cons nodes rest ih =>
    obtain ⟨inside, aList, tail⟩ := covered
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.length_cons, visits] at enough
      let s : Queue.State := ⟨m, SAT_NONE, head, count, hits⟩
      have trigger : Queue.literal l s ^^^ 1 = m.getD (l.trail_at.toNat + head.toNat) 0 ^^^ 1 := by
        simp only [s, Queue.literal, address trail (UInt32.lt_iff_toNat_lt.mp inside)]
      have step := (queue_list l s circ _ nodes (fuel - (1 + nodes.length)) rfl trigger heads links aList).1
      rw [show fuel - (1 + nodes.length) + 1 + nodes.length = fuel by omega] at step
      obtain ⟨entries, later⟩ := ih (head+1) (count + nodes.length.toUInt32)
        (hits + nodes.length.toUInt32) fuel tail (by omega)
      have pending : s.head < Queue.length l s := by simpa [Queue.length, s, word_eq state (k := ST_TRAIL_LEN) (by decide)] using inside
      have run := Queue.Trace.visit (s := s) rfl pending step later
      exact ⟨_, by simpa [s, visits, Nat.toUInt32, UInt32.add_assoc] using run⟩

/-- When all pending links are true blockers, the public production propagator
drains the queue and publishes the new head, visit count and hit count. Every
other word retains its value by `Queue.publish_frame`. The fuel bound covers
every nested list traversal. -/
theorem propagate {l m} (rows : List (List UInt32)) (fuel : Nat)
    (state : Fits m l.state_at ST_WORDS.toNat) (trail : Fits m l.trail_at (stateWord l m ST_TRAIL_LEN).toNat)
    (heads : Fits m l.watch_head_at (2 * (l.vars.toNat + 1)))
    (links : Fits m l.watch_next_at (2 * l.clause_cap.toNat))
    (covered : Covered l m (stateWord l m ST_WIDE_INPUT != 0) (stateWord l m ST_QHEAD) rows)
    (enough : rows.length + visits rows < fuel) :
    sat_propagate l m fuel = some (SAT_NONE, Queue.publish l
      ⟨m, SAT_NONE, stateWord l m ST_TRAIL_LEN, stateWord l m ST_WATCH_VISITS + (visits rows).toUInt32,
        stateWord l m ST_BLOCK_HITS + (visits rows).toUInt32⟩) := by
  obtain ⟨entries, proof⟩ := traversal state trail heads links rows _ (stateWord l m ST_WATCH_VISITS)
    (stateWord l m ST_BLOCK_HITS) fuel covered enough
  apply (Queue.propagation_iff _ _ _ _ _).mpr
  refine ⟨entries, _, ?_, rfl, rfl⟩
  simpa only [Queue.initial, word_eq state (k := ST_QHEAD) (by decide),
    word_eq state (k := ST_WIDE_INPUT) (by decide), word_eq state (k := ST_WATCH_VISITS) (by decide),
    word_eq state (k := ST_BLOCK_HITS) (by decide)] using proof

end Oak.SATPropagation.BlockedWatchList
