import Oak.SATBlockedWatchList

/-! A physical watch list reaches a node after zero or more true blockers.
The production suffix search's observed nonmoving return supplies the unit
or conflict premises for that node. -/

namespace Oak.SATPropagation.FirstWatchMiss

open Oak WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics BlockedWatchList

/-- Read the returned flag of the actual full suffix scan. Its output arena,
remaining count and cursor are all existential. -/
def NoMove (l : SatLayout) (m : Array UInt32) (f prev n : UInt32) (w : Watch) (fuel : Nat) : Prop :=
  ∃ out left cursor, sat_propagate.loop3 l m f prev n w.next false w.slot w.start w.width
    (w.width - 2) w.cursor fuel = some (out, false, left, cursor)

/-- A successful nonmoving return establishes suffix exhaustion and sufficient
fuel on both wide and binary clauses. No per-slot rejection is assumed. -/
theorem scan_exhausted {l m f prev n w fuel}
    (policy : w.width = 2 ∨ (2 ≤ w.cursor ∧ w.cursor < w.width))
    (seen : NoMove l m f prev n w fuel) : Exhausted l m w ∧ w.width.toNat - 2 < fuel := by
  obtain ⟨out, left, cursor, run⟩ := seen
  obtain ⟨enough, _, _, _, rejected⟩ := unmoved run
  have wide : 2 ≤ w.width := policy.elim (fun h => h ▸ UInt32.le_refl _)
    (fun h => UInt32.le_trans h.1 (UInt32.le_of_lt h.2))
  have len : (w.width - 2).toNat = w.width.toNat - 2 := UInt32.toNat_sub_of_le _ _ wide
  rw [len] at enough rejected
  refine ⟨⟨policy, ?_⟩, enough⟩
  rcases policy with binary | ⟨lo, hi⟩
  · intro i lower upper
    rw [binary] at upper
    exact False.elim ((UInt32.not_lt.mpr lower) upper)
  · exact (no_watch_iff _ _ _ _ _ lo hi).mp rejected

/-- The missed node is on the list for the dequeued literal. Its physically
represented prefix has true blockers and its own cached literal fails the
fast-path test. No fact about subsequent nodes or their blockers is needed. -/
structure Reached (l : SatLayout) (s : Queue.State) (circ : Bool) (ns : List UInt32)
    (n : UInt32) (w : Watch) : Prop where
  running : s.conflict = SAT_NONE
  onTrail : value l s.mem (SATEnqueue.varIndex (Queue.literal l s)) = SATEnqueue.assignedValue (Queue.literal l s)
  heads : Fits s.mem l.watch_head_at (2 * (l.vars.toNat + 1))
  headIndex : (Queue.literal l s ^^^ 1).toNat < 2 * (l.vars.toNat + 1)
  member : ∃ rest, Represents l s.mem (Queue.literal l s ^^^ 1) (ns ++ n :: rest)
  hits : ∀ i ∈ ns, Hit l s.mem circ i
  physical : Physical l s.mem n circ
  read : readWatch l s.mem circ n = w
  clause : Represented l s.mem w (Queue.literal l s ^^^ 1)
  policy : w.width = 2 ∨ (2 ≤ w.cursor ∧ w.cursor < w.width)
  miss : w.value ≠ 1 + (w.other &&& 1)

private theorem arrive {l s circ ns n w} (atNode : Reached l s circ ns n w) (fuel : Nat) :
    n ≠ SAT_NONE ∧ Queue.watchList l circ s (fuel + ns.length) =
      sat_propagate.loop2 l s.mem SAT_NONE (s.visits + ns.length.toUInt32) (s.hits + ns.length.toUInt32)
        circ (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n fuel := by
  obtain ⟨rest, header, chain⟩ := atNode.member
  obtain ⟨pre, _, active, _, _⟩ := (chain_append _ _ _ _ _).mp chain
  refine ⟨active, ?_⟩
  have fbound := atNode.headIndex
  have cap := atNode.heads.2
  let f := Queue.literal l s ^^^ 1
  have addr : (l.watch_head_at + f).toNat = l.watch_head_at.toNat + f.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by dsimp [f]; omega)]
  have first : (ns ++ n :: rest).headD SAT_NONE = ns.headD n := by cases ns <;> rfl
  change s.mem.getD (l.watch_head_at.toNat + f.toNat) 0 = _ at header
  simp only [Queue.watchList, atNode.running]
  change sat_propagate.loop2 _ _ _ _ _ _ f _ (s.mem.getD (l.watch_head_at + f).toNat 0) _ = _
  rw [addr, header, first]
  exact skip_prefix _ _ _ _ _ ns fuel atNode.physical.next pre atNode.hits

/-- The actual unit branch at the first miss restricts completions precisely
to those satisfying its clause and resumes at the saved successor. If the
initial trail covers assigned variables, its stored reason is chronological. -/
theorem unit {l s circ ns n w fuel} (atNode : Reached l s circ ns n w)
    (seen : NoMove l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n w fuel)
    (free : w.value = 0) (room : SATEnqueue.Ready l s.mem w.other) :
    value l s.mem (SATEnqueue.varIndex w.other) = 0 ∧
    ∃ out, SATEnqueue.Enqueued l s.mem out w.other w.clause ∧
      (∀ a, Extends l out a ↔ Extends l s.mem a ∧ RupCheck.SatisfiesClause a (clauseAt l s.mem w.clause)) ∧
      (TrailCovers l s.mem → ChronologicalReason l s.mem out w.other w.clause ∧ TrailCovers l out) ∧
      Queue.watchList l circ s (fuel + 1 + ns.length) =
        sat_propagate.loop2 l out SAT_NONE (s.visits + ns.length.toUInt32 + 1) (s.hits + ns.length.toUInt32)
          circ (Queue.literal l s ^^^ 1) n w.next fuel := by
  obtain ⟨live, walked⟩ := arrive atNode (fuel + 1)
  obtain ⟨closed, enough⟩ := scan_exhausted atNode.policy seen
  have trigger := opposite_false atNode.onTrail
  obtain ⟨fresh, out, enqueue, restricts, run⟩ := unit_sound _ _ _ _ live atNode.physical atNode.read
    atNode.clause closed trigger enough free room
  exact ⟨fresh, out, enqueue, restricts, fun covered =>
    ⟨unit_reason_order atNode.physical atNode.read atNode.clause closed trigger covered enqueue,
      covered.enqueue room enqueue⟩, walked.trans run⟩

/-- An assigned opposite watch on the same exhausted scan returns its own
clause index and leaves the arena intact. That clause is false in every
Boolean completion of the assignment at the start of this watch-list walk. -/
theorem conflict {l s circ ns n w fuel} (atNode : Reached l s circ ns n w)
    (seen : NoMove l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n w fuel)
    (assigned : w.value ≠ 0) :
    (∀ a, Extends l s.mem a → ¬ RupCheck.SatisfiesClause a (clauseAt l s.mem w.clause)) ∧
    Queue.watchList l circ s (fuel + 1 + ns.length) =
      some (s.mem, w.clause, s.visits + ns.length.toUInt32 + 1, s.hits + ns.length.toUInt32, n, w.next) := by
  obtain ⟨live, walked⟩ := arrive atNode (fuel + 1)
  obtain ⟨closed, enough⟩ := scan_exhausted atNode.policy seen
  obtain ⟨falseClause, run⟩ := conflict_sound _ _ _ _ live atNode.physical atNode.read atNode.clause closed
    (opposite_false atNode.onTrail) enough assigned atNode.miss
  exact ⟨falseClause, walked.trans run⟩

/-- On the first pending queue item this miss exits the public propagator.
The queue head advances once even if further trail entries are pending, and
the published statistics include the prefix hits plus the conflicting visit. -/
theorem propagate_conflict {l m ns n w fuel}
    (atNode : Reached l (Queue.initial l m) (Queue.word l m ST_WIDE_INPUT != 0) ns n w)
    (pending : (Queue.initial l m).head < Queue.length l (Queue.initial l m))
    (seen : NoMove l m (Queue.literal l (Queue.initial l m) ^^^ 1) (ns.getLastD SAT_NONE) n w fuel)
    (assigned : w.value ≠ 0) :
    (∀ a, Extends l m a → ¬ RupCheck.SatisfiesClause a (clauseAt l m w.clause)) ∧
    sat_propagate l m (fuel + 1 + ns.length + 1) = some (w.clause, Queue.publish l
      ⟨m, w.clause, (Queue.initial l m).head + 1, (Queue.initial l m).visits + ns.length.toUInt32 + 1,
        (Queue.initial l m).hits + ns.length.toUInt32⟩) := by
  obtain ⟨unsatisfied, list⟩ := conflict atNode seen assigned
  have real : w.clause ≠ SAT_NONE := by
    rw [← atNode.read]
    exact clause_index_ne_none n
  let out : Queue.State := ⟨m, w.clause, (Queue.initial l m).head + 1,
    (Queue.initial l m).visits + ns.length.toUInt32 + 1, (Queue.initial l m).hits + ns.length.toUInt32⟩
  have stopped : Queue.Trace l (Queue.word l m ST_WIDE_INPUT != 0) (fuel + 1 + ns.length) out [] out := by
    rw [show fuel + 1 + ns.length = fuel + ns.length + 1 by omega]
    exact .stop (.inl real)
  have traced := Queue.Trace.visit atNode.running pending list stopped
  exact ⟨unsatisfied, (Queue.propagation_iff _ _ _ _ _).mpr ⟨_, out, traced, rfl, rfl⟩⟩

end Oak.SATPropagation.FirstWatchMiss
