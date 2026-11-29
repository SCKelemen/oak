import Oak.SATWatchForestPropagation
import Oak.SATWatchReachability

/-! Preserve already visited blocker hits across the two mutating branches
of the production watch loop. This allows its predecessor and saved next to
be interpreted in the new arena after an arbitrary number of earlier visits. -/
namespace Oak.SATPropagation.WatchTraversal

open Oak WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics FirstWatchMiss
open WatchCache WatchInstallLists BlockedWatchList

private theorem blockerBound {l m q} (bounded : WatchReachability.BoundedWords l m)
    (exactCache : Exact l m) (active : Watched l m q) :
    SATEnqueue.varIndex (cached l m q) < l.vars.toNat := by
  rw [exactCache q active]
  have low : (oppositeSlot q).toNat ≤ 1 := by rw [otherIndex]; omega
  exact bounded _ active.1 _ (by have h := active.2; omega)

private theorem hit_iff {l m q circ} (low : l.assign_at.toNat+l.vars.toNat ≤ l.store_at.toNat)
    (bound : SATEnqueue.varIndex (cached l m q) < l.vars.toNat) :
    Hit l m circ q ↔ value l m (SATEnqueue.varIndex (cached l m q)) = SATEnqueue.assignedValue (cached l m q) := by
  let x := cached l m q
  have hi := l.store_at.toNat_lt
  have addr : (l.assign_at+owner x).toNat = l.assign_at.toNat+SATEnqueue.varIndex x := by
    rw [UInt32.toNat_add,index,Nat.mod_eq_of_lt (by change x.toNat/2 < _ at bound; omega)]
  change m.getD (l.assign_at+owner x).toNat 0 = 1 + (x &&& 1) ↔ _
  rw [addr,Option.some.inj (SATEnqueue.literal_true x 0).1]; rfl

/-- Enqueuing a fresh variable keeps every previously true installed
blocker true. The node whose opposite literal is being enqueued now hits. -/
theorem hits_enqueue {l m out circ n word c fuel}
    (lay : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m) (bounded : WatchReachability.BoundedWords l m)
    (cache : Exact l m) (room : SATEnqueue.Ready l m word) (fresh : value l m (SATEnqueue.varIndex word) = 0)
    (atN : Watched l m n) (other : cached l m n = word) (ran : sat_enqueue l m word c fuel = some ((),out)) :
    Hit l out circ n ∧ ∀ q, Watched l m q → Hit l m circ q → Hit l out circ q := by
  have cacheFr := (WatchCache.enqueue_frame lay db room ran).2.1
  have step := SATEnqueue.of_run room ran
  have changed : cached l out n = word := (cacheFr _ (boundedNode db atN)).trans other
  refine ⟨?_,?_⟩
  · apply (hit_iff lay.assignments (changed ▸ room.variableValid)).2
    rw [changed]; exact step.assignment
  · intro q active hit
    have before := blockerBound bounded cache active
    have keep := cacheFr _ (boundedNode db active)
    have old := (hit_iff lay.assignments before).1 hit
    have different : SATEnqueue.varIndex (cached l m q) ≠ SATEnqueue.varIndex word := by
      intro eq; rw [eq,fresh] at old; unfold SATEnqueue.assignedValue at old
      split at old <;> contradiction
    apply (hit_iff lay.assignments (keep ▸ before)).2
    rw [keep,assignment_unchanged room step _ before different]; exact old

/-- On a move the only changed blocker belongs to the sibling of the moved
node. Its old blocker was exactly the falsified word, so that sibling cannot
be an earlier hit even when both watches of a clause watch the same literal. -/
theorem hits_move {l s circ pre n w fuel out left cursor}
    (atNode : Reached l s circ pre n w)
    (lay : ActiveDB.Layout l s.mem) (db : ActiveDB.RepresentedDB l s.mem)
    (bounded : WatchReachability.BoundedWords l s.mem) (cache : Exact l s.mem)
    (active : Watched l s.mem n) (bucket : watched l s.mem n = Queue.literal l s ^^^ 1)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (pre.getLastD SAT_NONE) n w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    ∀ q, Watched l s.mem q → Hit l s.mem circ q → Hit l (out.setIfInBounds (l.remap_at+w.clause).toNat cursor) circ q := by
  have own : w.clause = owner n := atNode.read ▸ rfl
  have live : w.clause.toNat < ActiveDB.count l s.mem := own ▸ active.1
  obtain ⟨_,_,_,upd⟩ := WatchCache.replacement atNode lay db live ran
  have frame := (ActiveDB.replacement_with_frame atNode lay db live ran).2
  intro q qa hit
  have bound := blockerBound bounded cache qa
  have truth := (hit_iff lay.assignments bound).1 hit
  have diff : q ≠ n ^^^ 1 := by
    intro eq; subst q
    have back : cached l s.mem (n ^^^ 1) = Queue.literal l s ^^^ 1 := (cache _ qa).trans bucket
    rw [back] at truth
    exact (opposite_false atNode.onTrail).2 (truth.trans (Option.some.inj (SATEnqueue.literal_true _ 0).1).symm)
  have same := upd.cache q (boundedNode db qa)
  rw [if_neg diff] at same
  apply (hit_iff lay.assignments (same ▸ bound)).2
  rw [same]
  exact (frame _ (.inl (by have low := lay.assignments; omega))).trans truth

end Oak.SATPropagation.WatchTraversal
