import Oak.SATWatchTraversalPrefix
import Oak.SATWatchPublish

/-! All successful extracted watch-list walks start each visit at a node
belonging to the current active database, including after a preceding unit
or relocation changed the physical arena. -/
namespace Oak.SATPropagation.WatchTraversal

open Oak WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics FirstWatchMiss
open WatchCache WatchInstallLists BlockedWatchList WatchReachability

private theorem scan_or_short {l m f prev n circ w count hits fuel}
    (live : n ≠ SAT_NONE) (read : readWatch l m circ n = w) (miss : w.value ≠ 1 + (w.other &&& 1))
    (wide : 2 ≤ w.width) (stored : w.start.toNat+w.width.toNat ≤ l.store_cap.toNat) :
    (sat_propagate.loop2 l m SAT_NONE count hits circ f prev n (fuel+1) = none ∧ fuel ≤ l.store_cap.toNat) ∨
      ∃ state moved left cursor, sat_propagate.loop3 l m f prev n w.next false w.slot w.start w.width
        (w.width-2) w.cursor fuel = some (state,moved,left,cursor) := by
  cases found : sat_propagate.loop3 l m f prev n w.next false w.slot w.start w.width (w.width-2) w.cursor fuel with
  | none =>
    left
    refine ⟨?_,?_⟩
    · subst w
      simp [readWatch] at miss found
      rw [sat_propagate.loop2]
      simp [live,sat_lit_true,miss,found]
    · have short : fuel ≤ (w.width-2).toNat := by
        apply Nat.le_of_not_gt
        intro enough
        have completes := first_available l m f prev n w.next w.slot w.start w.width w.cursor (w.width-2) fuel enough
        rw [found] at completes; contradiction
      rw [UInt32.toNat_sub_of_le _ _ wide] at short
      omega
  | some result => obtain ⟨a,b,c,d⟩ := result; exact .inr ⟨a,b,c,d,rfl⟩

private theorem moved_tail {l m f prev n circ w count hits fuel out left cursor} (live : n ≠ SAT_NONE)
    (read : readWatch l m circ n = w) (miss : w.value ≠ 1 + (w.other &&& 1))
    (scan : sat_propagate.loop3 l m f prev n w.next false w.slot w.start w.width (w.width-2) w.cursor fuel =
      some (out,true,left,cursor)) :
    sat_propagate.loop2 l m SAT_NONE count hits circ f prev n (fuel+1) =
      sat_propagate.loop2 l (out.setIfInBounds (l.remap_at+w.clause).toNat cursor)
        SAT_NONE (count+1) hits circ f prev w.next fuel := by
  subst w
  simp [readWatch] at scan miss
  rw [sat_propagate.loop2]; simp [readWatch,live,sat_lit_true,miss,scan]

private theorem extends_move {l s circ pre n w fuel out left cursor}
    (atNode : Reached l s circ pre n w) (lay : ActiveDB.Layout l s.mem) (db : ActiveDB.RepresentedDB l s.mem)
    (storage : PropagationTrail.Storage l s.mem.size) (trail : PropagationTrail.Coherent l s.mem)
    (live : w.clause.toNat < ActiveDB.count l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (pre.getLastD SAT_NONE) n w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    Queue.Extends l s.mem (out.setIfInBounds (l.remap_at+w.clause).toNat cursor) := by
  have frame := (ActiveDB.replacement_with_frame atNode lay db live ran).2
  have noWrap := storage.stateNoWrap
  change l.state_at.toNat+37 < 2^32 at noWrap
  have addr : (l.state_at+ST_TRAIL_LEN).toNat = l.state_at.toNat+3 :=
    Backtrack.addAddr _ _ (by change l.state_at.toNat+3 < 2^32; omega)
  have count : Queue.word l s.mem ST_TRAIL_LEN = SATEnqueue.trailCount l s.mem := by
    simp only [Queue.word,addr,SATEnqueue.trailCount,SATEnqueue.countSlot]; rfl
  refine ⟨UInt32.le_of_eq ?_,?_⟩
  · unfold Queue.word; rw [addr]; exact (frame _ (.inr (by omega))).symm
  · intro i hi
    have hc := trail.fits
    rw [count,UInt32.lt_iff_toNat_lt] at hi
    have ts := lay.trailStarts; have ss := lay.starts; have word := l.store_at.toNat_lt
    have ix := Backtrack.addAddr l.trail_at i (by omega)
    exact frame _ (.inl (by rw [ix]; omega))

private theorem steps_append {l a b c} (first : ActiveDB.Steps l a b) (last : ActiveDB.Steps l b c) :
    ActiveDB.Steps l a c := by
  induction last with
  | nil => exact first
  | snoc _ one ih => exact ih.snoc one

/-- In addition to the concrete memory invariants, the transitions from the
initial arena make every returned conflict a false active clause and preserve
all prior trail entries. -/
structure Result (l : SatLayout) (before out : Array UInt32) (conflict : UInt32) : Prop where
  steps : ActiveDB.Steps l before out
  extendsTrail : Queue.Extends l before out
  falseConflict : conflict ≠ SAT_NONE → conflict.toNat < ActiveDB.count l out ∧
    ∀ a, Extends l out a → ¬ RupCheck.SatisfiesClause a (clauseAt l out conflict)

private theorem Result.prepend {l a b c conflict} (first : ActiveDB.Step l a b) (trail : Queue.Extends l a b)
    (rest : Result l b c conflict) : Result l a c conflict :=
  ⟨steps_append (ActiveDB.Steps.nil.snoc first) rest.steps,trail.trans rest.extendsTrail,rest.falseConflict⟩

structure Cursor (l : SatLayout) (s : Queue.State) (circ : Bool) (f : UInt32) (pre todo : List UInt32) : Prop where
  running : s.conflict = SAT_NONE
  pending : s.head < Queue.length l s
  trigger : f = Queue.literal l s ^^^ 1
  chain : Represents l s.mem f (pre ++ todo)
  prior : ∀ q ∈ pre, Hit l s.mem circ q

private theorem Cursor.changed {l s circ f pre todo m pre' todo'} (old : Cursor l s circ f pre todo)
    (extended : Queue.Extends l s.mem m) (kept : Represents l m f (pre'++todo')) (hits : ∀q∈pre', Hit l m circ q) :
    Cursor l {s with mem := m} circ f pre' todo' := by
  refine ⟨old.running,UInt32.lt_of_lt_of_le old.pending extended.count,?_,kept,hits⟩
  rw [old.trigger]
  exact congrArg (fun x : UInt32 => x ^^^ 1) (extended.oldEntry _ old.pending).symm

private abbrev WalkOutput := Array UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

-- The same induction accounts for both outcomes of the fuelled interpreter.
-- A successful run has the established semantic postcondition; failure puts
-- an upper bound on the fuel available to this suffix and its nested scan.
private def Checked (l : SatLayout) (before : Array UInt32) (fuel reserve : Nat) : Option WalkOutput → Prop
  | none => fuel ≤ reserve
  | some (out,clauseID,_,_,_,_) => World l out ∧ Result l before out clauseID

private theorem Checked.advance {l before after fuel reserve answer}
    (tail : Checked l after fuel reserve answer)
    (prepend : ∀ {out conflict}, Result l after out conflict → Result l before out conflict) :
    Checked l before (fuel+1) (reserve+1) answer := by
  cases answer with
  | none => exact Nat.succ_le_succ tail
  | some r =>
    obtain ⟨out,conflict,_,_,_,_⟩ := r
    exact ⟨tail.1,prepend tail.2⟩

private theorem checked_walk {l s circ f pre todo count hits fuel}
    (world : World l s.mem) (position : Cursor l s circ f pre todo) :
    Checked l s.mem fuel (todo.length+l.store_cap.toNat)
      (sat_propagate.loop2 l s.mem SAT_NONE count hits circ f (pre.getLastD SAT_NONE) (todo.headD SAT_NONE) fuel) := by
  induction fuel generalizing pre todo s count hits with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    cases todo with
    | nil =>
      simp only [List.headD_nil,sat_propagate.loop2,beq_self_eq_true,pure]
      exact ⟨world,.mk .nil (Queue.Extends.refl _ _) (by simp)⟩
    | cons n tail =>
      simp only [List.headD_cons,List.length_cons,Nat.succ_add]
      let w := readWatch l s.mem circ n
      have dec := world.trail.dequeued world.storage position.pending
      have vf : (Pointer.head f).valid l := position.trigger ▸ dec.2.2
      obtain ⟨lists,forest⟩ := world.installed.forest
      have bucket := WatchForestPropagation.represents_unique (forest.physical f vf) position.chain
      have entry (q) (mem : q ∈ pre ++ n::tail) : Watched l s.mem q ∧ watched l s.mem q = f :=
        (forest.membership _ vf _).mp (bucket ▸ mem)
      obtain ⟨active,key⟩ := entry n (by simp)
      obtain ⟨phys,valid,wide,policy⟩ := WatchReachability.node (circ := circ) world.layout world.installed.db
        world.installed.bounded world.installed.codes world.installed.cursors world.installed.cache world.signed active key
      have links := ((chain_append _ _ _ _ _).mp position.chain.2).2
      have live := links.2.1
      have saved : w.next = tail.headD SAT_NONE := by
        have rd := (watch_words phys (w:=w) rfl).2.2.1
        change s.mem[l.watch_next_at.toNat+n.toNat]? = some w.next at rd
        exact (show (Pointer.link n).read l s.mem=w.next by simp [Pointer.read,Pointer.addr,Array.getD_eq_getD_getElem?,rd]).symm.trans links.2.2.1
      by_cases yes : Hit l s.mem circ n
      · rw [WatchVisit.blocked _ _ _ _ _ _ _ _ _ live w rfl yes,saved]
        have pos : Cursor l s circ f (pre++[n]) tail :=
          ⟨position.running,position.pending,position.trigger,by simpa only [List.append_assoc,List.singleton_append] using position.chain,
            by intro q hq; rcases List.mem_append.mp hq with old | one
               · exact position.prior q old
               · exact (show q=n by simpa using one) ▸ yes⟩
        exact Checked.advance (by simpa using ih (count:=count+1) (hits:=hits+1) world pos) id
      · have atN : Reached l s circ pre n w := ⟨position.running,dec.1,heads_fit world.layout,
          dec.2.2,⟨tail,position.trigger ▸ position.chain⟩,position.prior,phys,rfl,position.trigger ▸ valid,policy,yes⟩
        have row : w.clause.toNat < ActiveDB.count l s.mem := active.1
        rcases scan_or_short (f:=f) (prev:=pre.getLastD SAT_NONE) (count:=count) (hits:=hits) (fuel:=fuel)
          live (w:=w) rfl yes wide valid.stored with ⟨stopped,short⟩ | ⟨a,flag,left,cursor,scan⟩
        case inl =>
          rw [stopped]; change fuel+1 ≤ tail.length+l.store_cap.toNat+1; omega
        have scan' := position.trigger ▸ scan
        cases flag with
        | true =>
          have one := ActiveDB.Step.replacement atN row scan'
          let after := a.setIfInBounds (l.remap_at+w.clause).toNat cursor
          obtain ⟨j,t,next,_,order,_,apart,all,_⟩ :=
            WatchForestPropagation.replacement forest atN world.layout world.installed.db scan'
          rw [← position.trigger,bucket] at order
          have tailEq : tail = next := (List.cons.inj (List.append_cancel_left order)).2
          subst next
          have repped : Represents l after f (pre++tail) := by
            have keep := all.physical f vf
            simp only [← position.trigger,WatchForestPropagation.rekey] at keep
            rw [← position.trigger] at apart
            simpa [apart,after] using keep
          have frame := extends_move atN world.layout world.installed.db world.storage world.trail row scan'
          have oldHits := hits_move atN world.layout world.installed.db world.installed.bounded world.installed.cache
            active (key.trans position.trigger) scan' (world.move atN row scan').signed
          have pos := position.changed frame repped (fun q hq => oldHits q (entry q (by simp [hq])).1 (position.prior q hq))
          rw [moved_tail live (w:=w) rfl yes scan,saved]
          exact Checked.advance (ih (count:=count+1) (hits:=hits) (world.step one) pos) (fun later => later.prepend one frame)
        | false =>
          have seen : NoMove l s.mem (Queue.literal l s ^^^ 1) (pre.getLastD SAT_NONE) n w fuel := ⟨a,left,cursor,scan'⟩
          obtain ⟨closed,enough⟩ := scan_exhausted atN.policy seen
          by_cases free : w.value=0
          · obtain ⟨val,validOther,_⟩ := other_value phys (w:=w) rfl valid closed
            have fresh := val.symm.trans free
            have ready := world.trail.ready world.storage validOther fresh
            obtain ⟨a',enq,writes⟩ := SATEnqueue.enqueue l s.mem w.other w.clause fuel ready
            have one := ActiveDB.Step.unit atN row seen free ready enq
            have updated := WatchForestPropagation.enqueue forest world.layout world.installed.db ready enq
            have repped : Represents l a' f ((pre++[n])++tail) := by
              have physical := updated.physical f vf
              simpa only [bucket,List.append_assoc,List.singleton_append] using physical
            obtain ⟨current,older⟩ := hits_enqueue (circ:=circ) world.layout world.installed.db world.installed.bounded
              world.installed.cache world.signed ready fresh active (show cached l s.mem n = w.other from rfl) enq
            have frame := Queue.Extends.enqueued ready writes
            have pos := position.changed frame repped (by
              intro q hq; rcases List.mem_append.mp hq with h | single
              · exact older q (entry q (by simp [h])).1 (position.prior q h)
              · have eq : q=n := by simpa using single
                exact eq ▸ current)
            rw [WatchVisit.unit_of_run _ _ _ _ _ _ _ _ _ live w rfl closed enough free enq,saved]
            exact Checked.advance (by simpa using ih (count:=count+1) (hits:=hits) (world.step one) pos) (fun later => later.prepend one frame)
          · have bad := (conflict_sound count hits (pre.getLastD SAT_NONE) fuel live phys (w:=w) rfl valid closed
              (position.trigger ▸ opposite_false atN.onTrail) enough free yes)
            rw [bad.2]
            exact ⟨world,.mk .nil (Queue.Extends.refl _ _) (fun _ => ⟨row,bad.1⟩)⟩

theorem list_run {l}
    {s circ f pre todo count hits fuel out conflict visits' hits' prev' next'}
    (world : World l s.mem) (position : Cursor l s circ f pre todo)
    (run : sat_propagate.loop2 l s.mem SAT_NONE count hits circ f (pre.getLastD SAT_NONE) (todo.headD SAT_NONE)
      fuel = some (out,conflict,visits',hits',prev',next')) :
    World l out ∧ Result l s.mem out conflict := by
  have checked := checked_walk (count:=count) (hits:=hits) (fuel:=fuel) world position
  rw [run] at checked
  exact checked

/-- A suffix of this length needs at most one frame per remaining node plus
the largest possible clause scan, bounded by the physical literal area. -/
theorem list_total {l s circ f pre todo count hits fuel}
    (world : World l s.mem) (position : Cursor l s circ f pre todo)
    (enough : todo.length+l.store_cap.toNat < fuel) :
    ∃ out, sat_propagate.loop2 l s.mem SAT_NONE count hits circ f (pre.getLastD SAT_NONE) (todo.headD SAT_NONE)
      fuel = some out := by
  have checked := checked_walk (count:=count) (hits:=hits) (fuel:=fuel) world position
  cases h : sat_propagate.loop2 l s.mem SAT_NONE count hits circ f (pre.getLastD SAT_NONE) (todo.headD SAT_NONE) fuel with
  | none => rw [h] at checked; exact (Nat.not_le.mpr enough checked).elim
  | some out => exact ⟨out,rfl⟩

/-- Start at the head read by the actual loop, with no caller-supplied node,
successor, or intermediate watch hypotheses. -/
theorem watchList {l s circ fuel m conflict visits hits prev next} (world : World l s.mem)
    (running : s.conflict = SAT_NONE) (pending : s.head < Queue.length l s)
    (run : Queue.watchList l circ s fuel = some (m,conflict,visits,hits,prev,next)) :
    World l m ∧ Result l s.mem m conflict := by
  let f := Queue.literal l s ^^^ 1
  obtain ⟨lists,forest⟩ := world.installed.forest
  have h := (world.trail.dequeued world.storage pending).2.2
  have rep := forest.physical f h
  have pos : Cursor l s circ f [] (lists f) := ⟨running,pending,rfl,rep,by simp⟩
  have hf := (heads_fit world.layout).2
  have addr : (l.watch_head_at+f).toNat=l.watch_head_at.toNat+f.toNat :=
    Backtrack.addAddr _ _ (by dsimp [f]; omega)
  have first : s.mem.getD (l.watch_head_at+f).toNat 0 = (lists f).headD SAT_NONE := by rw [addr]; exact rep.1
  apply list_run (count:=s.visits) (hits:=s.hits) (fuel:=fuel) world pos
  change sat_propagate.loop2 l s.mem s.conflict _ _ circ f SAT_NONE (s.mem.getD (l.watch_head_at+f).toNat 0) fuel = _ at run
  simpa only [running,first,List.getLastD_nil] using run

/-- The production queue may visit literals appended by earlier visits. It
maintains a represented arena and gives semantic evidence for every reported
conflict. An arbitrary nonempty incoming conflict needs its previous evidence. -/
theorem queue {l circ fuel s entries final} (traced : Queue.Trace l circ fuel s entries final)
    (world : World l s.mem) (incoming : s.conflict ≠ SAT_NONE → s.conflict.toNat < ActiveDB.count l s.mem ∧
      ∀ a, Extends l s.mem a → ¬ RupCheck.SatisfiesClause a (clauseAt l s.mem s.conflict)) :
    World l final.mem ∧ Result l s.mem final.mem final.conflict := by
  induction traced with
  | stop => exact ⟨world,.mk .nil (.refl _ _) incoming⟩
  | visit live pending visited _ ih =>
    obtain ⟨mid,step⟩ := watchList world live pending visited
    obtain ⟨last,later⟩ := ih mid step.falseConflict
    exact ⟨last,.mk (steps_append step.steps later.steps) (step.extendsTrail.trans later.extendsTrail) later.falseConflict⟩

/-- A successful public call has a represented final arena before counter
publication. Its conflict is an active false clause under every extension
of the final assignment, and its mutation sequence preserves all completing
models of the original active CNF. -/
theorem run_before_publish {l m out conflict fuel} (world : World l m)
    (run : sat_propagate l m fuel = some (conflict,out)) :
    ∃ final, out = Queue.publish l final ∧ conflict = final.conflict ∧ World l final.mem ∧
      Result l m final.mem conflict ∧ ∀ a, ActiveDB.Completes l final.mem a ↔ ActiveDB.Completes l m a := by
  obtain ⟨entries,final,traced,rfl,rfl⟩ := (Queue.propagation_iff _ _ _ _ _).mp run
  obtain ⟨admitted,checked⟩ := queue traced world (by simp [Queue.initial])
  exact ⟨final,rfl,rfl,admitted,checked,(checked.steps.preserves world.layout world.installed.db).2.2⟩

/-- End-to-end soundness for the actual public return array. Publication
preserves the complete arena invariant, all completing Boolean assignments,
and every previous trail entry. A real reported conflict supplies a false
active clause in the returned array. -/
theorem propagate {l m out conflict fuel} (world : World l m) (run : sat_propagate l m fuel = some (conflict,out)) :
    World l out ∧ Queue.Extends l m out ∧
      (∀ a, ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a) ∧
      (conflict ≠ SAT_NONE → conflict.toNat < ActiveDB.count l out ∧
        ∀ a, Extends l out a → ¬ RupCheck.SatisfiesClause a (clauseAt l out conflict)) := by
  obtain ⟨final,rfl,_,admitted,checked,same⟩ := run_before_publish world run
  have frame := publish admitted
  refine ⟨frame.world,checked.extendsTrail.trans frame.extendsTrail,fun a => (frame.completes a).trans (same a),?_⟩
  intro nonempty
  obtain ⟨active,bad⟩ := checked.falseConflict nonempty
  rw [frame.count,frame.clauses _ active]
  exact ⟨active,fun a ext => bad a ((frame.assignments a).mp ext)⟩

theorem unsatisfiable_of_conflict {l m out conflict fuel} (world : World l m)
    (run : sat_propagate l m fuel = some (conflict,out)) (nonempty : conflict ≠ SAT_NONE) :
    ¬ ∃ a, ActiveDB.Completes l m a := by
  obtain ⟨_,_,same,falseClause⟩ := propagate world run
  obtain ⟨active,bad⟩ := falseClause nonempty
  rintro ⟨a,h⟩
  have finished := (same a).mpr h
  exact bad a finished.1 (finished.2 _ active)

theorem drains {l m out fuel} (world : World l m) (head : (Queue.initial l m).head ≤ Queue.length l (Queue.initial l m))
    (run : sat_propagate l m fuel = some (SAT_NONE,out)) (counters : l.state_at.toNat + ST_BLOCK_HITS.toNat < m.size) :
    Queue.word l out ST_QHEAD = Queue.word l out ST_TRAIL_LEN := by
  obtain ⟨entries,final,traced,finished,rfl⟩ := (Queue.propagation_iff _ _ _ _ _).mp run
  have step : Queue.PreservesTrail l (Queue.word l m ST_WIDE_INPUT != 0) (World l) :=
    fun _ _ _ _ _ _ _ _ ok live inside done =>
      let later := watchList ok live inside done
      ⟨later.1,later.2.extendsTrail⟩
  have exhausted := Queue.drains traced step world head finished.symm
  obtain ⟨admitted,checked⟩ := queue traced world (by simp [Queue.initial])
  have sz : final.mem.size = m.size := by
    have eq := (world.trail.steps world.layout world.storage world.installed.db checked.steps).2
    exact eq
  have words := Queue.published_words l final (sz ▸ counters) admitted.storage.stateNoWrap
  exact words.1.trans (exhausted.trans (publish admitted).trailLength.symm)

end Oak.SATPropagation.WatchTraversal
