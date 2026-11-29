import Oak.SATReasonRemap

/-! The checked prefix of `sat_reduce` through the call site of
`sat_delete_marked`. Lock states 0, 1 and 2 mean unlocked, locked and
marked for deletion respectively. IDs are the original clause indices. -/

namespace Oak.SATPropagation.ReduceLocks

open Oak Backtrack

abbrev trailCount := SATEnqueue.trailCount
abbrev reason := ReasonRemap.reason
abbrev clauses (l : SatLayout) (m : Array UInt32) := m.getD (l.state_at+ST_CLAUSES).toNat 0
abbrev originalCount (l : SatLayout) (m : Array UInt32) := m.getD (l.state_at+ST_INITIAL).toNat 0
abbrev atLock (l : SatLayout) (c : UInt32) := l.lock_at.toNat+c.toNat

structure Physical (l : SatLayout) (size : Nat) : Prop where
  layout : Layout l
  trailLock : l.trail_at.toNat + l.vars.toNat ≤ l.lock_at.toNat
  lengthsLock : l.lengths_at.toNat + l.clause_cap.toNat ≤ l.lock_at.toNat
  lockActivity : l.lock_at.toNat + l.clause_cap.toNat ≤ l.cact_at.toNat
  activityState : l.cact_at.toNat + l.clause_cap.toNat ≤ l.state_at.toNat
  stateFits : heapCountAt l < size

/-- The production allocator establishes separation and physical bounds. -/
theorem allocated {v c s recCap : UInt32} {fuel : Nat} {l : SatLayout} (a : Array UInt32)
    (ok : Oak.CNFEmission.sat_allocation_fits v c s recCap fuel = some true)
    (made : sat_layout v c s recCap fuel = some l) (size : l.total.toNat ≤ a.size) : Physical l a.size := by
  obtain ⟨layout, bound⟩ := Backtrack.allocated a ok made size
  refine ⟨layout, ?_, ?_, ?_, ?_, bound⟩ <;>
    have budget := (Oak.SolverAllocation.sat_admitted v c s recCap fuel).mp ok <;>
    unfold Oak.SolverAllocation.satWords at budget <;>
    simp only [sat_layout, Option.pure_def, Option.some.injEq] at made <;> subst l <;>
    simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat,
      Nat.reducePow, Nat.mod_eq_of_lt] <;> omega

structure Ready (l : SatLayout) (a : Array UInt32) : Prop where
  physical : Physical l a.size
  capacity : (clauses l a).toNat ≤ l.clause_cap.toNat
  trail : TrailValid l a (trailCount l a).toNat
  liveID : ∀ i, i < (trailCount l a).toNat → reason l a i ≠ SAT_NONE →
    (reason l a i).toNat < (clauses l a).toNat

/-- Only the active lock table can change during any of the five scans. -/
structure Frame (l : SatLayout) (a m : Array UInt32) : Prop where
  size : m.size = a.size
  read : ∀ q, (q < l.lock_at.toNat ∨ l.lock_at.toNat + (clauses l a).toNat ≤ q) →
    m.getD q 0 = a.getD q 0

def LockedThrough (l : SatLayout) (a m : Array UInt32) (k : Nat) : Prop :=
  ∀ j, j < k → reason l a j ≠ SAT_NONE → m.getD (atLock l (reason l a j)) 0 = 1

private def write (l : SatLayout) (m : Array UInt32) (c w : UInt32) :=
  m.setIfInBounds (l.lock_at + c).toNat w

private theorem address {l a} (r : Ready l a) (c : UInt32) (hc : c.toNat < (clauses l a).toNat) :
    (l.lock_at+c).toNat = atLock l c ∧ atLock l c < a.size := by
  have cap := r.capacity
  have upper := r.physical.lockActivity
  have state := r.physical.activityState
  have room := r.physical.stateFits
  have top := l.cact_at.toNat_lt
  unfold heapCountAt at room
  exact ⟨addAddr _ _ (by omega),by unfold atLock; omega⟩

private theorem Frame.afterWrite {l a m} (frame : Frame l a m) (r : Ready l a) (c w : UInt32)
    (hc : c.toNat < (clauses l a).toNat) : Frame l a (write l m c w) := by
  obtain ⟨addr,_⟩ := address r c hc
  refine ⟨by simp [write,frame.size],fun q outside => ?_⟩
  rw [write,addr,readAway _ (by unfold atLock; omega)]
  exact frame.read q outside

private theorem trailBefore {l a} (r : Ready l a) (i : Nat) (hi : i < (trailCount l a).toNat) :
    l.trail_at.toNat+i < l.lock_at.toNat := by
  have := r.trail.fits; have := r.physical.trailLock; omega

private theorem reasonBefore {l a} (r : Ready l a) (i : Nat) (hi : i < (trailCount l a).toNat) :
    ReasonRemap.slot l a i < l.lock_at.toNat := by
  have := r.trail.boundedVar i hi
  have := r.physical.layout.reasonPhase; have := r.physical.layout.phaseHeap
  have := r.physical.layout.heapBeforePos; have := r.physical.layout.posBeforeTrail
  have := r.physical.trailLock
  unfold ReasonRemap.slot; omega

private theorem readCause {l a m} (r : Ready l a) (fr : Frame l a m) (i : UInt32)
    (hi : i.toNat < (trailCount l a).toNat) :
    m.getD (l.reason_at + (m.getD (l.trail_at+i).toNat 0 / 2)).toNat 0 = reason l a i.toNat := by
  have before := trailBefore r i.toNat hi
  have top := l.lock_at.toNat_lt
  rw [addAddr l.trail_at i (by omega), fr.read _ (Or.inl before)]
  have slot := reasonBefore r i.toNat hi
  change m.getD (l.reason_at + varOf (entry l a i.toNat)).toNat 0 = _
  rw [addAddr _ _ (by change ReasonRemap.slot l a i.toNat < 2^32; omega)]
  exact fr.read _ (Or.inl slot)

private theorem readCount {l a m} (r : Ready l a) (fr : Frame l a m) (fuel : Nat) :
    sat_state l m ST_TRAIL_LEN fuel = some (trailCount l a,m) := by
  have upper := r.physical.lockActivity; have state := r.physical.activityState; have cap := r.capacity
  have bound := r.physical.layout.stateNoWrap
  unfold heapCountAt at bound
  have addr := addAddr l.state_at ST_TRAIL_LEN (by change l.state_at.toNat+3 < 2^32; omega)
  change (l.state_at+ST_TRAIL_LEN).toNat = l.state_at.toNat+3 at addr
  simp only [sat_state,addr,Option.pure_def,trailCount,SATEnqueue.trailCount,SATEnqueue.countSlot]
  rw [fr.read _ (Or.inr (by omega))]; rfl

private theorem inc {x lim : UInt32} (more : x < lim) : (x+1).toNat = x.toNat+1 := by
  have h : x.toNat < lim.toNat := more
  exact addAddr x 1 (by change x.toNat+1 < 2^32; have := lim.toNat_lt; omega)

-- Resetting arbitrary old marks preserves the inputs to the subsequent trail scan.
private theorem clear {l a} (r : Ready l a) (fuel : Nat) (m : Array UInt32) (fr : Frame l a m)
    (c : UInt32) (enough : (clauses l a).toNat-c.toNat < fuel) :
    ∃ out last, sat_reduce_marks.loop1 l m (clauses l a) c fuel = some (out,last) ∧ Frame l a out := by
  induction fuel generalizing m c with
  | zero => omega
  | succ f ih =>
    rw [sat_reduce_marks.loop1]
    by_cases more : c < clauses l a
    · simp only [more,decide_true,if_true]
      have hc : c.toNat < (clauses l a).toNat := more
      exact ih _ (fr.afterWrite r c 0 hc) (c+1) (by rw [inc more]; omega)
    · exact ⟨m,c,by simp only [more,decide_false,Bool.false_eq_true,if_false,Option.pure_def],fr⟩

-- A later trail entry may share the same reason. Writing 1 again preserves
-- earlier locks, including in that repeated-ID case.
private theorem lockOne {l a m} (r : Ready l a) (fr : Frame l a m) (i : UInt32)
    (prev : LockedThrough l a m i.toNat) (live : i.toNat < (trailCount l a).toNat)
    (nonempty : reason l a i.toNat ≠ SAT_NONE) :
    LockedThrough l a (write l m (reason l a i.toNat) 1) (i.toNat+1) := by
  have valid := r.liveID _ live nonempty
  obtain ⟨addr,bound⟩ := address r _ valid
  intro j hj hjr
  rw [write,addr,readWrite _ _ _ _ (fr.size ▸ bound)]
  split
  · rfl
  · next different =>
    have ne : j ≠ i.toNat := fun eq => different (eq ▸ rfl)
    exact prev j (by omega) hjr

private theorem lockTrail {l a} (r : Ready l a) (fuel : Nat) (m : Array UInt32)
    (fr : Frame l a m) (i : UInt32) (inside : i.toNat ≤ (trailCount l a).toNat)
    (prev : LockedThrough l a m i.toNat) (enough : (trailCount l a).toNat-i.toNat < fuel) :
    ∃ out last, sat_reduce_marks.loop2 l m (trailCount l a) i fuel = some (out,last) ∧
      Frame l a out ∧ LockedThrough l a out (trailCount l a).toNat := by
  induction fuel generalizing m i with
  | zero => omega
  | succ f ih =>
    rw [sat_reduce_marks.loop2]
    by_cases more : i < trailCount l a
    · have live : i.toNat < (trailCount l a).toNat := more
      simp only [more,decide_true,if_true,readCause r fr i live]
      have step := inc more
      by_cases skip : reason l a i.toNat = SAT_NONE
      · have next : LockedThrough l a m (i+1).toNat := by
          intro j hj hjr
          exact prev j (by have ne : j ≠ i.toNat := fun eq => hjr (eq ▸ skip); omega) hjr
        simpa only [skip,bne_self_eq_false,Bool.false_eq_true,if_false,bind,Option.pure_def,Option.bind_some] using
          ih m fr (i+1) (by omega) next (by omega)
      · have next := lockOne r fr i prev live skip
        rw [← step] at next
        simpa only [bne_iff_ne.mpr skip,if_true,bind,Option.pure_def,Option.bind_some,write] using
          ih _ (fr.afterWrite r _ 1 (r.liveID _ live skip)) (i+1) (by omega) next (by omega)
    · have hm : ¬ i.toNat < (trailCount l a).toNat := more
      exact ⟨m,i,by simp only [more,decide_false,Bool.false_eq_true,if_false,Option.pure_def],fr,by rwa [show (trailCount l a).toNat = i.toNat by omega]⟩

/-- The mark before compaction is exactly 1 for every non-sentinel reason of
the input trail. Repeated uses of a clause share the same physical lock. -/
structure Protected (l : SatLayout) (a m : Array UInt32) : Prop extends Frame l a m where
  locked : LockedThrough l a m (trailCount l a).toNat

private theorem Protected.mark {l a m} (p : Protected l a m) (r : Ready l a) (c : UInt32)
    (hc : c < clauses l a) (fresh : m.getD (l.lock_at+c).toNat 0 = 0) :
    Protected l a (write l m c 2) := by
  refine ⟨p.toFrame.afterWrite r c 2 hc, ?_⟩
  intro j hj nonempty
  have old := p.locked j hj nonempty
  have apart : (l.lock_at+c).toNat ≠ atLock l (reason l a j) := by
    intro eq
    rw [eq,old] at fresh
    contradiction
  exact (readAway _ apart).trans old

-- The candidate count and activity sum loop returns no arena. Its arithmetic
-- may select any mean without weakening the live-reason guarantee.
private theorem candidateTotal (l : SatLayout) (m : Array UInt32) (n : UInt32) (fuel : Nat)
    (c count : UInt32) (total : UInt64) (enough : n.toNat-c.toNat < fuel) :
    ∃ last k sum, sat_reduce_marks.loop3 l m n c count total fuel = some (last,k,sum) := by
  induction fuel generalizing c count total with
  | zero => omega
  | succ f ih =>
    rw [sat_reduce_marks.loop3]
    by_cases more : c < n
    · have live : c.toNat < n.toNat := more
      have next : n.toNat-(c+1).toNat < f := by rw [inc more]; omega
      simp only [more,decide_true,if_true]
      split <;> exact ih (c+1) _ _ next
    · exact ⟨c,count,total,by simp only [more,decide_false,Bool.false_eq_true,if_false,Option.pure_def]⟩

private theorem belowMean {l a} (r : Ready l a) (mean : UInt32) (fuel : Nat)
    (m : Array UInt32) (p : Protected l a m) (c dropped : UInt32)
    (enough : (clauses l a).toNat-c.toNat < fuel) :
    ∃ out last d, sat_reduce_marks.loop4 l m (clauses l a) c mean dropped fuel = some (out,last,d) ∧
      Protected l a out := by
  induction fuel generalizing m c dropped with
  | zero => omega
  | succ f ih =>
    rw [sat_reduce_marks.loop4]
    by_cases more : c < clauses l a
    · have live : c.toNat < (clauses l a).toNat := more
      have next : (clauses l a).toNat-(c+1).toNat < f := by rw [inc more]; omega
      simp only [more,decide_true,if_true]
      split
      next drop =>
        have fresh := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp drop).1).1
        exact ih _ (p.mark r c more fresh) (c+1) (dropped+1) next
      next keep => exact ih m p (c+1) dropped next
    · exact ⟨m,c,dropped,by simp only [more,decide_false,Bool.false_eq_true,if_false,Option.pure_def],p⟩

private theorem oldestHalf {l a} (r : Ready l a) (quota : UInt32) (fuel : Nat)
    (m : Array UInt32) (p : Protected l a m) (c dropped : UInt32)
    (enough : (clauses l a).toNat-c.toNat < fuel) :
    ∃ out last d, sat_reduce_marks.loop5 l m (clauses l a) c dropped quota fuel = some (out,last,d) ∧
      Protected l a out := by
  induction fuel generalizing m c dropped with
  | zero => omega
  | succ f ih =>
    rw [sat_reduce_marks.loop5]
    by_cases more : c < clauses l a ∧ dropped < quota
    · obtain ⟨nextC,room⟩ := more
      have live : c.toNat < (clauses l a).toNat := nextC
      have next : (clauses l a).toNat-(c+1).toNat < f := by rw [inc nextC]; omega
      simp only [nextC,room,decide_true,Bool.and_self,if_true]
      split
      next drop =>
        have fresh := beq_iff_eq.mp (Bool.and_eq_true_iff.mp drop).1
        exact ih _ (p.mark r c nextC fresh) (c+1) (dropped+1) next
      next keep => exact ih m p (c+1) dropped next
    · exact ⟨m,c,dropped,by simp only [Bool.and_eq_true_iff,decide_eq_true_eq,if_neg more,Option.pure_def],p⟩

/-- On every admitted trail and clause count, the entire extracted mark phase
completes with one more loop test than the longer input. It protects the
initial reasons regardless of which deletion policy the mean selects. -/
theorem completes {l a} (r : Ready l a) (fuel : Nat)
    (enough : max (clauses l a).toNat (trailCount l a).toNat < fuel) :
    ∃ out, sat_reduce_marks l a fuel = some ((),out) ∧ Protected l a out := by
  have start : Frame l a a := ⟨rfl,fun _ _ => rfl⟩
  obtain ⟨clean,ci,hClear,fr⟩ := clear r fuel a start 0 (by simp only [UInt32.toNat_zero]; omega)
  obtain ⟨locks,ti,hLock,next,locked⟩ := lockTrail r fuel clean fr 0 (Nat.zero_le _)
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (by simp only [UInt32.toNat_zero]; omega)
  let initial := originalCount l a
  have budget : (clauses l a).toNat-initial.toNat < fuel := by omega
  obtain ⟨last,count,sum,hCount⟩ := candidateTotal l locks (clauses l a) fuel initial 0 0 budget
  let mean : UInt32 := if count > 0 then (sum/count.toUInt64).toUInt32 else 0
  obtain ⟨marked,mi,d,hMean,safe⟩ := belowMean r mean fuel locks ⟨next,locked⟩ initial 0 budget
  have original : sat_state l a ST_INITIAL fuel = some (initial,a) := rfl
  have num : sat_state l a ST_CLAUSES fuel = some (clauses l a,a) := rfl
  rw [sat_reduce_marks]
  simp only [original,num,hClear,readCount r fr,hLock,hCount,Option.pure_def,bind,Option.bind_some,
    decide_eq_true_eq]
  rw [hMean]
  simp only [Option.bind_some]
  by_cases fallback : d = 0
  · obtain ⟨out,last,k,run,result⟩ := oldestHalf r (count/2) fuel marked safe initial d budget
    subst d
    exact ⟨out,by simp only [BEq.rfl,if_true,run,Option.bind_some],result⟩
  · exact ⟨marked,by simp only [beq_iff_eq,if_neg fallback,Option.bind_some],safe⟩

private theorem clearBudget (l : SatLayout) (n : UInt32) (fuel : Nat) (m : Array UInt32) (i : UInt32)
    {out : Array UInt32} {last : UInt32} (run : sat_reduce_marks.loop1 l m n i fuel = some (out,last)) :
    n.toNat-i.toNat < fuel := by
  induction fuel generalizing m i with
  | zero => contradiction
  | succ f ih =>
    by_cases more : i < n
    · simp only [sat_reduce_marks.loop1,more,decide_true,if_true] at run
      have next := ih _ (i+1) run
      rw [inc more] at next
      omega
    · have stop : ¬i.toNat < n.toNat := more
      omega

private theorem trailBudget (l : SatLayout) (n : UInt32) (fuel : Nat) (m : Array UInt32) (i : UInt32)
    {out : Array UInt32} {last : UInt32} (run : sat_reduce_marks.loop2 l m n i fuel = some (out,last)) :
    n.toNat-i.toNat < fuel := by
  induction fuel generalizing m i with
  | zero => contradiction
  | succ f ih =>
    by_cases more : i < n
    · simp only [sat_reduce_marks.loop2,more,decide_true,if_true] at run
      have next : n.toNat-(i+1).toNat < f := by split at run <;> exact ih _ (i+1) run
      rw [inc more] at next
      omega
    · have stop : ¬i.toNat < n.toNat := more
      omega

/-- Conversely, every successful execution had sufficient fuel for both
mandatory scans. Consequently the live locks and frame hold for every
result the extracted prefix can return, including at its minimum fuel. -/
theorem successful {l a out} (r : Ready l a) (fuel : Nat)
    (run : sat_reduce_marks l a fuel = some ((),out)) :
    max (clauses l a).toNat (trailCount l a).toNat < fuel ∧ Protected l a out := by
  have enough : max (clauses l a).toNat (trailCount l a).toNat < fuel := by
    have num : sat_state l a ST_CLAUSES fuel = some (clauses l a,a) := rfl
    have original : sat_state l a ST_INITIAL fuel = some (originalCount l a,a) := rfl
    simp only [sat_reduce_marks,num,original,bind,Option.bind_some] at run
    cases hc : sat_reduce_marks.loop1 l a (clauses l a) 0 fuel with
    | none => simp only [hc,Option.bind_none] at run; contradiction
    | some result =>
      obtain ⟨clean,ci⟩ := result
      have hcBound := clearBudget _ _ _ _ _ hc
      obtain ⟨m,j,e,fr⟩ := clear r fuel a ⟨rfl,fun _ _ => rfl⟩ 0 hcBound
      rw [hc] at e
      obtain ⟨rfl,rfl⟩ : clean = m ∧ ci = j := by simpa using e
      simp only [hc,Option.bind_some,readCount r fr] at run
      cases ht : sat_reduce_marks.loop2 l clean (trailCount l a) 0 fuel with
      | none => simp only [ht,Option.bind_none] at run; contradiction
      | some result =>
        obtain ⟨m,j⟩ := result
        have htBound := trailBudget _ _ _ _ _ ht
        simp only [UInt32.toNat_zero,Nat.sub_zero] at hcBound htBound
        omega
  obtain ⟨m,h,p⟩ := completes r fuel enough
  rw [run] at h
  obtain rfl : out = m := by simpa using h
  exact ⟨enough,p⟩

/-- At the handoff to compaction, each live reason is still the original ID
and its lock is 1, so the compactor's `lock == 2` deletion test is false. -/
theorem live_reason {l a m} (r : Ready l a) (p : Protected l a m) (i : Nat)
    (hi : i < (trailCount l a).toNat) (live : reason l a i ≠ SAT_NONE) :
    reason l m i = reason l a i ∧ m.getD (atLock l (reason l a i)) 0 = 1 ∧
      m.getD (atLock l (reason l a i)) 0 ≠ 2 := by
  have h := p.locked i hi live
  have trailEq : entry l m i = entry l a i := p.read _ (Or.inl (trailBefore r i hi))
  have slotEq : ReasonRemap.slot l m i = ReasonRemap.slot l a i := by simp only [ReasonRemap.slot,trailEq]
  refine ⟨?_,h,by rw [h]; decide⟩
  change m.getD (ReasonRemap.slot l m i) 0 = _
  rw [slotEq]
  exact p.read _ (Or.inl (reasonBefore r i hi))

end Oak.SATPropagation.ReduceLocks
