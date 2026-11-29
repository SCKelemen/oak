import Oak.SATBacktrackLayout

/-! The reason-table loop of `sat_delete_marked`. The surrounding routine
saves `ST_TRAIL_LEN` before compaction. The input arena here is the later
state in which compaction has populated the old-to-new clause table. -/

namespace Oak.SATPropagation.ReasonRemap

open Oak Backtrack WatchVisit.Semantics

abbrev slot (l : SatLayout) (m : Array UInt32) (i : Nat) :=
  l.reason_at.toNat + (varOf (entry l m i)).toNat

abbrev reason (l : SatLayout) (m : Array UInt32) (i : Nat) := m.getD (slot l m i) 0

/-- The original sentinel survives a pass; every other reason uses the
old-to-new table, whose value may itself be the deletion sentinel. -/
def mapped (l : SatLayout) (m : Array UInt32) (c : UInt32) : UInt32 :=
  if c = SAT_NONE then SAT_NONE else m.getD (l.remap_at.toNat + c.toNat) 0

structure Physical (l : SatLayout) (m : Array UInt32) : Prop where
  layout : Layout l
  trailRemap : l.trail_at.toNat + l.vars.toNat ≤ l.remap_at.toNat
  remapState : l.remap_at.toNat + l.clause_cap.toNat ≤ l.state_at.toNat
  stateFits : heapCountAt l < m.size

theorem allocated {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout} (m : Array UInt32)
    (ok : Oak.CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : sat_layout vars clauses store record fuel = some l) (size : l.total.toNat ≤ m.size) :
    Physical l m := by
  obtain ⟨layout, bound⟩ := Backtrack.allocated m ok made size
  refine ⟨layout, ?_, ?_, bound⟩ <;>
    have budget := (Oak.SolverAllocation.sat_admitted vars clauses store record fuel).mp ok <;>
    unfold Oak.SolverAllocation.satWords at budget <;>
    simp only [sat_layout, Option.pure_def, Option.some.injEq] at made <;> subst l <;>
    simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat,
      Nat.reducePow, Nat.mod_eq_of_lt] <;> omega

/-- The production read at entry to the deletion routine returns the
logical trail count decoded in the pre-compaction arena. -/
theorem saved_count {l : SatLayout} (layout : Layout l) (historic : Array UInt32) (fuel : Nat) :
    sat_state l historic ST_TRAIL_LEN fuel = some (SATEnqueue.trailCount l historic, historic) := by
  have noWrap := layout.stateNoWrap
  unfold heapCountAt at noWrap
  have address := addAddr l.state_at ST_TRAIL_LEN (by change l.state_at.toNat + 3 < 2^32; omega)
  simp only [sat_state, address, SATEnqueue.trailCount, SATEnqueue.countSlot, Option.pure_def]

structure Ready (l : SatLayout) (m : Array UInt32) (n : UInt32) : Prop where
  physical : Physical l m
  trail : TrailValid l m n.toNat
  reasonBound : ∀ i, i < n.toNat → reason l m i ≠ SAT_NONE → (reason l m i).toNat < l.clause_cap.toNat

private theorem beforeTrail {l m n} (r : Ready l m n) {i} (hi : i < n.toNat) :
    slot l m i < l.trail_at.toNat := by
  have a := r.trail.boundedVar i hi
  have b := r.physical.layout.reasonPhase; have c := r.physical.layout.phaseHeap
  have d := r.physical.layout.heapBeforePos; have e := r.physical.layout.posBeforeTrail
  unfold slot; omega

private theorem distinct {l m n} (r : Ready l m n) {i j} (hi : i < n.toNat) (hj : j < n.toNat)
    (diff : i ≠ j) : slot l m i ≠ slot l m j := by
  intro same
  exact diff (r.trail.unique i j hi hj (UInt32.toNat_inj.mp (Nat.add_left_cancel same)))

-- Evaluate the prefix against the input snapshot. Distinct trail variables
-- justify reading every as-yet-unprocessed reason from that snapshot.
private def copies (l : SatLayout) (m : Array UInt32) : Nat → Array UInt32
  | 0 => m
  | k + 1 =>
    let a := copies l m k
    let c := reason l m k
    if c = SAT_NONE then a else a.setIfInBounds (slot l m k) (mapped l m c)

private theorem copiesSize (l m k) : (copies l m k).size = m.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies]; split <;> simp [ih]

private theorem copiesFrame (l m k q) (away : ∀ i, i < k → slot l m i ≠ q) :
    (copies l m k).getD q 0 = m.getD q 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun i hi => away i (by omega))
    simp only [copies]; split
    · exact prev
    · exact (readAway _ (away k (by omega))).trans prev

private theorem copiesPoint {l m n} (r : Ready l m n) {k} (hk : k ≤ n.toNat) {i} (hi : i < k) :
    (copies l m k).getD (slot l m i) 0 = mapped l m (reason l m i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases last : i = k
    · subst i
      have bound := beforeTrail r (i := k) (by omega)
      have state := r.physical.layout.trailBeforeState; have room := r.physical.stateFits
      unfold heapCountAt at room
      by_cases decision : reason l m k = SAT_NONE
      · rw [copies, if_pos decision, copiesFrame l m k _ (fun j hj => distinct r (by omega) (by omega) (by omega))]
        change reason l m k = mapped l m (reason l m k)
        simp [decision, mapped]
      · rw [copies, if_neg decision, readWrite _ _ _ _ (by rw [copiesSize]; omega), if_pos rfl]
    · have prev := ih (by omega) (by omega)
      simp only [copies]; split
      · exact prev
      · exact (readAway _ (distinct r (by omega) (by omega) (Ne.symm last))).trans prev

private theorem loop {l m n} (r : Ready l m n) (i : UInt32) (fuel : Nat)
    (inside : i.toNat ≤ n.toNat) (enough : n.toNat - i.toNat < fuel) :
    sat_remap_reasons_pass.loop1 l (copies l m i.toNat) n i fuel = some (copies l m n.toNat, n) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    by_cases more : i < n
    · have live : i.toNat < n.toNat := more
      have rb := beforeTrail r live
      have tr := r.physical.trailRemap; have rs := r.physical.remapState
      have fit := r.trail.fits; have nMax := n.toNat_lt
      have trailAddr := addAddr l.trail_at i (by have := l.remap_at.toNat_lt; omega)
      have trailRead : (copies l m i.toNat).getD (l.trail_at+i).toNat 0 = entry l m i.toNat := by
        rw [trailAddr]
        exact copiesFrame _ _ _ _ (fun j hj => by have := beforeTrail r (i := j) (by omega); omega)
      have reasonAddr : (l.reason_at + varOf (entry l m i.toNat)).toNat = slot l m i.toNat :=
        addAddr _ _ (by change slot l m i.toNat < 2^32; have := l.trail_at.toNat_lt; omega)
      have reasonRead : (copies l m i.toNat).getD (slot l m i.toNat) 0 = reason l m i.toNat :=
        copiesFrame _ _ _ _ (fun j hj => distinct r (by omega) live (by omega))
      have inc : (i+1).toNat = i.toNat+1 := addAddr i 1 (by change i.toNat+1 < 2^32; omega)
      have tail := ih (i+1) (by rw [inc]; omega) (by rw [inc]; omega)
      rw [inc, copies] at tail
      rw [sat_remap_reasons_pass.loop1]
      simp only [more, decide_true, if_true, trailRead, reasonAddr, reasonRead]
      by_cases decision : reason l m i.toNat = SAT_NONE
      · simpa only [decision, show (SAT_NONE != SAT_NONE) = false from rfl, Bool.false_eq_true, if_false, if_true, Option.pure_def, bind, Option.bind] using tail
      · have good := r.reasonBound _ live decision
        have address := addAddr l.remap_at (reason l m i.toNat) (by have := l.state_at.toNat_lt; omega)
        have mapRead := copiesFrame l m i.toNat (l.remap_at.toNat + (reason l m i.toNat).toNat)
          (fun j hj => by have := beforeTrail r (i := j) (by omega); omega)
        simpa only [mapped, if_neg decision, bne_iff_ne.mpr decision, if_true, address, mapRead, Option.pure_def, bind, Option.bind] using tail
    · have same : i = n := UInt32.toNat_inj.mp (by have ord : ¬i.toNat < n.toNat := more; omega)
      subst i; simp [sat_remap_reasons_pass.loop1]

structure Remapped (l : SatLayout) (m out : Array UInt32) (n : UInt32) : Prop where
  size : out.size = m.size
  live : ∀ i, i < n.toNat → out.getD (slot l m i) 0 = mapped l m (reason l m i)
  frame : ∀ q, (∀ i, i < n.toNat → slot l m i ≠ q) → out.getD q 0 = m.getD q 0

/-- The production pass terminates in n+1 units of extraction fuel. Each
live reason is remapped once; every other word keeps its input value. -/
theorem completes {l m n} (r : Ready l m n) (fuel : Nat) (enough : n.toNat < fuel) :
    ∃ out, sat_remap_reasons_pass l m n fuel = some ((), out) ∧ Remapped l m out n := by
  refine ⟨copies l m n.toNat, ?_, copiesSize .., fun _ hi => copiesPoint r (Nat.le_refl _) hi, copiesFrame l m n.toNat⟩
  have run := loop r 0 fuel (Nat.zero_le _) (by simpa using enough)
  change sat_remap_reasons_pass.loop1 l m n 0 fuel = some (copies l m n.toNat, n) at run
  simp only [sat_remap_reasons_pass, run, bind, Option.bind, Option.pure_def]

private theorem upper {l m out n} (r : Ready l m n) (h : Remapped l m out n) (q : Nat)
    (lo : l.trail_at.toNat ≤ q) : out.getD q 0 = m.getD q 0 :=
  h.frame q fun _ hi => Nat.ne_of_lt (Nat.lt_of_lt_of_le (beforeTrail r hi) lo)

private theorem word {l m out n} (r : Ready l m n) (h : Remapped l m out n) (i : Nat) :
    entry l out i = entry l m i := upper r h _ (Nat.le_add_right _ _)

theorem live_reason {l m out n} (r : Ready l m n) (h : Remapped l m out n) (i : Nat) (hi : i < n.toNat) :
    reason l out i = mapped l m (reason l m i) := by
  change out.getD (l.reason_at.toNat + (varOf (entry l out i)).toNat) 0 = _
  rw [word r h i]
  exact h.live i hi

private theorem countEq {l m out n} (r : Ready l m n) (h : Remapped l m out n) :
    SATEnqueue.trailCount l out = SATEnqueue.trailCount l m :=
  upper r h _ (Nat.le_trans r.physical.layout.trailBeforeState (Nat.le_add_right _ _))

/-- The logical trail, including its length, is unchanged. -/
theorem trail_unchanged {l m out n} (r : Ready l m n) (h : Remapped l m out n) :
    SATEnqueue.trail l out = SATEnqueue.trail l m := by
  unfold SATEnqueue.trail
  rw [countEq r h]
  exact List.map_congr_left fun i _ => word r h i

private theorem clauseFrame {l m out n} (r : Ready l m n) (h : Remapped l m out n) (c : UInt32)
    (valid : ClauseFits l m c) : ClauseFits l out c ∧ clauseAt l out c = clauseAt l m c := by
  have ts := r.physical.layout.trailLimit; have ls := r.physical.layout.limitStarts
  have sl := r.physical.layout.startsLengths; have le := r.physical.layout.lengthsStore
  have start := upper r h (l.starts_at.toNat+c.toNat) (by omega)
  have width := upper r h (l.lengths_at.toNat+c.toNat) (by omega)
  refine ⟨⟨valid.1, by simpa only [start,width] using valid.2⟩, ?_⟩
  simp only [clauseAt,start,width]
  congr 1
  unfold SATModel.rawClause
  exact List.map_congr_left fun k _ => upper r h _ (by omega)

/-- The relation supplied by compaction: the snapshot and current live
trail and reasons agree, and each live non-decision maps to the same physical
clause literals in their new location. -/
structure KeptReasons (l : SatLayout) (historic m : Array UInt32) (n : UInt32) : Prop where
  savedCount : SATEnqueue.trailCount l historic = n
  currentCount : SATEnqueue.trailCount l m = n
  words : ∀ i, i < n.toNat → entry l m i = entry l historic i
  reasons : ∀ i, i < n.toNat → reason l m i = reason l historic i
  kept : ∀ i, i < n.toNat → reason l historic i ≠ SAT_NONE →
    let c := mapped l m (reason l historic i)
    c ≠ SAT_NONE ∧ ClauseFits l m c ∧ clauseAt l m c = clauseAt l historic (reason l historic i)

/-- Each retained propagation remains a propagation with exactly the
original decoded clause, even when its index or literal-store offset moves. -/
theorem retained_clause {l historic m out n} (r : Ready l m n) (h : Remapped l m out n)
    (k : KeptReasons l historic m n) (i : Nat) (hi : i < n.toNat) (propagated : reason l historic i ≠ SAT_NONE) :
    reason l out i ≠ SAT_NONE ∧ ClauseFits l out (reason l out i) ∧
      clauseAt l out (reason l out i) = clauseAt l historic (reason l historic i) := by
  rw [live_reason r h i hi, k.reasons i hi]
  obtain ⟨live, fits, same⟩ := k.kept i hi propagated
  obtain ⟨valid, frame⟩ := clauseFrame r h _ fits
  exact ⟨live,valid,frame.trans same⟩

/-- Under the explicit retained-clause relation, exactly the same earlier
trail positions witness each antecedent of each live propagated reason. -/
theorem reasons_ordered {l historic m out n} (r : Ready l m n) (h : Remapped l m out n)
    (k : KeptReasons l historic m n) (ordered : ReasonsOrdered l historic) : ReasonsOrdered l out := by
  intro i hi
  rw [countEq r h,k.currentCount] at hi
  have oldWord (j : Nat) (hj : j < n.toNat) : entry l out j = entry l historic j :=
    (word r h j).trans (k.words j hj)
  change reason l out i ≠ SAT_NONE → ClauseFits l out (reason l out i) ∧
    SATModel.literal (entry l out i) ∈ clauseAt l out (reason l out i) ∧
    ∀ x ∈ clauseAt l out (reason l out i), x ≠ SATModel.literal (entry l out i) →
      ∃ j, j < i ∧ SATModel.literal (entry l out j) = RupCheck.negate x
  intro live
  have why : reason l historic i ≠ SAT_NONE := by
    intro decision
    exact live (by rw [live_reason r h i hi, k.reasons i hi, decision, mapped, if_pos rfl])
  obtain ⟨_, member, prior⟩ := ordered i (by rwa [k.savedCount]) why
  obtain ⟨_, valid, same⟩ := retained_clause r h k i hi why
  simp only [same, oldWord i hi]
  refine ⟨valid,member, ?_⟩
  intro x hx other
  obtain ⟨j, earlier, opposite⟩ := prior x hx other
  exact ⟨j, earlier, by rw [oldWord j (Nat.lt_trans earlier hi), opposite]⟩

end Oak.SATPropagation.ReasonRemap
