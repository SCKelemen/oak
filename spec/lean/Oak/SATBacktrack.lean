import Oak.SATBacktrackHeap
import Oak.SATTrailDecoding
import Oak.SATSignedLookup

/-! Backtracking in the extracted solver. Reverse pops clear exactly the
variables in the discarded suffix. The retained reason clauses keep their
original literals and their strictly earlier antecedents. -/

namespace Oak.SATPropagation.Backtrack

open Oak
open WatchVisit.Semantics

structure Layout (l : SatLayout) : Prop extends HeapRegions l where
  assignReason : l.assign_at.toNat + l.vars.toNat ≤ l.reason_at.toNat
  reasonPhase : l.reason_at.toNat + l.vars.toNat ≤ l.phase_at.toNat
  phaseHeap : l.phase_at.toNat + l.vars.toNat ≤ l.heap_at.toNat
  trailLimit : l.trail_at.toNat + l.vars.toNat ≤ l.lim_at.toNat
  limitStarts : l.lim_at.toNat + l.vars.toNat ≤ l.starts_at.toNat
  startsLengths : l.starts_at.toNat + l.clause_cap.toNat ≤ l.lengths_at.toNat
  lengthsStore : l.lengths_at.toNat + l.clause_cap.toNat ≤ l.store_at.toNat
  storeState : l.store_at.toNat + l.store_cap.toNat ≤ l.state_at.toNat
  storeSigned : l.store_at.toNat + l.store_cap.toNat ≤ l.literal_state_at.toNat
  signedState : l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.state_at.toNat

abbrev entry (l : SatLayout) (m : Array UInt32) (i : Nat) := m.getD (SATEnqueue.trailSlot l i) 0
abbrev varOf (lit : UInt32) := lit / 2

private theorem varNat (lit : UInt32) : (varOf lit).toNat = SATEnqueue.varIndex lit := by
  rw [varOf, UInt32.toNat_div]; rfl

/-- A signed trail word and its complement index the two cache entries of one variable. -/
theorem signedPair (word : UInt32) :
    (word.toNat=2*(varOf word).toNat ∧ (word ^^^ 1).toNat=2*(varOf word).toNat+1) ∨
    (word.toNat=2*(varOf word).toNat+1 ∧ (word ^^^ 1).toNat=2*(varOf word).toNat) := by
  have index := SignedLookup.oppositeIndex word
  have parity : ((word ^^^ 1).toNat % 2=1) ↔ word.toNat % 2≠1 := by
    simp [UInt32.toNat_xor]
  rw [varNat]; unfold SATEnqueue.varIndex at *
  omega

structure VariableWords where
  assignment : UInt32
  reason : UInt32
  phase : UInt32
  negative : UInt32
  positive : UInt32
  deriving DecidableEq, Repr

def fields (l : SatLayout) (m : Array UInt32) (v : Nat) : VariableWords :=
  ⟨value l m v, m.getD (l.reason_at.toNat + v) 0, m.getD (l.phase_at.toNat + v) 0,
   m.getD (l.literal_state_at.toNat + 2*v) 0, m.getD (l.literal_state_at.toNat + 2*v+1) 0⟩

def released (word : UInt32) : VariableWords := ⟨0, SAT_NONE, word % 2, 0, 0⟩

/-- The trail, limits and physical clause headers and literal store. -/
def Stable (l : SatLayout) (q : Nat) : Prop := l.trail_at.toNat ≤ q ∧ q < l.state_at.toNat ∧
  (q < l.literal_state_at.toNat ∨ l.literal_state_at.toNat + 2*l.vars.toNat ≤ q)

private theorem stableEntry {l : SatLayout} (r : Layout l) {i : Nat} (hi : i < l.vars.toNat) :
    Stable l (SATEnqueue.trailSlot l i) := by
  have a := r.trailLimit; have b := r.limitStarts; have c := r.startsLengths
  have d := r.lengthsStore; have e := r.storeState; have := r.storeSigned
  unfold Stable SATEnqueue.trailSlot; omega

private def clear (l : SatLayout) (m : Array UInt32) (word : UInt32) :=
  let v := (varOf word).toNat
  let a := (m.setIfInBounds (l.phase_at.toNat + v) (word % 2)).setIfInBounds (l.assign_at.toNat + v) 0
  let a := (a.setIfInBounds (SATEnqueue.signedSlot l word) 0).setIfInBounds (SATEnqueue.signedSlot l (word ^^^ 1)) 0
  a.setIfInBounds (l.reason_at.toNat + v) SAT_NONE

private theorem clear_size (l : SatLayout) (m : Array UInt32) (word : UInt32) :
    (clear l m word).size = m.size := by simp [clear]

/-- Exact effect of one reverse pop, including the actual heap insertion. -/
private structure Popped (l : SatLayout) (m out : Array UInt32) (word : UInt32) : Prop where
  size : out.size = m.size
  stable : ∀ q, Stable l q → out.getD q 0 = m.getD q 0
  words : ∀ v, v < l.vars.toNat → fields l out v =
    if v = (varOf word).toNat then released word else fields l m v
  validHeap : HeapValues l out (heapCount l out).toNat
  heapCap : (heapCount l out).toNat ≤ l.vars.toNat
  growth : (heapCount l out).toNat ≤ (heapCount l m).toNat + (if pos l m (varOf word) = 0 then 1 else 0)
  occupied : ∀ v : UInt32, v.toNat < l.vars.toNat → pos l m v ≠ 0 → pos l out v ≠ 0

private theorem pop {l : SatLayout} {m out : Array UInt32} {word : UInt32} {fuel : Nat}
    (r : Layout l) (physical : heapCountAt l < m.size) (valid : (varOf word).toNat < l.vars.toNat)
    (vals : HeapValues l m (heapCount l m).toNat) (cap : (heapCount l m).toNat ≤ l.vars.toNat)
    (room : pos l m (varOf word) = 0 → (heapCount l m).toNat < l.vars.toNat)
    (run : sat_heap_insert l (clear l m word) (varOf word) fuel = some ((),out)) : Popped l m out word := by
  have ar := r.assignReason; have rp := r.reasonPhase; have ph := r.phaseHeap
  have hp := r.heapBeforePos; have pt := r.posBeforeTrail; have ts := r.trailBeforeState
  have top := r.stateNoWrap
  have sl := r.storeSigned; have lt := r.trailLimit; have ls := r.limitStarts
  have sw := r.startsLengths; have ws := r.lengthsStore; have ss := r.signedState
  let v := (varOf word).toNat
  have pair := signedPair word
  change (word.toNat=2*v ∧ (word ^^^ 1).toNat=2*v+1) ∨
    (word.toNat=2*v+1 ∧ (word ^^^ 1).toNat=2*v) at pair
  have f : word.toNat<2*l.vars.toNat := by dsimp [v] at pair;omega
  have g : (word ^^^ 1).toNat<2*l.vars.toNat := by dsimp [v] at pair;omega
  have vv : v<l.vars.toNat := valid
  let a := clear l m word
  have sz : a.size = m.size := clear_size _ _ _
  have reads (q : Nat) : a.getD q 0 = if q = l.reason_at.toNat + v then SAT_NONE
      else if q=l.literal_state_at.toNat+(word ^^^ 1).toNat then 0 else if q=l.literal_state_at.toNat+word.toNat then 0
      else if q = l.assign_at.toNat + v then 0 else if q = l.phase_at.toNat + v then word % 2 else m.getD q 0 := by
    have fits : l.state_at.toNat + 34 < m.size := physical
    unfold a clear SATEnqueue.signedSlot
    rw [readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega),
      readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega), readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega),
      readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega), readWrite _ _ _ _ (by omega)]
  have outside (q : Nat) (hq : l.heap_at.toNat ≤ q) (away : q<l.literal_state_at.toNat ∨ l.literal_state_at.toNat+2*l.vars.toNat≤q) : a.getD q 0 = m.getD q 0 := by
    simp (disch := omega) only [reads, if_neg]
  have count : heapCount l a = heapCount l m := outside _ (by unfold heapCountAt; omega) (by unfold heapCountAt;omega)
  have position (x : UInt32) (hv : x.toNat < l.vars.toNat) : pos l a x = pos l m x := by
    apply outside
    all_goals rw [addAddr _ _ (by have := l.trail_at.toNat_lt; omega)]; omega
  have validA : HeapValues l a (heapCount l a).toNat := by
    rw [count]; intro j hj
    rw [outside _ (by rw [addAddr _ _ (by have := l.trail_at.toNat_lt; omega)]; omega) (by rw [addAddr _ _ (by have := l.trail_at.toNat_lt; omega)]; omega)]; exact vals j hj
  have available : pos l a (varOf word) = 0 → (heapCount l a).toNat < l.vars.toNat := by
    rw [position _ valid,count]; exact room
  have fits : heapCountAt l<a.size := by rw [sz]; exact physical
  have capacity : (heapCount l a).toNat≤l.vars.toNat := by rw [count]; exact cap
  change sat_heap_insert l a (varOf word) fuel=some ((),out) at run
  have heapResult := @insert l a out (varOf word) fuel r.toHeapRegions fits valid validA capacity available run
  obtain ⟨size,frame,final,bound,growth,occupied⟩ := heapResult
  refine ⟨size.trans sz, ?_, ?_, final, bound, ?_, ?_⟩
  · intro q stable
    obtain ⟨lo, hi, apart⟩ := stable
    rw [frame _ (Or.inr lo) (by unfold heapCountAt; omega), outside _ (by omega) apart]
  · intro x hx
    have field (q : Nat) (h : q < l.heap_at.toNat) := frame q (Or.inl h) (by unfold heapCountAt; omega)
    have cache (k : Nat) (hk : k<2*l.vars.toNat) := frame (l.literal_state_at.toNat+k) (Or.inr (by omega)) (by unfold heapCountAt;omega)
    unfold fields value released
    simp only [field _ (show l.assign_at.toNat+x < l.heap_at.toNat by omega),
      field _ (show l.reason_at.toNat+x < l.heap_at.toNat by omega), field _ (show l.phase_at.toNat+x < l.heap_at.toNat by omega),cache (2*x) (by omega),
      show l.literal_state_at.toNat+2*x+1=l.literal_state_at.toNat+(2*x+1) by omega,cache (2*x+1) (by omega),reads]
    by_cases same : x = (varOf word).toNat
    · change x=v at same
      subst x
      rcases pair with ⟨even,odd⟩|⟨odd,even⟩ <;> simp (disch := omega) only [if_neg, if_pos, if_true]
    · change x≠v at same
      simp (disch := omega) only [if_neg]
  · rw [count,position _ valid] at growth; exact growth
  · intro x hx old
    have previous : pos l a x≠0 := by rw [position x hx]; exact old
    exact occupied x hx previous

/-- A variable already present in the heap consumes no free slot during a pop. -/
def needed (l : SatLayout) (m : Array UInt32) (target : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => needed l m target k + if pos l m (varOf (entry l m (target+k))) = 0 then 1 else 0

private theorem needed_le {l : SatLayout} {m a : Array UInt32} {target k : Nat} {word : UInt32}
    (r : Layout l) (step : Popped l m a word) (within : target+k ≤ l.vars.toNat)
    (valid : ∀ i, i < target+k → (varOf (entry l m i)).toNat < l.vars.toNat) :
    needed l a target k ≤ needed l m target k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have smaller := ih (by omega) (fun i hi => valid i (by omega))
    have e := step.stable _ (stableEntry r (i := target+k) (by omega))
    change entry l a (target+k) = entry l m (target+k) at e
    simp only [needed, e]
    by_cases absent : pos l m (varOf (entry l m (target+k))) = 0
    · split <;> simp <;> omega
    · have kept := step.occupied _ (valid _ (by omega)) absent
      simp only [if_neg absent, if_neg kept, Nat.add_zero, smaller]

/-- A trail is admissible when its entries name distinct in-range variables.
These are properties of the live prefix, not of unused trail storage. -/
structure TrailValid (l : SatLayout) (m : Array UInt32) (n : Nat) : Prop where
  fits : n ≤ l.vars.toNat
  boundedVar : ∀ i, i < n → (varOf (entry l m i)).toNat < l.vars.toNat
  unique : ∀ i j, i < n → j < n → varOf (entry l m i) = varOf (entry l m j) → i = j

structure Rolled (l : SatLayout) (m out : Array UInt32) (target n : Nat) : Prop where
  size : out.size = m.size
  stable : ∀ q, Stable l q → out.getD q 0 = m.getD q 0
  retained : ∀ v, v < l.vars.toNat → (∀ i, target ≤ i → i < n → (varOf (entry l m i)).toNat ≠ v) →
    fields l out v = fields l m v
  popped : ∀ i, target ≤ i → i < n → fields l out (varOf (entry l m i)).toNat = released (entry l m i)

private theorem rollback_loop {l : SatLayout} (r : Layout l) (target : UInt32) (fuel : Nat)
    (m out : Array UInt32) (n finish : UInt32) (physical : heapCountAt l < m.size)
    (inside : target.toNat ≤ n.toNat) (trail : TrailValid l m n.toNat)
    (heap : HeapValues l m (heapCount l m).toNat)
    (budget : (heapCount l m).toNat + needed l m target.toNat (n.toNat-target.toNat) ≤ l.vars.toNat)
    (run : sat_backtrack.loop1 l m target n fuel = some (out,finish)) :
    finish = target ∧ Rolled l m out target.toNat n.toNat := by
  induction fuel generalizing m n with
  | zero => simp [sat_backtrack.loop1] at run
  | succ fuel ih =>
    rw [sat_backtrack.loop1] at run
    by_cases more : target < n
    · simp only [more, decide_true, if_true] at run
      let prev := n-1
      let j := prev.toNat
      have moreNat := UInt32.lt_iff_toNat_lt.mp more
      have predNat : j + 1 = n.toNat := by
        have pos : (1 : UInt32) ≤ n := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ n.toNat; omega)
        dsimp [j, prev]; rw [UInt32.toNat_sub_of_le _ _ pos]; change n.toNat-1+1 = n.toNat; omega
      let word := entry l m j
      have good : (varOf word).toNat < l.vars.toNat := trail.boundedVar j (by omega)
      have ar := r.assignReason; have rp := r.reasonPhase; have ph := r.phaseHeap
      have tl := r.trailLimit; have hp := r.heapBeforePos; have pt := r.posBeforeTrail
      have ctr := r.stateNoWrap; have capped := trail.fits
      have targetJ : target.toNat + (j - target.toNat) = j := by omega
      have budgetStep : (heapCount l m).toNat + (needed l m target.toNat (j-target.toNat) +
          if pos l m (varOf word) = 0 then 1 else 0) ≤ l.vars.toNat := by
        simpa only [show n.toNat-target.toNat = (j-target.toNat)+1 by omega, needed, targetJ, word] using budget
      have trailAddr : (l.trail_at+prev).toNat = l.trail_at.toNat+j :=
        addAddr _ _ (by change l.trail_at.toNat+j < 2^32; have := l.lim_at.toNat_lt; omega)
      have a := addAddr l.assign_at (varOf word) (by have := l.trail_at.toNat_lt; omega)
      have b := addAddr l.reason_at (varOf word) (by have := l.trail_at.toNat_lt; omega)
      have c := addAddr l.phase_at (varOf word) (by have := l.trail_at.toNat_lt; omega)
      change (sat_heap_insert l _ _ fuel).bind (fun ⟨_,after⟩ => sat_backtrack.loop1 l after target prev fuel) = _ at run
      rw [trailAddr] at run
      have pair := signedPair word
      have signed := r.signedState
      have bound := l.state_at.toNat_lt
      have f := addAddr l.literal_state_at word (by omega)
      have g := addAddr l.literal_state_at (word ^^^ 1) (by omega)
      change (sat_heap_insert l (((((m.setIfInBounds _ _).setIfInBounds _ _).setIfInBounds _ _).setIfInBounds _ _).setIfInBounds _ _) (varOf word) fuel).bind _ = _ at run
      rw [a,b,c,f,g] at run
      change (sat_heap_insert l (clear l m word) (varOf word) fuel).bind _ = _ at run
      cases h : sat_heap_insert l (clear l m word) (varOf word) fuel with
      | none => rw [h] at run; contradiction
      | some result =>
        obtain ⟨⟨⟩,mid⟩ := result
        rw [h] at run
        obtain step := pop r physical good heap (by omega) (by intro absent; rw [if_pos absent] at budgetStep; omega) h
        have same (i : Nat) (hi : i < n.toNat) : entry l mid i = entry l m i :=
          step.stable _ (stableEntry r (by omega))
        have next : TrailValid l mid prev.toNat := by
          refine ⟨by change j ≤ l.vars.toNat; omega, ?_, ?_⟩
          · intro x hx; change x < j at hx; rw [same x (by omega)]; exact trail.boundedVar _ (by omega)
          · intro x y hx hy eq
            change x < j at hx; change y < j at hy
            rw [same x (by omega), same y (by omega)] at eq
            exact trail.unique _ _ (by omega) (by omega) eq
        have neededLess := needed_le (target := target.toNat) (k := j-target.toNat) r step (by omega)
          (fun x hx => trail.boundedVar x (by omega))
        have growth := step.growth
        obtain ⟨stopped, tail⟩ := ih mid prev (step.size ▸ physical) (by change target.toNat ≤ j; omega) next
          step.validHeap (by change _ + needed l mid target.toNat (j-target.toNat) ≤ _; omega) run
        refine ⟨stopped, tail.size.trans step.size, fun q stable => (tail.stable q stable).trans (step.stable q stable), ?_, ?_⟩
        · intro v hv outside
          rw [tail.retained v hv (by
            intro i lo hi; change i < j at hi; rw [same i (by omega)]; exact outside i lo (by omega)),
            step.words v hv, if_neg (Ne.symm (outside j (by omega) (by omega)))]
        · intro i lo hi
          by_cases last : i = j
          · subst i
            rw [tail.retained _ good (by
              intro x _ hx; change x < j at hx; rw [same x (by omega)]
              exact fun eq => (show x ≠ j by omega) (trail.unique _ _ (by omega) (by omega) (UInt32.toNat_inj.mp eq))),
              step.words _ good, if_pos rfl]
          · have earlier : i < prev.toNat := by change i < j; omega
            have kept := tail.popped i lo earlier
            rwa [same i hi] at kept
    · have eq : n = target := UInt32.toNat_inj.mp (by have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp more); omega)
      obtain ⟨rfl,rfl⟩ : m = out ∧ n = finish := by simpa [more] using run
      exact ⟨eq, rfl, by intros; rfl, by intros; rfl, by intro i lo hi; subst n; omega⟩

abbrev boundary (l : SatLayout) (m : Array UInt32) (to : UInt32) := m.getD (l.lim_at.toNat+to.toNat) 0
abbrev level (l : SatLayout) (m : Array UInt32) := m.getD (l.state_at.toNat+5) 0
abbrev qhead (l : SatLayout) (m : Array UInt32) := m.getD (l.state_at.toNat+4) 0

/-- Physical premises at entry to a rollback. An existing heap position
does not reserve another cell. All premises are over the initial arena. -/
structure Ready (l : SatLayout) (m : Array UInt32) (to : UInt32) : Prop where
  layout : Layout l
  stateFits : heapCountAt l < m.size
  limitIndex : to.toNat < l.vars.toNat
  limitInside : (boundary l m to).toNat ≤ (SATEnqueue.trailCount l m).toNat
  trail : TrailValid l m (SATEnqueue.trailCount l m).toNat
  heap : HeapValues l m (heapCount l m).toNat
  heapRoom : (heapCount l m).toNat + needed l m (boundary l m to).toNat
    ((SATEnqueue.trailCount l m).toNat - (boundary l m to).toNat) ≤ l.vars.toNat

structure Backtracked (l : SatLayout) (m out : Array UInt32) (to : UInt32) : Prop
    extends Rolled l m out (boundary l m to).toNat (SATEnqueue.trailCount l m).toNat where
  length : SATEnqueue.trailCount l out = boundary l m to
  queueHead : qhead l out = boundary l m to
  decisionLevel : level l out = to

private theorem levelAddr {l : SatLayout} (r : HeapRegions l) : (l.state_at+ST_LEVEL).toNat = l.state_at.toNat+5 := by
  have top := r.stateNoWrap; unfold heapCountAt at top
  exact addAddr _ _ (by change l.state_at.toNat+5 < 2^32; omega)

/-- A request at or above the current decision level is a no-op at any fuel. -/
theorem inactive {l : SatLayout} {m : Array UInt32} {to : UInt32} (r : HeapRegions l)
    (unchanged : level l m ≤ to) (fuel : Nat) : sat_backtrack l m to fuel = some ((),m) := by
  simp only [sat_backtrack, sat_state, levelAddr r, Option.pure_def, bind, Option.bind_some, decide_eq_true_eq,
    if_neg (UInt32.not_lt.mpr unchanged)]

/-- A successful active rollback publishes the limit, resets the queue head,
saves the phases of all popped variables and preserves every retained field. -/
theorem active {l : SatLayout} {m out : Array UInt32} {to : UInt32} {fuel : Nat}
    (r : Ready l m to) (lower : to < level l m) (run : sat_backtrack l m to fuel = some ((),out)) :
    Backtracked l m out to := by
  have top := r.layout.stateNoWrap; unfold heapCountAt at top
  have lim := r.layout.limitStarts; have idx := r.limitIndex
  have limAddr := addAddr l.lim_at to (by have := l.starts_at.toNat_lt; omega)
  have lenAddr : (l.state_at+ST_TRAIL_LEN).toNat = SATEnqueue.countSlot l :=
    addAddr _ _ (by change l.state_at.toNat+3 < 2^32; omega)
  have qAddr : (l.state_at+ST_QHEAD).toNat = l.state_at.toNat+4 :=
    addAddr _ _ (by change l.state_at.toNat+4 < 2^32; omega)
  simp only [sat_backtrack, sat_state, sat_set, levelAddr r.layout.toHeapRegions, lenAddr, limAddr, qAddr,
    Option.pure_def, bind, Option.bind_some, decide_eq_true_eq, if_pos lower] at run
  cases h : sat_backtrack.loop1 l m (boundary l m to) (SATEnqueue.trailCount l m) fuel with
  | none => rw [h] at run; contradiction
  | some result =>
    obtain ⟨a,n⟩ := result
    obtain ⟨rfl, effect⟩ := rollback_loop r.layout _ fuel m a _ n r.stateFits r.limitInside r.trail r.heap r.heapRoom h
    rw [h] at run
    obtain rfl : ((a.setIfInBounds (SATEnqueue.countSlot l) (boundary l m to)).setIfInBounds
      (l.state_at.toNat+4) (boundary l m to)).setIfInBounds (l.state_at.toNat+5) to = out := by simpa using run
    have size := effect.size
    have bound := r.stateFits; unfold heapCountAt at bound
    let b := ((a.setIfInBounds (SATEnqueue.countSlot l) (boundary l m to)).setIfInBounds
      (l.state_at.toNat+4) (boundary l m to)).setIfInBounds (l.state_at.toNat+5) to
    change Backtracked l m b to
    have reads (q : Nat) : b.getD q 0 = if q = l.state_at.toNat+5 then to else if q = l.state_at.toNat+4
        then boundary l m to else if q = l.state_at.toNat+3 then boundary l m to else a.getD q 0 := by
      unfold b
      rw [readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega),
        readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega),
        readWrite _ _ _ _ (by change l.state_at.toNat+3 < a.size; omega)]; rfl
    have kept (v : Nat) (hv : v < l.vars.toNat) : fields l b v = fields l a v := by
      have ar := r.layout.assignReason; have rp := r.layout.reasonPhase; have ph := r.layout.phaseHeap
      have hp := r.layout.heapBeforePos; have pt := r.layout.posBeforeTrail; have ts := r.layout.trailBeforeState
      have ss := r.layout.signedState
      simp (disch := omega) only [fields, value, reads, if_neg]
    refine ⟨⟨by simp [b,size], ?_, fun v hv outside => (kept v hv).trans (effect.retained v hv outside),
      fun i lo hi => (kept _ (r.trail.boundedVar i hi)).trans (effect.popped i lo hi)⟩, ?_, ?_, ?_⟩
    · intro q stable
      have hi := stable.2.1
      simp (disch := omega) only [reads, if_neg, effect.stable q stable]
    · change b.getD (l.state_at.toNat+3) 0 = _
      simp (disch := omega) only [reads, if_neg, if_true]
    · change b.getD (l.state_at.toNat+4) 0 = _
      simp (disch := omega) only [reads, if_neg, if_true]
    · change b.getD (l.state_at.toNat+5) 0 = _
      simp only [reads, if_true]

private theorem loop_total (l : SatLayout) (m : Array UInt32) (target n : UInt32) (fuel : Nat)
    (enough : n.toNat-target.toNat + 19 ≤ fuel) :
    ∃ out finish, sat_backtrack.loop1 l m target n fuel = some (out,finish) := by
  induction fuel generalizing m n with
  | zero => omega
  | succ fuel ih =>
    rw [sat_backtrack.loop1]
    split
    next more =>
      have low := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true more)
      have pos : (1 : UInt32) ≤ n := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ n.toNat; omega)
      have pred := UInt32.toNat_sub_of_le n 1 pos
      simp only [UInt32.toNat_one] at pred
      simp only []
      obtain ⟨a,inserted⟩ := insert_total l _ _ fuel (by omega)
      rw [inserted]
      exact ih a (n-1) (by omega)
    next stopped => exact ⟨m,n,rfl⟩

/-- A sufficient fuel budget adds 19 to the number of suffix entries. Each
inner heap sift halves a UInt32 index and has its own remaining fuel. -/
theorem completes {l : SatLayout} {m : Array UInt32} {to : UInt32} (r : Ready l m to)
    (lower : to < level l m) (fuel : Nat)
    (enough : (SATEnqueue.trailCount l m).toNat - (boundary l m to).toNat + 19 ≤ fuel) :
    ∃ out, sat_backtrack l m to fuel = some ((),out) ∧ Backtracked l m out to := by
  obtain ⟨a,n,scan⟩ := loop_total l m (boundary l m to) (SATEnqueue.trailCount l m) fuel enough
  have top := r.layout.stateNoWrap; unfold heapCountAt at top
  have limits := r.layout.limitStarts; have idx := r.limitIndex
  have limAddr := addAddr l.lim_at to (by have := l.starts_at.toNat_lt; omega)
  have lenAddr : (l.state_at+ST_TRAIL_LEN).toNat = SATEnqueue.countSlot l :=
    addAddr _ _ (by change l.state_at.toNat+3 < 2^32; omega)
  have terminated : ∃ out, sat_backtrack l m to fuel = some ((),out) := by
    simp only [sat_backtrack, sat_state, sat_set, levelAddr r.layout.toHeapRegions, lenAddr, limAddr, Option.pure_def,
      bind, Option.bind_some, decide_eq_true_eq, if_pos lower]
    rw [scan]; exact ⟨_,rfl⟩
  obtain ⟨out,run⟩ := terminated
  exact ⟨out,run,active r lower run⟩

/-- The live trail is exactly the prefix selected by the original limit cell. -/
theorem trail_prefix {l : SatLayout} {m out : Array UInt32} {to : UInt32} (r : Ready l m to)
    (result : Backtracked l m out to) :
    SATEnqueue.trail l out = (SATEnqueue.trail l m).take (boundary l m to).toNat := by
  unfold SATEnqueue.trail
  rw [result.length, ← List.map_take, List.take_range, Nat.min_eq_left r.limitInside]
  apply List.map_congr_left
  intro i hi
  exact result.stable _ (stableEntry r.layout (Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_trans r.limitInside r.trail.fits)))

/-- Backtracking retains coverage of every Boolean assignment word. A former
witness in the suffix has a cleared assignment and cannot represent a live variable. -/
theorem trail_covers {l : SatLayout} {m out : Array UInt32} {to : UInt32} (r : Ready l m to)
    (result : Backtracked l m out to) (covered : TrailCovers l m) : TrailCovers l out := by
  intro v hv live
  have outside (i : Nat) (lo : (boundary l m to).toNat ≤ i) (hi : i < (SATEnqueue.trailCount l m).toNat) :
      (varOf (entry l m i)).toNat ≠ v := by
    intro eq
    have gone := congrArg VariableWords.assignment (result.popped i lo hi)
    change value l out _ = 0 at gone
    rw [eq] at gone
    rcases live with one | two <;> rw [gone] at * <;> contradiction
  have same := congrArg VariableWords.assignment (result.retained v hv outside)
  change value l out v = value l m v at same
  obtain ⟨i,hi,which,assigned⟩ := covered v hv (same ▸ live)
  have eq : (varOf (entry l m i)).toNat = v := (varNat _).trans which
  have kept : i < (boundary l m to).toNat := by
    by_cases lo : (boundary l m to).toNat ≤ i
    · exact False.elim (outside i lo hi eq)
    · omega
  refine ⟨i, result.length ▸ kept, ?_⟩
  have read := result.stable _ (stableEntry r.layout (Nat.lt_of_lt_of_le hi r.trail.fits))
  simpa only [read, same] using And.intro which assigned

/-- The reason, assignment word and phase of a retained trail variable survive. -/
theorem retained_variable {l : SatLayout} {m out : Array UInt32} {to : UInt32} (r : Ready l m to)
    (result : Backtracked l m out to) (i : Nat) (hi : i < (boundary l m to).toNat) :
    fields l out (varOf (entry l m i)).toNat = fields l m (varOf (entry l m i)).toNat := by
  have live := Nat.lt_of_lt_of_le hi r.limitInside
  apply result.retained _ (r.trail.boundedVar i live)
  intro j lo upper same
  have eq := r.trail.unique _ _ upper live (UInt32.toNat_inj.mp same)
  omega

/-- Every returning rollback preserves the signed cache. Retained variables keep
their fields; both cached polarities of each popped variable are zero. -/
theorem signed_lookup {l m out to fuel} (r : Ready l m to) (prior : SignedLookup.Coherent l m)
    (run : sat_backtrack l m to fuel=some ((),out)) : SignedLookup.Coherent l out := by
  by_cases lower : to < level l m
  · have done_ := active r lower run
    intro p valid
    let v := SATEnqueue.varIndex p
    have hv : v<l.vars.toNat := valid
    let atPolarity (s : VariableWords) := if p.toNat=2*v then s.negative else s.positive
    have slot (a : Array UInt32) : SignedLookup.read l a p = atPolarity (fields l a v) := by
      have geometry := r.layout.signedState
      have bound := l.state_at.toNat_lt
      rw [SignedLookup.read, SignedLookup.address valid (by omega)]
      have div : (varOf p).toNat=v := varNat p
      obtain ⟨neg,_⟩|⟨pos,_⟩ := signedPair p
      · rw [div] at neg; simp [atPolarity,neg,fields,SATEnqueue.signedSlot]
      · rw [div] at pos; simp [atPolarity,pos,fields,SATEnqueue.signedSlot,Nat.add_assoc]
    let interpretation (s : VariableWords) := atPolarity s = SignedLookup.encode s.assignment p
    have original : interpretation (fields l m v) := by
      change atPolarity (fields l m v)=_
      rw [←slot]; exact prior p valid
    rw [slot]
    change interpretation (fields l out v)
    by_cases dropped : ∃ i, (boundary l m to).toNat≤i ∧ i<(SATEnqueue.trailCount l m).toNat ∧
        (varOf (entry l m i)).toNat=v
    · obtain ⟨i,lo,hi,eq⟩ := dropped
      have h := done_.popped i lo hi
      rw [eq] at h; rw [h]; simp [interpretation,atPolarity,released,SignedLookup.encode]
    · rw [done_.retained _ hv (fun i lo hi eq => dropped ⟨i,lo,hi,eq⟩)]
      exact original
  · have same := inactive r.layout.toHeapRegions (UInt32.not_lt.mp lower) fuel
    rw [same] at run; exact (Prod.mk.inj (Option.some.inj run)).2 ▸ prior

/-- A reason clause has a valid descriptor and an in-bounds literal span. -/
def ClauseFits (l : SatLayout) (m : Array UInt32) (c : UInt32) : Prop :=
  c.toNat < l.clause_cap.toNat ∧
  (m.getD (l.starts_at.toNat+c.toNat) 0).toNat + (m.getD (l.lengths_at.toNat+c.toNat) 0).toNat ≤ l.store_cap.toNat

private theorem clause_frame {l : SatLayout} {m out : Array UInt32} {to c : UInt32}
    (r : Ready l m to) (result : Backtracked l m out to) (valid : ClauseFits l m c) :
    ClauseFits l out c ∧ clauseAt l out c = clauseAt l m c := by
  have ts := r.layout.trailLimit; have ls := r.layout.limitStarts; have sl := r.layout.startsLengths
  have le := r.layout.lengthsStore; have end_ := r.layout.storeState; have := r.layout.storeSigned
  obtain ⟨index, span⟩ := valid
  have start := result.stable (l.starts_at.toNat+c.toNat) (by unfold Stable; omega)
  have width := result.stable (l.lengths_at.toNat+c.toNat) (by unfold Stable; omega)
  refine ⟨⟨index, by rwa [start,width]⟩, ?_⟩
  simp only [clauseAt,start,width]
  congr 1
  unfold SATModel.rawClause
  apply List.map_congr_left
  intro k member
  have inside := List.mem_range.mp member
  apply result.stable
  unfold Stable
  omega

/-- For each propagated trail entry, the reason contains that literal, and
every other literal in the reason was falsified strictly earlier. Decisions
with the sentinel reason have no clause. -/
def ReasonsOrdered (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ i, i < (SATEnqueue.trailCount l m).toNat →
    let word := entry l m i
    let c := (fields l m (varOf word).toNat).reason
    c ≠ SAT_NONE → ClauseFits l m c ∧ SATModel.literal word ∈ clauseAt l m c ∧
      ∀ x ∈ clauseAt l m c, x ≠ SATModel.literal word →
        ∃ j, j < i ∧ SATModel.literal (entry l m j) = RupCheck.negate x

/-- Every chronological reason of the retained prefix still has the same
physical clause, the same consequent and the same earlier antecedent slots. -/
theorem reasons_ordered {l : SatLayout} {m out : Array UInt32} {to : UInt32} (r : Ready l m to)
    (result : Backtracked l m out to) (ordered : ReasonsOrdered l m) : ReasonsOrdered l out := by
  intro i hi
  rw [result.length] at hi
  have live := Nat.lt_of_lt_of_le hi r.limitInside
  have word (j : Nat) (hj : j < (SATEnqueue.trailCount l m).toNat) : entry l out j = entry l m j :=
    result.stable _ (stableEntry r.layout (Nat.lt_of_lt_of_le hj r.trail.fits))
  simp only [word i live, retained_variable r result i hi]
  intro why
  obtain ⟨valid, member, prior⟩ := ordered i live why
  obtain ⟨validOut, same⟩ := clause_frame r result valid
  rw [same]
  refine ⟨validOut, member, ?_⟩
  intro x hx differs
  obtain ⟨j, earlier, opposite⟩ := prior x hx differs
  exact ⟨j, earlier, by rw [word j (Nat.lt_trans earlier live), opposite]⟩

end Oak.SATPropagation.Backtrack
