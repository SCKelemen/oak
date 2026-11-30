import Oak.SATHeapDown
import Oak.SATHeapRebuildExtracted

/-! The descending parent loop of the rescaling branch of `sat_bump`. -/
namespace Oak.SATHeapRebuild

open SATHeap SATHeap.Four SATHeapDown

/-- All active edges with parent index at least `lo` have priority order. -/
def OrderedFrom (activity : Nat → Nat) (size lo : Nat) (s : State) : Prop :=
  ∀ p, lo ≤ p → Four.OrderedChildren activity size s p

private theorem below_le {root k} (h : Four.Below root k) : root ≤ k := by
  induction h with
  | root => omega
  | step _ edge ih => have := Four.child_gt edge; omega

private theorem below_trans {u v k} (a : Four.Below u v) (b : Four.Below v k) : Four.Below u k := by
  induction b with
  | root => exact a
  | step _ edge ih => exact .step ih edge

private theorem parent_inside {root p c} (inside : Four.Below root c) (edge : Four.Child p c) (ne : c ≠ root) :
    Four.Below root p := by
  cases inside with
  | root => contradiction
  | step pre child => exact Four.parent_unique edge child ▸ pre

/-- A sift updates only heap slots in its rooted subtree. -/
theorem sift_outside (before : Nat → Nat → Bool) (n root : Nat) (s : State) {j : Nat}
    (away : ¬ Four.Below root j) : (Four.swapDown before n root s).heap j = s.heap j := by
  rw [Four.swapDown]
  split
  next live =>
    generalize hc : Four.bestChild before n root s = c
    have edge : Four.Child root c := hc ▸ Four.best_is_child _ _ _ _
    have hcBelow : Four.Below root c := .step .root edge
    dsimp only
    split
    next win =>
      have smaller := Four.child_bounds before n root s live
      rw [hc] at smaller
      have same := sift_outside before n c (swap s root c) (fun h => away (below_trans hcBelow h))
      exact same.trans (swap_else _ (fun h => away (h ▸ Four.Below.root)) (fun h => away (h ▸ hcBelow)))
    next => rfl
  next => rfl
termination_by n-root
decreasing_by omega

theorem repair_next (a : Nat → Nat) (n root : Nat) (s : State) (tail : OrderedFrom a n (root+1) s) :
    OrderedFrom a n root (Four.swapDown (satBefore a) n root s) := by
  have repaired := Four.swapDown_repairs a n root s (fun c edge _ p below =>
    tail p (by have := Four.child_gt edge; have := below_le below; omega))
  intro p hp c edge lc
  by_cases inside : Four.Below root p
  · exact repaired p inside c edge lc
  · have pc := Four.child_gt edge
    have ne : root ≠ p := fun h => inside (h ▸ Four.Below.root)
    have childOut : ¬ Four.Below root c := fun h => inside (parent_inside h edge (by omega))
    rw [sift_outside _ _ _ _ inside,sift_outside _ _ _ _ childOut]
    exact tail p (by omega) c edge lc

private theorem leaves (a : Nat → Nat) (n : Nat) (s : State) : OrderedFrom a n (Four.limit n) s := by
  intro p hp c edge live
  unfold Four.limit at hp
  unfold Four.Child Four.first at edge
  omega

/-- The count state word lies after both writable spans and its address is
a valid UInt32 index. -/
structure CountSlot (l : Spans) (mem : Array UInt32) (state : UInt32) : Prop where
  afterPos : l.pos.toNat + l.vars.toNat ≤ state.toNat
  room : state.toNat + SATHeapRebuildExtracted.ST_HEAP_LEN.toNat < mem.size
  noWrap : state.toNat + SATHeapRebuildExtracted.ST_HEAP_LEN.toNat < 2^32

abbrev count (mem : Array UInt32) (state : UInt32) := mem.getD (state+SATHeapRebuildExtracted.ST_HEAP_LEN).toNat 0

/-- Only executable allocator contracts and the heap count/capacity bound
are needed for the two physical layouts used by the rebuild. -/
theorem allocated {vars clauses store record : UInt32} {fuel : Nat} {l : SATPropagation.SatLayout}
    (m : Array UInt32) (n : UInt32) (capacity : n.toNat ≤ l.vars.toNat)
    (ok : CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : SATPropagation.sat_layout vars clauses store record fuel = some l)
    (room : l.total.toNat ≤ m.size) :
    let spans : Spans := ⟨l.heap_at,l.heap_pos_at,l.activity_at,n,l.vars⟩
    Fits spans m.size ∧ CountSlot spans m l.state_at := by
  obtain ⟨regions,cell⟩ := SATPropagation.Backtrack.allocated m ok made room
  refine ⟨fitsAllocated m n capacity ok made room,⟨?_,cell,regions.stateNoWrap⟩⟩
  have a := regions.posBeforeTrail
  have b := regions.trailBeforeState
  change l.heap_pos_at.toNat+l.vars.toNat ≤ l.state_at.toNat
  omega

/-- Postcondition at a parent boundary. The priority words and the count word
are included in the physical frame outside the active heap and inverse map. -/
structure Result (l : Spans) (input out : Array UInt32) (lo : Nat) : Prop where
  size : out.size = input.size
  frame : ∀ q, Outside l q → out.getD q 0 = input.getD q 0
  valid : ∀ j, j < l.count.toNat → (view l out).heap j < l.vars.toNat
  positions : Positions l.count.toNat (view l out)
  order : OrderedFrom (scores l out) l.count.toNat lo (view l out)

private theorem count_frame {l m out s state} (fit : Fits l m.size) (slot : CountSlot l m state)
    (r : Represents l m out s) : count out state = count m state := by
  have addr := SATPropagation.Backtrack.addAddr state SATHeapRebuildExtracted.ST_HEAP_LEN slot.noWrap
  have a := fit.heapPos
  have b := slot.afterPos
  exact r.frame _ ⟨.inr (by rw [addr]; omega),.inr (by rw [addr]; omega)⟩

private theorem repair_arena {l m out} (fits : Fits l m.size) (k : UInt32) (fuel : Nat)
    (valid : ∀ j, j < l.count.toNat → (view l m).heap j < l.vars.toNat)
    (positions : Positions l.count.toNat (view l m)) (ordered : OrderedFrom (scores l m) l.count.toNat (k.toNat+1) (view l m))
    (run : SATHeapDownExtracted.sat_heap_down m l.heap l.pos l.activity l.count k fuel = some ((),out)) :
    Result l m out k.toNat := by
  have r := refines l m out k fuel fits valid run
  have pos := (repairs l m out k fuel fits valid positions (fun c edge _ p below =>
    ordered p (by have := Four.child_gt edge; have := below_le below; omega)) run).1
  have score (v : Nat) (hv : v < l.vars.toNat) : scores l out v = scores l m v := by
    have a := fits.activityHeap; have b := fits.heapPos
    exact congrArg UInt32.toNat (r.frame _ ⟨.inl (by omega),.inl (by omega)⟩)
  have validOut (j : Nat) (hj : j < l.count.toNat) : (view l out).heap j < l.vars.toNat := r.heap j hj ▸ r.valid j hj
  refine ⟨r.size,r.frame,validOut,pos,?_⟩
  intro p hp c edge hc
  have pLive := Nat.lt_trans (Four.child_gt edge) hc
  have actual := repair_next _ _ _ _ ordered p hp c edge hc
  have vh := validOut p pLive
  have vc := validOut c hc
  unfold Dominates satBefore
  rw [score _ vh,score _ vc,r.heap p pLive,r.heap c hc]
  exact actual

/-- Both roots were generated from the checked package. Their worker and its
two recursive loops interpret each fuel value identically. -/
private theorem same_worker : SATHeapRebuildExtracted.sat_heap_down = SATHeapDownExtracted.sat_heap_down := by
  have rank : SATHeapRebuildExtracted.sat_heap_rank = SATHeapDownExtracted.sat_heap_rank := rfl
  have scan : SATHeapRebuildExtracted.sat_heap_down.loop2 = SATHeapDownExtracted.sat_heap_down.loop2 := by
    funext m h a b score c j stop fuel
    induction fuel generalizing b score c j with
    | zero => rfl
    | succ fuel ih => simp only [SATHeapRebuildExtracted.sat_heap_down.loop2,SATHeapDownExtracted.sat_heap_down.loop2,rank,ih]
  have sift : SATHeapRebuildExtracted.sat_heap_down.loop1 = SATHeapDownExtracted.sat_heap_down.loop1 := by
    funext m h p a n score i done fuel
    induction fuel generalizing m i done with
    | zero => rfl
    | succ fuel ih => simp only [SATHeapRebuildExtracted.sat_heap_down.loop1,SATHeapDownExtracted.sat_heap_down.loop1,rank,scan,ih]
  funext m h p a n root fuel
  simp only [SATHeapRebuildExtracted.sat_heap_down,SATHeapDownExtracted.sat_heap_down,rank,sift]

/-- Rebuilds every remaining parent. The actual loop rereads ST_HEAP_LEN
on every iteration, and the frame of the preceding sift preserves that word. -/
theorem descend (l : Spans) (state : UInt32) (fuel : Nat) (mem : Array UInt32) (k : UInt32)
    (fits : Fits l mem.size) (slot : CountSlot l mem state) (read : count mem state = l.count)
    (valid : ∀ j, j < l.count.toNat → (view l mem).heap j < l.vars.toNat)
    (positions : Positions l.count.toNat (view l mem)) (ordered : OrderedFrom (scores l mem) l.count.toNat k.toNat (view l mem))
    (enough : k.toNat+21 ≤ fuel) :
    ∃ out, SATHeapRebuildExtracted.sat_bump.loop2 mem l.activity l.heap l.pos state k fuel = some (out,0) ∧ Result l mem out 0 := by
  induction fuel generalizing mem k with
  | zero => omega
  | succ fuel ih =>
    by_cases active : k > 0
    · have pos : 0 < k.toNat := UInt32.lt_iff_toNat_lt.mp active
      have pred : (k-1).toNat = k.toNat-1 := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr pos)
      have index : (k-1).toNat+1 = k.toNat := by omega
      obtain ⟨next,run,rep⟩ := correct l mem (k-1) fuel (by omega) fits valid
      have step := repair_arena fits (k-1) fuel valid positions (index ▸ ordered) run
      have slotNext : CountSlot l next state := ⟨slot.afterPos,rep.size ▸ slot.room,slot.noWrap⟩
      obtain ⟨out,executed,final⟩ := ih next (k-1) (rep.size ▸ fits) slotNext ((count_frame fits slot rep).trans read)
        step.valid step.positions step.order (by omega)
      refine ⟨out,?_,⟨final.size.trans rep.size, fun q h => (final.frame q h).trans (rep.frame q h),
        final.valid,final.positions,final.order⟩⟩
      rw [SATHeapRebuildExtracted.sat_bump.loop2]; simp only [active,decide_true,if_true,same_worker,
        show mem.getD (state+SATHeapRebuildExtracted.ST_HEAP_LEN).toNat 0 = _ from read,run,bind,Option.bind_some]
      exact executed
    · have zero : k = 0 := UInt32.toNat_inj.mp (by have h := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp active); exact Nat.le_zero.mp h)
      subst k
      exact ⟨mem,by simp [SATHeapRebuildExtracted.sat_bump.loop2],⟨rfl,by intros; rfl,valid,positions,ordered⟩⟩

/-- The rescaling branch starts immediately past the last parent. Thus its
complete descending sweep requires no prior ordering under the new priorities. -/
theorem rebuild (l : Spans) (state : UInt32) (m : Array UInt32) (fuel : Nat)
    (fits : Fits l m.size) (slot : CountSlot l m state) (read : count m state = l.count)
    (valid : ∀ j, j < l.count.toNat → (view l m).heap j < l.vars.toNat)
    (positions : Positions l.count.toNat (view l m)) (enough : Four.limit l.count.toNat+21 ≤ fuel) :
    ∃ out, SATHeapRebuildExtracted.sat_bump.loop2 m l.activity l.heap l.pos state ((count m state+2)/4) fuel = some (out,0) ∧
      Result l m out 0 := by
  have guard := Four.guard_word l.count (by have := fits.childArithmetic; omega)
  rw [read]
  exact descend l state fuel m _ fits slot read valid positions (guard ▸ leaves _ _ _) (guard ▸ enough)

theorem Result.heapOrdered {l m out} (r : Result l m out 0) :
    HeapOrdered (scores l out) 4 l.count.toNat (view l out) := by
  intro k positive live
  exact r.order ((k-1)/4) (Nat.zero_le _) k (by unfold Four.Child Four.first; omega) live

private theorem scale {l : Spans} (m : Array UInt32) (i : UInt32) (fuel : Nat) (fits : Fits l m.size)
    (inside : i.toNat ≤ l.vars.toNat) (enough : l.vars.toNat-i.toNat < fuel) :
    ∃ out, SATHeapRebuildExtracted.sat_bump.loop1 m l.activity l.vars i fuel = some (out,l.vars) ∧
      out.size = m.size ∧ ∀ q, out.getD q 0 = if l.activity.toNat+i.toNat ≤ q ∧ q < l.activity.toNat+l.vars.toNat
        then m.getD q 0 >>> 16 else m.getD q 0 := by
  induction fuel generalizing m i with
  | zero => omega
  | succ fuel ih =>
    rw [SATHeapRebuildExtracted.sat_bump.loop1]
    by_cases more : i < l.vars
    · have lt := UInt32.lt_iff_toNat_lt.mp more
      have inc := position_word i (by have := l.vars.toNat_lt; omega)
      have addr := SATPropagation.Backtrack.addAddr l.activity i (by have := fits.activityHeap; have := l.heap.toNat_lt; omega)
      let q := l.activity.toNat+i.toNat
      let after := m.setIfInBounds q ((m.getD q 0) >>> 16)
      have size : after.size = m.size := by simp [after]
      have upper : q < m.size := by have := fits.activityHeap; have := fits.heapPos; have := fits.inMemory; dsimp [q]; omega
      obtain ⟨out,ran,sizeOut,words⟩ := ih after (i+1) (size ▸ fits) (by omega) (by omega)
      refine ⟨out,?_,sizeOut.trans size,?_⟩
      · simpa only [more,decide_true,if_true,addr] using ran
      · intro k
        rw [words,SATPropagation.Backtrack.readWrite m q k _ upper]
        dsimp only [q] at *
        rw [inc]
        by_cases here : k = l.activity.toNat+i.toNat
        · subst k
          simp (disch := omega) only [if_pos,if_neg,if_true]
        · simp only [if_neg here]
          have iff_ : l.activity.toNat+(i.toNat+1) ≤ k ↔ l.activity.toNat+i.toNat ≤ k := by omega
          simp only [iff_]
    · have eq : i = l.vars := UInt32.toNat_inj.mp (by have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp more); omega)
      subst i
      exact ⟨m,by simp, rfl, fun _ => (if_neg (by omega)).symm⟩

private abbrev incAt (state : UInt32) := (state+SATHeapRebuildExtracted.ST_ACTIVITY_INC).toNat
private abbrev bumped (l : Spans) (m : Array UInt32) (state v : UInt32) :=
  m.getD (l.activity+v).toNat 0 + m.getD (incAt state) 0

/-- When the actual bump chooses rescaling, the first loop shifts the
activities and the descending loop restores priority order under the new
scores. The input heap may start in any order. Both loops use the same fuel
argument. The returned inverse map is exact. -/
theorem rescale (l : Spans) (state v : UInt32) (m : Array UInt32) (fuel : Nat)
    (fits : Fits l m.size) (slot : CountSlot l m state) (read : count m state = l.count)
    (varOK : v.toNat < l.vars.toNat) (branch : bumped l m state v > 1073741824)
    (valid : ∀ j, j < l.count.toNat → (view l m).heap j < l.vars.toNat)
    (positions : Positions l.count.toNat (view l m))
    (scalingFuel : l.vars.toNat < fuel) (rebuildFuel : Four.limit l.count.toNat+21 ≤ fuel) :
    ∃ out, SATHeapRebuildExtracted.sat_bump m l.activity l.heap l.pos state l.vars v fuel = some ((),out) ∧
      out.size = m.size ∧ count out state = l.count ∧
      Positions l.count.toNat (view l out) ∧ HeapOrdered (scores l out) 4 l.count.toNat (view l out) ∧
      ∀ w : UInt32, w.toNat < l.vars.toNat → out.getD (l.activity.toNat+w.toNat) 0 =
        (if w = v then bumped l m state v else m.getD (l.activity.toNat+w.toNat) 0) >>> 16 := by
  have ah := fits.activityHeap
  have hp := fits.heapPos
  have ps := slot.afterPos
  have limit := slot.noWrap
  change state.toNat+34 < 2^32 at limit
  have inMem := fits.inMemory
  have av := SATPropagation.Backtrack.addAddr l.activity v (by omega)
  have inc : incAt state = state.toNat+9 := SATPropagation.Backtrack.addAddr _ _ (by change state.toNat+9 < 2^32; omega)
  have heapLen : (state+SATHeapRebuildExtracted.ST_HEAP_LEN).toNat = state.toNat+34 :=
    SATPropagation.Backtrack.addAddr _ _ limit
  let bumpedMem := m.setIfInBounds (l.activity+v).toNat (bumped l m state v)
  have sz : bumpedMem.size = m.size := by simp [bumpedMem]
  obtain ⟨scaled,walked,scaledSize,words⟩ := scale bumpedMem 0 fuel (sz ▸ fits) (by simp) (by simpa using scalingFuel)
  let nextInc := m.getD (incAt state) 0 >>> 16
  let start := scaled.setIfInBounds (incAt state) (if nextInc == 0 then 1 else nextInc)
  have size : start.size = m.size := by simp [start,scaledSize,sz]
  have keep (q : Nat) (outside : l.heap.toNat ≤ q) (different : state.toNat+9 ≠ q) :
      start.getD q 0 = m.getD q 0 := by
    have incDiff : incAt state ≠ q := inc ▸ different
    simp only [start,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne incDiff]
    rw [← Array.getD_eq_getD_getElem?, ← Array.getD_eq_getD_getElem?,words,if_neg (by omega)]
    have off : (l.activity+v).toNat ≠ q := by rw [av]; omega
    simp only [bumpedMem,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne off]
  have same : view l start = view l m := by
    apply State.ext
    · funext k; simp only [view]; split
      next h => rw [keep _ (by omega) (by omega)]
      next => rfl
    · funext k; simp only [view]; split
      next h => rw [keep _ (by omega) (by omega)]
      next => rfl
  have countStart : count start state = l.count :=
    (keep _ (by rw [heapLen]; omega) (by rw [heapLen]; omega)).trans read
  obtain ⟨out,ran,result⟩ := rebuild l state start fuel (size ▸ fits) ⟨slot.afterPos,size ▸ slot.room,slot.noWrap⟩
    countStart (same ▸ valid) (same ▸ positions) rebuildFuel
  have countOut : count out state = l.count :=
    (result.frame _ ⟨.inr (by rw [heapLen]; omega),.inr (by rw [heapLen]; omega)⟩).trans countStart
  refine ⟨out,?_,result.size.trans size,countOut,result.positions,result.heapOrdered,?_⟩
  · simp only [SATHeapRebuildExtracted.sat_bump,show m.getD (l.activity+v).toNat 0 + m.getD (incAt state) 0 > 1073741824 from branch,
      decide_true,if_true,show m.setIfInBounds (l.activity+v).toNat _ = bumpedMem from rfl,walked,bind,Option.bind_some]
    change ((SATHeapRebuildExtracted.sat_bump.loop2 start l.activity l.heap l.pos state ((count start state+2)/4) fuel).bind _).bind _ = _
    rw [ran]; rfl
  · intro w live
    let q := l.activity.toNat+w.toNat
    have low : q < l.heap.toNat := by dsimp [q]; omega
    have incDiff : incAt state ≠ q := by rw [inc]; omega
    change out.getD q 0 = _
    rw [result.frame _ ⟨.inl low,.inl (by omega)⟩]
    have sameRead : start.getD q 0 = scaled.getD q 0 := by
      simp only [start,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne incDiff]
    rw [sameRead,words,if_pos (by dsimp [q]; change l.activity.toNat+0 ≤ _ ∧ _; omega)]
    rw [show bumpedMem.getD q 0 = _ from SATPropagation.Backtrack.readWrite _ _ _ _ (by rw [av]; omega),av]
    have iff_ : q = l.activity.toNat+v.toNat ↔ w=v := by simp [q,UInt32.toNat_inj]
    simp only [iff_,q]

end Oak.SATHeapRebuild
