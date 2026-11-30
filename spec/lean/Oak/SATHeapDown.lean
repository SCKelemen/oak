import Oak.SATHeapDownExtracted
import Oak.SATBacktrackLayout
import Oak.SATFourHeap

/-! Refinement of the extracted downward sift on the SAT arena. The layout
orders the activity, active heap and inverse position ranges as in sat_layout. -/

namespace Oak.SATHeapDown

open Oak.SATHeap Oak.SATHeapDownExtracted
open Oak.SATPropagation.Backtrack (addAddr readAway readWrite)

/-- The production routine receives the three arena offsets separately. -/
structure Spans where
  heap : UInt32
  pos : UInt32
  activity : UInt32
  count : UInt32
  vars : UInt32

/-- Gaps between spans and additional arena storage are allowed. -/
structure Fits (l : Spans) (size : Nat) : Prop where
  activityHeap : l.activity.toNat + l.vars.toNat ≤ l.heap.toNat
  heapPos : l.heap.toNat + l.count.toNat ≤ l.pos.toNat
  inMemory : l.pos.toNat + l.vars.toNat ≤ size
  noWrap : l.pos.toNat + l.vars.toNat ≤ 2^32
  childArithmetic : l.count.toNat+3 < 2^32

/-- The actual layout constructor and allocation check establish the required
span separation whenever the active count fits the heap's capacity. -/
theorem fitsAllocated {vars clauses store record : UInt32} {fuel : Nat} {l : Oak.SATPropagation.SatLayout}
    (m : Array UInt32) (n : UInt32) (count : n.toNat ≤ l.vars.toNat)
    (ok : Oak.CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : Oak.SATPropagation.sat_layout vars clauses store record fuel = some l)
    (size : l.total.toNat ≤ m.size) :
    Fits ⟨l.heap_at, l.heap_pos_at, l.activity_at, n, l.vars⟩ m.size := by
  obtain ⟨layout,physical⟩ := Oak.SATPropagation.Backtrack.allocated m ok made size
  have heapPos := layout.heapBeforePos
  have posTrail := layout.posBeforeTrail
  have trailState := layout.trailBeforeState
  have upper := layout.stateNoWrap
  unfold Oak.SATPropagation.Backtrack.heapCountAt at physical upper
  constructor
  · have budget := (Oak.SolverAllocation.sat_admitted vars clauses store record fuel).mp ok
    simp only [Oak.SATPropagation.sat_layout, Option.pure_def, Option.some.injEq] at made
    subst l
    unfold Oak.SolverAllocation.satWords at budget
    simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt]
    omega
  · exact Nat.le_trans (Nat.add_le_add_left count _) heapPos
  · change l.heap_pos_at.toNat+l.vars.toNat ≤ m.size; omega
  · change l.heap_pos_at.toNat+l.vars.toNat ≤ 2^32; omega
  · have budget := (Oak.SolverAllocation.sat_admitted vars clauses store record fuel).mp ok
    unfold Oak.SolverAllocation.satWords at budget
    simp only [Oak.SATPropagation.sat_layout,Option.pure_def,Option.some.injEq] at made
    subst l; change n.toNat ≤ vars.toNat at count; change n.toNat+3 < 2^32; omega

/-- Zero extension makes the heap and inverse map total without exposing adjacent arena words. -/
def view (l : Spans) (m : Array UInt32) : State :=
  ⟨fun i => if i < l.count.toNat then (m.getD (l.heap.toNat+i) 0).toNat else 0,
   fun v => if v < l.vars.toNat then (m.getD (l.pos.toNat+v) 0).toNat else 0⟩

def scores (l : Spans) (m : Array UInt32) (v : Nat) :=
  (m.getD (l.activity.toNat+v) 0).toNat

def Outside (l : Spans) (q : Nat) : Prop :=
  (q < l.heap.toNat ∨ l.heap.toNat + l.count.toNat ≤ q) ∧
  (q < l.pos.toNat ∨ l.pos.toNat + l.vars.toNat ≤ q)

/-- The physical active heap and every inverse slot agree with the abstract
state. Every word outside those two ranges retains its initial value. -/
structure Represents (l : Spans) (initial m : Array UInt32) (s : State) : Prop where
  size : m.size = initial.size
  heap : ∀ j, j < l.count.toNat → (view l m).heap j = s.heap j
  valid : ∀ j, j < l.count.toNat → s.heap j < l.vars.toNat
  pos : ∀ v, v < l.vars.toNat → (view l m).pos v = s.pos v
  frame : ∀ q, Outside l q → m.getD q 0 = initial.getD q 0

private abbrev getHeap (l : Spans) (m : Array UInt32) (i : UInt32) := m.getD (l.heap+i).toNat 0
private abbrev getScore (l : Spans) (m : Array UInt32) (v : UInt32) := m.getD (l.activity+v).toNat 0
private abbrev rank (l : Spans) (m : Array UInt32) (v : UInt32) := packedRank (getScore l m v) v

private def place (l : Spans) (m : Array UInt32) (i v : UInt32) :=
  (m.setIfInBounds (l.heap+i).toNat v).setIfInBounds (l.pos+v).toNat (i+1)

private theorem Represents.afterPlace {l : Spans} {a m : Array UInt32} {s : State} (r : Represents l a m s)
    (fits : Fits l a.size) {i v : UInt32} (hi : i.toNat < l.count.toNat) (hv : v.toNat < l.vars.toNat) :
    Represents l a (place l m i v) (fill s i.toNat v.toNat) := by
  obtain ⟨ah,hp,mem,cap⟩ := fits
  have sz := r.size
  have h := addAddr l.heap i (by omega)
  have p := addAddr l.pos v (by omega)
  have index := position_word i (by have := l.count.toNat_lt; omega)
  refine ⟨by simp [place,sz], ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [view, if_pos hj]
    change ((place l m i v).getD (l.heap.toNat+j) 0).toNat = (if j = i.toNat then _ else _)
    rw [place, h, p, readAway _ (by omega), readWrite _ _ _ _ (by omega)]
    by_cases same : j = i.toNat
    · simp [same]
    · simpa [view, hj, same, show l.heap.toNat+j ≠ l.heap.toNat+i.toNat by omega] using r.heap j hj
  · intro j hj
    change (if j = i.toNat then v.toNat else s.heap j) < _
    split <;> first | exact hv | exact r.valid j hj
  · intro x hx
    simp only [view, if_pos hx]
    change ((place l m i v).getD (l.pos.toNat+x) 0).toNat = (if x = v.toNat then _ else _)
    rw [place, h, p, readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega)]
    by_cases same : x = v.toNat
    · simp [same,index]
    · rw [if_neg (by omega), readAway _ (by omega), if_neg same]
      simpa only [view, if_pos hx] using r.pos x hx
  · intro q outside
    obtain ⟨hOut,pOut⟩ := outside
    rw [place,h,p,readAway _ (by omega),readAway _ (by omega)]
    exact r.frame q ⟨hOut,pOut⟩

private theorem Represents.readHeap {l : Spans} {a m : Array UInt32} {s : State}
    (r : Represents l a m s) (fits : Fits l a.size) (j : UInt32) (hj : j.toNat < l.count.toNat) :
    (getHeap l m j).toNat = s.heap j.toNat := by
  have off := addAddr l.heap j (by have := fits.heapPos; have := l.pos.toNat_lt; omega)
  simpa only [getHeap,off,view,if_pos hj] using r.heap j.toNat hj

private theorem Represents.score {l : Spans} {a m : Array UInt32} {s : State}
    (r : Represents l a m s) (fits : Fits l a.size) (v : UInt32) (hv : v.toNat < l.vars.toNat) :
    scores l a v.toNat = (getScore l m v).toNat := by
  have ah := fits.activityHeap
  have hp := fits.heapPos
  have off := addAddr l.activity v (by have := l.heap.toNat_lt; omega)
  simp only [scores,getScore,off,r.frame _ (show Outside l (l.activity.toNat+v.toNat) from
    ⟨Or.inl (by omega),Or.inl (by omega)⟩)]

private abbrev firstWord (i : UInt32) := i*4+1
private abbrev rankAt (l : Spans) (m : Array UInt32) (i : UInt32) := rank l m (getHeap l m i)
private def byRank (l : Spans) (m : Array UInt32) (j k : Nat) :=
  decide (rankAt l m (UInt32.ofNat j) > rankAt l m (UInt32.ofNat k))
private def indices : State := ⟨id,fun _ => 0⟩
private def winner (l : Spans) (m : Array UInt32) (i : UInt32) :=
  Four.bestChild (byRank l m) l.count.toNat i.toNat indices
private def choose (l : Spans) (m : Array UInt32) (i : UInt32) := UInt32.ofNat (winner l m i)

private theorem choose_word {l : Spans} {m : Array UInt32} {i : UInt32} (live : i.toNat < Four.limit l.count.toNat) :
    (choose l m i).toNat = winner l m i := by
  have bound := (Four.child_bounds (byRank l m) _ _ indices live).2
  exact Nat.mod_eq_of_lt (by have := l.count.toNat_lt; change winner l m i < _ at bound; omega)

private theorem selected {l : Spans} {a m : Array UInt32} {s : State}
    (r : Represents l a m s) (fits : Fits l a.size) (i : UInt32) (live : i.toNat < Four.limit l.count.toNat) :
    i.toNat < (choose l m i).toNat ∧ (choose l m i).toNat < l.count.toNat ∧
    (choose l m i).toNat = Four.bestChild (satBefore (scores l a)) l.count.toNat i.toNat s := by
  rw [choose_word live]
  have bounds := Four.child_bounds (byRank l m) _ _ indices live
  refine ⟨bounds.1,bounds.2,?_⟩
  apply Four.bestChild_congr live
  intro j k hj hk
  have jword : (UInt32.ofNat j).toNat = j := Nat.mod_eq_of_lt (by have := l.count.toNat_lt; omega)
  have kword : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by have := l.count.toNat_lt; omega)
  have jr := r.readHeap fits (UInt32.ofNat j) (by rwa [jword])
  have kr := r.readHeap fits (UInt32.ofNat k) (by rwa [kword])
  rw [jword] at jr; rw [kword] at kr
  have cmp := packedRank_satBefore (scores l a) _ _ _ _ (r.score fits _ (jr ▸ r.valid j hj)) (r.score fits _ (kr ▸ r.valid k hk))
  exact cmp.trans (by rw [jr,kr])

private theorem rank_extracted (s v : UInt32) (fuel : Nat) :
    sat_heap_rank s v fuel = some (packedRank s v) := rfl

private def cost (l : Spans) (i : UInt32) := 1 + min 3 (l.count.toNat-(Four.first i.toNat+1))
private theorem cost_le (l : Spans) (i : UInt32) : cost l i ≤ 4 := by unfold cost; omega

/-- The exact extracted sibling loop, including its partial last group and its
fuel failure. A complete iteration returns the variable, packed rank and slot
of the first maximal live child. -/
private theorem scan_exact (l : Spans) (m : Array UInt32) (stop : UInt32) (fuel : Nat)
    (best j : UInt32) (bound : j.toNat ≤ stop.toNat) :
    sat_heap_down.loop2 m l.heap l.activity (getHeap l m best) (rankAt l m best) best j stop fuel =
    if stop.toNat-j.toNat < fuel then
      let c := UInt32.ofNat (Four.scan (byRank l m) indices best.toNat j.toNat (stop.toNat-j.toNat))
      some (getHeap l m c,rankAt l m c,c,stop)
    else none := by
  induction fuel generalizing best j with
  | zero => simp [sat_heap_down.loop2]
  | succ fuel ih =>
    rw [sat_heap_down.loop2]
    by_cases more : j < stop
    · have lt := UInt32.lt_iff_toNat_lt.mp more
      have next : (j+1).toNat = j.toNat+1 := position_word _ (by have := stop.toNat_lt; omega)
      have diff : stop.toNat-j.toNat = stop.toNat-(j+1).toNat + 1 := by omega
      have within : (j+1).toNat ≤ stop.toNat := by omega
      rw [diff,Four.scan]
      simp only [more,decide_true,if_true,rank_extracted,Option.pure_def,bind,Option.bind_some,
        indices,id_eq,byRank,UInt32.ofNat_toNat,decide_eq_true_eq]
      by_cases win : rankAt l m j > rankAt l m best
      · simp only [rankAt,rank,getScore,getHeap] at win
        simp only [rankAt,rank,getScore,getHeap,win,if_true,Option.bind_some]
        rw [ih j (j+1) within,next]
        simp only [Nat.add_lt_add_iff_right]; rfl
      · simp only [rankAt,rank,getScore,getHeap] at win
        simp only [rankAt,rank,getScore,getHeap,win,if_false,Option.bind_some]
        rw [ih best (j+1) within,next]
        simp only [Nat.add_lt_add_iff_right]; rfl
    · have eq : j = stop := UInt32.toNat_inj.mp (by have le := UInt32.not_lt.mp more; have := UInt32.le_iff_toNat_le.mp le; omega)
      subst j; simp [UInt32.ofNat_toNat,Four.scan]

private theorem loop_step (l : Spans) (m : Array UInt32) (saved : UInt64) (i : UInt32) (fuel : Nat)
    (safe : l.count.toNat+3 < 2^32) (live : i < (l.count+2)/4) :
    sat_heap_down.loop1 m l.heap l.pos l.activity l.count saved i false (fuel+1) =
      if cost l i ≤ fuel then
        let c := choose l m i
        let best := getHeap l m c
        if rank l m best > saved then
          sat_heap_down.loop1 (place l m i best) l.heap l.pos l.activity l.count saved c false fuel
        else sat_heap_down.loop1 m l.heap l.pos l.activity l.count saved i true fuel
      else none := by
  have internal : i.toNat < Four.limit l.count.toNat := by
    simpa only [← Four.guard_word l.count (by omega)] using UInt32.lt_iff_toNat_lt.mp live
  obtain ⟨firstVal,lastBound⟩ := Four.first_word i l.count safe internal
  let first := firstWord i
  let stop := if first+4 < l.count then first+4 else l.count
  have start : first.toNat = Four.first i.toNat := firstVal
  have begin : (first+1).toNat = Four.first i.toNat+1 := by rw [position_word _ (by omega),start]
  have end_ : (first+4).toNat = Four.first i.toNat+4 := by rw [addAddr _ _ (by change first.toNat+4 < 2^32; omega),start]; rfl
  have endVal : stop.toNat = min (Four.first i.toNat+4) l.count.toNat := by
    unfold stop; split
    next has => rw [end_,Nat.min_eq_left]; exact Nat.le_of_lt (end_ ▸ UInt32.lt_iff_toNat_lt.mp has)
    next absent => rw [Nat.min_eq_right]; exact end_ ▸ UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp absent)
  have fbound : Four.first i.toNat < l.count.toNat := by unfold Four.first Four.limit at *; omega
  have between : (first+1).toNat ≤ stop.toNat := by omega
  have len : stop.toNat-(first+1).toNat = min 3 (l.count.toNat-(Four.first i.toNat+1)) := by omega
  have returned := scan_exact l m stop fuel first (first+1) between
  rw [len,start,begin] at returned
  rw [sat_heap_down.loop1]
  simp only [live,decide_true,Bool.not_false,Bool.and_self,if_true,rank_extracted,bind,Option.bind_some,decide_eq_true_eq]
  change ((sat_heap_down.loop2 m l.heap l.activity (getHeap l m first) (rankAt l m first) first (first+1) stop fuel).bind _) = _
  rw [returned]
  have admitted : (min 3 (l.count.toNat-(Four.first i.toNat+1)) < fuel) ↔ cost l i ≤ fuel := by unfold cost; omega
  by_cases yes : cost l i ≤ fuel
  · rw [if_pos yes,if_pos (admitted.mpr yes)]
    change (some (getHeap l m (choose l m i),rankAt l m (choose l m i),choose l m i,stop)).bind _ = _
    simp only [Option.bind_some]
    let c := choose l m i
    let best := getHeap l m c
    change (if rankAt l m c > saved then some (place l m i best,c,false) else some (m,i,true)).bind _ =
      (if rankAt l m c > saved then _ else _)
    split <;> rfl
  · rw [if_neg yes,if_neg (fun h => yes (admitted.mp h))]; rfl

private def finish (l : Spans) (root i held : UInt32) (m : Array UInt32) :=
  if i = root then m else place l m i held

private def stopped (root i held : Nat) (s : State) :=
  if i = root then s else fill s i held

-- The first iteration can exit without writing; subsequent holes must be filled.
private def expected (before : Nat → Nat → Bool) (n root i held : Nat) (s : State) :=
  Four.swapDown before n i (stopped root i held s)

private theorem expected_step (before : Nat → Nat → Bool) (strict : ∀ v, before v v = false)
    (n root i held : Nat) (s : State) (desc : root ≤ i) (initial : i = root → s.heap i = held) :
    expected before n root i held s =
      if i < Four.limit n then
        let c := Four.bestChild before n i s
        if before (s.heap c) held then expected before n root c held (slide s i c)
        else stopped root i held s
      else stopped root i held s := by
  unfold expected
  rw [Four.swapDown]
  by_cases live : i < Four.limit n
  · have bounds := Four.child_bounds before n i s live
    have sel : Four.bestChild before n i (stopped root i held s) = Four.bestChild before n i s := by
      unfold stopped; split; next => rfl
      next => exact Four.bestChild_fill _ _ _ _ _
    have atC : (stopped root i held s).heap (Four.bestChild before n i s) = s.heap (Four.bestChild before n i s) := by
      unfold stopped; split; next => rfl
      next => exact fill_heap_ne _ _ _ _ (by omega)
    have atI : (stopped root i held s).heap i = held := by
      unfold stopped; split
      next e => exact initial e
      next => exact fill_heap_eq _ _ _
    simp only [live,dif_pos,if_true,sel,atC,atI]
    split
    next win =>
      congr 1
      unfold stopped
      split
      next first =>
        have later : Four.bestChild before n i s ≠ root := by omega
        rw [if_neg later,← initial first]
        exact swap_first _ _ _ (winning_distinct strict (by rwa [initial first])).symm
      next later =>
        have end_ : Four.bestChild before n i s ≠ root := by omega
        rw [if_neg end_]
        exact swap_hole _ _ _ _ (by omega) (winning_distinct strict win).symm
    next => rfl
  · rw [dif_neg live,if_neg live]

private theorem finish_rep {l : Spans} {a m : Array UInt32} {s : State} (r : Represents l a m s)
    (fits : Fits l a.size) (root i held : UInt32) (hi : i.toNat < l.count.toNat)
    (valid : held.toNat < l.vars.toNat) :
    Represents l a (finish l root i held m) (stopped root.toNat i.toNat held.toNat s) := by
  by_cases same : i = root
  · subst i; simpa [finish,stopped] using r
  · have ne : i.toNat ≠ root.toNat := fun h => same (UInt32.toNat_inj.mp h)
    simpa only [finish,stopped,same,ne,if_false] using r.afterPlace fits hi valid

private theorem loop_done {l : Spans} {m out : Array UInt32} {i j : UInt32} {rank : UInt64}
    {stop : Bool} {fuel : Nat}
    (run : sat_heap_down.loop1 m l.heap l.pos l.activity l.count rank i true fuel = some (out,j,stop)) :
    out = m ∧ j = i := by
  cases fuel with
  | zero => contradiction
  | succ _ =>
    obtain ⟨rfl,rfl,_⟩ : m = out ∧ i = j ∧ true = stop := by simpa [sat_heap_down.loop1] using run
    exact ⟨rfl,rfl⟩

private theorem loop_refines {l : Spans} {a : Array UInt32} (fits : Fits l a.size)
    (root held saved : UInt32) (valid : held.toNat < l.vars.toNat)
    (heldScore : scores l a held.toNat = saved.toNat) (fuel : Nat)
    (m : Array UInt32) (s : State) (r : Represents l a m s) (i : UInt32)
    (hi : i.toNat < l.count.toNat) (desc : root.toNat ≤ i.toNat)
    (initial : i.toNat = root.toNat → s.heap i.toNat = held.toNat)
    {out : Array UInt32} {j : UInt32} {stop : Bool}
    (run : sat_heap_down.loop1 m l.heap l.pos l.activity l.count (packedRank saved held) i false fuel =
      some (out,j,stop)) :
    Represents l a (finish l root j held out) (expected (satBefore (scores l a)) l.count.toNat
      root.toNat i.toNat held.toNat s) := by
  induction fuel generalizing m s i with
  | zero => contradiction
  | succ fuel ih =>
    rw [expected_step _ (fun _ => by simp [satBefore]) _ _ _ _ _ desc initial]
    by_cases live : i < (l.count+2)/4
    · have internal : i.toNat < Four.limit l.count.toNat := by simpa only [← Four.guard_word l.count (by have := fits.childArithmetic; omega)] using UInt32.lt_iff_toNat_lt.mp live
      rw [if_pos internal]
      let c := choose l m i
      let v := getHeap l m c
      obtain ⟨incr,inside,chosen⟩ := selected r fits i internal
      have hv : v.toNat = s.heap c.toNat := r.readHeap fits c inside
      have vb : v.toNat < l.vars.toNat := hv ▸ r.valid _ inside
      have cmp := packedRank_satBefore (scores l a) (getScore l m v) v saved held (r.score fits v vb) heldScore
      change decide (rank l m v > packedRank saved held) = _ at cmp
      rw [hv] at cmp
      rw [← chosen]
      change Represents _ _ _ (if satBefore (scores l a) (s.heap c.toNat) held.toNat then _ else _)
      simp only [← cmp, decide_eq_true_eq]
      rw [loop_step l m _ i fuel fits.childArithmetic live] at run
      have allowed : cost l i ≤ fuel := by
        by_cases h : cost l i ≤ fuel
        · exact h
        · rw [if_neg h] at run; contradiction
      rw [if_pos allowed] at run
      change (if rank l m v > packedRank saved held then _ else _) = _ at run
      split at run
      next win =>
        rw [if_pos win]
        have advance : c.toNat ≠ root.toNat := by change (choose l m i).toNat ≠ _; omega
        have slideEq : fill s i.toNat v.toNat = slide s i.toNat c.toNat := by rw [hv]; rfl
        have next := r.afterPlace fits hi vb
        rw [slideEq] at next
        have tail := ih (place l m i v) _ next c inside (by change root.toNat ≤ (choose l m i).toNat; omega)
          (fun h => False.elim (advance h)) run
        exact tail
      next lose =>
        rw [if_neg lose]
        obtain ⟨rfl,rfl⟩ := loop_done run
        exact finish_rep r fits root _ held hi valid
    · have leaf : ¬ i.toNat < Four.limit l.count.toNat := by simpa only [← Four.guard_word l.count (by have := fits.childArithmetic; omega), ← UInt32.lt_iff_toNat_lt] using live
      rw [if_neg leaf]
      obtain ⟨rfl,rfl,_⟩ : m = out ∧ i = j ∧ false = stop := by
        simpa only [sat_heap_down.loop1,live,decide_false,Bool.false_and,Bool.false_eq_true,if_false,
          Option.pure_def,Option.some.injEq,Prod.mk.injEq] using run
      exact finish_rep r fits root _ held hi valid

/-- On a separated, in-bounds arena, every successful extracted call
implements the four-child sift on the active heap and inverse positions.
The reference swaps each winning child with its parent. The initial
inverse map and heap order may be arbitrary. -/
theorem refines (l : Spans) (a out : Array UInt32) (root : UInt32) (fuel : Nat)
    (fits : Fits l a.size)
    (valid : ∀ j, j < l.count.toNat → (view l a).heap j < l.vars.toNat)
    (run : sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out)) :
    Represents l a out (Four.swapDown (satBefore (scores l a)) l.count.toNat root.toNat (view l a)) := by
  have start : Represents l a a (view l a) := ⟨rfl, fun _ _ => rfl, valid, fun _ _ => rfl, fun _ _ => rfl⟩
  by_cases live : root < (l.count+2)/4
  · have internal : root.toNat < Four.limit l.count.toNat := by simpa only [← Four.guard_word l.count (by have := fits.childArithmetic; omega)] using UInt32.lt_iff_toNat_lt.mp live
    have inside : root.toNat < l.count.toNat := by unfold Four.limit at internal; omega
    let held := getHeap l a root
    let saved := getScore l a held
    have hv : held.toNat = (view l a).heap root.toNat := start.readHeap fits root inside
    have bound : held.toNat < l.vars.toNat := hv ▸ valid _ inside
    rw [sat_heap_down] at run
    simp only [live, decide_true, if_true,rank_extracted,bind,Option.bind_some] at run
    generalize e : sat_heap_down.loop1 a l.heap l.pos l.activity l.count (packedRank saved held) root false fuel = ans
    change ((sat_heap_down.loop1 a l.heap l.pos l.activity l.count (packedRank saved held) root false fuel).bind
      (fun x => if x.2.1 != root then some (place l x.1 x.2.1 held) else some x.1)).bind
      (fun m => some ((),m)) = some ((),out) at run
    rw [e] at run
    cases ans with
    | none => contradiction
    | some result =>
      obtain ⟨m,i,done⟩ := result
      have h := loop_refines fits root held saved bound (start.score fits held bound) fuel a _ start root
        inside (Nat.le_refl _) (fun _ => hv.symm) e
      have eq : finish l root i held m = out := by
        by_cases same : i = root <;> simpa [same,finish] using run
      simpa only [eq,expected,stopped,if_true] using h
  · have leaf : ¬ root.toNat < Four.limit l.count.toNat := by simpa only [← Four.guard_word l.count (by have := fits.childArithmetic; omega), ← UInt32.lt_iff_toNat_lt] using live
    obtain rfl : a = out := by simpa [sat_heap_down,live] using run
    rw [Four.swapDown,dif_neg leaf]; exact start

/-- The two abstract heap invariants hold for reads of the resulting arena.
Only the children must already be ordered; the starting root may violate order. -/
theorem repairs (l : Spans) (a out : Array UInt32) (root : UInt32) (fuel : Nat)
    (fits : Fits l a.size)
    (valid : ∀ j, j < l.count.toNat → (view l a).heap j < l.vars.toNat)
    (positions : Positions l.count.toNat (view l a))
    (children : ∀ c, Four.Child root.toNat c → c < l.count.toNat →
      Four.OrderedSubtree (scores l a) l.count.toNat (view l a) c)
    (run : sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out)) :
    Positions l.count.toNat (view l out) ∧ Four.OrderedSubtree (scores l a) l.count.toNat (view l out) root.toNat := by
  have r := refines l a out root fuel fits valid run
  have inverse := Four.swapDown_positions (satBefore (scores l a)) (fun _ => by simp [satBefore]) _ root.toNat _ positions
  have ordered := Four.swapDown_repairs (scores l a) _ _ _ children
  constructor
  · intro v j
    by_cases inPos : v < l.vars.toNat
    · rw [r.pos v inPos,inverse v j]
      exact and_congr_right fun hj => by rw [r.heap j hj]
    · simp only [view,if_neg inPos,Nat.zero_ne_add_one,false_iff,not_and]
      intro hj
      have hv := r.valid j hj
      have eq := r.heap j hj
      simp only [view,if_pos hj] at hv eq ⊢
      omega
  · intro p below c edge live
    have hp : p < l.count.toNat := Nat.lt_trans (Four.child_gt edge) live
    rw [r.heap p hp,r.heap c live]
    exact ordered p below c edge live

/-- On a four-child move the potential 3*i+1 grows at least fourfold. Four
reserved fuel units cover the selector, including the last partial child group. -/
private theorem loop_total (l : Spans) (safe : l.count.toNat+3 < 2^32) (saved : UInt64) (fuel : Nat)
    (m : Array UInt32) (i : UInt32) (room : 4 ≤ fuel)
    (bound : 3*l.count.toNat+1 < (3*i.toNat+1) * 4^(fuel-4)) :
    ∃ out j stop, sat_heap_down.loop1 m l.heap l.pos l.activity l.count saved i false fuel =
      some (out,j,stop) := by
  induction fuel generalizing m i with
  | zero => omega
  | succ fuel ih =>
    by_cases live : i < (l.count+2)/4
    · have internal : i.toNat < Four.limit l.count.toNat := by
        simpa only [← Four.guard_word l.count (by omega)] using UInt32.lt_iff_toNat_lt.mp live
      have inside : i.toNat < l.count.toNat := by unfold Four.limit at internal; omega
      have remain : 4 ≤ fuel := by
        by_cases already : 4 ≤ fuel
        · exact already
        · have zero : fuel+1-4 = 0 := by omega
          rw [zero,Nat.pow_zero,Nat.mul_one] at bound; omega
      rw [loop_step l m saved i fuel safe live,if_pos (Nat.le_trans (cost_le _ _) remain)]
      dsimp only
      split
      next win =>
        have edge := Four.best_is_child (byRank l m) l.count.toNat i.toNat indices
        have chosen := choose_word (m := m) internal
        have grows : 4*(3*i.toNat+1) ≤ 3*(choose l m i).toNat+1 := by
          rw [chosen]; unfold winner
          unfold Four.Child Four.first at edge
          omega
        have expEq : fuel+1-4 = fuel-4+1 := by omega
        rw [expEq,Nat.pow_succ,Nat.mul_comm (4^_) 4,← Nat.mul_assoc,Nat.mul_comm (3*i.toNat+1) 4] at bound
        apply ih _ _ remain
        exact Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_right _ grows)
      next lose =>
        cases fuel with
        | zero => omega
        | succ _ => exact ⟨m,i,true,by simp [sat_heap_down.loop1]⟩
    · exact ⟨m,i,false,by simp [sat_heap_down.loop1,live]⟩

/-- Twenty-one units of extraction fuel suffice for every admitted UInt32 heap.
The result agrees with a sequence of physical swaps on the heap and inverses. -/
theorem correct (l : Spans) (a : Array UInt32) (root : UInt32) (fuel : Nat) (enough : 21 ≤ fuel)
    (fits : Fits l a.size) (valid : ∀ j, j < l.count.toNat → (view l a).heap j < l.vars.toNat) :
    ∃ out, sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out) ∧
      Represents l a out (Four.swapDown (satBefore (scores l a)) l.count.toNat root.toNat (view l a)) := by
  suffices completes : ∃ out, sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out) by
    obtain ⟨out,run⟩ := completes
    exact ⟨out,run,refines l a out root fuel fits valid run⟩
  by_cases live : root < (l.count+2)/4
  · have cap : 3*l.count.toNat+1 < 4^17 := by have := l.count.toNat_lt; omega
    have powers : 4^17 ≤ 4^(fuel-4) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
    have factor : 4^(fuel-4) ≤ (3*root.toNat+1)*4^(fuel-4) := by
      have := Nat.mul_le_mul_right (4^(fuel-4)) (show 1 ≤ 3*root.toNat+1 by omega)
      simpa only [Nat.one_mul] using this
    obtain ⟨m,j,stop,ok⟩ := loop_total l fits.childArithmetic (rank l a (getHeap l a root)) fuel a root (by omega)
      (Nat.lt_of_lt_of_le cap (Nat.le_trans powers factor))
    by_cases same : j = root <;> simp only [sat_heap_down,rank_extracted,live,decide_true,if_true,
      bind,Option.bind_some,getScore,rank,getHeap] at ok ⊢ <;> rw [ok] <;> simp [same]
  · exact ⟨a,by simp [sat_heap_down,live]⟩

end Oak.SATHeapDown
