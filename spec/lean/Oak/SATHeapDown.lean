import Oak.SATHeapDownExtracted
import Oak.SATBacktrackLayout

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

private abbrev left (i : UInt32) := i*2+1
private abbrev right (i : UInt32) := left i + 1
private def choose (l : Spans) (m : Array UInt32) (i : UInt32) :=
  if right i < l.count ∧ rank l m (getHeap l m (right i)) > rank l m (getHeap l m (left i))
  then right i else left i

private theorem rank_extracted (s v : UInt32) (fuel : Nat) :
    sat_heap_rank s v fuel = some (packedRank s v) := rfl

/-- A single unfolding of the generated loop, retaining its subsequent
iteration with `done = true` on a losing comparison. -/
private theorem loop_step (l : Spans) (m : Array UInt32) (saved : UInt64) (i : UInt32) (fuel : Nat)
    (live : i < l.count/2) :
    sat_heap_down.loop1 m l.heap l.pos l.activity l.count saved i false (fuel+1) =
      let c := choose l m i
      let best := getHeap l m c
      if rank l m best > saved then
        sat_heap_down.loop1 (place l m i best) l.heap l.pos l.activity l.count saved c false fuel
      else sat_heap_down.loop1 m l.heap l.pos l.activity l.count saved i true fuel := by
  by_cases available : right i < l.count <;>
    by_cases preferred : rank l m (getHeap l m (right i)) > rank l m (getHeap l m (left i)) <;>
    by_cases winLeft : rank l m (getHeap l m (left i)) > saved <;>
    by_cases winRight : rank l m (getHeap l m (right i)) > saved <;>
    simp only [sat_heap_down.loop1, rank_extracted, live, decide_true, decide_false, Bool.not_false,
      Bool.and_self, if_true, if_false, choose, right, left, rank, getHeap, getScore, place,
      Option.pure_def, bind, Option.bind_some, Bool.false_eq_true, false_and, true_and,
      available, preferred, winLeft, winRight] <;> rfl

private theorem selected {l : Spans} {a m : Array UInt32} {s : State}
    (r : Represents l a m s) (fits : Fits l a.size) (i : UInt32) (live : i.toNat < l.count.toNat/2) :
    i.toNat < (choose l m i).toNat ∧ (choose l m i).toNat < l.count.toNat ∧
    (choose l m i).toNat = bestChild (satBefore (scores l a)) l.count.toNat i.toNat s := by
  obtain ⟨hl,hr⟩ := children_word i l.count live
  change (left i).toNat = 2*i.toNat+1 at hl
  change (right i).toNat = 2*i.toNat+2 at hr
  have leftInside : (left i).toNat < l.count.toNat := by omega
  by_cases has : right i < l.count
  · have rightInside := UInt32.lt_iff_toNat_lt.mp has
    have x := r.readHeap fits (right i) rightInside
    have y := r.readHeap fits (left i) leftInside
    let rx := getHeap l m (right i)
    let ly := getHeap l m (left i)
    have validX : rx.toNat < l.vars.toNat := x ▸ r.valid _ rightInside
    have validY : ly.toNat < l.vars.toNat := y ▸ r.valid _ leftInside
    have cmp := packedRank_satBefore (scores l a) (getScore l m rx) rx (getScore l m ly) ly
      (r.score fits rx validX) (r.score fits ly validY)
    change decide (rank l m (getHeap l m (right i)) > rank l m (getHeap l m (left i))) = _ at cmp
    change _ = satBefore (scores l a) (getHeap l m (right i)).toNat (getHeap l m (left i)).toNat at cmp
    rw [x,y,hl,hr] at cmp
    have bound : 2*i.toNat+1+1 < l.count.toNat := by omega
    by_cases win : rank l m (getHeap l m (right i)) > rank l m (getHeap l m (left i)) <;>
      simp only [choose,has,true_and,win,if_true,if_false,hl,hr,bestChild,bound,← cmp,
        decide_true, decide_false, Bool.false_eq_true, Nat.add_assoc, show i.toNat < 2*i.toNat+1 by omega,
        show i.toNat < 2*i.toNat+2 by omega, show 2*i.toNat+1 < l.count.toNat by omega, true_and]
  · have missing : ¬ (right i).toNat < l.count.toNat := fun h => has (UInt32.lt_iff_toNat_lt.mpr h)
    have bound : ¬ 2*i.toNat+1+1 < l.count.toNat := by omega
    simp only [choose, has, false_and, if_false, hl, bestChild, bound, true_and,
      show i.toNat < 2*i.toNat+1 by omega, show 2*i.toNat+1 < l.count.toNat by omega]

private def finish (l : Spans) (root i held : UInt32) (m : Array UInt32) :=
  if i = root then m else place l m i held

private def stopped (root i held : Nat) (s : State) :=
  if i = root then s else fill s i held

-- The first iteration can exit without writing; subsequent holes must be filled.
private def expected (before : Nat → Nat → Bool) (n root i held : Nat) (s : State) :=
  if i = root then heldDown before n i s else holeDown before n held i s

private theorem expected_step (before : Nat → Nat → Bool) (n root i held : Nat) (s : State)
    (initial : i = root → s.heap i = held) :
    expected before n root i held s =
      if i < n/2 then
        let c := bestChild before n i s
        if before (s.heap c) held then holeDown before n held c (slide s i c)
        else stopped root i held s
      else stopped root i held s := by
  by_cases first : i = root
  · subst root
    simp only [expected,stopped,if_true,heldDown,initial rfl]
  · simp only [expected,stopped,if_neg first]
    rw [holeDown]
    split <;> rfl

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
    rw [expected_step _ _ _ _ _ _ initial]
    by_cases live : i < l.count/2
    · have internal : i.toNat < l.count.toNat/2 := UInt32.lt_iff_toNat_lt.mp live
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
      rw [loop_step l m _ i fuel live] at run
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
        simpa only [expected,advance,if_false] using tail
      next lose =>
        rw [if_neg lose]
        obtain ⟨rfl,rfl⟩ := loop_done run
        exact finish_rep r fits root _ held hi valid
    · have leaf : ¬ i.toNat < l.count.toNat/2 := fun h => live (UInt32.lt_iff_toNat_lt.mpr h)
      rw [if_neg leaf]
      obtain ⟨rfl,rfl,_⟩ : m = out ∧ i = j ∧ false = stop := by
        simpa only [sat_heap_down.loop1,live,decide_false,Bool.false_and,Bool.false_eq_true,if_false,
          Option.pure_def,Option.some.injEq,Prod.mk.injEq] using run
      exact finish_rep r fits root _ held hi valid

/-- On a separated, in-bounds arena, every successful extracted call
implements the held-variable sift on the active heap and inverse positions.
No initial position-map or heap-order invariant is needed for this equality. -/
theorem refines (l : Spans) (a out : Array UInt32) (root : UInt32) (fuel : Nat)
    (fits : Fits l a.size)
    (valid : ∀ j, j < l.count.toNat → (view l a).heap j < l.vars.toNat)
    (run : sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out)) :
    Represents l a out (heldDown (satBefore (scores l a)) l.count.toNat root.toNat (view l a)) := by
  have start : Represents l a a (view l a) := ⟨rfl, fun _ _ => rfl, valid, fun _ _ => rfl, fun _ _ => rfl⟩
  by_cases live : root < l.count/2
  · have internal : root.toNat < l.count.toNat/2 := UInt32.lt_iff_toNat_lt.mp live
    have inside : root.toNat < l.count.toNat := by omega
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
      simpa only [eq,expected,if_true] using h
  · have leaf : ¬ root.toNat < l.count.toNat/2 := fun h => live (UInt32.lt_iff_toNat_lt.mpr h)
    obtain rfl : a = out := by simpa [sat_heap_down,live] using run
    simpa only [heldDown,if_neg leaf] using start

/-- The two abstract heap invariants hold for reads of the resulting arena.
Only the children must already be ordered; the starting root may violate order. -/
theorem repairs (l : Spans) (a out : Array UInt32) (root : UInt32) (fuel : Nat)
    (fits : Fits l a.size)
    (valid : ∀ j, j < l.count.toNat → (view l a).heap j < l.vars.toNat)
    (positions : Positions l.count.toNat (view l a))
    (children : ∀ c, Child root.toNat c → c < l.count.toNat →
      OrderedSubtree (scores l a) l.count.toNat (view l a) c)
    (run : sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out)) :
    Positions l.count.toNat (view l out) ∧ OrderedSubtree (scores l a) l.count.toNat (view l out) root.toNat := by
  have r := refines l a out root fuel fits valid run
  have inverse := heldDown_positions (scores l a) _ root.toNat _ positions
  have ordered := heldDown_repairs (scores l a) _ _ _ children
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
    have hp : p < l.count.toNat := by rcases edge with h | h <;> omega
    rw [r.heap p hp,r.heap c live]
    exact ordered p below c edge live

/-- Every descent at least doubles the one-based heap index. This also accounts
for the extra loop test after the source sets `done` on a losing comparison. -/
private theorem loop_total (l : Spans) (saved : UInt64) (fuel : Nat) (m : Array UInt32) (i : UInt32)
    (positive : 0 < fuel) (bound : l.count.toNat < (i.toNat+1) * 2^fuel) :
    ∃ out j stop, sat_heap_down.loop1 m l.heap l.pos l.activity l.count saved i false fuel =
      some (out,j,stop) := by
  induction fuel generalizing m i with
  | zero => omega
  | succ fuel ih =>
    by_cases live : i < l.count/2
    · have internal : i.toNat < l.count.toNat/2 := UInt32.lt_iff_toNat_lt.mp live
      have remaining : 0 < fuel := by
        by_cases zero : fuel = 0
        · subst fuel; simp at bound; omega
        · omega
      rw [loop_step l m saved i fuel live]
      dsimp only
      split
      next win =>
        have grows : (i.toNat+1)*2 ≤ (choose l m i).toNat+1 := by
          obtain ⟨hl,hr⟩ := children_word i l.count internal
          unfold choose
          split <;> dsimp only [left,right] <;> omega
        have factor : (i.toNat+1)*2^(fuel+1) = ((i.toNat+1)*2)*2^fuel := by
          conv => lhs; rw [Nat.pow_succ, Nat.mul_comm (2^_) 2, ← Nat.mul_assoc]
        rw [factor] at bound
        apply ih _ _ remaining
        exact Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_right _ grows)
      next lose =>
        cases fuel with
        | zero => omega
        | succ _ => exact ⟨m,i,true,by simp [sat_heap_down.loop1]⟩
    · exact ⟨m,i,false,by simp [sat_heap_down.loop1,live]⟩

/-- Thirty-two loop tests suffice for every UInt32 count and starting index.
Together with the checked packed comparison this connects the production
stores to the pairwise-swap reference, including both physical tables. -/
theorem correct (l : Spans) (a : Array UInt32) (root : UInt32) (fuel : Nat) (enough : 32 ≤ fuel)
    (fits : Fits l a.size)
    (valid : ∀ j, j < l.count.toNat → (view l a).heap j < l.vars.toNat) :
    ∃ out, sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out) ∧
      Represents l a out (swapDown (satBefore (scores l a)) l.count.toNat root.toNat (view l a)) := by
  suffices completes : ∃ out, sat_heap_down a l.heap l.pos l.activity l.count root fuel = some ((),out) by
    obtain ⟨out,run⟩ := completes
    exact ⟨out,run,sat_siftDown_agrees _ _ _ _ ▸ refines l a out root fuel fits valid run⟩
  by_cases live : root < l.count/2
  · have cap : l.count.toNat < 2^32 := l.count.toNat_lt
    have powers : 2^32 ≤ 2^fuel := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have factor : 2^fuel ≤ (root.toNat+1)*2^fuel := by
      have := Nat.mul_le_mul_right (2^fuel) (show 1 ≤ root.toNat+1 by omega)
      simpa only [Nat.one_mul] using this
    obtain ⟨m,j,stop,ok⟩ := loop_total l (rank l a (getHeap l a root)) fuel a root (by omega)
      (Nat.lt_of_lt_of_le cap (Nat.le_trans powers factor))
    by_cases same : j = root <;> simp only [sat_heap_down,rank_extracted,live,decide_true,if_true,
      bind,Option.bind_some,getScore,rank,getHeap] at ok ⊢ <;> rw [ok] <;> simp [same]
  · exact ⟨a,by simp [sat_heap_down,live]⟩

end Oak.SATHeapDown
