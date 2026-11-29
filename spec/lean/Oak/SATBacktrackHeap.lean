import Oak.SATPropagationExtracted
import Oak.SATHeap

/-! Write footprint of the extracted heap insertion used by backtracking. -/

namespace Oak.SATPropagation.Backtrack

abbrev heapCountAt (l : SatLayout) := l.state_at.toNat + 34
abbrev heapCount (l : SatLayout) (m : Array UInt32) := m.getD (heapCountAt l) 0

structure HeapRegions (l : SatLayout) : Prop where
  heapBeforePos : l.heap_at.toNat + l.vars.toNat ≤ l.heap_pos_at.toNat
  posBeforeTrail : l.heap_pos_at.toNat + l.vars.toNat ≤ l.trail_at.toNat
  trailBeforeState : l.trail_at.toNat ≤ l.state_at.toNat
  stateNoWrap : heapCountAt l < 2^32

/-- Only the active prefix of the forward heap needs to name valid variables. -/
def HeapValues (l : SatLayout) (m : Array UInt32) (n : Nat) : Prop :=
  ∀ i : UInt32, i.toNat < n → (m.getD (l.heap_at + i).toNat 0).toNat < l.vars.toNat

abbrev pos (l : SatLayout) (m : Array UInt32) (v : UInt32) := m.getD (l.heap_pos_at + v).toNat 0

structure SiftFrame (l : SatLayout) (before after : Array UInt32) : Prop where
  size : after.size = before.size
  read : ∀ q, (q < l.heap_at.toNat ∨ l.trail_at.toNat ≤ q) →
    after.getD q 0 = before.getD q 0
  occupied : ∀ v : UInt32, v.toNat < l.vars.toNat → pos l before v ≠ 0 → pos l after v ≠ 0

theorem addAddr (a b : UInt32) (fits : a.toNat + b.toNat < 2^32) : (a+b).toNat = a.toNat+b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt fits]

theorem readAway (m : Array UInt32) {q i : Nat} {w : UInt32} (diff : i ≠ q) :
    (m.setIfInBounds i w).getD q 0 = m.getD q 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne diff]

theorem readWrite (m : Array UInt32) (i q : Nat) (w : UInt32) (bound : i < m.size) :
    (m.setIfInBounds i w).getD q 0 = if q = i then w else m.getD q 0 := by
  by_cases same : i = q
  · subst q; simp [bound, Array.getD_eq_getD_getElem?]
  · simp [Ne.symm same, readAway _ same]

theorem SiftFrame.refl (l : SatLayout) (m : Array UInt32) : SiftFrame l m m := ⟨rfl, by intros; rfl, fun _ _ h => h⟩

theorem SiftFrame.trans {l : SatLayout} {a b c : Array UInt32} (h : SiftFrame l a b) (k : SiftFrame l b c) :
    SiftFrame l a c := ⟨k.size.trans h.size, fun q area => (k.read q area).trans (h.read q area),
      fun v hv occupied => k.occupied v hv (h.occupied v hv occupied)⟩

private def place (l : SatLayout) (m : Array UInt32) (i v : UInt32) :=
  (m.setIfInBounds (l.heap_at+i).toNat v).setIfInBounds (l.heap_pos_at+v).toNat (i+1)

private theorem place_effect {l : SatLayout} {m : Array UInt32} {i v : UInt32} {n : Nat} (r : HeapRegions l)
    (physical : heapCountAt l < m.size) (index : i.toNat < l.vars.toNat) (valid : v.toNat < l.vars.toNat)
    (capacity : n ≤ l.vars.toNat) (prior : ∀ j : UInt32, j.toNat < n → i ≠ j →
        (m.getD (l.heap_at+j).toNat 0).toNat < l.vars.toNat) :
    SiftFrame l m (place l m i v) ∧ HeapValues l (place l m i v) n := by
  obtain ⟨hp, pt, ts, top⟩ := r
  change l.state_at.toNat + 34 < 2^32 at top
  change l.state_at.toNat + 34 < m.size at physical
  have heap := addAddr l.heap_at i (by omega)
  have pos := addAddr l.heap_pos_at v (by omega)
  constructor
  · refine ⟨by simp [place], ?_, ?_⟩
    · intro q outside
      simp only [place, pos, heap, readAway _ (show l.heap_pos_at.toNat + v.toNat ≠ q by omega),
        readAway _ (show l.heap_at.toNat + i.toNat ≠ q by omega)]
    · intro x hx prior
      have atx := addAddr l.heap_pos_at x (by omega)
      change (place l m i v).getD _ 0 ≠ 0
      simp only [place, pos, heap, atx]
      rw [readWrite _ _ _ _ (by simp only [Array.size_setIfInBounds]; omega)]
      split
      · intro zero
        have h := congrArg UInt32.toNat zero
        rw [addAddr _ _ (by change i.toNat+1 < 2^32; omega)] at h
        simp at h
      · rw [readAway _ (by omega)]
        exact atx ▸ prior
  · intro j inside
    have atj := addAddr l.heap_at j (by omega)
    simp only [place, pos, heap, atj, readAway _ (show l.heap_pos_at.toNat + v.toNat ≠ l.heap_at.toNat+j.toNat by omega)]
    rw [readWrite _ _ _ _ (by omega)]
    by_cases same : i = j
    · subst j; simpa using valid
    · have ne : i.toNat ≠ j.toNat := fun eq => same (UInt32.toNat_inj.mp eq)
      rw [if_neg (by omega)]; simpa only [atj] using prior j inside same

private theorem sift_loop {l : SatLayout} (r : HeapRegions l) (n : Nat) (capacity : n ≤ l.vars.toNat)
    (fuel : Nat) (m : Array UInt32) (moving i : UInt32) (done : Bool) (out : Array UInt32) (end_ : UInt32) (stop : Bool)
    (physical : heapCountAt l < m.size) (index : i.toNat < n) (vals : HeapValues l m n)
    (run : sat_heap_up.loop1 m l.heap_at l.heap_pos_at l.activity_at moving i done fuel = some (out,end_,stop)) :
    end_.toNat < n ∧ SiftFrame l m out ∧ HeapValues l out n := by
  induction fuel generalizing m i done with
  | zero => simp [sat_heap_up.loop1] at run
  | succ fuel ih =>
    rw [sat_heap_up.loop1] at run
    split at run
    next active =>
      let p := (i-1)/4
      let parent := m.getD (l.heap_at+p).toNat 0
      have positive : 0 < i.toNat := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp active).1)
      have parentNat := Oak.SATHeap.parent_word i positive 4
      change ((i-1)/4).toNat = (i.toNat-1)/4 at parentNat
      have smaller : p.toNat < n := by dsimp [p]; omega
      have parentValid : parent.toNat < l.vars.toNat := vals p smaller
      simp only [] at run
      split at run
      next winning =>
        obtain ⟨frame, nextVals⟩ := place_effect r physical (Nat.lt_of_lt_of_le index capacity) parentValid capacity
          (fun j hj _ => vals j hj)
        change sat_heap_up.loop1 (place l m i parent) l.heap_at l.heap_pos_at l.activity_at moving p done fuel = _ at run
        obtain ⟨bound, tail, held⟩ := ih _ _ _ (frame.size ▸ physical) smaller nextVals run
        exact ⟨bound, frame.trans tail, held⟩
      next losing =>
        exact ih m i true physical index vals run
    next inactive =>
      obtain ⟨rfl,rfl,rfl⟩ : m = out ∧ i = end_ ∧ done = stop := by simpa using run
      exact ⟨index, SiftFrame.refl _ _, vals⟩

private theorem sift {l : SatLayout} {m out : Array UInt32} {at_ : UInt32} {fuel n : Nat}
    (r : HeapRegions l) (physical : heapCountAt l < m.size) (capacity : n ≤ l.vars.toNat)
    (index : at_.toNat < n) (vals : HeapValues l m n)
    (run : sat_heap_up m l.heap_at l.heap_pos_at l.activity_at at_ fuel = some ((),out)) :
    SiftFrame l m out ∧ HeapValues l out n := by
  rw [sat_heap_up] at run
  split at run
  next active =>
    simp only [] at run
    generalize h : sat_heap_up.loop1 m l.heap_at l.heap_pos_at l.activity_at (m.getD (l.heap_at + at_).toNat 0)
      at_ false fuel = ans at run
    cases ans with
    | none => simp at run
    | some result =>
      obtain ⟨a,i,done⟩ := result
      obtain ⟨inside,frame,next⟩ := sift_loop r n capacity fuel m _ at_ false a i done physical index vals h
      change (do let b ← (if i != at_ then some (place l a i (m.getD (l.heap_at+at_).toNat 0)) else some a)
                 pure ((), b)) = _ at run
      split at run
      next fill =>
        obtain rfl : place l a i (m.getD (l.heap_at+at_).toNat 0) = out := by simpa using run
        obtain ⟨f,ok⟩ := place_effect r (frame.size ▸ physical) (Nat.lt_of_lt_of_le inside capacity) (vals _ index)
          capacity (fun j hj _ => next j hj)
        exact ⟨frame.trans f,ok⟩
      next stays =>
        obtain rfl : a = out := by simpa using run
        exact ⟨frame,next⟩
  next inactive =>
    obtain rfl : m = out := by simpa using run
    exact ⟨SiftFrame.refl _ _,vals⟩

/-- If the variable is absent the heap needs a free slot. The insertion
preserves the valid active prefix and can grow the heap by at most one.
Only heap cells, inverse positions and the heap length may change. -/
theorem insert {l : SatLayout} {m out : Array UInt32} {v : UInt32} {fuel : Nat}
    (r : HeapRegions l) (physical : heapCountAt l < m.size) (valid : v.toNat < l.vars.toNat)
    (vals : HeapValues l m (heapCount l m).toNat) (cap : (heapCount l m).toNat ≤ l.vars.toNat)
    (room : m.getD (l.heap_pos_at + v).toNat 0 = 0 → (heapCount l m).toNat < l.vars.toNat)
    (run : sat_heap_insert l m v fuel = some ((),out)) :
    out.size = m.size ∧
    (∀ q, (q < l.heap_at.toNat ∨ l.trail_at.toNat ≤ q) → q ≠ heapCountAt l → out.getD q 0 = m.getD q 0) ∧
    HeapValues l out (heapCount l out).toNat ∧ (heapCount l out).toNat ≤ l.vars.toNat ∧
      (heapCount l out).toNat ≤ (heapCount l m).toNat + (if pos l m v = 0 then 1 else 0) ∧
      ∀ x : UInt32, x.toNat < l.vars.toNat → pos l m x ≠ 0 → pos l out x ≠ 0 := by
  have hp := r.heapBeforePos
  have pt := r.posBeforeTrail
  have ts := r.trailBeforeState
  have hc := addAddr l.state_at ST_HEAP_LEN r.stateNoWrap
  change (l.state_at+ST_HEAP_LEN).toNat = heapCountAt l at hc
  have countArea : l.trail_at.toNat ≤ heapCountAt l := by unfold heapCountAt; omega
  by_cases absent : m.getD (l.heap_pos_at+v).toNat 0 = 0
  · have free := room absent
    let n := heapCount l m
    let a := place l m n v
    let b := a.setIfInBounds (heapCountAt l) (n+1)
    have next : (n+1).toNat = n.toNat+1 := addAddr n 1 (by change n.toNat+1 < 2^32; have := l.vars.toNat_lt; dsimp [n]; omega)
    have preceding : ∀ j : UInt32, j.toNat < n.toNat+1 → n ≠ j → (m.getD (l.heap_at+j).toNat 0).toNat < l.vars.toNat := by
      intro j hj different
      exact vals _ (by change j.toNat < n.toNat; have ne : n.toNat ≠ j.toNat := fun h => different (UInt32.toNat_inj.mp h); omega)
    obtain ⟨placed, bounded⟩ := place_effect r physical free valid (show n.toNat+1 ≤ l.vars.toNat from free) preceding
    have sizeB : b.size = m.size := by simpa only [b, Array.size_setIfInBounds] using placed.size
    have counted : heapCount l b = n+1 := by
      change (a.setIfInBounds _ _).getD _ 0 = _
      rw [readWrite _ _ _ _ (placed.size ▸ physical), if_pos rfl]
    have validB : HeapValues l b (n.toNat+1) := by
      intro j hj
      have atj := addAddr l.heap_at j (by have := l.trail_at.toNat_lt; dsimp [n] at hj; omega)
      have apart : heapCountAt l ≠ (l.heap_at+j).toNat := by rw [atj]; unfold heapCountAt; dsimp [n] at hj; omega
      change (b.getD _ 0).toNat < _
      rw [show b = a.setIfInBounds (heapCountAt l) (n+1) by rfl, readAway _ apart]
      exact bounded j hj
    simp only [sat_heap_insert, absent, BEq.rfl, if_true, sat_state, sat_set, hc, Option.pure_def, bind,
      Option.bind_some] at run
    generalize e : sat_heap_up b l.heap_at l.heap_pos_at l.activity_at n fuel = result
    have expression : (sat_heap_up b l.heap_at l.heap_pos_at l.activity_at n fuel).bind
      (fun ⟨_,after⟩ => some after) >>= (fun after => some ((), after)) = some ((),out) := by
      exact run
    rw [e] at expression
    cases result with
    | none => contradiction
    | some res =>
      obtain ⟨⟨⟩, z⟩ := res
      obtain rfl : z = out := by simpa using expression
      obtain ⟨frame, final⟩ := sift r (sizeB ▸ physical) (show n.toNat+1 ≤ l.vars.toNat from free)
        (show n.toNat < n.toNat+1 by omega) validB e
      have changed : heapCount l z = n+1 := (frame.read _ (Or.inr countArea)).trans counted
      refine ⟨frame.size.trans sizeB, ?_, ?_, ?_, ?_, ?_⟩
      · intro q area away
        rw [frame.read q area, show b = a.setIfInBounds _ _ by rfl, readAway _ (Ne.symm away)]
        exact placed.read q area
      · simpa only [changed, next] using final
      · rw [changed,next]; exact free
      · rw [changed,next, if_pos absent]; exact Nat.le_refl _
      · intro x hx old
        apply frame.occupied x hx
        have atx := addAddr l.heap_pos_at x (by have := l.trail_at.toNat_lt; omega)
        have apart : heapCountAt l ≠ (l.heap_pos_at+x).toNat := by rw [atx]; unfold heapCountAt; omega
        change (a.setIfInBounds _ _).getD _ 0 ≠ 0
        rw [readAway _ apart]
        exact placed.occupied x hx old
  · have eq : m = out := by
      simpa only [sat_heap_insert, beq_eq_false_iff_ne.mpr absent, Bool.false_eq_true, if_false, Option.pure_def,
        bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and] using run
    subst out
    exact ⟨rfl, by intros; rfl, vals, cap, by simp only [if_neg absent, Nat.add_zero, Nat.le_refl], fun _ _ h => h⟩

private theorem sift_loop_total (m : Array UInt32) (heap pos activity moving i : UInt32) (done : Bool) (fuel : Nat)
    (enough : 2 ≤ fuel) (rank : i.toNat < 4^(fuel-2)) :
    ∃ out j stop, sat_heap_up.loop1 m heap pos activity moving i done fuel = some (out,j,stop) := by
  induction fuel generalizing m i done with
  | zero => omega
  | succ fuel ih =>
    rw [sat_heap_up.loop1]
    split
    next active =>
      have positive : 0 < i.toNat := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp active).1)
      have rest : 2 ≤ fuel := by
        by_cases h : fuel = 1
        · subst fuel; simp at rank; omega
        · omega
      have exponent : fuel+1-2 = (fuel-2)+1 := by omega
      rw [exponent, Nat.pow_succ] at rank
      have smaller := Oak.SATHeap.parent_word i positive 4
      change ((i-1)/4).toNat = (i.toNat-1)/4 at smaller
      simp only []
      split
      next win =>
        apply ih _ _ _ rest
        change ((i-1)/4).toNat < 4^(fuel-2)
        omega
      next stop =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
        exact ⟨m,i,true,by simp [sat_heap_up.loop1]⟩
    next stop => exact ⟨m,i,done,rfl⟩

/-- At most 16 parent ascents are possible for any UInt32 heap index. -/
theorem insert_total (l : SatLayout) (m : Array UInt32) (v : UInt32) (fuel : Nat) (enough : 18 ≤ fuel) :
    ∃ out, sat_heap_insert l m v fuel = some ((),out) := by
  have siftAny (a : Array UInt32) (at_ : UInt32) : ∃ b, sat_heap_up a l.heap_at l.heap_pos_at l.activity_at at_ fuel = some ((),b) := by
    rw [sat_heap_up]
    split
    next active =>
      have rank : at_.toNat < 4^(fuel-2) := Nat.lt_of_lt_of_le at_.toNat_lt
        (show 4^16 ≤ 4^(fuel-2) from Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨z,j,d,run⟩ := sift_loop_total a l.heap_at l.heap_pos_at l.activity_at
        (a.getD (l.heap_at+at_).toNat 0) at_ false fuel (by omega) rank
      simp only []
      rw [run]
      simp only [Option.pure_def, bind, Option.bind_some]
      split <;> exact ⟨_,rfl⟩
    next inactive => exact ⟨_, rfl⟩
  rw [sat_heap_insert]
  split
  next absent =>
    simp only [sat_state, sat_set, Option.pure_def, bind, Option.bind_some]
    obtain ⟨b,run⟩ := siftAny _ (m.getD (l.state_at+ST_HEAP_LEN).toNat 0)
    exact ⟨b,by rw [run]; rfl⟩
  next present => exact ⟨m,rfl⟩

end Oak.SATPropagation.Backtrack
