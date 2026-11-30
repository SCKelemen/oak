import Oak.SATEliminationParent

/-! One reserved positive occurrence interval in the actual elimination loop. -/
namespace Oak.SATPropagation.EliminationGroup

open EliminationSpace EliminationPush Backtrack

/-- Additional allocator separation for the one lock write following each push. -/
structure Geometry (l : SatLayout) (size : Nat) : Prop extends Physical l size where
  startsLock : l.starts_at.toNat+l.clause_cap.toNat≤l.lock_at.toNat
  lengthsLock : l.lengths_at.toNat+l.clause_cap.toNat≤l.lock_at.toNat
  storeLock : l.store_at.toNat+l.store_cap.toNat≤l.lock_at.toNat
  lockOcc : l.lock_at.toNat+l.clause_cap.toNat≤l.occ_list_at.toNat

set_option maxHeartbeats 700000 in
theorem allocated {v c s r : UInt32} {f l size}
    (ok : Oak.CNFEmission.sat_allocation_fits v c s r f=some true)
    (made : sat_layout v c s r f=some l) (extent : l.total.toNat ≤ size) : Geometry l size := by
  have budget := (Oak.SolverAllocation.sat_admitted v c s r f).mp ok
  refine ⟨EliminationPush.allocated ok made extent,?_,?_,?_,?_⟩ <;>
    simp only [sat_layout,Option.pure_def,Option.some.injEq] at made <;>
    subst l <;> unfold Oak.SolverAllocation.satWords at budget <;>
    simp (disch := omega) only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_ofNat,
      Nat.reducePow,Nat.mod_eq_of_lt] <;> omega

abbrev lockAddr (l : SatLayout) (c : UInt32) := (l.lock_at+c).toNat
abbrev mark (l : SatLayout) (b : Array UInt32) (c : UInt32) := b.setIfInBounds (lockAddr l c) 2

structure Row where
  id : UInt32
  width : UInt32
  data : List UInt32
  deriving DecidableEq, Repr

def row (l : SatLayout) (a : Array UInt32) (c : UInt32) : Row :=
  ⟨c,lengthAt l a c,SATModel.rawClause a (src l a c) (lengthAt l a c).toNat⟩

/-- Snapshot all originally live occurrences. The running producer suppresses
later copies of an ID by setting its lock after a successful append. -/
def candidates (l : SatLayout) (a : Array UInt32) (k : UInt32) : Nat → List Row
  | 0 => []
  | n+1 =>
    let c := parentAt l a k
    let next := candidates l a (k+1) n
    if lockAt l a c = 2 then next else row l a c :: next

def firstOnly : List Row → List Row
  | [] => []
  | r :: rs => r :: firstOnly (rs.filter (fun d => d.id != r.id))
termination_by rows => rows.length
decreasing_by have := List.length_filter_le (fun d : Row => d.id != r.id) rs; simp; omega

/-- A duplicate-free occurrence interval is published without any filtering. -/
theorem firstOnly_of_distinct {rs : List Row} (distinct : (rs.map Row.id).Nodup) : firstOnly rs=rs := by
  induction rs with
  | nil => simp only [firstOnly]
  | cons r rs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    have keep : rs.filter (fun d => d.id != r.id)=rs := by
      apply List.filter_eq_self.mpr
      intro d hd
      exact bne_iff_ne.mpr (fun same => absent (List.mem_map.mpr ⟨d,hd,same⟩))
    rw [firstOnly,keep,ih tail]

def cost (rows : List Row) : Nat := words (rows.map Row.width)

private theorem widths (l) (a) (k) (n) : (candidates l a k n).map Row.width=lengths l a k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [candidates,lengths]; split <;> simp only [ih,List.map_cons,row]

private theorem filter_cost (rs : List Row) (keep : Row → Bool) : cost (rs.filter keep) ≤ cost rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    by_cases kh : keep r
    · simpa only [List.filter_cons,kh,ite_true,cost,List.map_cons,words,Nat.add_le_add_iff_left] using ih
    · simp only [List.filter_cons,kh,cost,List.map_cons,words]
      exact Nat.le_trans ih (Nat.le_add_left ..)

private theorem addr {l a c} (g : Geometry l a) (live : c.toNat<l.clause_cap.toNat) :
    lockAddr l c=l.lock_at.toNat+c.toNat := by
  have := g.locks; have := g.stack; have := g.noWrap
  exact addAddr _ _ (by omega)

/-- One source push followed by its guarded lock write. -/
structure Step (l : SatLayout) (a out : Array UInt32) (pivot c : UInt32) : Prop where
  mk' ::
  pushed : ∃ b, Appended l a b c pivot ∧ out=mark l b c

theorem Step.size {l a b p c} (s : Step l a b p c) : b.size=a.size := by
  obtain ⟨_,h,rfl⟩ := s.pushed
  simpa only [mark,Array.size_setIfInBounds] using h.size

private theorem Step.marked_addr {l a out pivot c} (s : Step l a out pivot c) (g : Geometry l a.size)
    (inside : c.toNat<l.clause_cap.toNat) (q : Nat) (below : q<l.elim_at.toNat) :
    out.getD q 0=if q=lockAddr l c then 2 else a.getD q 0 := by
  obtain ⟨b,h,rfl⟩ := s.pushed
  have locks := g.locks; have stack := g.stack; have end_ := g.cursor
  rw [mark,readWrite _ _ _ _ (by rw [h.size,addr g inside]; omega),h.before_stack g.toPhysical q below]

theorem Step.cursor {l a out pivot c} (s : Step l a out pivot c) (g : Geometry l a.size)
    (inside : c.toNat<l.clause_cap.toNat) :
    (used l out).toNat=(used l a).toNat+(lengthAt l a c).toNat+2 := by
  obtain ⟨b,h,rfl⟩ := s.pushed
  have locks := g.locks; have stack := g.stack; have nw := g.noWrap
  have ca : cursorAt l=l.state_at.toNat+23 := addAddr _ _ g.noWrap
  change ((mark l b c).getD (cursorAt l) 0).toNat=_
  rw [mark,readAway _ (by rw [addr g inside,ca];omega)]
  exact h.cursor

/-- Row data and occurrence IDs are immutable across a push and mark.
Exactly the chosen row gains deletion lock 2. -/
private theorem Step.tables {l a b pivot c} (s : Step l a b pivot c) (g : Geometry l a.size)
    (inside : c.toNat<l.clause_cap.toNat) (k d : UInt32)
    (occ : k.toNat<l.store_cap.toNat) (live : d.toNat<l.clause_cap.toNat)
    (span : (startAt l a d).toNat+(lengthAt l a d).toNat≤l.store_cap.toNat) :
    parentAt l b k=parentAt l a k ∧ startAt l b d=startAt l a d ∧ row l b d=row l a d ∧
    lockAt l b d=(if d=c then 2 else lockAt l a d) := by
  have locks := g.locks; have stack := g.stack; have nw := g.noWrap
  have first := g.startsLock; have widths' := g.lengthsLock; have store := g.storeLock
  have occ0 := g.lockOcc; have occ1 := g.occurrences
  have lockc := addr g inside
  have lower (q) (lo : q<l.lock_at.toNat) : b.getD q 0=a.getD q 0 := by
    rw [s.marked_addr g inside q (by omega),if_neg (by rw [lockc];omega)]
  have start : startAt l b d=startAt l a d := lower _ (by rw [addAddr _ _ (by omega)];omega)
  have width : lengthAt l b d=lengthAt l a d := lower _ (by rw [addAddr _ _ (by omega)];omega)
  constructor
  · unfold parentAt
    rw [addAddr _ _ (by omega),s.marked_addr g inside _ (by omega),if_neg (by rw [lockc];omega)]
  refine ⟨start,?_,?_⟩
  · simp only [row,width,src,start]
    apply congrArg (Row.mk d _)
    unfold SATModel.rawClause
    apply List.map_congr_left; intro i hi
    have := List.mem_range.mp hi
    exact lower _ (by omega)
  · change b.getD (lockAddr l d) 0=_
    rw [s.marked_addr g inside _ (by rw [addr g live];omega),addr g live,lockc]
    by_cases same : d=c
    · subst d; simp
    · have ne : d.toNat≠c.toNat := fun eq => same (UInt32.toNat_inj.mp eq)
      rw [if_neg (by omega),if_neg same,← addr g live]

/-- All CSR occurrence offsets in this interval address bounded rows whose
literal spans lie in the arena. The width bound supplies finite extraction fuel. -/
structure Interval (l : SatLayout) (a : Array UInt32) (k : UInt32) (n w : Nat) : Prop where
  range : k.toNat+n≤l.store_cap.toNat
  rows : ∀ q : UInt32, k.toNat≤q.toNat → q.toNat<k.toNat+n →
    let c := parentAt l a q
    c.toNat<l.clause_cap.toNat ∧ (startAt l a c).toNat+(lengthAt l a c).toNat≤l.store_cap.toNat ∧
    (lengthAt l a c).toNat≤w

private theorem Interval.next {l a k n w} (r : Interval l a k (n+1) w) :
    (k+1).toNat=k.toNat+1 := by
  have := r.range;have := l.store_cap.toNat_lt
  exact addAddr _ _ (by change k.toNat+1<2^32;omega)

private theorem Interval.tail {l a k n w} (r : Interval l a k (n+1) w) : Interval l a (k+1) n w := by
  have := r.range;have next := r.next
  exact ⟨by omega,fun q lo hi => r.rows q (by omega) (by omega)⟩

private theorem Step.interval {l a b p c k n w} (s : Step l a b p c) (g : Geometry l a.size)
    (current : c.toNat<l.clause_cap.toNat) (r : Interval l a k n w) : Interval l b k n w := by
  refine ⟨r.range,?_⟩
  intro q lo hi
  obtain ⟨live,span,fw⟩ := r.rows q lo hi
  have bound := r.range
  obtain ⟨occ,start,roweq,_⟩ := s.tables g current q _ (by omega) live span
  have width := congrArg Row.width roweq
  change lengthAt l b _ = lengthAt l a _ at width
  dsimp only
  rw [occ,start,width]
  exact ⟨live,span,fw⟩

private theorem filter_current (id saved lock : UInt32) (head : Row) (tail : List Row)
    (ident : head.id=id) :
    (if (if id=saved then 2 else lock)=2 then tail.filter (fun d => d.id != saved)
      else head::tail.filter (fun d => d.id != saved)) =
    (if lock=2 then tail else head::tail).filter (fun d => d.id != saved) := by
  by_cases same : id=saved <;> by_cases gone : lock=2 <;>
    simp [same,gone,ident]

private theorem Step.candidates {l a b p c k n w} (s : Step l a b p c) (g : Geometry l a.size)
    (current : c.toNat<l.clause_cap.toNat) (r : Interval l a k n w) :
    candidates l b k n=(candidates l a k n).filter (fun d => d.id != c) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have bound := r.range
    obtain ⟨live,span,_⟩ := r.rows k (by omega) (by omega)
    obtain ⟨occ,_,roweq,lock⟩ := s.tables g current k _ (by omega) live span
    have tail := ih r.tail
    simp only [EliminationGroup.candidates,occ,lock,roweq,tail]
    exact filter_current _ _ _ _ _ rfl

/-- A complete sequence of physical append and lock updates. Each label
carries the exact source payload read when its entry was published. -/
inductive Recorded (l : SatLayout) (pivot : UInt32) : Array UInt32 → List Row → Array UInt32 → Prop
  | nil (a) : Recorded l pivot a [] a
  | cons {a b out c rest} : c.toNat<l.clause_cap.toNat → Step l a b pivot c →
      Recorded l pivot b rest out → Recorded l pivot a (row l a c::rest) out

theorem Recorded.cursor {l p a rs out} (trace : Recorded l p a rs out) (g : Geometry l a.size) :
    (used l out).toNat=(used l a).toNat+cost rs := by
  induction trace with
  | nil => simp [cost,words]
  | cons valid step _ ih =>
    rw [ih (step.size ▸ g),step.cursor g valid]
    simp only [cost,List.map_cons,row,words];omega

private theorem run_loop {l a pivot k limit n w f}
    (g : Geometry l a.size) (r : Interval l a k n w) (end_ : k.toNat+n=limit.toNat)
    (fuel : n+w<f)
    (reserved : (used l a).toNat+cost (candidates l a k n)≤l.store_cap.toNat) :
    ∃ out, sat_save_positive_parents.loop1 l a pivot limit true k f=some (out,true,limit) ∧
      Recorded l pivot a (firstOnly (candidates l a k n)) out := by
  induction n generalizing a k f with
  | zero =>
    have eq : k=limit := UInt32.toNat_inj.mp (by omega)
    subst k
    cases f with
    | zero => omega
    | succ f => exact ⟨a,by simp [sat_save_positive_parents.loop1],by simpa [candidates,firstOnly] using Recorded.nil (l:=l) (pivot:=pivot) a⟩
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      let c := parentAt l a k
      have live : k<limit := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have next := r.next
      have last : (k+1).toNat+n=limit.toNat := by omega
      obtain ⟨valid,span,fw⟩ := r.rows k (by omega) (by omega)
      by_cases deleted : lockAt l a c=2
      · have rows : candidates l a k (n+1)=candidates l a (k+1) n := if_pos deleted
        rw [rows] at reserved ⊢
        obtain ⟨out,run,history⟩ := ih (f:=f) g r.tail last (by omega) reserved
        refine ⟨out,?_,history⟩
        rw [sat_save_positive_parents.loop1]
        simp only [live,decide_true,Bool.and_self,ite_true]
        change ((if lockAt l a c != 2 then _ else _) >>= _) = _
        simpa only [deleted,bne_self_eq_false,Bool.false_eq_true,ite_false,bind,Option.bind,Option.pure_def] using run
      · have rows : candidates l a k (n+1)=row l a c::candidates l a (k+1) n := if_neg deleted
        rw [rows] at reserved ⊢
        simp only [cost,List.map_cons,words,row] at reserved
        have room : (used l a).toNat+(lengthAt l a c).toNat+2≤l.store_cap.toNat := by omega
        obtain ⟨b,append,written⟩ := append_reserved (pivot:=pivot) (f:=f) g.toPhysical span room (by omega)
        let marked := mark l b c
        have step : Step l a marked pivot c := ⟨⟨b,written,rfl⟩⟩
        have cand := step.candidates g valid r.tail
        have cursor := step.cursor g valid
        have costLe := filter_cost (candidates l a (k+1) n) (fun d => d.id != c)
        have room' : (used l marked).toNat+cost (candidates l marked (k+1) n)≤l.store_cap.toNat := by
          rw [cand,cursor]
          unfold cost at costLe ⊢; omega
        obtain ⟨out,run,hist⟩ := ih (f:=f) (step.size ▸ g) (step.interval g valid r.tail) last (by omega) room'
        refine ⟨out,?_,?_⟩
        · rw [sat_save_positive_parents.loop1]
          simp only [live,decide_true,Bool.and_self,ite_true]
          change ((if lockAt l a c != 2 then _ else _) >>= _) = _
          simp only [bne_iff_ne,if_pos deleted,ite_true,Option.bind_eq_bind,append,
            Option.bind_some,Option.pure_def]
          exact run
        · rw [firstOnly]
          apply Recorded.cons valid step
          simpa only [cand,row] using hist

/-- The preflight result of the checked scanner suffices for the real
positive-parent saving loop. No distinct-occurrence hypothesis is needed:
a repeated live clause is saved only on its first occurrence. -/
theorem save_reserved {l a pivot first limit scanFuel fuel w plan}
    (g : Geometry l a.size) (range : first≤limit)
    (sparse : limit.toNat-first.toNat≤BVE_OCCURRENCE_CAP.toNat) (scanEnough : limit.toNat-first.toNat<scanFuel)
    (r : Interval l a first (limit.toNat-first.toNat) w) (enough : limit.toNat-first.toNat+w<fuel)
    (scan : sat_positive_parents l a first limit scanFuel=some (plan,a))
    (reserved : plan.end_≤l.store_cap.toUInt64) :
    ∃ out, sat_save_positive_parents l a pivot first limit true fuel=some (true,out) ∧
      Recorded l pivot a (firstOnly (candidates l a first (limit.toNat-first.toNat))) out := by
  obtain ⟨p,scanned,_,costeq⟩ := reservation l a first limit scanFuel range sparse scanEnough
  rw [scan] at scanned
  cases (congrArg Prod.fst (Option.some.inj scanned))
  have reserve : (used l a).toNat+cost (candidates l a first (limit.toNat-first.toNat))≤l.store_cap.toNat := by
    rw [UInt64.le_iff_toNat_le,UInt32.toNat_toUInt64,costeq] at reserved
    simpa only [cost,widths] using reserved
  have le := UInt32.le_iff_toNat_le.mp range
  obtain ⟨out,run,hist⟩ := run_loop (pivot:=pivot) (limit:=limit) g r (by omega) enough reserve
  exact ⟨out,by simp only [sat_save_positive_parents,bind,Option.bind,run,Option.pure_def],hist⟩

/-- For duplicate-free live occurrences, the final cursor reaches the planner's
end exactly. With duplicates the planner safely reserves their space again. -/
theorem exact_reserved_cursor {l a pivot first limit scanFuel plan out}
    (g : Geometry l a.size) (range : first≤limit)
    (sparse : limit.toNat-first.toNat≤BVE_OCCURRENCE_CAP.toNat) (enough : limit.toNat-first.toNat<scanFuel)
    (scan : sat_positive_parents l a first limit scanFuel=some (plan,a))
    (recorded : Recorded l pivot a (firstOnly (candidates l a first (limit.toNat-first.toNat))) out)
    (distinct : ((candidates l a first (limit.toNat-first.toNat)).map Row.id).Nodup) :
    (used l out).toNat=plan.end_.toNat := by
  obtain ⟨_,run,_,end_⟩ := reservation l a first limit scanFuel range sparse enough
  rw [scan] at run
  cases (congrArg Prod.fst (Option.some.inj run))
  rw [firstOnly_of_distinct distinct] at recorded
  simpa only [end_,cost,widths] using recorded.cursor g

end Oak.SATPropagation.EliminationGroup
