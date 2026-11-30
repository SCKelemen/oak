import Oak.SATReduceLocks
import Oak.SATRecordCopy

/-! In-place compaction of the clause descriptors and literal store. The
physical loop is projected from the checked body of `sat_delete_marked`. -/

namespace Oak.SATPropagation.Compaction

open Oak Backtrack

inductive Region where
  | starts | lengths | ids | literals | remap | lock | activity
  deriving DecidableEq, Repr

def base (l : SatLayout) : Region → UInt32
  | .starts => l.starts_at | .lengths => l.lengths_at | .ids => l.ids_at
  | .literals => l.store_at | .remap => l.remap_at | .lock => l.lock_at | .activity => l.cact_at

def cap (l : SatLayout) : Region → Nat
  | .literals => l.store_cap.toNat | _ => l.clause_cap.toNat

abbrev addr (l : SatLayout) (r : Region) (i : Nat) := (base l r).toNat+i
def read (l : SatLayout) (a : Array UInt32) (r : Region) (i : Nat) := a.getD (addr l r i) 0

structure Physical (l : SatLayout) (a : Array UInt32) : Prop where
  ordered : l.starts_at.toNat+l.clause_cap.toNat ≤ l.lengths_at.toNat ∧
    l.lengths_at.toNat+l.clause_cap.toNat ≤ l.ids_at.toNat ∧
    l.ids_at.toNat+l.clause_cap.toNat ≤ l.store_at.toNat ∧
    l.store_at.toNat+l.store_cap.toNat ≤ l.remap_at.toNat ∧
    l.remap_at.toNat+l.clause_cap.toNat ≤ l.lock_at.toNat ∧
    l.lock_at.toNat+l.clause_cap.toNat ≤ l.cact_at.toNat ∧
    l.cact_at.toNat+l.clause_cap.toNat ≤ l.state_at.toNat
  room : heapCountAt l < a.size
  noWrap : heapCountAt l < 2^32

theorem allocated {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout} (a : Array UInt32)
    (ok : Oak.CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : sat_layout vars clauses store record fuel = some l) (size : l.total.toNat ≤ a.size) :
    Physical l a := by
  obtain ⟨layout, room⟩ := Backtrack.allocated a ok made size
  refine ⟨?_,room,layout.stateNoWrap⟩
  have budget := (Oak.SolverAllocation.sat_admitted vars clauses store record fuel).mp ok
  unfold Oak.SolverAllocation.satWords at budget
  simp only [sat_layout, Option.pure_def, Option.some.injEq] at made
  subst l
  simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.mod_eq_of_lt]
  omega

private theorem located {l m} (p : Physical l m) (r : Region) {i} (hi : i < cap l r) :
    l.starts_at.toNat ≤ addr l r i ∧ addr l r i < l.state_at.toNat := by
  obtain ⟨a,b,c,d,e,f,g⟩ := p.ordered
  cases r <;> simp only [addr,base,cap] at * <;> omega

private theorem different {l m} (p : Physical l m) {r s : Region} {i j}
    (hi : i < cap l r) (hj : j < cap l s) (ne : r ≠ s) : addr l r i ≠ addr l s j := by
  obtain ⟨a,b,c,d,e,f,g⟩ := p.ordered
  cases r <;> cases s <;> simp only [addr,base,cap] at * <;> first | contradiction | omega

private theorem address {l m} (p : Physical l m) (r : Region) {i : UInt32} (hi : i.toNat < cap l r) :
    (base l r+i).toNat = addr l r i.toNat :=
  addAddr _ _ (Nat.lt_trans (located p r hi).2 l.state_at.toNat_lt)

private theorem addressRoom {l m} (p : Physical l m) (r : Region) {i} (hi : i < cap l r) :
    addr l r i < m.size := by
  have bound := (located p r hi).2; have room := p.room; unfold heapCountAt at room; omega

private def write (l : SatLayout) (a : Array UInt32) (r : Region) (i : Nat) (v : UInt32) :=
  a.setIfInBounds (addr l r i) v

private theorem write_read {l m a} (p : Physical l m) (size : a.size=m.size) {r s : Region} {i j}
    (hi : i < cap l r) (hj : j < cap l s) (v : UInt32) :
    read l (write l a r i v) s j = if r=s ∧ i=j then v else read l a s j := by
  rw [read,write,readWrite _ _ _ _ (size ▸ addressRoom p r hi)]
  by_cases same : r = s
  · subst s; simp [addr, eq_comm,read]
  · simp only [same, false_and, if_false, if_neg (Ne.symm (different p hi hj same)),read]

-- The input snapshot is safe even when the destination overlaps its source:
-- the next source word is at or beyond the end of the already written prefix.
theorem copy_loop {l m} (p : Physical l m) (dest source len j : UInt32) (fuel : Nat)
    (left : dest.toNat ≤ source.toNat) (span : source.toNat+len.toNat ≤ l.store_cap.toNat)
    (inside : j.toNat ≤ len.toNat) (enough : len.toNat-j.toNat < fuel) :
    sat_compact_clauses_pass.loop2 l
      (RecordCopy.copy m (addr l .literals source.toNat) (addr l .literals dest.toNat) j.toNat)
      dest source len j fuel =
      some (RecordCopy.copy m (addr l .literals source.toNat) (addr l .literals dest.toNat) len.toNat,len) := by
  induction fuel generalizing j with
  | zero => omega
  | succ f ih =>
    by_cases more : j < len
    · have hj : j.toNat < len.toNat := more
      obtain ⟨_,_,_,before,_,_,_⟩ := p.ordered
      have rem := l.remap_at.toNat_lt
      have top := len.toNat_lt
      have addr2 (off : UInt32) (h : off.toNat ≤ source.toNat) :
          ((l.store_at+off)+j).toNat = addr l .literals off.toNat+j.toNat := by
        have baseEq := addAddr l.store_at off (by omega)
        rw [addAddr _ _ (by rw [baseEq]; omega),baseEq]; rfl
      have room := addressRoom p .literals (i := dest.toNat+j.toNat) (by change _ < l.store_cap.toNat; omega)
      have initial :
          (RecordCopy.copy m (addr l .literals source.toNat) (addr l .literals dest.toNat) j.toNat).getD
            (addr l .literals source.toNat+j.toNat) 0 = m.getD (addr l .literals source.toNat+j.toNat) 0 := by
        rw [RecordCopy.copy_read _ _ _ _ _ (by unfold addr at *; omega),RecordCopy.prefixWord,
          if_neg (by unfold addr; omega)]
      have inc : (j+1).toNat = j.toNat+1 := addAddr j 1 (by change j.toNat+1<2^32; omega)
      have tail := ih (j+1) (by rw [inc]; omega) (by rw [inc]; omega)
      rw [inc,RecordCopy.copy] at tail
      simpa only [sat_compact_clauses_pass.loop2,more,decide_true,if_true,addr2 dest left,addr2 source (Nat.le_refl _),initial] using tail
    · have same : j=len := UInt32.toNat_inj.mp (by have : ¬ j.toNat<len.toNat := more; omega)
      subst j; simp [sat_compact_clauses_pass.loop2]

abbrev keptAt (l : SatLayout) (m : Array UInt32) (i : Nat) := read l m .lock i ≠ 2
abbrev width (l : SatLayout) (m : Array UInt32) (i : Nat) := (read l m .lengths i).toNat
abbrev start (l : SatLayout) (m : Array UInt32) (i : Nat) := (read l m .starts i).toNat

/-- A prefix sum over exactly those original rows whose lock is not 2. -/
def sumKept (l : SatLayout) (m : Array UInt32) (weight : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if keptAt l m i then sumKept l m weight i + weight i else sumKept l m weight i

abbrev rank (l : SatLayout) (m : Array UInt32) := sumKept l m (fun _ => 1)
abbrev packed (l : SatLayout) (m : Array UInt32) := sumKept l m (width l m)

private theorem mono {l m w i j} (h : i≤j) : sumKept l m w i ≤ sumKept l m w j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [sumKept]; split <;> omega

private theorem past {l m w i j} (h : i<j) (k : keptAt l m i) :
    sumKept l m w i+w i ≤ sumKept l m w j := by
  have h' := mono (l := l) (m := m) (w := w) (Nat.succ_le_of_lt h)
  simpa only [sumKept, if_pos k] using h'

theorem rank_le (l m i) : rank l m i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => unfold rank at *; rw [sumKept]; split <;> omega

structure Ready (l : SatLayout) (m : Array UInt32) (n : UInt32) : Prop where
  physical : Physical l m
  count : n.toNat ≤ l.clause_cap.toNat
  spans : ∀ i, i<n.toNat → start l m i+width l m i ≤ l.store_cap.toNat
  sorted : ∀ i, i+1<n.toNat → start l m i+width l m i ≤ start l m (i+1)

private theorem sliding {l m n} (r : Ready l m n) {i} (hi : i<n.toNat) : packed l m i ≤ start l m i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := ih (by omega)
    have s := r.sorted i hi
    unfold packed at *; rw [sumKept]; split <;> omega

private def header : Region → Bool
  | .starts | .lengths | .ids | .activity => true | _ => false

private def headerWord (l : SatLayout) (m : Array UInt32) (i u : Nat) : Region → UInt32
  | .starts => UInt32.ofNat u | .activity => read l m .activity i / 2 | t => read l m t i

private def copied (l : SatLayout) (a : Array UInt32) (u s n : Nat) :=
  RecordCopy.copy a (addr l .literals s) (addr l .literals u) n

private theorem copy_read {l m a} (p : Physical l m) (size : a.size=m.size) {u s n : Nat}
    (left : u≤s) (span : s+n ≤ l.store_cap.toNat) {t x} (hx : x<cap l t) :
    read l (copied l a u s n) t x =
      if t=.literals ∧ u≤x ∧ x<u+n then read l a .literals (s+(x-u)) else read l a t x := by
  have room := p.room; unfold heapCountAt at room
  obtain ⟨_,_,_,sr,rl,la,cs⟩ := p.ordered
  have fits : addr l .literals u+n ≤ a.size := by change l.store_at.toNat+u+n ≤ a.size; omega
  rw [read,copied,RecordCopy.copy_read _ _ _ _ _ fits,RecordCopy.prefixWord]
  by_cases literal : t=.literals
  · subst t
    simp only [true_and]
    by_cases hit : u≤x ∧ x<u+n
    · rw [if_pos hit,if_pos (by unfold addr; omega)]
      congr 1; unfold addr; omega
    · rw [if_neg hit,if_neg (by unfold addr; omega)]; rfl
  · have miss : ¬(addr l .literals u ≤ addr l t x ∧ addr l t x < addr l .literals u+n) := by
      intro ⟨lo,hi⟩
      let j := addr l t x-(base l .literals).toNat
      have eq : addr l .literals j=addr l t x := by dsimp [j,addr] at *; omega
      have hj : j<cap l .literals := by dsimp [j,addr,cap] at *; omega
      exact different p hx hj literal eq.symm
    rw [if_neg miss, if_neg (fun h => literal h.1)]; rfl

private def move (l : SatLayout) (a : Array UInt32) (i k u : Nat) : Array UInt32 :=
  let b := copied l a u (start l a i) (width l a i)
  let b := write l b .starts k (UInt32.ofNat u)
  let b := write l b .lengths k (read l a .lengths i)
  let b := write l b .ids k (read l a .ids i)
  let b := write l b .activity k (read l a .activity i / 2)
  write l b .remap i (UInt32.ofNat k)

private theorem move_read {l m a} (p : Physical l m) (size : a.size=m.size) {i k u : Nat}
    (hi : i<l.clause_cap.toNat) (hk : k<l.clause_cap.toNat)
    (left : u ≤ start l a i) (span : start l a i+width l a i ≤ l.store_cap.toNat)
    {t x} (valid : x<cap l t) :
    read l (move l a i k u) t x =
      if t=.remap ∧ x=i then UInt32.ofNat k
      else if header t ∧ x=k then headerWord l a i u t
      else if t=.literals ∧ u≤x ∧ x<u+width l a i then read l a .literals (start l a i+(x-u))
      else read l a t x := by
  let b := copied l a u (start l a i) (width l a i)
  let h := write l b .starts k (UInt32.ofNat u)
  let w := write l h .lengths k (read l a .lengths i)
  let d := write l w .ids k (read l a .ids i)
  let v := write l d .activity k (read l a .activity i / 2)
  have bs : b.size=m.size := by simp only [b,copied,RecordCopy.copy_size,size]
  have hs : h.size=m.size := by simp only [h,write,Array.size_setIfInBounds,bs]
  have ws : w.size=m.size := by simp only [w,write,Array.size_setIfInBounds,hs]
  have ds : d.size=m.size := by simp only [d,write,Array.size_setIfInBounds,ws]
  have vs : v.size=m.size := by simp only [v,write,Array.size_setIfInBounds,ds]
  change read l (write l v .remap i (UInt32.ofNat k)) t x = _
  rw [write_read p vs (show i<cap l .remap from hi) valid]
  dsimp only [v]; rw [write_read p ds (show k<cap l .activity from hk) valid]
  dsimp only [d]; rw [write_read p ws (show k<cap l .ids from hk) valid]
  dsimp only [w]; rw [write_read p hs (show k<cap l .lengths from hk) valid]
  dsimp only [h]; rw [write_read p bs (show k<cap l .starts from hk) valid]
  dsimp only [b]; rw [copy_read p size left span valid]
  cases t <;> simp [header,headerWord,eq_comm]

private def frontier (l : SatLayout) (m : Array UInt32) (i : Nat) : Region → Nat
  | .literals => packed l m i | .lock => 0 | .remap => i | _ => rank l m i

/-- The clause tables and packed store lie on either side of watch and
scratch storage. None of the compaction writes touches this middle gap. -/
private abbrev Outside (l : SatLayout) (q : Nat) :=
  q<l.starts_at.toNat ∨ l.state_at.toNat≤q ∨
    (l.store_at.toNat+l.store_cap.toNat ≤ q ∧ q < l.remap_at.toNat)

private theorem outside_addr {l m} (p : Physical l m) {q} (away : Outside l q)
    (t : Region) (i : Nat) (hi : i<cap l t) : addr l t i ≠ q := by
  obtain ⟨a,b,c,d,e,f,g⟩ := p.ordered
  cases t <;> simp only [Outside,addr,base,cap] at * <;> omega

private structure Stage (l : SatLayout) (m a : Array UInt32) (i : Nat) : Prop where
  size : a.size=m.size
  outside : ∀ q, Outside l q → a.getD q 0=m.getD q 0
  future : ∀ t x, frontier l m i t ≤ x → x<cap l t → read l a t x=read l m t x
  table : ∀ c, c<i → read l a .remap c=if keptAt l m c then UInt32.ofNat (rank l m c) else SAT_NONE
  rows : ∀ c, c<i → keptAt l m c → ∀ t, header t → read l a t (rank l m c)=headerWord l m c (packed l m c) t
  words : ∀ c, c<i → keptAt l m c → ∀ j, j<width l m c →
    read l a .literals (packed l m c+j)=read l m .literals (start l m c+j)

private theorem empty (l m) : Stage l m m 0 :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, by omega, by omega, by omega⟩

private theorem headerFuture {l m a i} (s : Stage l m a i) (hi : i<l.clause_cap.toNat) :
    ∀ t, header t → read l a t i = read l m t i := by
  intro t ht; apply s.future
  · cases t <;> first | exact rank_le .. | contradiction
  · cases t <;> first | exact hi | contradiction

private theorem move_outside {l m a} (p : Physical l m) (size : a.size=m.size) {i k u}
    (hi : i<l.clause_cap.toNat) (hk : k<l.clause_cap.toNat)
    (left : u ≤ start l a i) (span : start l a i+width l a i ≤ l.store_cap.toNat)
    {q} (away : Outside l q) : (move l a i k u).getD q 0 = a.getD q 0 := by
  have ne (t : Region) (x : Nat) (hx : x<cap l t) : addr l t x ≠ q := outside_addr p away t x hx
  obtain ⟨_,_,beforeLo,beforeHi,rl,la,cs⟩ := p.ordered
  have room := p.room; unfold heapCountAt at room
  have bounds := p.ordered
  simp only [move,write,readAway _ (ne .remap i hi),readAway _ (ne .activity k hk),
    readAway _ (ne .ids k hk),readAway _ (ne .lengths k hk),readAway _ (ne .starts k hk),copied]
  have fits : addr l .literals u + width l a i ≤ a.size := by change l.store_at.toNat+u+width l a i ≤ a.size; omega
  rw [RecordCopy.copy_read _ _ _ _ _ fits,RecordCopy.prefixWord,if_neg]
  obtain ⟨ab,bc,cd,de,ef,fg,gh⟩ := bounds
  change ¬(l.store_at.toNat+u ≤ q ∧ q<l.store_at.toNat+u+width l a i)
  unfold Outside at away; omega

private theorem keepRank {l m i} (k : keptAt l m i) : rank l m (i+1)=rank l m i+1 := by
  unfold rank; rw [sumKept,if_pos k]

private theorem keepPacked {l m i} (k : keptAt l m i) : packed l m (i+1)=packed l m i+width l m i := by
  unfold packed; rw [sumKept,if_pos k]

private theorem skipRank {l m i} (k : ¬keptAt l m i) : rank l m (i+1)=rank l m i := by
  unfold rank; rw [sumKept,if_neg k]

private theorem skipPacked {l m i} (k : ¬keptAt l m i) : packed l m (i+1)=packed l m i := by
  unfold packed; rw [sumKept,if_neg k]

private theorem skip {l m a n i} (r : Ready l m n) (s : Stage l m a i) (live : i<n.toNat)
    (drop : ¬keptAt l m i) : Stage l m (write l a .remap i SAT_NONE) (i+1) := by
  have capI := Nat.lt_of_lt_of_le live r.count
  have w {t x} (hx : x<cap l t) := write_read r.physical s.size (show i<cap l .remap from capI) hx SAT_NONE
  refine ⟨by simpa only [write, Array.size_setIfInBounds] using s.size, ?_, ?_, ?_, ?_, ?_⟩
  · intro q away
    exact (readAway _ (outside_addr r.physical away .remap i capI)).trans (s.outside q away)
  · intro t x later valid
    rw [w valid,if_neg]; apply s.future _ _ _ valid
    · cases t <;> simp only [frontier,skipRank drop,skipPacked drop] at later ⊢ <;> omega
    · rintro ⟨rfl,eq⟩
      change i+1 ≤ x at later
      omega
  · intro c hc
    rw [w (show c<cap l .remap by change c<l.clause_cap.toNat; omega)]
    by_cases eq : i=c
    · subst c; simp only [and_self,if_true,if_neg drop]
    · simp only [true_and,if_neg eq]; exact s.table c (by omega)
  · intro c hc keep t ht
    have old : c<i := by have diff : c≠i := fun eq => drop (eq ▸ keep); omega
    have rk := rank_le l m c
    have bounds : rank l m c<cap l t := by cases t <;> first | contradiction | change _<l.clause_cap.toNat; omega
    rw [w bounds,if_neg]; exact s.rows c old keep t ht
    rintro ⟨rfl,_⟩; contradiction
  · intro c hc keep j hj
    have old : c<i := by have diff : c≠i := fun eq => drop (eq ▸ keep); omega
    have left := sliding r (i := c) (by omega); have limit := r.spans c (by omega)
    rw [w (show packed l m c+j<cap l .literals by change _<l.store_cap.toNat; omega),if_neg (by simp)]
    exact s.words c old keep j hj

private theorem keep {l m a n i} (r : Ready l m n) (s : Stage l m a i) (live : i<n.toNat)
    (survives : keptAt l m i) : Stage l m (move l a i (rank l m i) (packed l m i)) (i+1) := by
  have hi := Nat.lt_of_lt_of_le live r.count
  have hk := Nat.lt_of_le_of_lt (rank_le l m i) hi
  have hdr := headerFuture s hi
  have source : start l a i=start l m i := congrArg UInt32.toNat (hdr .starts rfl)
  have length : width l a i=width l m i := congrArg UInt32.toNat (hdr .lengths rfl)
  have left : packed l m i≤start l a i := source ▸ sliding r live
  have span : start l a i+width l a i≤l.store_cap.toNat := by rw [source,length]; exact r.spans i live
  have step {t x} (hx : x<cap l t) := move_read r.physical s.size hi hk left span hx
  have limit := r.spans i live
  have slide := sliding r live
  refine ⟨by simpa only [move,write,copied,Array.size_setIfInBounds,RecordCopy.copy_size] using s.size, ?_, ?_, ?_, ?_, ?_⟩
  · intro q away; exact (move_outside r.physical s.size hi hk left span away).trans (s.outside q away)
  · intro t x later valid
    have old : frontier l m i t ≤ x := by
      cases t <;> simp only [frontier,keepRank survives,keepPacked survives] at * <;> omega
    rw [step valid,if_neg,if_neg,if_neg]; exact s.future t x old valid
    · rintro ⟨rfl,_,lt⟩; change packed l m (i+1) ≤ x at later; rw [keepPacked survives] at later; omega
    · rintro ⟨ht,rfl⟩
      cases t <;> first | contradiction | change rank l m (i+1) ≤ rank l m i at later; rw [keepRank survives] at later; omega
    · rintro ⟨rfl,eq⟩; change i+1 ≤ x at later; omega
  · intro c hc
    have bound : c<cap l .remap := by change c<l.clause_cap.toNat; omega
    rw [step bound]
    by_cases last : c=i
    · subst c; simp only [and_self,if_true,if_pos survives]
    · simp only [true_and,if_neg last,header,Bool.false_eq_true,false_and,if_false,reduceCtorEq]
      exact s.table c (by omega)
  · intro c hc k t ht
    have rk := rank_le l m c
    have bounds : rank l m c<cap l t := by cases t <;> first | contradiction | change _<l.clause_cap.toNat; omega
    have nr : t≠.remap := by rintro rfl; contradiction
    have nl : t≠.literals := by rintro rfl; contradiction
    rw [step bounds]
    simp only [nr,nl,false_and,if_false,ht,true_and]
    by_cases last : c=i
    · subst c; rw [if_pos rfl]
      cases t <;> first | contradiction | rfl | apply hdr _ rfl | exact congrArg (· / 2) (hdr .activity rfl)
    · have old : c<i := by omega
      have prev : rank l m c+1 ≤ rank l m i := past (w := fun _ => 1) old k
      rw [if_neg (show rank l m c≠rank l m i by omega)]
      exact s.rows c old k t ht
  · intro c hc k j hj
    have liveC : c<n.toNat := by omega
    have sc := sliding r liveC; have ec := r.spans c liveC
    have bound : packed l m c+j<cap l .literals := by change _<l.store_cap.toNat; omega
    rw [step bound]
    simp only [header,reduceCtorEq,Bool.false_eq_true,false_and,if_false,true_and,length,source]
    by_cases last : c=i
    · subst c
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      apply s.future _ _ _ (by change _<l.store_cap.toNat; omega)
      change packed l m i≤start l m i+j; omega
    · have old : c<i := by omega
      have prev : packed l m c+width l m c ≤ packed l m i := past old k
      rw [if_neg (by omega)]
      exact s.words c old k j hj

-- The Oak body reads the ID and activity after writing the first two
-- descriptor tables. Disjoint tables make those the original ID and score.
private def actualMove (l : SatLayout) (a : Array UInt32) (i k u : Nat) : Array UInt32 :=
  let b := copied l a u (start l a i) (width l a i)
  let b := write l b .starts k (UInt32.ofNat u)
  let b := write l b .lengths k (read l a .lengths i)
  let b := write l b .ids k (read l b .ids i)
  let b := write l b .activity k (read l b .activity i / 2)
  write l b .remap i (UInt32.ofNat k)

private theorem actualMove_eq {l m a} (p : Physical l m) (size : a.size=m.size) {i k u}
    (hi : i<l.clause_cap.toNat) (hk : k<l.clause_cap.toNat)
    (left : u≤start l a i) (span : start l a i+width l a i≤l.store_cap.toNat) :
    actualMove l a i k u=move l a i k u := by
  have away (t s : Region) (bound : k<cap l t) (valid : i<cap l s) (d : t≠s) (b : Array UInt32) (v : UInt32) :
      read l (write l b t k v) s i=read l b s i := readAway _ (different p bound valid d)
  have ci := copy_read p size left span (show i<cap l .ids from hi)
  have ca := copy_read p size left span (show i<cap l .activity from hi)
  simp only [reduceCtorEq,false_and,if_false] at ci ca
  simp only [actualMove,move,away .lengths .ids hk hi (by decide),away .starts .ids hk hi (by decide),
    away .ids .activity hk hi (by decide),away .lengths .activity hk hi (by decide),
    away .starts .activity hk hi (by decide),ci,ca]

private theorem loop {l m n} (r : Ready l m n) (fuel : Nat) (a : Array UInt32) (i k u : UInt32)
    (s : Stage l m a i.toNat) (ki : k.toNat=rank l m i.toNat) (ui : u.toNat=packed l m i.toNat)
    (inside : i.toNat≤n.toNat) (enough : n.toNat-i.toNat+l.store_cap.toNat < fuel) :
    ∃ out, sat_compact_clauses_pass.loop1 l a n k u i fuel =
      some (out,UInt32.ofNat (rank l m n.toNat), UInt32.ofNat (packed l m n.toNat),n) ∧ Stage l m out n.toNat := by
  induction fuel generalizing a i k u with
  | zero => omega
  | succ f ih =>
    by_cases more : i<n
    · have live : i.toNat<n.toNat := more
      have ci := Nat.lt_of_lt_of_le live r.count
      have ck : k.toNat<l.clause_cap.toNat := ki ▸ Nat.lt_of_le_of_lt (rank_le ..) ci
      have idx : (i+1).toNat=i.toNat+1 := addAddr i 1 (by change i.toNat+1<2^32; have := n.toNat_lt; omega)
      have al := address r.physical .lock (i := i) ci
      have lock : a.getD (l.lock_at+i).toNat 0=read l m .lock i.toNat :=
        al ▸ s.future .lock i.toNat (Nat.zero_le _) ci
      have ar : (l.remap_at+i).toNat=addr l .remap i.toNat := address r.physical .remap ci
      by_cases survives : keptAt l m i.toNat
      · have hdr := headerFuture s ci
        have ns : start l a i.toNat=start l m i.toNat := congrArg UInt32.toNat (hdr .starts rfl)
        have nl : width l a i.toNat=width l m i.toNat := congrArg UInt32.toNat (hdr .lengths rfl)
        have left : u.toNat≤start l a i.toNat := by rw [ui,ns]; exact sliding r live
        have span : start l a i.toNat+width l a i.toNat≤l.store_cap.toNat := by rw [ns,nl]; exact r.spans _ live
        have inMem : Physical l a := ⟨r.physical.ordered,s.size ▸ r.physical.room,r.physical.noWrap⟩
        have copiedRun := copy_loop inMem u (read l a .starts i.toNat) (read l a .lengths i.toNat) 0 f
          left span (Nat.zero_le _) (by change width l a i.toNat - 0 < f; omega)
        change sat_compact_clauses_pass.loop2 l a u (read l a .starts i.toNat) (read l a .lengths i.toNat) 0 f =
          some (copied l a u.toNat (start l a i.toNat) (width l a i.toNat), read l a .lengths i.toNat) at copiedRun
        have aStart : (l.starts_at+i).toNat=addr l .starts i.toNat := address r.physical .starts ci
        have aLen : (l.lengths_at+i).toNat=addr l .lengths i.toNat := address r.physical .lengths ci
        have kStart : (l.starts_at+k).toNat=addr l .starts k.toNat := address r.physical .starts ck
        have kLen : (l.lengths_at+k).toNat=addr l .lengths k.toNat := address r.physical .lengths ck
        have kId : (l.ids_at+k).toNat=addr l .ids k.toNat := address r.physical .ids ck
        have kAct : (l.cact_at+k).toNat=addr l .activity k.toNat := address r.physical .activity ck
        have iId : (l.ids_at+i).toNat=addr l .ids i.toNat := address r.physical .ids ci
        have iAct : (l.cact_at+i).toNat=addr l .activity i.toNat := address r.physical .activity ci
        have kc : (k+1).toNat=k.toNat+1 := addAddr k 1 (by change k.toNat+1<2^32; have := l.clause_cap.toNat_lt; omega)
        have uc : (u+read l a .lengths i.toNat).toNat=u.toNat+width l a i.toNat :=
          addAddr _ _ (by change u.toNat+width l a i.toNat<2^32; have := l.store_cap.toNat_lt; omega)
        have next := keep r s live survives
        rw [← idx,← ki,← ui,← actualMove_eq r.physical s.size ci ck left span] at next
        obtain ⟨out,tail,post⟩ := ih _ (i+1) (k+1) (u+read l a .lengths i.toNat) next
          (by rw [kc,idx,keepRank survives,ki]) (by rw [uc,idx,keepPacked survives,ui,nl])
          (by rw [idx]; omega) (by rw [idx]; omega)
        refine ⟨out,?_,post⟩
        rw [sat_compact_clauses_pass.loop1]
        simp only [more,decide_true,if_true,lock,bne_iff_ne.mpr survives,aStart,aLen]
        simp only [read] at copiedRun
        simp only [copiedRun,bind,Option.bind,Option.pure_def,kStart,kLen,kId,kAct,iId,iAct,ar]
        simpa only [actualMove,write,read,UInt32.ofNat_toNat] using tail
      · have eq : read l m .lock i.toNat=2 := Classical.not_not.mp survives
        have next := skip r s live survives
        rw [← idx] at next
        obtain ⟨out,tail,post⟩ := ih _ (i+1) k u next
          (by rw [idx,skipRank survives,ki]) (by rw [idx,skipPacked survives,ui]) (by rw [idx]; omega) (by rw [idx]; omega)
        exact ⟨out,by simpa only [sat_compact_clauses_pass.loop1,more,decide_true,if_true,lock,eq,
          show ((2 : UInt32) != 2)=false from rfl,Bool.false_eq_true,if_false,ar,bind,Option.bind,Option.pure_def,write] using tail,post⟩
    · obtain rfl : i=n := UInt32.toNat_inj.mp (by have : ¬i.toNat<n.toNat := more; omega)
      have keq : UInt32.ofNat (rank l m i.toNat)=k := ki ▸ UInt32.ofNat_toNat
      have ueq : UInt32.ofNat (packed l m i.toNat)=u := ui ▸ UInt32.ofNat_toNat
      exact ⟨a,by simp [sat_compact_clauses_pass.loop1,keq,ueq],s⟩

abbrev state (l : SatLayout) (a : Array UInt32) (i : Nat) := a.getD (l.state_at.toNat+i) 0

/-- The preprocessing decision reads the physical status and pending clause slots
    and leaves the complete arena intact. Clause index zero is a live index. -/
theorem preprocessing_guard {l m} (p : Physical l m) (fuel : Nat) :
    sat_preprocessing_open l m fuel =
      some ((state l m 8 == SAT_RUNNING && state l m 2 == SAT_NONE), m) := by
  have bound := p.noWrap
  unfold heapCountAt at bound
  have hs : (l.state_at + ST_STATUS).toNat = l.state_at.toNat + 8 := by
    apply addAddr; change l.state_at.toNat + 8 < 2^32; omega
  have hp : (l.state_at + ST_PENDING).toNat = l.state_at.toNat + 2 := by
    apply addAddr; change l.state_at.toNat + 2 < 2^32; omega
  simp [sat_preprocessing_open, sat_state, hs, hp, state]

/-- Skipping a preprocessing pass or its final compaction preserves every
    clause, certificate ID, and reason at its original address. The result is
    independent of which pass was selected or how many clauses it marked. -/
theorem pending_preserves_arena {l m} (p : Physical l m) (fuel : Nat)
    (closed : state l m 8 ≠ SAT_RUNNING ∨ state l m 2 ≠ SAT_NONE)
    (selected : Bool) (pass : Array UInt32 → Option (Unit × Array UInt32)) :
    (do let (allow, arena) ← sat_preprocessing_open l m fuel
        if selected && allow then pass arena else pure ((), arena)) = some ((), m) := by
  rw [preprocessing_guard p]
  have blocked : (state l m 8 == SAT_RUNNING && state l m 2 == SAT_NONE) = false := by
    simpa only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] using closed
  rw [blocked]
  simp

private def publish (l : SatLayout) (a : Array UInt32) (n k u : UInt32) :=
  ((a.setIfInBounds (l.state_at.toNat+0) k).setIfInBounds (l.state_at.toNat+1) u).setIfInBounds
    (l.state_at.toNat+20) (state l a 20 + (n-k))

private theorem published {l m a} (p : Physical l m) (size : a.size=m.size) (n k u : UInt32) (q : Nat) :
    (publish l a n k u).getD q 0 =
      if q=l.state_at.toNat+20 then state l a 20+(n-k)
      else if q=l.state_at.toNat+1 then u else if q=l.state_at.toNat+0 then k else a.getD q 0 := by
  have room := p.room; unfold heapCountAt at room
  let b := a.setIfInBounds (l.state_at.toNat+0) k
  let d := b.setIfInBounds (l.state_at.toNat+1) u
  have sb : b.size=m.size := by simp [b,size]
  have sd : d.size=m.size := by simp [d,sb]
  change (d.setIfInBounds _ _).getD q 0=_
  rw [readWrite d _ _ _ (by omega)]
  dsimp only [d]; rw [readWrite b _ _ _ (by omega)]
  dsimp only [b]; rw [readWrite a _ _ _ (by omega)]

/-- Stable ranks and tightly packed literal prefixes computed from the input
locks. The read frame for state and the region below descriptors includes
each live trail word and every reason. The deletion counter uses UInt32
arithmetic just as the production routine does. -/
structure Compacted (l : SatLayout) (m out : Array UInt32) (n : UInt32) : Prop where
  size : out.size=m.size
  below : ∀ q, q<l.starts_at.toNat → out.getD q 0=m.getD q 0
  gap : ∀ q, l.store_at.toNat+l.store_cap.toNat ≤ q → q<l.remap_at.toNat → out.getD q 0=m.getD q 0
  stateFrame : ∀ j, j≠0 → j≠1 → j≠20 → state l out j=state l m j
  count : state l out 0=UInt32.ofNat (rank l m n.toNat)
  used : state l out 1=UInt32.ofNat (packed l m n.toNat)
  deleted : state l out 20=state l m 20+(n-UInt32.ofNat (rank l m n.toNat))
  mapping : ∀ i, i<n.toNat → read l out .remap i=if keptAt l m i then UInt32.ofNat (rank l m i) else SAT_NONE
  starts : ∀ i, i<n.toNat → keptAt l m i → read l out .starts (rank l m i)=UInt32.ofNat (packed l m i)
  lengths : ∀ i, i<n.toNat → keptAt l m i → read l out .lengths (rank l m i)=read l m .lengths i
  ids : ∀ i, i<n.toNat → keptAt l m i → read l out .ids (rank l m i)=read l m .ids i
  activity : ∀ i, i<n.toNat → keptAt l m i → read l out .activity (rank l m i)=read l m .activity i / 2
  literals : ∀ i, i<n.toNat → keptAt l m i → ∀ j, j<width l m i →
    read l out .literals (packed l m i+j)=read l m .literals (start l m i+j)

/-- Every live output descriptor has a kept input row at that rank. This
also covers zero-width rows, which increment the rank without moving the
literal-store frontier. -/
private theorem rank_origin {l m} (n k : Nat) (live : k < rank l m n) :
    ∃ i, i < n ∧ keptAt l m i ∧ rank l m i = k := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases kept : keptAt l m n
    · rw [keepRank kept] at live
      by_cases last : rank l m n = k
      · exact ⟨n,Nat.lt_succ_self _,kept,last⟩
      · obtain ⟨i,hi,hk,hr⟩ := ih (by omega)
        exact ⟨i,Nat.lt_succ_of_lt hi,hk,hr⟩
    · rw [skipRank kept] at live
      obtain ⟨i,hi,hk,hr⟩ := ih live
      exact ⟨i,Nat.lt_succ_of_lt hi,hk,hr⟩

theorem Compacted.count_nat {l m out n} (done : Compacted l m out n) :
    (state l out 0).toNat = rank l m n.toNat := by
  rw [done.count]
  change _ % 2^32 = _
  apply Nat.mod_eq_of_lt
  have := rank_le l m n.toNat
  have := n.toNat_lt
  omega

/-- Every surviving reason maps into the newly published live prefix. -/
theorem Compacted.live_rank {l m out n} (done : Compacted l m out n) {c : UInt32}
    (live : c.toNat < n.toNat) (kept : keptAt l m c.toNat) :
    (ReasonRemap.mapped l out c).toNat < (state l out 0).toNat := by
  have last := n.toNat_lt
  have valid : c ≠ SAT_NONE := by intro eq; rw [eq] at live; change 4294967295 < n.toNat at live; omega
  have bound := past (w := fun _ => 1) live kept
  change rank l m c.toNat + 1 ≤ rank l m n.toNat at bound
  have small := rank_le l m n.toNat
  have mapped := done.mapping c.toNat live
  rw [if_pos kept] at mapped
  change out.getD (l.remap_at.toNat+c.toNat) 0 = _ at mapped
  rw [ReasonRemap.mapped,if_neg valid,mapped,done.count_nat]
  change rank l m c.toNat % 2^32 < _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The surviving row's literals, width and packed start all refer to the
same original row. This is a backward lookup for an arbitrary output row. -/
theorem Compacted.row_origin {l m out n} (r : Ready l m n) (done : Compacted l m out n) (k : Nat)
    (live : k < (state l out 0).toNat) :
    ∃ i, i < n.toNat ∧ keptAt l m i ∧ rank l m i = k ∧
      start l out k = packed l m i ∧ width l out k = width l m i ∧
      ∀ j, j < width l out k → read l out .literals (start l out k+j) = read l m .literals (start l m i+j) := by
  rw [done.count_nat] at live
  obtain ⟨i,hi,kept,rfl⟩ := rank_origin _ _ live
  have off := congrArg UInt32.toNat (done.starts i hi kept)
  have inside := sliding r hi
  have end_ := r.spans i hi
  have limit := l.store_cap.toNat_lt
  change start l out (rank l m i) = packed l m i % 2^32 at off
  rw [Nat.mod_eq_of_lt (by omega)] at off
  have widthEq : width l out (rank l m i) = width l m i := congrArg UInt32.toNat (done.lengths i hi kept)
  exact ⟨i,hi,kept,rfl,off,widthEq,fun j hj => by
    rw [off]; exact done.literals i hi kept j (by rwa [← widthEq])⟩

/-- Compaction produces sorted, bounded descriptors for its published count.
No descriptor validity assumption is needed on the post-compaction arena. -/
theorem Compacted.ready {l m out n} (r : Ready l m n) (done : Compacted l m out n) :
    Ready l out (state l out 0) := by
  have count := done.count_nat
  have room := r.physical.room
  refine ⟨⟨r.physical.ordered,by rw [done.size]; exact room,r.physical.noWrap⟩,
    count ▸ Nat.le_trans (rank_le l m n.toNat) r.count,?_,?_⟩
  · intro k hk
    obtain ⟨i,hi,_,_,hs,hw,_⟩ := done.row_origin r k hk
    rw [hs,hw]
    exact Nat.le_trans (Nat.add_le_add_right (sliding r hi) _) (r.spans i hi)
  · intro k hk
    obtain ⟨i,hi,kept,ri,si,wi,_⟩ := done.row_origin r k (by omega)
    obtain ⟨j,hj,_,rj,sj,_,_⟩ := done.row_origin r (k+1) hk
    have lt : i < j := by
      by_cases lt : i < j
      · exact lt
      have rev : j ≤ i := by omega
      have inv := mono (l := l) (m := m) (w := fun _ => 1) rev
      change rank l m j ≤ rank l m i at inv
      omega
    rw [si,wi,sj]
    exact past lt kept

theorem compact {l m n} (r : Ready l m n) (fuel : Nat) (enough : n.toNat+l.store_cap.toNat<fuel) :
    ∃ out, sat_compact_clauses_pass l m n fuel=some ((),out) ∧ Compacted l m out n := by
  obtain ⟨a,run,s⟩ := loop r fuel m 0 0 0 (empty l m) rfl rfl (Nat.zero_le _) (by simpa using enough)
  let k := UInt32.ofNat (rank l m n.toNat)
  let u := UInt32.ofNat (packed l m n.toNat)
  let out := publish l a n k u
  have noWrap := r.physical.noWrap; unfold heapCountAt at noWrap
  have addr0 := addAddr l.state_at ST_CLAUSES (by change l.state_at.toNat+0<2^32; omega)
  have addr1 := addAddr l.state_at ST_STORE_USED (by change l.state_at.toNat+1<2^32; omega)
  have addr20 := addAddr l.state_at ST_DELETED (by change l.state_at.toNat+20<2^32; omega)
  have reader (q : Nat) := published r.physical s.size n k u q
  have untouched {t x} (hx : x<cap l t) : read l out t x=read l a t x := by
    have here := located r.physical t hx
    change (publish l a n k u).getD (addr l t x) 0=a.getD (addr l t x) 0
    rw [reader,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have bound {i} (hi : i<n.toNat) : rank l m i<l.clause_cap.toNat :=
    Nat.lt_of_le_of_lt (rank_le ..) (Nat.lt_of_lt_of_le hi r.count)
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sat_compact_clauses_pass,run,bind,Option.bind,Option.pure_def,sat_state,sat_set,addr0,addr1,addr20]
    change some ((),_) = some ((),publish l a n k u)
    simp only [show ST_CLAUSES.toNat=0 from rfl, show ST_STORE_USED.toNat=1 from rfl,
      show ST_DELETED.toNat=20 from rfl, k,u,publish,state,readAway _ (show l.state_at.toNat+1≠l.state_at.toNat+20 by omega),
      readAway _ (show l.state_at.toNat+0≠l.state_at.toNat+20 by omega)]
  · simp only [out,publish,Array.size_setIfInBounds,s.size]
  · intro q h
    obtain ⟨aa,bb,cc,dd,ee,ff,gg⟩ := r.physical.ordered
    change (publish l a n k u).getD q 0=_
    rw [reader,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact s.outside q (Or.inl h)
  · intro q lo hi
    obtain ⟨_,_,_,_,remap,lock,activity⟩ := r.physical.ordered
    change (publish l a n k u).getD q 0=_
    rw [reader,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact s.outside q (.inr (.inr ⟨lo,hi⟩))
  · intro j j0 j1 j20
    change (publish l a n k u).getD _ 0=_
    rw [reader,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact s.outside _ (.inr (.inl (Nat.le_add_right _ _)))
  · change (publish l a n k u).getD _ 0=k
    rw [reader,if_neg (by omega),if_neg (by omega),if_pos rfl]
  · change (publish l a n k u).getD _ 0=u
    rw [reader,if_neg (by omega),if_pos rfl]
  · change (publish l a n k u).getD _ 0=state l m 20+(n-k)
    rw [reader,if_pos rfl,state,s.outside _ (.inr (.inl (show l.state_at.toNat≤l.state_at.toNat+20 by omega)))]
  · intro i hi; exact (untouched (t := .remap) (Nat.lt_of_lt_of_le hi r.count)).trans (s.table i hi)
  · intro i hi h; exact (untouched (t := .starts) (bound hi)).trans (s.rows i hi h .starts rfl)
  · intro i hi h; exact (untouched (t := .lengths) (bound hi)).trans (s.rows i hi h .lengths rfl)
  · intro i hi h; exact (untouched (t := .ids) (bound hi)).trans (s.rows i hi h .ids rfl)
  · intro i hi h; exact (untouched (t := .activity) (bound hi)).trans (s.rows i hi h .activity rfl)
  · intro i hi h j hj
    have slide := sliding r hi; have end_ := r.spans i hi
    exact (untouched (t := .literals) (show packed l m i+j<l.store_cap.toNat by omega)).trans (s.words i hi h j hj)

private theorem copy_more {l a u s n i fuel result} (extra : Nat)
    (run : sat_compact_clauses_pass.loop2 l a u s n i fuel = some result) :
    sat_compact_clauses_pass.loop2 l a u s n i (fuel+extra) = some result := by
  induction fuel generalizing a i with
  | zero => simp [sat_compact_clauses_pass.loop2] at run
  | succ f ih =>
    rw [Nat.succ_add,sat_compact_clauses_pass.loop2]
    rw [sat_compact_clauses_pass.loop2] at run
    split at run
    · rename_i inside; rw [if_pos inside]; exact ih run
    · rename_i stopped; rw [if_neg stopped]; exact run

private theorem rows_more {l a n k u i fuel result} (extra : Nat)
    (run : sat_compact_clauses_pass.loop1 l a n k u i fuel = some result) :
    sat_compact_clauses_pass.loop1 l a n k u i (fuel+extra) = some result := by
  induction fuel generalizing a i k u with
  | zero => simp [sat_compact_clauses_pass.loop1] at run
  | succ f ih =>
    rw [Nat.succ_add,sat_compact_clauses_pass.loop1]
    rw [sat_compact_clauses_pass.loop1] at run
    split at run
    · rename_i inside
      rw [if_pos inside]
      split at run
      · rename_i kept
        rw [if_pos kept]
        cases cp : sat_compact_clauses_pass.loop2 l a u (a.getD (l.starts_at+i).toNat 0)
            (a.getD (l.lengths_at+i).toNat 0) 0 f with
        | none => simp only [cp,Option.bind_eq_bind,Option.bind_none,reduceCtorEq] at run
        | some pair =>
          obtain ⟨b,j⟩ := pair
          simp only [cp,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at run
          simp only [copy_more extra cp,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
          exact ih run
      · rename_i dropped
        rw [if_neg dropped]
        exact ih run
    · rename_i finished
      rw [if_neg finished]; exact run

/-- Every returning run has the compacted representation and frames the gap,
even when the caller supplied less fuel than the worst-case totality bound. -/
theorem compacted_of_run {l m n out fuel} (r : Ready l m n)
    (run : sat_compact_clauses_pass l m n fuel = some ((),out)) : Compacted l m out n := by
  let extra := n.toNat+l.store_cap.toNat+1
  obtain ⟨other,complete,h⟩ := compact r (fuel+extra) (by dsimp [extra]; omega)
  have longer : sat_compact_clauses_pass l m n (fuel+extra) = some ((),out) := by
    cases rows : sat_compact_clauses_pass.loop1 l m n 0 0 0 fuel with
    | none => simp [sat_compact_clauses_pass,rows] at run
    | some result =>
      rcases result with ⟨a,k,u,c⟩
      simpa only [sat_compact_clauses_pass,rows_more extra rows,rows,sat_set,sat_state,
        Option.pure_def,Option.bind_eq_bind,Option.bind_some] using run
  rw [complete] at longer
  obtain rfl : other=out := (Prod.mk.inj (Option.some.inj longer)).2
  exact h

open WatchVisit.Semantics

/-- A surviving row keeps its decoded clause and its certificate ID. Its
new index is the number of preceding surviving rows. -/
theorem survivor {l m out n} (r : Ready l m n) (done : Compacted l m out n)
    (c : UInt32) (live : c.toNat<n.toNat) (kept : keptAt l m c.toNat) :
    let target := ReasonRemap.mapped l out c
    target=UInt32.ofNat (rank l m c.toNat) ∧ target≠SAT_NONE ∧ ClauseFits l out target ∧
      clauseAt l out target=clauseAt l m c ∧ read l out .ids target.toNat=read l m .ids c.toNat := by
  have inside := Nat.lt_of_lt_of_le live r.count
  have rankBound := Nat.lt_of_le_of_lt (rank_le l m c.toNat) inside
  have capMax := l.clause_cap.toNat_lt
  have notNone : c≠SAT_NONE := by intro same; subst c; change 4294967295<l.clause_cap.toNat at inside; omega
  have table := done.mapping _ live
  rw [if_pos kept] at table
  change out.getD (l.remap_at.toNat+c.toNat) 0=_ at table
  simp only [ReasonRemap.mapped,if_neg notNone,table]
  have rankNat : (UInt32.ofNat (rank l m c.toNat)).toNat=rank l m c.toNat := by
    change _ % 2^32 = _; apply Nat.mod_eq_of_lt; omega
  have startEq := done.starts _ live kept
  have widthEq := done.lengths _ live kept
  have slide := sliding r live; have end_ := r.spans _ live
  have smax := l.store_cap.toNat_lt
  have posNat : (UInt32.ofNat (packed l m c.toNat)).toNat=packed l m c.toNat := by
    change _ % 2^32 = _; apply Nat.mod_eq_of_lt; omega
  change out.getD (l.starts_at.toNat+rank l m c.toNat) 0=_ at startEq
  change out.getD (l.lengths_at.toNat+rank l m c.toNat) 0=m.getD (l.lengths_at.toNat+c.toNat) 0 at widthEq
  refine ⟨True.intro,?_,⟨by rw [rankNat]; exact rankBound, ?_⟩,?_,by rw [rankNat]; exact done.ids _ live kept⟩
  · intro same; have bad := congrArg UInt32.toNat same
    rw [rankNat] at bad; change rank l m c.toNat=4294967295 at bad; omega
  · rw [rankNat,startEq,posNat,widthEq]
    change packed l m c.toNat+width l m c.toNat≤l.store_cap.toNat; omega
  · simp only [clauseAt,rankNat,startEq,widthEq,posNat]
    congr 1
    unfold SATModel.rawClause
    apply List.map_congr_left
    intro j member
    simpa only [start,read,addr,base,Nat.add_assoc] using done.literals _ live kept j (List.mem_range.mp member)

/-- Compose compaction with reason remapping. Only liveness of the old
clause index and its surviving lock are required for each old non-decision;
the remap table and the equality of decoded clauses are consequences. -/
theorem kept_reasons {l m out n trail} (r : Ready l m n) (done : Compacted l m out n)
    (layout : Backtrack.Layout l) (count : SATEnqueue.trailCount l m=trail)
    (valid : TrailValid l m trail.toNat)
    (locks : ∀ i, i<trail.toNat → ReasonRemap.reason l m i≠SAT_NONE →
      (ReasonRemap.reason l m i).toNat<n.toNat ∧ keptAt l m (ReasonRemap.reason l m i).toNat) :
    ReasonRemap.KeptReasons l m out trail := by
  have lim := layout.trailLimit; have starts := layout.limitStarts
  have reasonPhase := layout.reasonPhase; have phaseHeap := layout.phaseHeap
  have hp := layout.heapBeforePos; have pt := layout.posBeforeTrail; have room := valid.fits
  have same (i : Nat) (hi : i<trail.toNat) : entry l out i=entry l m i :=
    done.below _ (by unfold SATEnqueue.trailSlot; omega)
  refine ⟨count,(done.stateFrame 3 (by decide) (by decide) (by decide)).trans count,same,?_,?_⟩
  · intro i hi; change out.getD (l.reason_at.toNat+(varOf (entry l out i)).toNat) 0=_
    rw [same i hi]
    have bound := valid.boundedVar i hi
    exact done.below _ (by omega)
  · intro i hi why
    obtain ⟨live,kept⟩ := locks i hi why
    obtain ⟨_,nonzero,fits,equal,_⟩ := survivor r done _ live kept
    exact ⟨nonzero,fits,equal⟩

/-- Between the lock scan and compaction, the deletion routine can emit its
text trace and append to its record region. These are the only preservation
facts about that intervening code needed by the composition. -/
structure TraceFrame (l : SatLayout) (marked input : Array UInt32) : Prop where
  low : ∀ q, q<l.cact_at.toNat → input.getD q 0=marked.getD q 0
  count : SATEnqueue.trailCount l input=SATEnqueue.trailCount l marked

/-- Connect the checked marking prefix, the trace handoff and compaction.
The historic clauses and reasons are those from before the lock scan. -/
theorem protected_reasons {l original marked m out} (locks : ReduceLocks.Ready l original)
    (policy : ReduceLocks.Protected l original marked) (trace : TraceFrame l marked m)
    (r : Ready l m (ReduceLocks.clauses l original)) (done : Compacted l m out (ReduceLocks.clauses l original)) :
    ReasonRemap.KeptReasons l original out (SATEnqueue.trailCount l original) := by
  obtain ⟨sl,li,is,sr,rl,lc,cs⟩ := r.physical.ordered
  have trail : (SATEnqueue.trailCount l original).toNat≤l.vars.toNat := locks.trail.fits
  have tr := locks.physical.layout.trailLimit; have ls := locks.physical.layout.limitStarts
  have cap0 := locks.capacity
  have low (q : Nat) (hq : q<l.lock_at.toNat) : m.getD q 0=original.getD q 0 :=
    (trace.low q (by omega)).trans (policy.read q (Or.inl hq))
  have word (i : Nat) (hi : i<(SATEnqueue.trailCount l original).toNat) : entry l out i=entry l original i := by
    exact (done.below _ (by unfold SATEnqueue.trailSlot; omega)).trans (low _ (by unfold SATEnqueue.trailSlot; omega))
  have reasonEq (i : Nat) (hi : i<(SATEnqueue.trailCount l original).toNat) :
      ReasonRemap.reason l out i=ReasonRemap.reason l original i := by
    have bound := locks.trail.boundedVar i hi; have a := locks.physical.layout.reasonPhase
    have b := locks.physical.layout.phaseHeap; have c := locks.physical.layout.heapBeforePos
    have d := locks.physical.layout.posBeforeTrail
    change out.getD (l.reason_at.toNat+(varOf (entry l out i)).toNat) 0=_
    rw [word i hi]
    exact (done.below _ (by omega)).trans (low _ (by omega))
  have current : SATEnqueue.trailCount l marked=SATEnqueue.trailCount l original :=
    policy.read _ (Or.inr (by change l.lock_at.toNat+_≤l.state_at.toNat+3; omega))
  refine ⟨rfl,(done.stateFrame 3 (by decide) (by decide) (by decide)).trans (trace.count.trans current),word, reasonEq, ?_⟩
  intro i hi why
  let c := ReasonRemap.reason l original i
  have live : c.toNat<(ReduceLocks.clauses l original).toNat := locks.liveID _ hi why
  obtain ⟨_,_,notDeleted⟩ := ReduceLocks.live_reason locks policy i hi why
  have survives : keptAt l m c.toNat := by
    change m.getD (l.lock_at.toNat+c.toNat) 0≠2
    rw [trace.low _ (by omega)]; exact notDeleted
  obtain ⟨_,valid,fits,same,_⟩ := survivor r done c live survives
  have oldStart := low (l.starts_at.toNat+c.toNat) (by omega)
  have oldLen := low (l.lengths_at.toNat+c.toNat) (by omega)
  refine ⟨valid,fits,same.trans ?_⟩
  change clauseAt l m c=clauseAt l original c
  simp only [clauseAt,← oldStart,← oldLen]
  congr 1
  unfold SATModel.rawClause
  apply List.map_congr_left
  intro j member
  have bound : j<width l m c.toNat := List.mem_range.mp member
  have span := r.spans _ live
  apply low
  change l.store_at.toNat + start l m c.toNat + j < l.lock_at.toNat
  omega

/-- Once compaction finishes, run the extracted reason remapper and recover
the original chronological antecedents without a table/old-clause assumption. -/
theorem protected_ordered {l original marked m out} (locks : ReduceLocks.Ready l original)
    (policy : ReduceLocks.Protected l original marked) (trace : TraceFrame l marked m)
    (r : Ready l m (ReduceLocks.clauses l original)) (done : Compacted l m out (ReduceLocks.clauses l original))
    (ordered : ReasonsOrdered l original) (fuel : Nat) (enough : (SATEnqueue.trailCount l original).toNat<fuel) :
    ∃ finalArena, sat_remap_reasons_pass l out (SATEnqueue.trailCount l original) fuel=some ((),finalArena) ∧
      ReasonRemap.Remapped l out finalArena (SATEnqueue.trailCount l original) ∧ ReasonsOrdered l finalArena := by
  have link := protected_reasons locks policy trace r done
  have ready : ReasonRemap.Ready l out (SATEnqueue.trailCount l original) := by
    obtain ⟨sl,li,is,sr,rl,lc,cs⟩ := r.physical.ordered
    have tr := locks.physical.layout.trailLimit; have ls := locks.physical.layout.limitStarts
    refine ⟨⟨locks.physical.layout,by omega,by omega,done.size ▸ r.physical.room⟩,
      ⟨locks.trail.fits,?_,?_⟩,?_⟩
    · intro i hi; rw [link.words i hi]; exact locks.trail.boundedVar _ hi
    · intro i j hi hj eq; rw [link.words i hi,link.words j hj] at eq
      exact locks.trail.unique _ _ hi hj eq
    · intro i hi why; rw [link.reasons i hi] at why ⊢
      exact Nat.lt_of_lt_of_le (locks.liveID i hi why) locks.capacity
  obtain ⟨a,run,result⟩ := ReasonRemap.completes ready fuel enough
  exact ⟨a,run,result,ReasonRemap.reasons_ordered ready result link ordered⟩

end Oak.SATPropagation.Compaction
