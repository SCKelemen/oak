import Oak.SATEliminationSpace
import Oak.SATBacktrackLayout

/-! Publication of a complete eliminated parent by the extracted Oak writer. -/
namespace Oak.SATPropagation.EliminationPush

open Backtrack EliminationSpace

abbrev startAt (l : SatLayout) (a : Array UInt32) (c : UInt32) := a.getD (l.starts_at+c).toNat 0
abbrev cursorAt (l : SatLayout) := (l.state_at+ST_ELIM_USED).toNat

/-- The source store, occurrence table, and descriptors all precede the
elimination stack. The cursor follows the entire stack. -/
structure Physical (l : SatLayout) (size : Nat) : Prop where
  assign : l.assign_at.toNat+l.vars.toNat≤l.store_at.toNat
  starts : l.starts_at.toNat+l.clause_cap.toNat≤l.elim_at.toNat
  lengths : l.lengths_at.toNat+l.clause_cap.toNat≤l.elim_at.toNat
  locks : l.lock_at.toNat+l.clause_cap.toNat≤l.elim_at.toNat
  occurrences : l.occ_list_at.toNat+l.store_cap.toNat≤l.elim_at.toNat
  store : l.store_at.toNat+l.store_cap.toNat≤l.elim_at.toNat
  stack : l.elim_at.toNat+l.store_cap.toNat≤l.state_at.toNat
  cursor : l.state_at.toNat+23< size
  noWrap : l.state_at.toNat+23<2^32

set_option maxHeartbeats 900000 in
theorem allocated {v c s r : UInt32} {f l size}
    (ok : Oak.CNFEmission.sat_allocation_fits v c s r f=some true)
    (made : sat_layout v c s r f=some l) (extent : l.total.toNat ≤ size) : Physical l size := by
  have budget := (Oak.SolverAllocation.sat_admitted v c s r f).mp ok
  have stateEnd := (Backtrack.regions budget made).2
  have top := l.total.toNat_lt
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by omega,by omega⟩ <;>
    simp only [sat_layout,Option.pure_def,Option.some.injEq] at made <;>
    subst l <;> unfold Oak.SolverAllocation.satWords at budget <;>
    simp (disch := omega) only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_ofNat,
      Nat.reducePow,Nat.mod_eq_of_lt] <;> omega

private theorem cursor_addr {l size} (p : Physical l size) : cursorAt l=l.state_at.toNat+23 :=
  addAddr _ _ p.noWrap

/-- Exact writes of a returning pass through the source copy loop. -/
private theorem copy_words {l a b u start n j last f}
    (p : Physical l a.size) (source : start.toNat+n.toNat≤l.store_cap.toNat)
    (space : u.toNat+n.toNat+2≤l.store_cap.toNat)
    (run : sat_push_eliminated.loop1 l a u start n j f=some (b,last)) :
    b.size=a.size ∧
    (∀ k, j.toNat≤k → k<n.toNat →
      b.getD (l.elim_at.toNat+u.toNat+k) 0 = a.getD (l.store_at.toNat+start.toNat+k) 0) ∧
    (∀ q, q<l.elim_at.toNat+u.toNat+j.toNat ∨ l.elim_at.toNat+u.toNat+n.toNat≤q →
      b.getD q 0=a.getD q 0) := by
  induction f generalizing a j with
  | zero => simp [sat_push_eliminated.loop1] at run
  | succ f ih =>
    have separated := p.store
    have limit := p.stack
    have nw := p.noWrap
    have cap := p.cursor
    by_cases inside : j<n
    · have lt := UInt32.lt_iff_toNat_lt.mp inside
      have dst := addAddr l.elim_at u (by omega)
      have dest := addAddr (l.elim_at+u) j (by rw [dst]; omega)
      have src := addAddr l.store_at start (by omega)
      have from_ := addAddr (l.store_at+start) j (by rw [src]; omega)
      have next : (j+1).toNat=j.toNat+1 := addAddr j 1 (by have := n.toNat_lt; change j.toNat+1<2^32;omega)
      simp only [sat_push_eliminated.loop1,inside,decide_true,ite_true,dest,dst,from_,src] at run
      obtain ⟨size,words,frame⟩ := ih (by simpa only [Array.size_setIfInBounds] using p) run
      rw [next] at words frame
      refine ⟨size.trans Array.size_setIfInBounds,?_,?_⟩
      · intro k lo hi
        by_cases same : k=j.toNat
        · subst k
          rw [frame _ (.inl (by omega)),readWrite _ _ _ _ (by omega),if_pos rfl]
        · rw [words _ (by omega) hi, readAway _ (by omega)]
      · intro q outside
        rw [frame q (by omega),readAway _ (by omega)]
    · simp only [sat_push_eliminated.loop1,inside,decide_false,Bool.false_eq_true,ite_false,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      have stop := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp inside)
      exact ⟨rfl,fun k lo hi => by omega,fun _ _ => rfl⟩

abbrev dst (l : SatLayout) (a : Array UInt32) := l.elim_at.toNat+(used l a).toNat
abbrev src (l : SatLayout) (a : Array UInt32) (c : UInt32) := l.store_at.toNat+(startAt l a c).toNat

/-- Everything that a backward reader needs, including the original order,
multiplicity and exact signed pivot. Words outside the new record and the
single cursor cell are preserved even when they held arbitrary values. -/
structure Appended (l : SatLayout) (a b : Array UInt32) (c pivot : UInt32) : Prop where
  size : b.size=a.size
  fits : (used l a).toNat+(lengthAt l a c).toNat+2≤l.store_cap.toNat
  cursor : (used l b).toNat=(used l a).toNat+(lengthAt l a c).toNat+2
  words : ∀ i, i<(lengthAt l a c).toNat → b.getD (dst l a+i) 0=a.getD (src l a c+i) 0
  pivotAt : b.getD (dst l a+(lengthAt l a c).toNat) 0=pivot
  widthAt : b.getD (dst l a+(lengthAt l a c).toNat+1) 0=lengthAt l a c
  frame : ∀ q, q≠cursorAt l → (q<dst l a ∨ dst l a+(lengthAt l a c).toNat+2≤q) →
    b.getD q 0=a.getD q 0

private theorem end_nat (u n : UInt32) :
    (u.toUInt64+n.toUInt64+2).toNat=u.toNat+n.toNat+2 := by
  have hu := u.toNat_lt
  have hn := n.toNat_lt
  simp (disch := omega) only [UInt64.toNat_add,UInt32.toNat_toUInt64,UInt64.toNat_ofNat,
    Nat.reducePow,Nat.mod_eq_of_lt]

/-- A successful append publishes exactly one complete parent. Capacity
and fuel are inferred from the observed source return. The caller supplies
only a valid source row span and the admitted physical layout. -/
theorem of_run {l a b c pivot f} (p : Physical l a.size)
    (source : (startAt l a c).toNat+(lengthAt l a c).toNat≤l.store_cap.toNat)
    (run : sat_push_eliminated l a c pivot f=some (true,b)) : Appended l a b c pivot := by
  let u := used l a
  let n := lengthAt l a c
  let start := startAt l a c
  let e := u.toUInt64+n.toUInt64+2
  have fits : u.toNat+n.toNat+2≤l.store_cap.toNat := by
    apply Classical.byContradiction
    intro h
    have denied := push_declined l a c pivot f (Nat.lt_of_not_ge h)
    rw [run] at denied
    cases denied
  have en : e.toNat=u.toNat+n.toNat+2 := end_nat u n
  have yes : e≤l.store_cap.toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [en,UInt32.toNat_toUInt64];exact fits)
  simp only [sat_push_eliminated,sat_state,sat_set,sat_elim_parent_end,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some] at run
  change @Option.bind (Array UInt32) (Bool × Array UInt32) (if decide (e≤l.store_cap.toUInt64) then _ else _) _ = _ at run
  rw [if_pos (decide_eq_true yes)] at run
  cases copy : sat_push_eliminated.loop1 l a u start n 0 f with
  | none =>
    simp only [u,start,n,used,lengthAt,startAt] at copy
    rw [copy] at run; contradiction
  | some pair =>
    obtain ⟨m,j⟩ := pair
    obtain ⟨sz,words,frame⟩ := copy_words p source fits copy
    have raw := copy
    simp only [u,start,n,used,lengthAt,startAt] at raw
    rw [raw] at run
    let trailers := (m.setIfInBounds ((l.elim_at+u)+n).toNat pivot).setIfInBounds (((l.elim_at+u)+n)+1).toNat n
    change some (decide (e≤l.store_cap.toUInt64),trailers.setIfInBounds (cursorAt l) e.toUInt32) = some (true,b) at run
    have eq := congrArg Prod.snd (Option.some.inj run)
    dsimp only at eq
    subst b
    dsimp only [trailers]
    have pos := p.stack
    have nw := p.noWrap
    have backing := p.cursor
    have addr := addAddr l.elim_at u (by omega)
    have ea := addAddr (l.elim_at+u) n (by rw [addr];omega)
    have tailAddr : ((l.elim_at+u+n)+1).toNat=(l.elim_at+u+n).toNat+1 := addAddr _ _ (by rw [ea,addr]; change _+1<2^32; omega)
    have cur := cursor_addr p
    let tail := dst l a+n.toNat
    have cursorRoom : cursorAt l < a.size := by rw [cur]; exact backing
    have before : tail+1 < cursorAt l := by change l.elim_at.toNat+u.toNat+n.toNat+1 < _; rw [cur]; omega
    rw [tailAddr,ea,addr]
    change Appended l a (((m.setIfInBounds tail pivot).setIfInBounds (tail+1) n).setIfInBounds (cursorAt l) e.toUInt32) c pivot
    constructor
    · simpa only [Array.size_setIfInBounds] using sz
    · exact fits
    · unfold used
      rw [show (l.state_at+ST_ELIM_USED).toNat=cursorAt l from rfl,
        readWrite _ _ _ _ (by simpa only [Array.size_setIfInBounds,sz] using cursorRoom),
        if_pos rfl,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by rw [en];have := l.store_cap.toNat_lt;omega),en]
    · intro i hi
      change i<n.toNat at hi
      have lt : dst l a+i < tail := by dsimp only [tail];omega
      rw [readAway _ (by omega),readAway _ (by omega),readAway _ (by omega)]
      exact words i (Nat.zero_le _) hi
    · change _ = pivot
      change (_ : Array UInt32).getD tail 0=pivot
      rw [readAway _ (by omega),readAway _ (by omega),readWrite _ _ _ _ (by omega),if_pos rfl]
    · change (_ : Array UInt32).getD (tail+1) 0=n
      rw [readAway _ (by omega),readWrite _ _ _ _ (by rw [Array.size_setIfInBounds];omega),if_pos rfl]
    · intro q away border
      change q<dst l a ∨ tail+2≤q at border
      have lo : dst l a≤tail := Nat.le_add_right ..
      rw [readAway _ (Ne.symm away),readAway _ (by omega),readAway _ (by omega)]
      apply frame q
      change q < dst l a + (0 : UInt32).toNat ∨ tail ≤q
      simp only [UInt32.toNat_zero,Nat.add_zero]
      omega

/-- Reservation plus sufficient copy fuel guarantees publication, with
the same representation and frame as any observed successful append. -/
theorem append_reserved {l a c pivot f} (p : Physical l a.size)
    (source : (startAt l a c).toNat+(lengthAt l a c).toNat≤l.store_cap.toNat)
    (fits : (used l a).toNat+(lengthAt l a c).toNat+2≤l.store_cap.toNat)
    (enough : (lengthAt l a c).toNat<f) :
    ∃ b, sat_push_eliminated l a c pivot f=some (true,b) ∧ Appended l a b c pivot := by
  have cell : cursorAt l < a.size := (cursor_addr p) ▸ p.cursor
  obtain ⟨b,run,_⟩ := push_reserved l a c pivot f fits cell enough
  exact ⟨b,run,of_run p source run⟩

/-- Every cell before the elimination region, including the paired occurrence
offset/count tables, clause descriptors, lock flags and source literal store,
is outside both writes. -/
theorem Appended.before_stack {l a b c pivot} (h : Appended l a b c pivot) (p : Physical l a.size)
    (q : Nat) (below : q<l.elim_at.toNat) : b.getD q 0=a.getD q 0 := by
  have stop := p.stack
  apply h.frame q
  · rw [cursor_addr p]; omega
  · left; unfold dst; omega

/-- Reconstruction entries written by previous parents remain unmodified. -/
theorem Appended.old_stack {l a b c pivot} (h : Appended l a b c pivot) (p : Physical l a.size)
    (i : Nat) (hi : i<(used l a).toNat) :
    b.getD (l.elim_at.toNat+i) 0 = a.getD (l.elim_at.toNat+i) 0 := by
  have stop := p.stack
  have inside := h.fits
  apply h.frame
  · rw [cursor_addr p]; omega
  · left; unfold dst; omega

/-- The next iteration obtains the same occurrence, lock, width, and start
for any valid occurrence-table position and descriptor index. -/
theorem Appended.planner_reads {l a b c pivot} (h : Appended l a b c pivot) (p : Physical l a.size)
    (k d : UInt32) (occ : k.toNat<l.store_cap.toNat) (row : d.toNat<l.clause_cap.toNat) :
    parentAt l b k=parentAt l a k ∧ lockAt l b d=lockAt l a d ∧
    lengthAt l b d=lengthAt l a d ∧ startAt l b d=startAt l a d := by
  have stops := p.stack
  have nw := p.noWrap
  have one (base off : UInt32) (lo : base.toNat+off.toNat<l.elim_at.toNat) :
      b.getD (base+off).toNat 0 = a.getD (base+off).toNat 0 := by
    apply h.before_stack p
    rw [addAddr _ _ (by omega)];exact lo
  exact ⟨one _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left occ _) p.occurrences),
    one _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left row _) p.locks),
    one _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left row _) p.lengths),
    one _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left row _) p.starts)⟩

/-- The previously reserved sequence of live widths still describes the
same occurrence interval immediately after the append. A caller that later
marks the saved row deleted may separately account for that lock write. -/
theorem Appended.planned_lengths {l a b c pivot} (h : Appended l a b c pivot) (p : Physical l a.size)
    (k : UInt32) (count : Nat) (range : k.toNat+count≤l.store_cap.toNat)
    (rows : ∀ q : UInt32, k.toNat≤q.toNat → q.toNat<k.toNat+count →
      (parentAt l a q).toNat<l.clause_cap.toNat) :
    lengths l b k count = lengths l a k count := by
  induction count generalizing k with
  | zero => rfl
  | succ n ih =>
    have cap := l.store_cap.toNat_lt
    have next : (k+1).toNat=k.toNat+1 := addAddr k 1 (by change k.toNat+1<2^32;omega)
    have live := rows k (by omega) (by omega)
    obtain ⟨occ,lock,len,_⟩ := h.planner_reads p k (parentAt l a k) (by omega) live
    have tail := ih (k+1) (by omega) (fun q lo hi => rows q (by omega) (by omega))
    simp only [lengths,occ,lock,len,tail]

end Oak.SATPropagation.EliminationPush
