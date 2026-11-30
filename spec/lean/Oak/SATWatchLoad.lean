import Oak.SATSignedStorage
import Oak.SATRecordCopy

/-! Clause admission from the solver's checked Oak source, in word offsets. -/
namespace Oak.SATPropagation.WatchLoad
open Oak

inductive Region where
  | assign | level | reason | seen | trail | starts | lengths | ids | store | heads | links | blockers | scratch | signed | cursors | lock | activity | state
  deriving DecidableEq

def base (l : SatLayout) : Region → UInt32
  | .assign => l.assign_at | .level => l.level_at | .reason => l.reason_at | .trail => l.trail_at
  | .seen => l.seen_at | .starts => l.starts_at | .lengths => l.lengths_at | .ids => l.ids_at
  | .heads => l.watch_head_at | .links => l.watch_next_at | .blockers => l.watch_block_at
  | .cursors => l.remap_at | .store => l.store_at | .scratch => l.learnt_at | .lock => l.lock_at
  | .signed => l.literal_state_at | .activity => l.cact_at | .state => l.state_at
def cap (l : SatLayout) : Region → Nat
  | .assign | .reason | .level | .trail | .seen => l.vars.toNat | .scratch => l.vars.toNat+1 | .store => l.store_cap.toNat
  | .signed => 2*l.vars.toNat | .heads => 2*(l.vars.toNat+1) | .links | .blockers => 2*l.clause_cap.toNat
  | .state => 40 | _ => l.clause_cap.toNat
abbrev addr (l : SatLayout) (r : Region) (i : Nat) := (base l r).toNat+i
abbrev get (l : SatLayout) (a : Array UInt32) (r : Region) (i : Nat) := a.getD (addr l r i) 0
abbrev put (l : SatLayout) (a : Array UInt32) (r : Region) (i : Nat) (w : UInt32) :=
  a.setIfInBounds (addr l r i) w

structure Layout (l : SatLayout) (m : Array UInt32) : Prop where
  limits : ∀ r, (base l r).toNat+cap l r ≤ m.size ∧ (base l r).toNat+cap l r < 2^32
  apart : ∀ r s i j, r≠s → i<cap l r → j<cap l s → addr l r i ≠ addr l s j

theorem Layout.fits {l m} (p : Layout l m) (r : Region) (i : Nat) (hi : i<cap l r) :
    addr l r i<m.size ∧ addr l r i<2^32 := by
  obtain ⟨room,nowrap⟩ := p.limits r
  unfold addr; omega

theorem allocated {vars clauses store record : UInt32} {f : Nat} {l : SatLayout} (m : Array UInt32)
    (admit : CNFEmission.sat_allocation_fits vars clauses store record f = some true)
    (made : sat_layout vars clauses store record f = some l) (size : l.total.toNat ≤ m.size) :
    Layout l m := by
  have chain :
      l.assign_at.toNat+l.vars.toNat ≤ l.level_at.toNat ∧
      l.level_at.toNat+l.vars.toNat ≤ l.reason_at.toNat ∧
      l.reason_at.toNat+l.vars.toNat ≤ l.seen_at.toNat ∧
      l.seen_at.toNat+l.vars.toNat ≤ l.trail_at.toNat ∧
      l.trail_at.toNat+l.vars.toNat ≤ l.starts_at.toNat ∧
      l.starts_at.toNat+l.clause_cap.toNat ≤ l.lengths_at.toNat ∧
      l.lengths_at.toNat+l.clause_cap.toNat ≤ l.ids_at.toNat ∧
      l.ids_at.toNat+l.clause_cap.toNat ≤ l.store_at.toNat ∧
      l.store_at.toNat+l.store_cap.toNat ≤ l.watch_head_at.toNat ∧
      l.watch_head_at.toNat+2*(l.vars.toNat+1) ≤ l.watch_next_at.toNat ∧
      l.watch_next_at.toNat+2*l.clause_cap.toNat ≤ l.watch_block_at.toNat ∧
      l.watch_block_at.toNat+2*l.clause_cap.toNat ≤ l.learnt_at.toNat ∧
      l.learnt_at.toNat+(l.vars.toNat+1) ≤ l.literal_state_at.toNat ∧
      l.literal_state_at.toNat+2*l.vars.toNat ≤ l.remap_at.toNat ∧
      l.remap_at.toNat+l.clause_cap.toNat ≤ l.lock_at.toNat ∧
      l.lock_at.toNat+l.clause_cap.toNat ≤ l.cact_at.toNat ∧
      l.cact_at.toNat+l.clause_cap.toNat ≤ l.state_at.toNat ∧
      l.state_at.toNat+40 ≤ l.total.toNat := by
    have budget := (SolverAllocation.sat_admitted vars clauses store record f).mp admit
    unfold SolverAllocation.satWords at budget
    simp only [sat_layout, Option.pure_def, Option.some.injEq] at made
    subst l
    simp (disch := omega) only [ST_WORDS, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat,
      Nat.reducePow, Nat.mod_eq_of_lt]
    omega
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,signed,h14,h15,h16,h17⟩ := chain
  have limit := l.total.toNat_lt
  constructor
  · intro r; cases r <;> simp only [base,cap] at * <;> constructor <;> omega
  · intro r s i j ne hi hj; cases r <;> cases s <;> first | exact False.elim (ne rfl) | (simp only [addr,base,cap] at *; omega)

private theorem add (a b : UInt32) (h : a.toNat+b.toNat<2^32) :
    (a+b).toNat = a.toNat+b.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]
theorem address {l m} (p : Layout l m) (r : Region) {i : UInt32} (hi : i.toNat<cap l r) :
    (base l r+i).toNat = addr l r i.toNat := add _ _ (p.fits r _ hi).2

theorem signed_poles {l : SatLayout} {w : UInt32} (valid : SATEnqueue.varIndex w < l.vars.toNat) :
    w.toNat < cap l .signed ∧ (w ^^^ 1).toNat < cap l .signed := by
  have opposite := SignedLookup.oppositeIndex w
  change (w ^^^ 1).toNat/2 = w.toNat/2 at opposite
  change w.toNat/2 < l.vars.toNat at valid
  change w.toNat < 2*l.vars.toNat ∧ (w ^^^ 1).toNat < 2*l.vars.toNat
  omega

/-- Preserving the variable words and both polarity slots is enough to carry
coherence through reader scratch, clause publication, and watch installation. -/
theorem signed_frame {l m out} (p : Layout l m) (h : SignedLookup.Coherent l m)
    (assign : ∀ i, i < l.vars.toNat → get l out .assign i = get l m .assign i)
    (signed : ∀ i, i < 2*l.vars.toNat → get l out .signed i = get l m .signed i) :
    SignedLookup.Coherent l out := by
  intro w hw
  have hi : w.toNat < cap l .signed := by
    change w.toNat/2 < l.vars.toNat at hw; change _ < 2*l.vars.toNat; omega
  have ad := address p .signed hi
  change (l.literal_state_at+w).toNat = _ at ad
  have old := h w hw
  rw [SignedLookup.read,ad] at old ⊢
  exact (signed w.toNat hi).trans (old.trans (congrArg (fun a => SignedLookup.encode a w) (assign _ hw).symm))

private theorem set_read (a : Array UInt32) (i q : Nat) (v : UInt32) (room : i<a.size) :
    (a.setIfInBounds i v).getD q 0 = if q=i then v else a.getD q 0 := by
  by_cases same : q=i
  · subst q; simp [room,Array.getD_eq_getD_getElem?]
  · simp [same,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne (Ne.symm same)]

theorem write_read {l m a} (p : Layout l m) (sz : a.size=m.size) (r s : Region) {i j : Nat}
    (hi : i<cap l r) (hj : j<cap l s) (v : UInt32) :
    get l (put l a r i v) s j = if s=r ∧ j=i then v else get l a s j := by
  rw [get,put,set_read _ _ _ _ (sz ▸ (p.fits r i hi).1)]
  by_cases eq : s=r
  · subst s; simp [get,addr]
  · simp [eq,p.apart s r j i eq hj hi,get]

abbrev row (l : SatLayout) (m : Array UInt32) := get l m .state 0
abbrev used (l : SatLayout) (m : Array UInt32) := get l m .state 1
def header (l : SatLayout) (m : Array UInt32) (c u n id : UInt32) :=
  let a := put l m .starts c.toNat u
  let a := put l a .lengths c.toNat n
  let a := put l a .ids c.toNat id
  let a := put l a .lock c.toNat 0
  put l a .activity c.toNat 0
def publish (l : SatLayout) (m : Array UInt32) (c u n id : UInt32) :=
  let a := RecordCopy.copy (header l m c u n id) l.learnt_at.toNat (l.store_at.toNat+u.toNat) n.toNat
  put l (put l a .state 1 (u+n)) .state 0 (c+1)

theorem copy_loop {l m} (p : Layout l m) (u n j : UInt32) (fuel : Nat)
    (inside : j.toNat ≤ n.toNat) (scratch : n.toNat ≤ cap l .scratch)
    (space : u.toNat+n.toNat ≤ l.store_cap.toNat) (enough : n.toNat-j.toNat<fuel) :
    sat_add_learnt.loop1 l (RecordCopy.copy m l.learnt_at.toNat (l.store_at.toNat+u.toNat) j.toNat)
      n u j fuel = some (RecordCopy.copy m l.learnt_at.toNat (l.store_at.toNat+u.toNat) n.toNat,n) := by
  induction fuel generalizing j with
  | zero => omega
  | succ f ih =>
    by_cases more : j<n
    · have hj : j.toNat<n.toNat := more
      have hs := address p .scratch (i:=j) (by omega)
      have hregion : u.toNat+j.toNat<cap l .store := by change _<l.store_cap.toNat; omega
      obtain ⟨fits,hu⟩ := p.fits .store _ hregion
      change l.store_at.toNat + (u.toNat+j.toNat)<2^32 at hu
      change l.store_at.toNat + (u.toNat+j.toNat)<m.size at fits
      have hd : ((l.store_at+u)+j).toNat=l.store_at.toNat+u.toNat+j.toNat := by
        rw [add _ _ (by rw [add _ _ (by omega)]; omega),add _ _ (by omega)]
      have diff : ¬ (l.store_at.toNat+u.toNat ≤ addr l .scratch j.toNat ∧
          addr l .scratch j.toNat < l.store_at.toNat+u.toNat+j.toNat) := by
        rintro ⟨lo,hi⟩
        let i := addr l .scratch j.toNat - l.store_at.toNat
        have eq : addr l .scratch j.toNat = addr l .store i := by change _=l.store_at.toNat+i; dsimp [i]; omega
        exact p.apart .scratch .store _ i (by decide) (by omega)
          (by change i<l.store_cap.toNat; dsimp [i]; omega) eq
      have initial := RecordCopy.copy_read m l.learnt_at.toNat (l.store_at.toNat+u.toNat) j.toNat
        (addr l .scratch j.toNat) (by omega)
      rw [RecordCopy.prefixWord,if_neg diff] at initial
      have inc : (j+1).toNat=j.toNat+1 := add _ _ (by have := n.toNat_lt; change j.toNat+1<2^32; omega)
      have tail := ih (j+1) (by rw [inc]; omega) (by rw [inc]; omega)
      rw [inc,RecordCopy.copy] at tail
      simp only [sat_add_learnt.loop1,more,decide_true,if_true,hd]
      change (l.learnt_at+j).toNat = _ at hs
      rw [hs,initial]
      exact tail
    · have same : j=n := UInt32.toNat_inj.mp (by have h : ¬j.toNat<n.toNat := more; omega)
      subst j; simp [sat_add_learnt.loop1]

theorem Layout.of_size {l m a} (p : Layout l m) (sz : a.size=m.size) : Layout l a :=
  ⟨fun r => ⟨sz ▸ (p.limits r).1,(p.limits r).2⟩,p.apart⟩

private theorem header_size (l m c u n id) : (header l m c u n id).size=m.size := by
  simp [header,put]

def headerWord (l : SatLayout) (m : Array UInt32) (c u n id : UInt32) (r : Region) (i : Nat) :=
  if i=c.toNat then match r with
    | .starts => u | .lengths => n | .ids => id | .lock | .activity => 0 | _ => get l m r i
  else get l m r i

theorem header_read {l m} (p : Layout l m) (c u n id : UInt32) (r : Region) (i : Nat)
    (live : c.toNat<l.clause_cap.toNat) (hi : i<cap l r) :
    get l (header l m c u n id) r i = headerWord l m c u n id r i := by
  unfold header
  rw [write_read p (by simp [put]) .activity _ live hi,write_read p (by simp [put]) .lock _ live hi,
    write_read p (by simp [put]) .ids _ live hi,write_read p (by simp [put]) .lengths _ live hi,
    write_read p rfl .starts _ live hi]
  cases r <;> by_cases same : i=c.toNat <;> simp [headerWord,same]

def wordAt (l : SatLayout) (m : Array UInt32) (c u n id : UInt32) (r : Region) (i : Nat) : UInt32 :=
  if r=.state ∧ i=0 then c+1 else if r=.state ∧ i=1 then u+n
  else if r=.store ∧ u.toNat≤i ∧ i<u.toNat+n.toNat then get l m .scratch (i-u.toNat)
  else headerWord l m c u n id r i

theorem publish_size (l m c u n id) : (publish l m c u n id).size=m.size := by
  simp [publish,put,RecordCopy.copy_size,header_size]

/-- Exact reads in the published row, its copied literals, both live counters,
and every earlier descriptor and literal. -/
theorem publish_read {l m} (p : Layout l m) (c u n id : UInt32) (r : Region) (i : Nat)
    (live : c.toNat<l.clause_cap.toNat) (space : u.toNat+n.toNat≤l.store_cap.toNat)
    (scratch : n.toNat≤cap l .scratch) (hi : i<cap l r) :
    get l (publish l m c u n id) r i = wordAt l m c u n id r i := by
  unfold publish wordAt
  rw [write_read p (by simp [put,RecordCopy.copy_size,header_size]) .state _ (by simp [cap]) hi,
    write_read p (by simp [RecordCopy.copy_size,header_size]) .state _ (by simp [cap]) hi]
  congr 1
  congr 1
  have room := (p.limits .store).1
  change l.store_at.toNat+l.store_cap.toNat≤m.size at room
  let d := l.store_at.toNat+u.toNat
  let q := addr l r i
  have eq := RecordCopy.copy_read (header l m c u n id) l.learnt_at.toNat d n.toNat q
    (by rw [header_size]; dsimp [d]; omega)
  rw [RecordCopy.prefixWord] at eq
  change _= if _ then _ else _ at eq
  change _ = _
  rw [show get l (RecordCopy.copy (header l m c u n id) l.learnt_at.toNat d n.toNat) r i = _ from eq]
  by_cases inside : d≤q ∧ q<d+n.toNat
  · have off : q-l.store_at.toNat<l.store_cap.toNat := by dsimp [d] at inside; omega
    have same : r=.store := by
      apply Classical.byContradiction
      intro ne
      apply p.apart r .store i (q-l.store_at.toNat) ne hi off
      change q = l.store_at.toNat+(q-l.store_at.toNat)
      dsimp [d] at inside; omega
    subst r
    change l.store_at.toNat+u.toNat ≤ l.store_at.toNat+i ∧
      l.store_at.toNat+i < l.store_at.toNat+u.toNat+n.toNat at inside
    simp only [if_pos (show d≤q ∧ q<d+n.toNat from inside),true_and,
      if_pos (show u.toNat≤i ∧ i<u.toNat+n.toNat by omega)]
    have idx : q-d=i-u.toNat := by change (l.store_at.toNat+i)-(l.store_at.toNat+u.toNat)=_; omega
    rw [idx]
    change get l (header l m c u n id) .scratch (i-u.toNat) = _
    rw [header_read p _ _ _ _ _ _ live (by omega)]
    simp [headerWord]
  · have outside : ¬ (r=.store ∧ u.toNat≤i ∧ i<u.toNat+n.toNat) := by
      rintro ⟨rfl,h1,h2⟩; apply inside
      change l.store_at.toNat+u.toNat ≤ l.store_at.toNat+i ∧
        l.store_at.toNat+i<l.store_at.toNat+u.toNat+n.toNat; omega
    rw [if_neg inside,if_neg outside]
    exact header_read p _ _ _ _ r i live hi

/-- Run the actual copy, publish its new live prefix, and install exactly the
two source watch calls for width at least two. Empty and unit rows return the
published memory directly. -/
theorem insert {l m} (p : Layout l m) (n id : UInt32) (fuel : Nat)
    (live : (row l m).toNat<l.clause_cap.toNat) (space : (used l m).toNat+n.toNat≤l.store_cap.toNat)
    (scratch : n.toNat≤cap l .scratch) (enough : n.toNat<fuel) :
    sat_add_learnt l m n id fuel = (do
      let c := row l m
      let a := publish l m c (used l m) n id
      if 2≤n then
        let (_,b) ← sat_watch l a c 0 fuel
        let (_,out) ← sat_watch l b c 1 fuel
        pure (c,out)
      else pure (c,a)) := by
  let c := row l m
  let u := used l m
  have cp := copy_loop (p.of_size (header_size l m c u n id)) u n 0 fuel (by simp) scratch space (by simpa using enough)
  simp only [RecordCopy.copy,UInt32.toNat_zero] at cp
  have countAddr := address p .state (i:=ST_CLAUSES) (by change (0 : Nat)<40; decide)
  have usedAddr := address p .state (i:=ST_STORE_USED) (by change (1 : Nat)<40; decide)
  change (l.state_at+ST_CLAUSES).toNat=addr l .state 0 at countAddr
  change (l.state_at+ST_STORE_USED).toNat=addr l .state 1 at usedAddr
  change u.toNat+n.toNat ≤ l.store_cap.toNat at space
  have fit : u+n≤l.store_cap := UInt32.le_iff_toNat_le.mpr (by rw [add _ _ (by have := l.store_cap.toNat_lt; omega)]; exact space)
  have hc : c<l.clause_cap := live
  have hs := address p .starts (i:=c) live
  have hl := address p .lengths (i:=c) live
  have hid := address p .ids (i:=c) live
  have hk := address p .lock (i:=c) live
  have ha := address p .activity (i:=c) live
  simp only [base] at hs hl hid hk ha
  simp only [sat_add_learnt,sat_state,sat_set,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    countAddr,usedAddr]
  simp only [show m.getD (addr l .state 0) 0 = c from rfl,
    show m.getD (addr l .state 1) 0 = u from rfl,hc,fit,decide_true,Bool.and_self,if_true,hs,hl,hid,hk,ha]
  simp only [header,put] at cp
  rw [cp]
  by_cases wide : 2≤n <;> simp only [wide,decide_true,decide_false,if_true,if_false,
    Bool.false_eq_true,Option.bind_some,Option.bind_assoc,publish,header,put]


end Oak.SATPropagation.WatchLoad
