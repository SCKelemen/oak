import Oak.BDDUnique
import Oak.BddCache

set_option autoImplicit false
namespace Oak.BDDUnique.Init
open Oak.CNFEmission

/-! Initializing the diagram interner over arbitrary old storage. The table
window includes the operation cache. The outer array may also have an unused
suffix beyond the admitted allocation. -/

private theorem counted (limit : UInt32)
    (run : Array UInt32 → UInt32 → Nat → Option (Array UInt32 × UInt32))
    (inv : Array UInt32 → Nat → Prop)
    (step : ∀ m i f, inv m i.toNat → i<limit →
      ∃ next, run m i (f+1) = run next (i+1) f ∧ inv next (i.toNat+1))
    (done_ : ∀ m f, inv m limit.toNat → run m limit (f+1) = some (m,limit))
    {m : Array UInt32} {i : UInt32} {f : Nat} (pre : inv m i.toNat)
    (start : i≤limit) (enough : limit.toNat-i.toNat < f) :
    ∃ out, run m i f = some (out,limit) ∧ inv out limit.toNat := by
  induction f generalizing m i with
  | zero => omega
  | succ f ih =>
    by_cases active : i<limit
    · obtain ⟨next,eq,ready⟩ := step m i f pre active
      have lt := UInt32.lt_iff_toNat_lt.mp active
      have max := limit.toNat_lt
      have inc : (i+1).toNat = i.toNat+1 := by change (i.toNat+1)%4294967296 = _; omega
      rw [eq]; exact ih (inc.symm ▸ ready) (UInt32.le_iff_toNat_le.mpr (by rw [inc]; omega)) (by rw [inc]; omega)
    · have eq := UInt32.le_antisymm start (UInt32.not_lt.mp active)
      subst limit
      exact ⟨m, done_ _ f pre,pre⟩

private theorem read_set {m : Array UInt32} {i : Nat} (hi : i<m.size) (j : Nat) (v : UInt32) :
    (m.setIfInBounds i v).getD j 0 = if i=j then v else m.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]; split <;> simp_all

theorem clear {m : Array UInt32} {f : Nat} (small : m.size < 2^32) (enough : m.size < f) :
    ∃ out, clear_table_words m f = some ((),out) ∧
      out.size = m.size ∧ ∀ j, j<out.size → out.getD j 0=0 := by
  let bound := m.size.toUInt32
  have b : bound.toNat=m.size := Nat.mod_eq_of_lt small
  let inv (a : Array UInt32) (i : Nat) := a.size=m.size ∧ ∀ j, j<i → a.getD j 0=0
  have step (a i fuel) (pre : inv a i.toNat) (lt : i<bound) :
      ∃ next, clear_table_words.loop1 a i (fuel+1) = clear_table_words.loop1 next (i+1) fuel ∧ inv next (i.toNat+1) := by
    have same : a.size.toUInt32=bound := by rw [pre.1]
    have at_ : i.toNat<a.size := by rw [pre.1,←b]; exact UInt32.lt_iff_toNat_lt.mp lt
    refine ⟨a.setIfInBounds i.toNat 0,by simp [clear_table_words.loop1,same,lt],by simp [pre.1],?_⟩
    intro j hj; rw [read_set at_]; split <;> first | rfl | exact pre.2 _ (by omega)
  have last (a fuel) (pre : inv a bound.toNat) : clear_table_words.loop1 a bound (fuel+1)=some (a,bound) := by
    have same : a.size.toUInt32=bound := by rw [pre.1]
    simp [clear_table_words.loop1,same]
  obtain ⟨out,h,sz,zero⟩ := counted bound clear_table_words.loop1 inv step last (m:=m) (i:=0)
    ⟨rfl,by intro j hj; exact False.elim (Nat.not_lt_zero j hj)⟩ UInt32.zero_le (by simpa [b] using enough)
  exact ⟨out,by simp [clear_table_words,h],sz,by simpa [sz,b] using zero⟩

private def splice (m table : Array UInt32) (lo : Nat) :=
  m.extract 0 lo ++ table ++ m.extract (lo+table.size) m.size

private theorem splice_clear {m table : Array UInt32} {lo hi : Nat}
    (order : lo≤hi) (end_ : hi≤m.size) (sz : table.size=hi-lo)
    (zero : ∀ j, j<table.size → table.getD j 0=0) :
    (splice m table lo).size=m.size ∧ ∀ q, lo≤q → q<hi → (splice m table lo).getD q 0=0 := by
  have low : (m.extract 0 lo).size=lo := by simp [Array.size_extract]; omega
  have total : (splice m table lo).size=m.size := by
    simp only [splice,Array.size_append,Array.size_extract]; omega
  refine ⟨total,?_⟩; intro q small big
  have within : q < (m.extract 0 lo ++ table).size := by simp [low]; omega
  have tableAt : q-lo<table.size := by omega
  have get {a : Array UInt32} {i : Nat} (h : i<a.size) : a.getD i 0 = a[i] := by simp [Array.getD,h]
  rw [get (a:=splice m table lo) (by omega : q < (splice m table lo).size)]
  unfold splice; rw [Array.getElem_append_left within,Array.getElem_append_right (by omega)]
  simp only [low]
  simpa only [get tableAt] using zero _ tableAt

/-! Geometry used by solver_init. The zero-cap allocation aliases the terminal
slots and the start of the table; the subsequent low/high zero stores repair it. -/
private structure Physical (l : Layout) : Prop where
  geo : Geometry l
  nonempty : l.unique_at.toNat ≤ l.stack_at.toNat
  table : l.unique_at.toNat+l.umask.toNat < l.stack_at.toNat
  select : l.stack_at.toNat ≤ l.selects_at.toNat
  bound : l.select_cap=16
  headers : l.selects_at.toNat+3104=l.state_at.toNat
  room : l.state_at.toNat+16≤l.total.toNat
  terminal : l.var_at.toNat < l.unique_at.toNat ∨ l.var_at=l.low_at
  nodeWords : l.var_at.toNat<l.total.toNat ∧ l.low_at.toNat<l.total.toNat ∧ l.high_at.toNat<l.total.toNat

private theorem physical {cap terms variants : UInt32} {f : Nat} {l : Layout}
    (ok : bdd_allocation_fits cap terms variants f = some true) (built : layout_for cap terms f = some l) : Physical l := by
  obtain ⟨_,_,_,u,pow,budget⟩ := Oak.SolverAllocation.bdd_admitted _ _ _ _ ok
  have maskFields : l.select_cap=16 ∧ l.cmask=l.umask := by
    simp only [layout_for,pow,Option.pure_def,Bind.bind,Option.bind,Option.some.injEq] at built
    subst l; exact ⟨rfl,rfl⟩
  obtain ⟨cl,run,shape⟩ : ∃ cl, layout_for_clauses cap terms 0 f=some cl ∧ cl.var_at=l.var_at ∧
      cl.low_at=l.low_at ∧ cl.high_at=l.high_at ∧ cl.unique_at=l.unique_at ∧ cl.cache_at=l.cache_at ∧
      cl.stack_at=l.stack_at ∧ cl.selects_at=l.selects_at ∧ cl.state_at=l.state_at ∧ cl.total=l.total := by
    simp only [layout_for_clauses,built,Bind.bind,Option.bind,Option.pure_def]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,UInt32.add_zero _⟩
  have room : Oak.CNFLayout.footprint cap terms 0 u < 4294967296 := by
    unfold Oak.SolverAllocation.bddWords at budget
    unfold Oak.CNFLayout.footprint
    change 3*cap.toNat+5*u.toNat+16*(Oak.CNFLayout.stackSlots cap).toNat+64*terms.toNat+3120+0 < _
    omega
  obtain ⟨lo,hi,un,ca,stk,bi,se,st,cla,tot,_⟩ := Oak.CNFLayout.complete_regions _ _ _ _ _ cl pow run room
  obtain ⟨v,a,b,c,k,t,e,s,z⟩ := shape
  rw [v,a] at lo; rw [a,b] at hi; rw [b,c] at un; rw [c,k] at ca; rw [k,t] at stk
  rw [t] at bi; rw [e] at se; rw [e,s] at st; rw [s] at cla; rw [z] at tot
  have cache := (Oak.BddCache.allocated ok built).cache
  rw [maskFields.2] at cache
  refine ⟨geometry ok built,by omega,by omega,by omega,maskFields.1,st,by omega,?_,by omega⟩
  by_cases same : l.var_at.toNat = l.low_at.toNat
  · exact Or.inr (UInt32.toNat_inj.mp same)
  · exact Or.inl (by omega)

def ZeroRegion (l : Layout) (m : Array UInt32) :=
  ∀ q, l.unique_at.toNat≤q → q<l.stack_at.toNat → m.getD q 0=0

private theorem zeroWrite {l m} (clean : ZeroRegion l m) (i : Nat) (bound : i<m.size) :
    ZeroRegion l (m.setIfInBounds i 0) := by
  intro q hq hq'; rw [read_set bound]; split <;> first | rfl | exact clean _ hq hq'

private theorem selectors {l : Layout} (p : Physical l) {m : Array UInt32} {f : Nat}
    (space : l.total.toNat ≤ m.size) (clean : ZeroRegion l m) (enough : 16 < f) :
    ∃ out, solver_init_mode.loop1 l m 0 f = some (out,l.select_cap) ∧ out.size=m.size ∧ ZeroRegion l out := by
  let inv (a : Array UInt32) (_ : Nat) := a.size=m.size ∧ ZeroRegion l a
  have step (a i fuel) (pre : inv a i.toNat) (lt : i<l.select_cap) :
      ∃ next, solver_init_mode.loop1 l a i (fuel+1)=solver_init_mode.loop1 l next (i+1) fuel ∧ inv next (i.toNat+1) := by
    have small := UInt32.lt_iff_toNat_lt.mp lt
    rw [p.bound] at small
    have end_ := p.headers; have room := p.room; have limit := l.total.toNat_lt
    -- Every source selector store has an in-range word address (including the last).
    have safe : ((l.selects_at+i*SELECT_SLOT_WORDS)+1).toNat < a.size := by
      change ((l.selects_at.toNat+(i.toNat*194)%4294967296)%4294967296+1)%4294967296 < _
      change i.toNat<16 at small; rw [pre.1]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat*194<4294967296),
        Nat.mod_eq_of_lt (by omega : l.selects_at.toNat+i.toNat*194<4294967296),Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨a.setIfInBounds _ 0,by simp only [solver_init_mode.loop1,lt,decide_true,if_true],by simp [pre.1],zeroWrite pre.2 _ safe⟩
  have stop (a fuel) (_ : inv a l.select_cap.toNat) :
      solver_init_mode.loop1 l a l.select_cap (fuel+1)=some (a,l.select_cap) := by simp [solver_init_mode.loop1]
  exact counted _ _ inv step stop ⟨rfl,clean⟩ UInt32.zero_le (by simpa [p.bound] using enough)

private def Ready (l : Layout) (m : Array UInt32) := ZeroRegion l m ∧ count l m=1
private def zeroState (l : Layout) (m : Array UInt32) (d : UInt32) :=
  m.setIfInBounds (l.state_at+d).toNat 0
@[simp] private theorem zeroState_size (l m d) : (zeroState l m d).size=m.size := Array.size_setIfInBounds

private theorem zeroState_ready {l : Layout} (p : Physical l) {m : Array UInt32} {d : UInt32}
    (space : l.total.toNat ≤ m.size) (ready : Ready l m) (low : 0<d.toNat) (high : d.toNat<16) :
    Ready l (zeroState l m d) := by
  have room := p.room; have limit := l.total.toNat_lt
  have addr : (l.state_at+d).toNat = l.state_at.toNat+d.toNat := by rw [UInt32.toNat_add,Nat.mod_eq_of_lt]; omega
  have safe : (l.state_at+d).toNat<m.size := by omega
  have ne : (l.state_at+d).toNat ≠ l.state_at.toNat := by omega
  refine ⟨zeroWrite ready.1 _ safe,?_⟩
  change (m.setIfInBounds _ 0).getD (l.state_at+0).toNat 0=1
  rw [UInt32.add_zero,read_set safe,if_neg ne]
  simpa [BDDUnique.count,readCell,Cell.addr,STATE_COUNT] using ready.2

private def markTerminal (l : Layout) (m : Array UInt32) :=
  ((m.setIfInBounds l.var_at.toNat TERMINAL_VAR).setIfInBounds l.low_at.toNat 0).setIfInBounds l.high_at.toNat 0

private theorem terminal_cleared {l : Layout} (p : Physical l) {m : Array UInt32}
    (space : l.total.toNat≤m.size) (clean : ZeroRegion l m) : ZeroRegion l (markTerminal l m) := by
  obtain ⟨vb,lb,hb⟩ := p.nodeWords
  have safeV : l.var_at.toNat < m.size := by omega
  have safeL : l.low_at.toNat < (m.setIfInBounds l.var_at.toNat TERMINAL_VAR).size := by simp; omega
  apply zeroWrite _ _ (by simp; omega)
  intro q lo hi
  rw [read_set safeL,read_set safeV]
  by_cases low : l.low_at.toNat=q
  · simp [low]
  · have ne : l.var_at.toNat ≠ q := by
      rcases p.terminal with h | h
      · omega
      · rwa [h]
    simp [low,ne,clean q lo hi]

private def header (l : Layout) (m : Array UInt32) :=
  let written := (markTerminal l m).setIfInBounds (l.state_at+STATE_COUNT).toNat 1
  let a := zeroState l written STATE_EXCEEDED
  let b := zeroState l a STATE_SELECTS
  let c := zeroState l b STATE_MODE
  let d := zeroState l c STATE_CLAUSES_USED
  let e := zeroState l d STATE_CLAUSE_COUNT
  zeroState l e STATE_CREATED

@[simp] private theorem header_size (l m) : (header l m).size=m.size := by simp [header,markTerminal]

private theorem header_ready {l : Layout} (p : Physical l) {m : Array UInt32}
    (space : l.total.toNat≤m.size) (clean : ZeroRegion l m) : Ready l (header l m) := by
  let node := markTerminal l m
  let written := node.setIfInBounds (l.state_at+STATE_COUNT).toNat 1
  have nsz : node.size=m.size := by simp [node,markTerminal]
  have wsz : written.size=m.size := by simp [written,nsz]
  have sc := p.select; have headerPos := p.headers; have room := p.room
  have base : (l.state_at+STATE_COUNT).toNat=l.state_at.toNat := by simp [STATE_COUNT]
  have safe : (l.state_at+STATE_COUNT).toNat<node.size := by omega
  have ready : Ready l written := by
    constructor
    · intro q low hi
      have ne : (l.state_at+STATE_COUNT).toNat≠q := by omega
      rw [show written = node.setIfInBounds (l.state_at+STATE_COUNT).toNat 1 from rfl, read_set safe,if_neg ne]
      exact terminal_cleared p space clean _ low hi
    · change written.getD (l.state_at+STATE_COUNT).toNat 0=1
      simp only [written,read_set safe,if_true]
  unfold header
  change Ready l (zeroState l (zeroState l (zeroState l (zeroState l (zeroState l (zeroState l written _) _) _) _) _) _)
  iterate 6 apply zeroState_ready p (by simpa [wsz] using space) _ (by decide) (by decide)
  exact ready

private theorem headers {l : Layout} (p : Physical l) {m : Array UInt32} {f : Nat}
    (space : l.total.toNat≤m.size) (clean : Ready l m) (enough : 9 < f) :
    ∃ out, solver_init_mode.loop2 l m 7 f = some (out,16) ∧ out.size=m.size ∧ Ready l out := by
  let inv (a : Array UInt32) (i : Nat) := a.size=m.size ∧ Ready l a ∧ 7≤i
  have step (a i fuel) (pre : inv a i.toNat) (lt : i<(16:UInt32)) :
      ∃ next, solver_init_mode.loop2 l a i (fuel+1)=solver_init_mode.loop2 l next (i+1) fuel ∧ inv next (i.toNat+1) := by
    have bound := UInt32.lt_iff_toNat_lt.mp lt
    refine ⟨zeroState l a i,by simp [solver_init_mode.loop2,lt,zeroState],by simp [pre.1],?_,?_⟩
    · exact zeroState_ready p (pre.1 ▸ space) pre.2.1 (by have := pre.2.2; omega) bound
    · have := pre.2.2; omega
  have last (a fuel) (_ : inv a 16) : solver_init_mode.loop2 l a 16 (fuel+1)=some (a,16) := by
    simp [solver_init_mode.loop2]
  obtain ⟨out,h,sz,r,_⟩ := counted 16 _ inv step last (m:=m) (i:=7) ⟨rfl,clean,by decide⟩ (by decide) enough
  exact ⟨out,h,sz,r⟩


/-- A shared fuel argument bounds each loop separately. One extra step observes
the stopping condition after the final write. -/
def fuel (l : Layout) := max (l.stack_at.toNat-l.unique_at.toNat) 16 + 1

/-- An admitted diagram layout can start over arbitrary prior words. The
returning production initializer clears both tables and establishes precisely
the relation required by BDDUnique.intern. -/
theorem diagram {cap terms variants : UInt32} {allocFuel steps : Nat} {l : Layout} (m : Array UInt32)
    (ok : bdd_allocation_fits cap terms variants allocFuel = some true)
    (built : layout_for cap terms allocFuel = some l) (space : l.total.toNat ≤ m.size)
    (enough : fuel l ≤ steps) :
    ∃ out, solver_init l m steps = some ((),out) ∧ out.size=m.size ∧ ZeroRegion l out ∧ count l out=1 ∧ State l out out := by
  let p := physical ok built
  let lo := l.unique_at.toNat
  let hi := l.stack_at.toNat
  let table := m.extract lo hi
  have order : lo ≤ hi := p.nonempty
  have stop : hi ≤ m.size := by have := p.select; have := p.headers; have := p.room; dsimp [hi]; omega
  have sz : table.size=hi-lo := by simp only [table,Array.size_extract]; omega
  have diff : (l.stack_at-l.unique_at).toNat = hi-lo :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr order)
  have length : lo+(l.stack_at-l.unique_at).toNat = hi := by omega
  have maximum : table.size<2^32 := by have := l.stack_at.toNat_lt; dsimp [hi] at sz; omega
  have bound : hi-lo<steps ∧ 16<steps := by change max (hi-lo) 16+1 ≤ steps at enough; omega
  obtain ⟨cleared,run,wsize,zero⟩ := clear (m:=table) maximum (by omega : table.size<steps)
  let joined := splice m cleared lo
  obtain ⟨sizeJ,cleanJ⟩ := splice_clear (m:=m) (table:=cleared) order stop (wsize.trans sz) zero
  have joinedSize : joined.size=m.size := sizeJ
  obtain ⟨selected,sel,sizeS,cleanS⟩ := selectors p (m:=joined) (by omega) cleanJ bound.2
  have sizeH : (header l selected).size=m.size := by rw [header_size,sizeS,joinedSize]
  have ready := header_ready p (m:=selected) (by omega) cleanS
  obtain ⟨out,hdr,sizeOut,cleanOut⟩ := headers p (m:=header l selected) (by omega) ready (by omega : 9<steps)
  have initialized : solver_init_mode l m false steps = some ((),out) := by
    simp only [solver_init_mode,Bool.false_and,Bool.false_eq_true,if_false]
    change (do
      let (_,short) ← clear_table_words (m.extract lo (lo+(l.stack_at-l.unique_at).toNat)) steps
      let (next,_) ← solver_init_mode.loop1 l (splice m short lo) 0 steps
      let (final,_) ← solver_init_mode.loop2 l (header l next) 7 steps
      pure ((), final)) = some ((),out)
    rw [length]; change clear_table_words table steps >>= _ = some ((),out)
    rw [run]; change solver_init_mode.loop1 l joined 0 steps >>= _ = _
    rw [sel]; change solver_init_mode.loop2 l (header l selected) 7 steps >>= _ = _
    rw [hdr]; rfl
  have size : out.size=m.size := sizeOut.trans sizeH
  refine ⟨out,by simp [solver_init,initialized],size,cleanOut.1,cleanOut.2,State.initial p.geo out (by omega) cleanOut.2 ?_⟩
  intro h idx
  have le := UInt32.le_iff_toNat_le.mp idx
  have max := l.stack_at.toNat_lt
  have room := p.table
  have addr : (l.unique_at+h).toNat=l.unique_at.toNat+h.toNat := by rw [UInt32.toNat_add,Nat.mod_eq_of_lt]; omega
  exact cleanOut.1 (l.unique_at+h).toNat (by omega) (by omega)

private theorem clear_short (a : Array UInt32) (i : UInt32) (f : Nat) (room : a.size<2^32)
    (short : f ≤ a.size-i.toNat) : clear_table_words.loop1 a i f=none := by
  induction f generalizing a i with
  | zero => rfl
  | succ f ih =>
    have word : a.size.toUInt32.toNat=a.size := Nat.mod_eq_of_lt room
    have lt : i<a.size.toUInt32 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    rw [clear_table_words.loop1]
    simp only [lt,decide_true,if_true]
    have inc : (i+1).toNat=i.toNat+1 := by change (i.toNat+1)%4294967296 = _; omega
    exact ih _ _ (by simpa using room) (by simp only [Array.size_setIfInBounds,inc]; omega)

private theorem selects_short (l : Layout) (a : Array UInt32) (i : UInt32) (f : Nat)
    (short : f ≤ l.select_cap.toNat-i.toNat) : solver_init_mode.loop1 l a i f=none := by
  induction f generalizing a i with
  | zero => rfl
  | succ f ih =>
    have lt : i<l.select_cap := UInt32.lt_iff_toNat_lt.mpr (by omega)
    rw [solver_init_mode.loop1]
    simp only [lt,decide_true,if_true]
    have lim := l.select_cap.toNat_lt
    have inc : (i+1).toNat=i.toNat+1 := by change (i.toNat+1)%4294967296 = _; omega
    exact ih _ _ (by rw [inc]; omega)

/-- The extracted initializer fails below its exact fuel threshold. In particular,
every successful run, including one whose fuel was not chosen by the caller,
has the established physical and semantic postconditions. -/
theorem insufficient {cap terms variants : UInt32} {allocFuel steps : Nat} {l : Layout}
    (m : Array UInt32) (ok : bdd_allocation_fits cap terms variants allocFuel = some true)
    (built : layout_for cap terms allocFuel = some l) (space : l.total.toNat ≤ m.size) (short : steps<fuel l) :
    solver_init l m steps = none := by
  let p := physical ok built
  let n := l.stack_at.toNat-l.unique_at.toNat
  let table := m.extract l.unique_at.toNat l.stack_at.toNat
  have limit := l.stack_at.toNat_lt
  have order := p.nonempty
  have end_ : l.stack_at.toNat≤m.size := by have := p.select; have := p.headers; have := p.room; omega
  have size : table.size=n := by simp only [table,Array.size_extract,n]; omega
  have natural : (l.stack_at-l.unique_at).toNat=n := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr order)
  have length : l.unique_at.toNat + (l.stack_at-l.unique_at).toNat=l.stack_at.toNat := by dsimp [n] at natural; omega
  have mode : solver_init_mode l m false steps = none := by
    simp only [solver_init_mode,Bool.false_and,Bool.false_eq_true,if_false,length]
    change (clear_table_words table steps >>= _) = none
    by_cases few : steps≤n
    · have h := clear_short table 0 steps (by dsimp [n] at size; omega) (by simpa [size] using few)
      simp [clear_table_words,h]
    · have remain : steps≤l.select_cap.toNat := by
        change steps < max n 16+1 at short; rw [p.bound]; change steps≤16; omega
      cases h : clear_table_words table steps with
      | none => rfl
      | some pair =>
        obtain ⟨_,cleared⟩ := pair
        change solver_init_mode.loop1 l _ 0 steps >>= _ = none
        rw [selects_short l _ 0 steps (by simpa using remain)]; rfl
  simp [solver_init,mode]

theorem of_run {cap terms variants : UInt32} {allocFuel steps : Nat} {l : Layout} {m out : Array UInt32}
    (ok : bdd_allocation_fits cap terms variants allocFuel = some true)
    (built : layout_for cap terms allocFuel = some l) (space : l.total.toNat ≤ m.size)
    (run : solver_init l m steps=some ((),out)) :
    fuel l≤steps ∧ out.size=m.size ∧ ZeroRegion l out ∧ count l out=1 ∧ State l out out := by
  have enough : fuel l≤steps := by
    by_cases h : fuel l≤steps
    · exact h
    · rw [insufficient m ok built space (by omega)] at run; contradiction
  obtain ⟨actual,h,post⟩ := diagram m ok built space enough
  rw [run] at h; cases h; exact ⟨enough,post⟩

/-- Initializing the real dirty arena supplies the relation for every interning fuel. -/
theorem diagram_intern {cap terms variants : UInt32} {allocFuel steps : Nat} {l : Layout}
    (m : Array UInt32) (ok : bdd_allocation_fits cap terms variants allocFuel = some true)
    (built : layout_for cap terms allocFuel = some l) (space : l.total.toNat ≤ m.size)
    (enough : fuel l ≤ steps) :
    ∃ out, solver_init l m steps = some ((),out) ∧ ∀ v low high f,
      Agreement l (Reference.mk l out v low high f) (mk l out v low high f) := by
  obtain ⟨out,h,_,_,_,ready⟩ := diagram m ok built space enough
  exact ⟨out,h,intern ready⟩

end Oak.BDDUnique.Init
