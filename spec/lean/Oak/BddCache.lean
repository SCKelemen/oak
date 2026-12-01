import Oak.SolverAllocation

set_option autoImplicit false
namespace Oak.BddCache
open Oak.CNFEmission

/-- The allocator gives four contiguous words to each mask-selected slot.
Complemented edges carry a node index in all but the low bit. -/
structure Geometry (l : Layout) : Prop where
  cache : l.cache_at.toNat + 4*(l.cmask.toNat+1) = l.stack_at.toNat
  stack : l.stack_at.toNat ≤ l.total.toNat
  edges : 2*l.cap.toNat ≤ 2^28

private theorem pow_lower {n p u : UInt32} {f : Nat} (pos : 0 < p.toNat)
    (bound : n.toNat ≤ 2147483648) (h : next_pow2.loop1 n p f = some u) :
    n.toNat ≤ u.toNat ∧ 0 < u.toNat := by
  induction f generalizing p with
  | zero => simp [next_pow2.loop1] at h
  | succ f ih =>
    by_cases step : p < n
    · have small := UInt32.lt_iff_toNat_lt.mp step
      have double : (p*2).toNat = p.toNat*2 := by
        change (p.toNat*2)%4294967296 = _; omega
      exact ih (by rw [double]; omega) (by simpa [next_pow2.loop1,step] using h)
    · have eq : p = u := by simpa [next_pow2.loop1,step] using h
      subst u; rw [UInt32.lt_iff_toNat_lt] at step; omega

theorem allocated {cap terms variants : UInt32} {fuel : Nat} {l : Layout}
    (ok : bdd_allocation_fits cap terms variants fuel = some true)
    (made : layout_for cap terms fuel = some l) : Geometry l := by
  obtain ⟨small,_,_,u,pow,budget⟩ := Oak.SolverAllocation.bdd_admitted _ _ _ _ ok
  have double : (cap*2).toNat = cap.toNat*2 := by
    change (cap.toNat*2)%4294967296 = _; omega
  have loop : next_pow2.loop1 (cap*2) 1 fuel = some u := by simpa [next_pow2] using pow
  obtain ⟨lower,pos⟩ := pow_lower (by decide) (by rw [double]; omega) loop
  rw [double] at lower
  obtain ⟨cl,run,fields⟩ : ∃ cl, layout_for_clauses cap terms 0 fuel = some cl ∧
      cl.cache_at = l.cache_at ∧ cl.stack_at = l.stack_at ∧ cl.total = l.total := by
    simp only [layout_for_clauses,made,Bind.bind,Option.bind,Option.pure_def]
    exact ⟨_,rfl,rfl,rfl,UInt32.add_zero _⟩
  have footprint : Oak.CNFLayout.footprint cap terms 0 u < 4294967296 := by
    unfold Oak.SolverAllocation.bddWords at budget
    unfold Oak.CNFLayout.footprint
    change 3*cap.toNat+5*u.toNat+16*(Oak.CNFLayout.stackSlots cap).toNat+64*terms.toNat+3120+0 < _
    omega
  obtain ⟨_,_,_,_,cache,st,bit,sel,state,cla,_⟩ := Oak.CNFLayout.complete_regions _ _ _ _ _ cl pow run footprint
  obtain ⟨ca,sta,tot⟩ := fields
  rw [ca,sta] at cache; rw [sta] at st; rw [tot] at cla
  have defs : l.cap = cap ∧ l.cmask = u-1 := by
    simp only [layout_for,pow,Option.pure_def,Bind.bind,Option.bind,Option.some.injEq] at made
    subst l; exact ⟨rfl,rfl⟩
  have mask : l.cmask.toNat+1 = u.toNat := by
    rw [defs.2, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact pos)]
    change u.toNat-1+1 = _; omega
  unfold Oak.SolverAllocation.bddWords at budget
  refine ⟨by simpa [mask] using cache,by omega,?_⟩
  rw [defs.1]; change 2*cap.toNat ≤ 268435456; omega

theorem Geometry.edge {l : Layout} (g : Geometry l) {x : UInt32}
    (node : x.toNat/2 < l.cap.toNat) : x.toNat < 2^28 := by
  have := g.edges; omega

def tag (op x : UInt32) := (op <<< (28 : UInt32)) ||| x

private theorem pack {k a b : UInt32} (shift : k.toNat < 32) (lo : b.toNat < 2^k.toNat)
    (hi : 2^k.toNat * a.toNat < 2^32) :
    ((a <<< k) ||| b).toNat = 2^k.toNat*a.toNat + b.toNat := by
  rw [UInt32.toNat_or,UInt32.toNat_shiftLeft,Nat.mod_eq_of_lt shift,Nat.shiftLeft_eq,
    Nat.mul_comm a.toNat, Nat.mod_eq_of_lt hi, ← Nat.two_pow_add_eq_or_of_lt lo]

theorem tag_injective {a b x y : UInt32} (ha : a.toNat < 16) (hb : b.toNat < 16)
    (hx : x.toNat < 2^28) (hy : y.toNat < 2^28) :
    tag a x = tag b y ↔ a=b ∧ x=y := by
  constructor
  · intro h
    have left := pack (k:=28) (a:=a) (by decide) hx (by change 268435456*a.toNat < 4294967296; omega)
    have right := pack (k:=28) (a:=b) (by decide) hy (by change 268435456*b.toNat < 4294967296; omega)
    have eq := congrArg UInt32.toNat h
    change ((a <<< (28:UInt32)) ||| x).toNat = ((b <<< (28:UInt32)) ||| y).toNat at eq
    rw [left,right] at eq
    change 268435456*a.toNat + x.toNat = 268435456*b.toNat + y.toNat at eq
    exact ⟨UInt32.toNat_inj.mp (by omega),UInt32.toNat_inj.mp (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem restrict_key {v value : UInt32} (small : v.toNat < 2^31) (bit : value.toNat < 2) (f : Nat) :
    ∃ k, restrict_cache_key v value f = some k ∧ k.toNat = 2*v.toNat + value.toNat := by
  exact ⟨_,rfl,pack (k:=1) (by decide) bit (by change 2*v.toNat < 4294967296; omega)⟩

def slot (l : Layout) (a b c : UInt32) :=
  l.cache_at + (((hash3 a b c 0).getD 0 &&& l.cmask)*4)

theorem slot_bounds {l : Layout} (g : Geometry l) (a b c : UInt32) :
    l.cache_at.toNat ≤ (slot l a b c).toNat ∧ (slot l a b c).toNat+4 ≤ l.stack_at.toNat := by
  have h := UInt32.le_iff_toNat_le.mp (UInt32.and_le_right (a:=(hash3 a b c 0).getD 0) (b:=l.cmask))
  have end_ := g.cache
  have limit := l.stack_at.toNat_lt
  unfold slot; rw [UInt32.toNat_add, UInt32.toNat_mul]
  change _ ≤ (_+(_*4)%4294967296)%4294967296 ∧ (_+(_*4)%4294967296)%4294967296 + 4 ≤ _
  omega

/-- Binary includes restrict (opcode 3, whose second operand is a packed
variable/value). ITE receives the normalized condition and two branches. -/
inductive Key where
  | binary (op x y : UInt32)
  | ite (c t e : UInt32)
  deriving DecidableEq, Repr

def Key.valid : Key → Prop
  | .binary op x _ => op.toNat ≤ 3 ∧ x.toNat < 2^28
  | .ite c _ _ => c.toNat < 2^28

def Key.slot (l : Layout) : Key → UInt32
  | .binary a b c | .ite a b c => BddCache.slot l a b c

@[ext] structure Row where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  deriving DecidableEq, Repr

def row (mem : Array UInt32) (i : UInt32) : Row :=
  ⟨mem.getD i.toNat 0,mem.getD (i+1).toNat 0,mem.getD (i+2).toNat 0,mem.getD (i+3).toNat 0⟩

def Key.entry : Key → UInt32 → UInt32 → Row
  | .binary op x y, r, stale => ⟨tag op x,y,r,stale⟩
  | .ite c t e, r, _ => ⟨tag 4 c,t,e,r⟩

def Key.matches : Key → Row → Bool
  | .binary op x y, w => w.a == tag op x && w.b == y
  | .ite c t e, w => w.a == tag 4 c && w.b == t && w.c == e

def Key.probe (k : Key) (w : Row) (flip : UInt32) :=
  if k.matches w then match k with
    | .binary .. => w.c
    | .ite .. => w.d ^^^ flip
  else NONE

theorem matches_entry {k stored : Key} (key : k.valid) (old : stored.valid) (r stale : UInt32) :
    k.matches (stored.entry r stale) = true ↔ k = stored := by
  cases k with
  | binary op x y =>
    obtain ⟨ok,hx⟩ := key
    cases stored with
    | binary op' x' y' =>
      obtain ⟨ok',hx'⟩ := old
      simp only [Key.matches,Key.entry,Bool.and_eq_true,beq_iff_eq, Key.binary.injEq]
      rw [tag_injective (by omega) (by omega) hx' hx]; grind
    | ite c t e =>
      have separate := (tag_injective (a:=4) (b:=op) (by decide) (by omega) old hx)
      have different : (4:UInt32) ≠ op := by intro eq; subst op; contradiction
      simp [Key.matches,Key.entry,separate,different]
  | ite c t e =>
    cases stored with
    | binary op x y =>
      obtain ⟨ok,hx⟩ := old
      have separate := (tag_injective (a:=op) (b:=4) (by omega) (by decide) hx key)
      have different : op ≠ (4:UInt32) := by intro eq; subst op; contradiction
      simp [Key.matches,Key.entry,separate,different]
    | ite c' t' e' =>
      simp only [Key.matches,Key.entry,Bool.and_eq_true,beq_iff_eq,Key.ite.injEq]
      rw [tag_injective (a:=4) (b:=4) (by decide) (by decide) old key]; grind

/-- Production binary and projected inline ITE reads, including the ITE result phase. -/
def read (l : Layout) (m : Array UInt32) (flip : UInt32) (f : Nat) : Key → Option (UInt32 × Array UInt32)
  | .binary op x y => cache_get l m op x y f
  | .ite c t e => ite_cache_get l m c t e flip f

theorem read_eq (l : Layout) (m : Array UInt32) (k : Key) (flip : UInt32) (f : Nat) :
    read l m flip f k = some (k.probe (row m (k.slot l)) flip,m) := by cases k <;> rfl

def publish (l : Layout) (m : Array UInt32) (r : UInt32) (f : Nat) : Key → Option (Unit × Array UInt32)
  | .binary op x y => apply_cache_put l m op x y r f
  | .ite c t e => ite_cache_put l m c t e r f

theorem restrict_publish (l : Layout) (m : Array UInt32) (e key r : UInt32) (f : Nat) :
    restrict_cache_put l m e key r f = publish l m r f (.binary OP_RESTRICT e key) := rfl

theorem publish_row {l : Layout} (g : Geometry l) (m : Array UInt32) (space : l.total.toNat ≤ m.size)
    (k : Key) (r : UInt32) (f : Nat) :
    ∃ out, publish l m r f k = some ((),out) ∧
      row out (k.slot l) = k.entry r (row m (k.slot l)).d ∧
      ∀ j, j < (k.slot l).toNat ∨ (k.slot l).toNat+4 ≤ j → out.getD j 0 = m.getD j 0 := by
  have bounds : (k.slot l).toNat+4 ≤ l.stack_at.toNat := by
    cases k <;> exact (slot_bounds g _ _ _).2
  let i := k.slot l
  have stack := g.stack
  have lim := l.stack_at.toNat_lt
  have addr : ∀ d : UInt32, d.toNat ≤ 3 → (i+d).toNat = i.toNat+d.toNat := by
    intro d hd; rw [UInt32.toNat_add,Nat.mod_eq_of_lt]; dsimp [i]; omega
  have a1 : (i+1).toNat=i.toNat+1 := addr 1 (by decide)
  have a2 : (i+2).toNat=i.toNat+2 := addr 2 (by decide)
  have a3 : (i+3).toNat=i.toNat+3 := addr 3 (by decide)
  have sz : i.toNat+3<m.size := by dsimp [i]; omega
  have b0 : i.toNat<m.size := by omega
  have b1 : i.toNat+1<m.size := by omega
  have b2 : i.toNat+2<m.size := by omega
  cases k with
  | binary op x y =>
    let out := ((m.setIfInBounds i.toNat (tag op x)).setIfInBounds (i+1).toNat y).setIfInBounds (i+2).toNat r
    refine ⟨out,rfl,?_,?_⟩
    · change row out i = (Key.binary op x y).entry r (row m i).d
      apply Row.ext <;> simp [out,row,Key.entry,a1,a2,a3,b0,b1,b2]
    · intro j hj
      change j < i.toNat ∨ i.toNat+4 ≤ j at hj
      have ne0 : i.toNat ≠ j := by omega
      have ne1 : i.toNat+1 ≠ j := by omega
      have ne2 : i.toNat+2 ≠ j := by omega
      simp [out,a1,a2,ne0,ne1,ne2]
  | ite c t e =>
    let out := (((m.setIfInBounds i.toNat (tag 4 c)).setIfInBounds (i+1).toNat t).setIfInBounds (i+2).toNat e).setIfInBounds (i+3).toNat r
    refine ⟨out,rfl,?_,?_⟩
    · change row out i = (Key.ite c t e).entry r (row m i).d
      apply Row.ext <;> simp [out,row,Key.entry,a1,a2,a3,b0,b1,b2,sz]
    · intro j hj
      change j < i.toNat ∨ i.toNat+4 ≤ j at hj
      have ne0 : i.toNat ≠ j := by omega
      have ne1 : i.toNat+1 ≠ j := by omega
      have ne2 : i.toNat+2 ≠ j := by omega
      have ne3 : i.toNat+3 ≠ j := by omega
      simp [out,a1,a2,a3,ne0,ne1,ne2,ne3]

private theorem slot_offset (base i : UInt32) (bound : base.toNat+4*i.toNat < 4294967296) :
    (base+i*4).toNat = base.toNat+4*i.toNat := by
  change (base.toNat+(i.toNat*4)%4294967296)%4294967296 = _; omega

private theorem aligned {l : Layout} (g : Geometry l) (k : Key) :
    ∃ n, (k.slot l).toNat = l.cache_at.toNat + 4*n := by
  have align (a b c : UInt32) : ∃ n, (slot l a b c).toNat = l.cache_at.toNat+4*n := by
    let i := (hash3 a b c 0).getD 0 &&& l.cmask
    have le : i.toNat ≤ l.cmask.toNat := UInt32.le_iff_toNat_le.mp UInt32.and_le_right
    have end_ := g.cache; have := l.stack_at.toNat_lt
    exact ⟨i.toNat,slot_offset l.cache_at i (by omega)⟩
  cases k <;> exact align _ _ _

/-- A write at the same physical address replaces the old key, including across
binary and ITE encodings. A write at a different address preserves the query. -/
theorem read_after_publish {l : Layout} (g : Geometry l) {m out : Array UInt32}
    (space : l.total.toNat ≤ m.size) {k stored : Key} (query : k.valid) (old : stored.valid)
    (r flip : UInt32) (f : Nat) (put : publish l m r f stored = some ((),out)) :
    read l out flip f k = some ((if k = stored then
      match k with | .binary .. => r | .ite .. => r ^^^ flip
      else if k.slot l = stored.slot l then NONE else k.probe (row m (k.slot l)) flip),out) := by
  obtain ⟨out',hput,atSlot,frame⟩ := publish_row g m space stored r f
  rw [put] at hput; cases hput
  rw [read_eq]
  by_cases same : k = stored
  · subst stored
    have hit := (matches_entry query query r (row m (k.slot l)).d).mpr rfl
    rw [atSlot]; simp only [if_true,Key.probe,hit]
    cases k <;> rfl
  · simp only [same,if_false]
    by_cases collide : k.slot l = stored.slot l
    · have miss := mt (matches_entry query old r (row m (stored.slot l)).d).mp same
      simp [collide,atSlot,Key.probe,miss]
    · have bounds : (k.slot l).toNat+4 ≤ l.stack_at.toNat := by
        cases k <;> exact (slot_bounds g _ _ _).2
      obtain ⟨q,hq⟩ := aligned g k
      obtain ⟨s,hs⟩ := aligned g stored
      have hne := mt UInt32.toNat_inj.mp collide
      have outside (n : Nat) (hn : n ≤ 3) :
          (k.slot l).toNat+n < (stored.slot l).toNat ∨ (stored.slot l).toNat+4 ≤ (k.slot l).toNat+n := by omega
      have addr (d : UInt32) (hd : d.toNat ≤ 3) : (k.slot l+d).toNat = (k.slot l).toNat+d.toNat := by
        have := l.stack_at.toNat_lt; rw [UInt32.toNat_add,Nat.mod_eq_of_lt]; omega
      have eqRow : row out (k.slot l) = row m (k.slot l) := by
        apply Row.ext
        · exact frame _ (outside 0 (by decide))
        all_goals dsimp [row]; rw [addr _ (by decide)]; apply frame; apply outside; decide
      simp [collide,eqRow]

/-- Exactly one otherwise-legal raw key matches a zero-filled slot. The apply
scheduler's terminal check handles it before consulting the cache. -/
theorem cleared {k : Key} (ok : k.valid) :
    k.matches ⟨0,0,0,0⟩ = true ↔ k = .binary 0 0 0 := by
  exact matches_entry ok (show (Key.binary 0 0 0).valid from ⟨by decide,by decide⟩) 0 0

theorem empty_binary {op x y : UInt32} (ok : (Key.binary op x y).valid)
    (reached : terminal_case op x y 0 = some NONE ∨ op = 3) :
    (Key.binary op x y).matches ⟨0,0,0,0⟩ = false := by
  cases e : (Key.binary op x y).matches ⟨0,0,0,0⟩ with
  | false => rfl
  | true =>
    have eq := (cleared ok).mp e
    cases eq
    rcases reached with h | h <;> contradiction

/-- The apply loop checks the original pair and queries the sorted pair. -/
theorem empty_apply {op x y : UInt32} (opBound : op.toNat ≤ 2)
    (hx : x.toNat < 2^28) (hy : y.toNat < 2^28)
    (reached : terminal_case op x y 0 = some NONE) :
    (Key.binary op (if x > y then y else x) (if x > y then x else y)).matches ⟨0,0,0,0⟩ = false := by
  by_cases reverse : x > y
  · simp only [reverse,if_true]
    cases hit : (Key.binary op y x).matches ⟨0,0,0,0⟩ with
    | false => rfl
    | true =>
      have eq := (cleared (k:=.binary op y x) ⟨by omega,hy⟩).mp hit
      cases eq; contradiction
  · simp only [reverse,if_false]
    exact empty_binary ⟨by omega,hx⟩ (Or.inl reached)

theorem restrict_distinct {v w x y k : UInt32} (hv : v.toNat < 2^31) (hw : w.toNat < 2^31)
    (hx : x.toNat < 2) (hy : y.toNat < 2) (f : Nat)
    (a : restrict_cache_key v x f = some k) (b : restrict_cache_key w y f = some k) : v=w ∧ x=y := by
  obtain ⟨_,a',ea⟩ := restrict_key hv hx f; rw [a] at a'; cases a'
  obtain ⟨_,b',eb⟩ := restrict_key hw hy f; rw [b] at b'; cases b'
  exact ⟨UInt32.toNat_inj.mp (by omega), UInt32.toNat_inj.mp (by omega)⟩

end Oak.BddCache
