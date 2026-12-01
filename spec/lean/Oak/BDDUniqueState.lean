import Oak.BDDUniqueBits
import Oak.SolverAllocation

set_option autoImplicit false
namespace Oak.BDDUnique
open Oak.CNFEmission

/-! Relation between an arena whose unique slots contain node+1 and one
whose slots contain a fingerprint and the node. Only the slot representation
may differ. Occupied slots refer to immutable, already allocated nodes. -/
inductive Cell where
  | var (n : UInt32) | low (n : UInt32) | high (n : UInt32) | slot (h : UInt32) | count | exceeded
  deriving DecidableEq

def Cell.addr (l : Layout) : Cell → UInt32
  | .var n => l.var_at+n | .low n => l.low_at+n | .high n => l.high_at+n
  | .slot h => l.unique_at+h | .count => l.state_at+STATE_COUNT | .exceeded => l.state_at+STATE_EXCEEDED

def Cell.valid (l : Layout) : Cell → Prop
  | .var n | .low n | .high n => n<l.cap
  | .slot h => h≤l.umask
  | .count | .exceeded => True

def readCell (l : Layout) (m : Array UInt32) (c : Cell) := m.getD (c.addr l).toNat 0
abbrev entry (l : Layout) (m : Array UInt32) (h : UInt32) := readCell l m (.slot h)
abbrev count (l : Layout) (m : Array UInt32) := readCell l m .count
def nodeHash (l : Layout) (m : Array UInt32) (n : UInt32) :=
  hashWord (readCell l m (.var n)) (readCell l m (.low n)) (readCell l m (.high n))

structure Geometry (l : Layout) : Prop where
  fit : ∀ n : UInt32, n<l.cap → n &&& l.umask = n
  cells : ∀ c : Cell, c.valid l → (c.addr l).toNat < l.total.toNat
  apart : ∀ c d : Cell, c.valid l → d.valid l → c.addr l = d.addr l → c = d
  cap : l.cap.toNat ≤ 1073741824

private theorem geometry_of_regions {l : Layout}
    (fit : ∀ n : UInt32, n<l.cap → n &&& l.umask = n)
    (bound : l.cap.toNat ≤ 1073741824)
    (lo : l.var_at.toNat+l.cap.toNat = l.low_at.toNat)
    (hi : l.low_at.toNat+l.cap.toNat = l.high_at.toNat)
    (un : l.high_at.toNat+l.cap.toNat = l.unique_at.toNat)
    (st : l.unique_at.toNat+l.umask.toNat < l.state_at.toNat)
    (en : l.state_at.toNat+1 < l.total.toNat) : Geometry l := by
  have limit := l.total.toNat_lt
  let offset (c : Cell) : Nat := match c with
    | .var n => l.var_at.toNat+n.toNat | .low n => l.low_at.toNat+n.toNat
    | .high n => l.high_at.toNat+n.toNat | .slot h => l.unique_at.toNat+h.toNat
    | .count => l.state_at.toNat | .exceeded => l.state_at.toNat+1
  have physical (c : Cell) (valid : c.valid l) :
      (c.addr l).toNat = offset c ∧ offset c < l.total.toNat := by
    cases c <;> simp only [Cell.valid,UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le] at valid <;>
      simp only [Cell.addr,offset,STATE_COUNT,STATE_EXCEEDED,UInt32.toNat_add,
        UInt32.toNat_ofNat,Nat.reducePow,Nat.reduceMod] <;> omega
  refine ⟨fit,fun c valid => (physical c valid).1 ▸ (physical c valid).2,?_,bound⟩
  intro c d vc vd same
  have eq := congrArg UInt32.toNat same
  rw [(physical c vc).1,(physical d vd).1] at eq
  cases c <;> cases d <;>
    simp only [Cell.valid,UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le,offset] at vc vd eq <;>
    first | rfl | (congr 1; apply UInt32.toNat_inj.mp; omega) | omega

theorem geometry {cap terms variants : UInt32} {f : Nat} {l : Layout}
    (ok : bdd_allocation_fits cap terms variants f = some true) (built : layout_for cap terms f = some l) :
    Geometry l := by
  obtain ⟨small,_,_,u,pow,budget⟩ := Oak.SolverAllocation.bdd_admitted _ _ _ _ ok
  have fields : l.cap=cap ∧ l.umask=u-1 := by
    simp only [layout_for,pow,Option.pure_def,Bind.bind,Option.bind,Option.some.injEq] at built
    subst l; exact ⟨rfl,rfl⟩
  obtain ⟨cl,run,shape⟩ : ∃ cl, layout_for_clauses cap terms 0 f=some cl ∧ cl.var_at=l.var_at ∧
      cl.low_at=l.low_at ∧ cl.high_at=l.high_at ∧ cl.unique_at=l.unique_at ∧ cl.state_at=l.state_at ∧ cl.total=l.total := by
    simp only [layout_for_clauses,built,Bind.bind,Option.bind,Option.pure_def]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,UInt32.add_zero _⟩
  have room : Oak.CNFLayout.footprint cap terms 0 u < 4294967296 := by
    unfold Oak.SolverAllocation.bddWords at budget
    unfold Oak.CNFLayout.footprint
    change 3*cap.toNat+5*u.toNat+16*(Oak.CNFLayout.stackSlots cap).toNat+64*terms.toNat+3120+0 < _
    omega
  obtain ⟨lo,hi,un,ca,stack,bits,sel,st,cla,tot,_⟩ := Oak.CNFLayout.complete_regions _ _ _ _ _ cl pow run room
  obtain ⟨v,a,b,c,s,t⟩ := shape
  rw [v,a] at lo; rw [a,b] at hi; rw [b,c] at un; rw [c] at ca
  rw [s] at st cla; rw [t] at tot
  -- The allocator returns a positive table size even for a zero node budget.
  have nz_loop {n p q : UInt32} {f : Nat} (p0 : 0 < p.toNat) (nb : n.toNat ≤ 2147483648)
      (run : next_pow2.loop1 n p f = some q) : 0 < q.toNat := by
    induction f generalizing p with
    | zero => contradiction
    | succ f ih =>
      by_cases more : p<n
      · have m := UInt32.lt_iff_toNat_lt.mp more
        apply ih (p:=p*2) _ (by simpa [next_pow2.loop1,more] using run)
        change 0 < (p.toNat*2)%4294967296; omega
      · have eq : p=q := by simpa [next_pow2.loop1,more] using run
        rwa [←eq]
  have pos : 0<u.toNat := nz_loop (n:=cap*2) (p:=1) (by decide)
    (by change (cap.toNat*2)%4294967296 ≤ 2147483648; omega) (by simpa [next_pow2] using pow)
  have mask : l.umask.toNat < u.toNat := by
    rw [fields.2,UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact pos)]
    change u.toNat-1 < u.toNat; omega
  apply geometry_of_regions _ (fields.1 ▸ small) (fields.1 ▸ lo) (fields.1 ▸ hi) (fields.1 ▸ un) (by omega) (by omega)
  intro n hn
  rw [fields.1] at hn; rw [fields.2]; exact fits small hn pow

structure State (l : Layout) (a b : Array UInt32) : Prop where
  geo : Geometry l
  sameSize : a.size=b.size
  space : l.total.toNat ≤ a.size
  nonUnique : ∀ q : Nat, (∀ h, h≤l.umask → (l.unique_at+h).toNat ≠ q) → b.getD q 0 = a.getD q 0
  positive : 0 < (count l a).toNat
  slots : ∀ h, h≤l.umask →
    if entry l a h = 0 then entry l b h = 0 else
      let n := entry l a h - 1
      0<n.toNat ∧ n.toNat < (count l a).toNat ∧ n<l.cap ∧
        entry l b h = packed l.umask (nodeHash l a n) n

  /-- Every occupied slot was written by an insertion. Even a full node
  arena leaves at least one of the mask's addressable slots empty. -/
  occupiedSlots : ∃ used : List Nat, used.length < (count l a).toNat ∧ used.length ≤ l.umask.toNat ∧
    ∀ h, h ≤ l.umask → entry l a h ≠ 0 → h.toNat ∈ used

private theorem away {l : Layout} (g : Geometry l) (c : Cell) (valid : c.valid l)
    (notSlot : ∀ h, c ≠ .slot h) :
    ∀ h, h≤l.umask → (l.unique_at+h).toNat ≠ (c.addr l).toNat := by
  intro h idx eq
  exact notSlot h ((g.apart (.slot h) c idx valid (UInt32.toNat_inj.mp eq)).symm)

theorem State.countEq {l a b} (s : State l a b) : count l b = count l a :=
  s.nonUnique _ (away s.geo .count trivial (by intro _ eq; cases eq))

theorem State.empty {l a b} (s : State l a b) {h : UInt32} (idx : h≤l.umask) :
    entry l b h=0 ↔ entry l a h=0 := by
  have enc := s.slots h idx
  split at enc
  · simp_all
  · rename_i ne; obtain ⟨pos,_,node,word⟩ := enc
    have nz : entry l a h-1 ≠ 0 := by intro eg; rw [eg] at pos; contradiction
    have nn := nonzero l.umask (nodeHash l a (entry l a h-1)) _ nz (s.geo.fit _ node)
    simp_all

theorem State.occupied {l a b} (s : State l a b) {h : UInt32} (idx : h≤l.umask) (ne : entry l a h ≠ 0) :
    let n := entry l a h-1
    entry l b h = packed l.umask (nodeHash l a n) n ∧ n &&& l.umask = n ∧
    readCell l b (.var n) = readCell l a (.var n) ∧ readCell l b (.low n) = readCell l a (.low n) ∧
    readCell l b (.high n) = readCell l a (.high n) := by
  have enc := s.slots h idx
  simp only [ne,if_false] at enc
  obtain ⟨_,_,valid,word⟩ := enc
  exact ⟨word,s.geo.fit _ valid,s.nonUnique _ (away s.geo (.var _) valid (by intro _ eq; cases eq)),
    s.nonUnique _ (away s.geo (.low _) valid (by intro _ eq; cases eq)),
    s.nonUnique _ (away s.geo (.high _) valid (by intro _ eq; cases eq))⟩

theorem State.initial {l : Layout} (g : Geometry l) (m : Array UInt32) (space : l.total.toNat ≤ m.size)
    (countOne : count l m = 1) (empty : ∀ h, h≤l.umask → entry l m h = 0) : State l m m :=
  ⟨g,rfl,space,by intros; rfl,by rw [countOne]; decide,by intro h idx; simp [empty h idx],
    ⟨[],by simp [countOne],by simp,by intro h idx ne; exact (ne (empty h idx)).elim⟩⟩

def store (l : Layout) (m : Array UInt32) (c : Cell) (v : UInt32) := m.setIfInBounds (c.addr l).toNat v

private theorem store_nat {l m} (g : Geometry l) {c : Cell} (valid : c.valid l)
    (space : l.total.toNat ≤ m.size) (q : Nat) (v : UInt32) :
    (store l m c v).getD q 0 = if (c.addr l).toNat=q then v else m.getD q 0 := by
  have inside := Nat.lt_of_lt_of_le (g.cells c valid) space
  simp only [store,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  split <;> simp_all

private theorem store_cell {l m} (g : Geometry l) {c d : Cell} (vc : c.valid l) (vd : d.valid l)
    (space : l.total.toNat ≤ m.size) (v : UInt32) :
    readCell l (store l m c v) d = if c=d then v else readCell l m d := by
  unfold readCell; rw [store_nat g vc space]
  by_cases eq : c=d
  · simp [eq]
  · have ne := mt (fun (h : (c.addr l).toNat=(d.addr l).toNat) => g.apart _ _ vc vd (UInt32.toNat_inj.mp h)) eq
    simp [eq,ne]

@[simp] private theorem size_store (l m c v) : (store l m c v).size=m.size := Array.size_setIfInBounds

def insertWords (l : Layout) (m : Array UInt32) (n h v low high word : UInt32) :=
  store l (store l (store l (store l (store l m (.var n) v) (.low n) low) (.high n) high) (.slot h) word) .count (n+1)

private theorem insert_read {l m n h} (g : Geometry l) (space : l.total.toNat ≤ m.size)
    (room : n<l.cap) (idx : h≤l.umask) (v low high word : UInt32) (c : Cell) (valid : c.valid l) :
    readCell l (insertWords l m n h v low high word) c =
      if Cell.count=c then n+1 else if Cell.slot h=c then word else
      if Cell.high n=c then high else if Cell.low n=c then low else if Cell.var n=c then v else readCell l m c := by
  unfold insertWords
  rw [store_cell g (c:=.count) trivial valid (by simpa using space),
    store_cell g (c:=.slot h) idx valid (by simpa using space),
    store_cell g (c:=.high n) room valid (by simpa using space),
    store_cell g (c:=.low n) room valid (by simpa using space),
    store_cell g (c:=.var n) room valid (by simpa using space)]

private theorem insert_nat {l m n h} (g : Geometry l) (space : l.total.toNat ≤ m.size)
    (room : n<l.cap) (idx : h≤l.umask) (v low high word : UInt32) (q : Nat) :
    (insertWords l m n h v low high word).getD q 0 =
      if (Cell.count.addr l).toNat=q then n+1 else if ((Cell.slot h).addr l).toNat=q then word else
      if ((Cell.high n).addr l).toNat=q then high else if ((Cell.low n).addr l).toNat=q then low else
      if ((Cell.var n).addr l).toNat=q then v else m.getD q 0 := by
  unfold insertWords
  rw [store_nat g (c:=.count) trivial (by simpa using space),
    store_nat g (c:=.slot h) idx (by simpa using space),
    store_nat g (c:=.high n) room (by simpa using space),
    store_nat g (c:=.low n) room (by simpa using space),
    store_nat g (c:=.var n) room (by simpa using space)]

theorem State.insert {l a b} (s : State l a b) {h : UInt32} (idx : h≤l.umask)
    (_oldEmpty : entry l a h = 0) (room : count l a < l.cap) (v low high : UInt32) :
    let n := count l a
    State l (insertWords l a n h v low high (n+1))
      (insertWords l b n h v low high (packed l.umask (hashWord v low high) n)) := by
  let n := count l a
  let fw := packed l.umask (hashWord v low high) n
  let a' := insertWords l a n h v low high (n+1)
  let b' := insertWords l b n h v low high fw
  change State l a' b'
  have ra := insert_read (n:=n) s.geo s.space room idx v low high (n+1)
  have sizeB : l.total.toNat ≤ b.size := s.sameSize ▸ s.space
  have rb := insert_read (n:=n) s.geo sizeB room idx v low high fw
  have ct : count l a' = n+1 := by exact (ra .count trivial).trans (if_pos rfl)
  have bound := s.geo.cap
  have nh := UInt32.lt_iff_toNat_lt.mp room
  have next : (n+1).toNat = n.toNat+1 := by change (n.toNat+1)%4294967296 = _; change n.toNat < l.cap.toNat at nh; omega
  have inc : n+1 ≠ 0 := by intro eq; rw [eq] at next; change 0 = _ at next; omega
  refine ⟨s.geo,by simpa [a',b',insertWords] using s.sameSize,by simpa [a',insertWords] using s.space,?_,?_,?_,?_⟩
  · intro q outside
    have ne : ((Cell.slot h).addr l).toNat ≠ q := outside h idx
    simp only [a',b',insert_nat (n:=n) s.geo s.space room idx,insert_nat (n:=n) s.geo sizeB room idx,ne,if_false,s.nonUnique q outside]
  · rw [ct,next]; omega
  · intro j good
    have readA : entry l a' j = if h=j then n+1 else entry l a j := by
      simpa only [a',entry,reduceCtorEq,Cell.slot.injEq,if_false] using ra (.slot j) good
    have readB : entry l b' j = if h=j then fw else entry l b j := by
      simpa only [b',entry,reduceCtorEq,Cell.slot.injEq,if_false] using rb (.slot j) good
    rw [readA,readB,ct]
    by_cases same : h=j
    · simp only [same,if_true,inc,if_false,UInt32.add_sub_cancel]
      have fields : nodeHash l a' n = hashWord v low high := by
        unfold nodeHash
        rw [show readCell l a' (.var n)=v by simpa [a'] using ra (.var n) room,
            show readCell l a' (.low n)=low by simpa [a'] using ra (.low n) room,
            show readCell l a' (.high n)=high by simpa [a'] using ra (.high n) room]
      exact ⟨s.positive,by omega,room,by rw [fields]⟩
    · simp only [same,if_false]
      have prior := s.slots j good
      split at prior
      · rename_i empty; simpa [empty] using prior
      · rename_i live
        simp only [live,if_false]
        let prev := entry l a j-1
        obtain ⟨pos,older,valid,code⟩ := prior
        change prev.toNat < n.toNat at older
        have different : n ≠ prev := by intro e; rw [e] at older; omega
        have fields : nodeHash l a' prev = nodeHash l a prev := by
          unfold nodeHash
          rw [show readCell l a' (.var prev)=readCell l a (.var prev) by simpa [a',different] using ra (.var prev) valid,
              show readCell l a' (.low prev)=readCell l a (.low prev) by simpa [a',different] using ra (.low prev) valid,
              show readCell l a' (.high prev)=readCell l a (.high prev) by simpa [a',different] using ra (.high prev) valid]
        exact ⟨pos,by change prev.toNat < _; omega,valid,by rw [show entry l a j-1=prev from rfl,fields]; exact code⟩
  · obtain ⟨used,below,_,covers⟩ := s.occupiedSlots
    change used.length < n.toNat at below
    have fits : n ≤ l.umask := (s.geo.fit n room) ▸ UInt32.and_le_right (a := n) (b := l.umask)
    refine ⟨h.toNat :: used, by simp only [List.length_cons,ct,next]; omega,
      by have := UInt32.le_iff_toNat_le.mp fits; simp only [List.length_cons]; omega, ?_⟩
    intro j valid live
    by_cases same : h=j
    · simp [same]
    · have unmodified : entry l a' j = entry l a j := by simpa [a',same] using ra (.slot j) valid
      exact List.mem_cons_of_mem _ (covers j valid (unmodified ▸ live))

theorem State.exhaust {l a b} (s : State l a b) :
    State l (store l a .exceeded 1) (store l b .exceeded 1) := by
  have sizeB : l.total.toNat ≤ b.size := s.sameSize ▸ s.space
  have ra (d : Cell) (valid : d.valid l) := store_cell s.geo (m:=a) (c:=.exceeded) trivial valid s.space 1
  have rb (d : Cell) (valid : d.valid l) := store_cell s.geo (m:=b) (c:=.exceeded) trivial valid sizeB 1
  have ct : count l (store l a .exceeded 1) = count l a := by
    simpa using ra .count trivial
  refine ⟨s.geo,by simpa using s.sameSize,by simpa using s.space,?_,by rw [ct]; exact s.positive,?_,?_⟩
  · intro q outside
    simp [store_nat s.geo (c:=.exceeded) trivial s.space,store_nat s.geo (c:=.exceeded) trivial sizeB,s.nonUnique q outside]
  · intro j idx
    have ea : entry l (store l a .exceeded 1) j=entry l a j := by simpa using ra (.slot j) idx
    have eb : entry l (store l b .exceeded 1) j=entry l b j := by simpa using rb (.slot j) idx
    rw [ea,eb,ct]; have prior := s.slots j idx
    split at prior
    · rename_i eq; simpa [eq] using prior
    · rename_i ne; simp only [ne,if_false]
      obtain ⟨pos,older,valid,code⟩ := prior
      refine ⟨pos,older,valid,code.trans ?_⟩
      simp only [nodeHash,store_cell s.geo (c:=.exceeded) trivial (d:=.var _) valid s.space,
        store_cell s.geo (c:=.exceeded) trivial (d:=.low _) valid s.space,
        store_cell s.geo (c:=.exceeded) trivial (d:=.high _) valid s.space,reduceCtorEq,if_false]

  · obtain ⟨used,below,space,covered⟩ := s.occupiedSlots
    refine ⟨used,ct ▸ below,space,?_⟩
    intro j valid live
    have unmodified : entry l (store l a .exceeded 1) j = entry l a j := by simpa using ra (.slot j) valid
    exact covered j valid (unmodified ▸ live)

/-- A concrete initialized table for every allocation. Production initialization
also sets scratch and metadata; State.initial allows arbitrary contents there. -/
def zeroTable (l : Layout) := store l (Array.replicate l.total.toNat 0) .count 1

theorem State.zeroTable {l : Layout} (g : Geometry l) : State l (zeroTable l) (zeroTable l) := by
  let m := Array.replicate l.total.toNat (0:UInt32)
  have size : l.total.toNat ≤ m.size := by simp [m]
  apply State.initial g
  · change l.total.toNat ≤ (store l m .count 1).size
    simpa only [size_store] using size
  · exact (store_cell g (m:=m) (c:=.count) (d:=.count) trivial trivial size 1).trans (if_pos rfl)
  · intro h idx
    change readCell l (store l m .count 1) (.slot h) = 0
    rw [store_cell g (c:=.count) (d:=.slot h) trivial idx size]
    simp only [reduceCtorEq,if_false,readCell,m,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
    split <;> rfl

end Oak.BDDUnique
