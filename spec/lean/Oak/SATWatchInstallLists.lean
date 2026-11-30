import Oak.SATWatchCache

/-! Exact chains and ownership of partially installed watch lists. -/
namespace Oak.SATPropagation.WatchInstallLists

open Oak WatchSearch WatchSearch.Relocation WatchCache

/-- The literal in a node's own watched slot of its physical owner. -/
def watched (l : SatLayout) (m : Array UInt32) (n : UInt32) : UInt32 :=
  opposite l m (n ^^^ 1)

/-- Prepend exactly one watch node to exactly one literal's list. -/
def push (lists : UInt32 → List UInt32) (word node f : UInt32) :=
  if f = word then node :: lists f else lists f

/-- List membership is exact for the installed subset. Including a node
requires a valid two-watch owner and an addressable literal head. -/
structure State (l : SatLayout) (m : Array UInt32) (installed : UInt32 → Prop)
    (lists : UInt32 → List UInt32) : Prop where
  active : ∀ n, installed n → Watched l m n
  bounded : ∀ n, installed n → (Pointer.head (watched l m n)).valid l
  physical : ∀ f, (Pointer.head f).valid l → Represents l m f (lists f)
  nodup : ∀ f, (Pointer.head f).valid l → (lists f).Nodup
  membership : ∀ f, (Pointer.head f).valid l → ∀ n, n ∈ lists f ↔ installed n ∧ watched l m n = f

theorem State.empty {l m} (cleared : ∀ f, (Pointer.head f).valid l → (Pointer.head f).read l m = SAT_NONE) :
    State l m (fun _ => False) (fun _ => []) := by
  exact ⟨by simp,by simp,fun f valid => ⟨cleared f valid,trivial⟩,by simp,by simp⟩

theorem State.congr {l m installed installed' lists lists'} (old : State l m installed lists)
    (nodes : ∀ n, installed n ↔ installed' n) (chains : ∀ f, (Pointer.head f).valid l → lists f = lists' f) :
    State l m installed' lists' := by
  refine ⟨fun n hn => old.active n ((nodes n).2 hn),fun n hn => old.bounded n ((nodes n).2 hn),?_,?_,?_⟩
  · intro f valid; rw [← chains f valid]; exact old.physical f valid
  · intro f valid; rw [← chains f valid]; exact old.nodup f valid
  · intro f valid n; rw [← chains f valid,old.membership f valid n,nodes]

private theorem addAddr {a b : UInt32} (h : a.toNat + b.toNat < 2^32) :
    (a+b).toNat = a.toNat+b.toNat := by rw [UInt32.toNat_add,Nat.mod_eq_of_lt h]

private theorem sibling {n : UInt32} : owner (n ^^^ 1) = owner n ∧ (oppositeSlot (n ^^^ 1)).toNat = (n &&& 1).toNat := by
  constructor
  · exact sibling_owner n
  · rw [oppositeSlot,UInt32.toNat_sub_of_le _ _ UInt32.and_le_right,parity,parity,UInt32.toNat_xor,UInt32.toNat_one]
    have : ((n.toNat ^^^ 1) % 2 = 1) ↔ n.toNat % 2 ≠ 1 := by simp
    omega

private theorem siblingWatched {l m n} : Watched l m (n ^^^ 1) ↔ Watched l m n := by
  unfold Watched; rw [sibling.1]

theorem watched_opposite (l : SatLayout) (m : Array UInt32) (n : UInt32) :
    watched l m n = opposite l m (n ^^^ 1) := rfl

theorem watched_at (l : SatLayout) (m : Array UInt32) (n : UInt32) :
    watched l m n = m.getD (l.store_at.toNat + ActiveDB.start l m (owner n) + (n &&& 1).toNat) 0 := by
  simp only [watched,opposite,sibling.1,sibling.2]

private theorem watched_frame {l m out node} (stores : Installation l m out node) {q} (live : Watched l m q) :
    watched l out q = watched l m q := by
  rw [watched_opposite,watched_opposite l m]; exact stores.words _ (siblingWatched.mpr live)

theorem encoded {l m c k} (layout : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m)
    (live : c.toNat < ActiveDB.count l m) (side : k ≤ 1) :
    (2*c+k).toNat = 2*c.toNat+k.toNat ∧ owner (2*c+k) = c ∧ (2*c+k) &&& 1 = k ∧
      (Pointer.link (2*c+k)).valid l ∧ 2*c+k ≠ SAT_NONE := by
  have cap := db.bounded
  have links := layout.regions.links
  have top := l.watch_block_at.toNat_lt
  have hk : k.toNat ≤ 1 := UInt32.le_iff_toNat_le.mp side
  have hn : (2*c+k).toNat = 2*c.toNat+k.toNat := by
    simp only [UInt32.toNat_add,UInt32.toNat_mul,show (2:UInt32).toNat = 2 by rfl,
      Nat.mod_eq_of_lt (show 2*c.toNat < 2^32 by omega),Nat.mod_eq_of_lt (show 2*c.toNat+k.toNat < 2^32 by omega)]
  refine ⟨hn,?_,?_,?_,?_⟩
  · apply UInt32.toNat_inj.mp; rw [WatchCache.index,hn]; omega
  · apply UInt32.toNat_inj.mp; rw [parity,hn]; omega
  · change _ < 2*l.clause_cap.toNat; omega
  · intro eq; rw [eq] at hn; change 4294967295 = _ at hn; omega

theorem watched_encoded {l m c k} (layout : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m)
    (live : c.toNat < ActiveDB.count l m) (wide : 2 ≤ ActiveDB.width l m c) (side : k ≤ 1) :
    watched l m (2*c+k) = literal l m (m.getD (l.starts_at+c).toNat 0) k := by
  obtain ⟨_,own,slot,_,_⟩ := encoded layout db live side
  have st := layout.starts
  have cap := db.bounded
  have room := db.store _ live
  have store := layout.regions.store
  have high := l.watch_head_at.toNat_lt
  have hk : k.toNat ≤ 1 := UInt32.le_iff_toNat_le.mp side
  have desc : (l.starts_at+c).toNat = l.starts_at.toNat+c.toNat := addAddr (by omega)
  rw [watched_at]
  unfold literal
  rw [own,slot,desc]
  change m.getD (l.store_at.toNat + ActiveDB.start l m c + k.toNat) 0 =
    m.getD (l.store_at + m.getD (l.starts_at.toNat+c.toNat) 0 + k).toNat 0
  have startAddr := addAddr (a := l.store_at) (b := m.getD (l.starts_at.toNat+c.toNat) 0)
    (show l.store_at.toNat + ActiveDB.start l m c < 2^32 by omega)
  rw [addAddr (by rw [startAddr]; change l.store_at.toNat + ActiveDB.start l m c + k.toNat < _; omega),startAddr]

private theorem ptrIn {l m} (r : ActiveDB.Layout l m) {p : Pointer} (valid : p.valid l) :
    l.watch_head_at.toNat ≤ p.addr l ∧ p.addr l < l.watch_block_at.toNat := by
  have h := r.regions.heads; have n := r.regions.links
  cases p <;> simp only [Pointer.addr,Pointer.valid] at * <;> omega

private theorem addrEq {l m} (layout : ActiveDB.Layout l m) {p q : Pointer} (vp : p.valid l) (vq : q.valid l) :
    p.addr l = q.addr l ↔ p = q := by
  have h := layout.regions.heads
  cases p <;> cases q <;> simp_all [Pointer.valid,Pointer.addr,UInt32.toNat_inj] <;> omega

private theorem read_set (m : Array UInt32) {i : Nat} (v : UInt32) (q : Nat) (fits : i < m.size) :
    (m.setIfInBounds i v).getD q 0 = if q=i then v else m.getD q 0 := by
  by_cases h : q=i
  · subst q; simp [fits,Array.getD_eq_getD_getElem?]
  · simp [h,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne (Ne.symm h)]

/-- The emitted watch install changes the selected head and the new node's
link, including when the destination list was already nonempty. -/
theorem pointers {l m out c k fuel} (layout : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m)
    (live : c.toNat < ActiveDB.count l m) (wide : 2 ≤ ActiveDB.width l m c) (side : k ≤ 1)
    (head : (Pointer.head (watched l m (2*c+k))).valid l)
    (ran : sat_watch l m c k fuel = some ((),out)) :
    let n := 2*c+k
    let f := watched l m n
    out.size = m.size ∧ ∀ p : Pointer, p.valid l → p.read l out =
      if p = .head f then n else if p = .link n then (Pointer.head f).read l m else p.read l m := by
  intro n f
  let pre := if k = 0 then m.setIfInBounds (l.remap_at+c).toNat 2 else m
  let tail := pre.setIfInBounds (l.watch_next_at+n).toNat (pre.getD (l.watch_head_at+f).toNat 0)
  let linked := tail.setIfInBounds (l.watch_head_at+f).toNat n
  have eqw := watched_encoded layout db live wide side
  have source : out = linked.setIfInBounds (l.watch_block_at+n).toNat
      (linked.getD (l.store_at + linked.getD (l.starts_at+c).toNat 0 + (1-k)).toNat 0) := by
    by_cases eq : k = 0 <;> simpa [sat_watch,n,f,pre,tail,linked,eq,eqw,literal] using ran.symm
  have size : pre.size = m.size := by by_cases eq : k = 0 <;> simp [pre,eq]
  have cap := db.bounded
  have blocks := layout.regions.blocks; have scratch := layout.scratch
  have state := layout.state; have top := l.state_at.toNat_lt
  have room := layout.regions.allocated
  have hn : (Pointer.link n).valid l := (encoded layout db live side).2.2.2.1
  have nk : n.toNat < 2*l.clause_cap.toNat := hn
  have hf : (Pointer.head f).valid l := head
  have cut := ptrIn layout hn
  have hd := ptrIn layout hf
  have cursor := addAddr (a := l.remap_at) (b := c) (by omega)
  have block := addAddr (a := l.watch_block_at) (b := n) (by omega)
  have link : (l.watch_next_at+n).toNat = (Pointer.link n).addr l := addAddr (by simpa [Pointer.addr] using Nat.lt_trans cut.2 l.watch_block_at.toNat_lt)
  have dest : (l.watch_head_at+f).toNat = (Pointer.head f).addr l := addAddr (by simpa [Pointer.addr] using Nat.lt_trans hd.2 l.watch_block_at.toNat_lt)
  have preRead (p : Pointer) (v : p.valid l) : pre.getD (p.addr l) 0 = p.read l m := by
    have h := ptrIn layout v
    have diff : (l.remap_at+c).toNat ≠ p.addr l := by rw [cursor]; omega
    by_cases eq : k = 0 <;> simp only [pre,eq,ite_true,ite_false,Pointer.read,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne diff]
  refine ⟨by rw [source]; simp [linked,tail,size],?_⟩
  intro p valid
  have hp := ptrIn layout valid
  have diff : (l.watch_block_at+n).toNat ≠ p.addr l := by rw [block]; omega
  rw [source]
  unfold Pointer.read
  rw [show (linked.setIfInBounds (l.watch_block_at+n).toNat _).getD (p.addr l) 0 = linked.getD (p.addr l) 0 by
    simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne diff]]
  dsimp only [linked]
  rw [dest, read_set _ _ _ (show (Pointer.head f).addr l < tail.size by simp [tail,size]; omega)]
  dsimp only [tail]
  rw [link, dest, read_set _ _ _ (show (Pointer.link n).addr l < pre.size by omega)]
  simp only [addrEq layout valid hf,addrEq layout valid hn, preRead _ hf,preRead _ valid,Pointer.read]


private theorem chain_transport {l m out stop xs} (links : Chain l m stop xs)
    (same : ∀ q ∈ xs, (Pointer.link q).valid l → (Pointer.link q).read l out = (Pointer.link q).read l m) :
    Chain l out stop xs := by
  induction xs with
  | nil => trivial
  | cons n ns ih =>
    obtain ⟨valid,live,link,tail⟩ := links
    exact ⟨valid,live,(same _ (by simp) valid).trans link,
      ih tail (fun q h => same q (by simp [h]))⟩

/-- Transport through writes that preserve the installed nodes' decoded
words, their reachability, and the physical head/link region. -/
theorem State.frame {l m out installed lists} (prior : State l m installed lists)
    (active : ∀ n, installed n → Watched l out n)
    (words : ∀ n, installed n → watched l out n = watched l m n)
    (ptr : ∀ p : Pointer, p.valid l → p.read l out = p.read l m) :
    State l out installed lists := by
  refine ⟨active,fun n hn => words n hn ▸ prior.bounded n hn,?_,prior.nodup,?_⟩
  · intro f valid
    obtain ⟨head,chain⟩ := prior.physical f valid
    exact ⟨(ptr _ valid).trans head, chain_transport chain (fun q _ v => ptr _ v)⟩
  · intro f valid q
    rw [prior.membership _ valid]
    exact and_congr_right (fun hn => by rw [words q hn])

/-- Inserting a fresh node gives an exact new forest, with the node first on
its watched literal's old list. Prior nodes of the same literal remain in
order, including the other watch of the very same clause. -/
theorem State.install {l m out installed lists c k fuel} (prior : State l m installed lists)
    (layout : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m) (live : c.toNat < ActiveDB.count l m)
    (wide : 2 ≤ ActiveDB.width l m c) (side : k ≤ 1) (head : (Pointer.head (watched l m (2*c+k))).valid l)
    (fresh : ¬installed (2*c+k)) (ran : sat_watch l m c k fuel = some ((),out)) :
    State l out (fun q => q = 2*c+k ∨ installed q) (push lists (watched l m (2*c+k)) (2*c+k)) := by
  let n := 2*c+k
  let f := watched l m n
  have trace := (pointers layout db live wide side head ran).2
  change ∀ p : Pointer, p.valid l → p.read l out =
    if p = .head f then n else if p = .link n then (Pointer.head f).read l m else p.read l m at trace
  have sourceHead : (literal l m (m.getD (l.starts_at+c).toNat 0) k).toNat < 2*(l.vars.toNat+1) := by
    rw [← watched_encoded layout db live wide side]; exact head
  have stores := WatchCache.install layout db live wide side sourceHead ran
  obtain ⟨_,own,_,vn,nn⟩ := encoded layout db live side
  have nWatch : Watched l m n := by unfold Watched; change owner n = _ at own; rw [own]; exact ⟨live,wide⟩
  have watchIn (q : UInt32) (hq : q = n ∨ installed q) : Watched l m q := hq.elim (fun eq => eq ▸ nWatch) (prior.active q)
  have words (q : UInt32) (hq : q = n ∨ installed q) : watched l out q = watched l m q := watched_frame stores (watchIn q hq)
  have absent (g : UInt32) (vg : (Pointer.head g).valid l) : n ∉ lists g :=
    fun h => fresh ((prior.membership _ vg _).mp h).1
  change State l out (fun q => q = n ∨ installed q) (push lists f n)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨active,paired⟩ := watchIn q hq
    unfold Watched
    rw [stores.headers.count_eq, stores.headers.widths _ active]
    exact ⟨active,paired⟩
  · intro q hq
    rw [words _ hq]
    exact hq.elim (fun eq => eq ▸ head) (prior.bounded q)
  · intro g valid
    obtain ⟨oldHead,oldChain⟩ := prior.physical g valid
    have tail : Chain l out SAT_NONE (lists g) := by
      apply chain_transport oldChain
      intro q inList validLink
      have ne : q ≠ n := fun eq => absent g valid (eq ▸ inList)
      simpa [ne] using trace (.link q) validLink
    by_cases eq : g = f
    · subst g
      refine ⟨?_,?_⟩
      · simpa [push] using trace (.head f) valid
      · simp only [push,ite_true]
        refine ⟨vn,nn,?_,tail⟩
        simpa using (show (Pointer.link n).read l out = (Pointer.head f).read l m by simpa using trace (.link n) vn).trans oldHead
    · simp only [push,if_neg eq]
      exact ⟨(show (Pointer.head g).read l out = (Pointer.head g).read l m by simpa [eq] using trace _ valid).trans oldHead,tail⟩
  · intro g valid
    by_cases eq : g = f
    · simp only [push,if_pos eq,List.nodup_cons]; exact ⟨absent _ valid,prior.nodup _ valid⟩
    · simpa [push,eq] using prior.nodup _ valid
  · intro g valid q
    have old := prior.membership g valid q
    constructor
    · intro member
      by_cases eq : g = f
      · simp only [push,if_pos eq,List.mem_cons] at member
        rcases member with rfl | member
        · exact ⟨.inl rfl,(words _ (.inl rfl)).trans eq.symm⟩
        · obtain ⟨was,word⟩ := old.mp member
          exact ⟨.inr was,(words _ (.inr was)).trans word⟩
      · simp only [push,if_neg eq] at member
        obtain ⟨was,word⟩ := old.mp member
        exact ⟨.inr was,(words _ (.inr was)).trans word⟩
    · rintro ⟨hq,word⟩
      rw [words _ hq] at word
      rcases hq with rfl | was
      · change f = g at word; simp [push,word]
      · have inside := old.mpr ⟨was,word⟩
        unfold push; split <;> simp [inside]

/-- The production calls for slots zero and then one. Both heads are the
original row literals, even when they coincide. The new lists reflect the
actual last-in-first-out order with no distinct-literal assumption. -/
theorem State.installPair {l m mid out installed lists c fuel₀ fuel₁} (prior : State l m installed lists)
    (layout : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m) (live : c.toNat < ActiveDB.count l m)
    (wide : 2 ≤ ActiveDB.width l m c)
    (head₀ : (Pointer.head (watched l m (2*c))).valid l)
    (head₁ : (Pointer.head (watched l m (2*c+1))).valid l)
    (fresh₀ : ¬installed (2*c)) (fresh₁ : ¬installed (2*c+1))
    (first : sat_watch l m c 0 fuel₀ = some ((),mid)) (second : sat_watch l mid c 1 fuel₁ = some ((),out)) :
    State l out (fun q => q = 2*c+1 ∨ q = 2*c ∨ installed q)
      (push (push lists (watched l m (2*c)) (2*c)) (watched l m (2*c+1)) (2*c+1)) := by
  have z : (0:UInt32) ≤ 1 := by decide
  have o : (1:UInt32) ≤ 1 := by decide
  have hz : (Pointer.head (watched l m (2*c+0))).valid l := by simpa using head₀
  have fz : ¬installed (2*c+0) := by simpa using fresh₀
  have one :=  prior.install layout db live wide z hz fz first
  simp only [UInt32.add_zero] at one
  have bound : (literal l m (m.getD (l.starts_at+c).toNat 0) 0).toNat < 2*(l.vars.toNat+1) := by
    rw [← watched_encoded layout db live wide z]; exact hz
  have stores := WatchCache.install layout db live wide z bound first
  have sameSize := (pointers layout db live wide z hz first).1
  have hx := encoded layout db live o
  have active : Watched l m (2*c+1) := by unfold Watched; rw [hx.2.1]; exact ⟨live,wide⟩
  have high := watched_frame stores active
  have live' : c.toNat < ActiveDB.count l mid := by rwa [stores.headers.count_eq]
  have wide' : 2 ≤ ActiveDB.width l mid c := by rwa [stores.headers.widths _ live]
  have diff : 2*c+1 ≠ 2*c := by
    have a := (encoded layout db live z).1
    simp only [UInt32.add_zero,UInt32.toNat_zero,Nat.add_zero] at a
    intro eq; rw [eq,a] at hx; have h := hx.1; change _ = _+1 at h; omega
  have fresh : ¬ (2*c+1 = 2*c ∨ installed (2*c+1)) := fun h => h.elim diff fresh₁
  simpa only [high] using one.install (layout.of_size sameSize) (stores.headers.transport db)
    live' wide' o (by rw [high]; exact head₁) fresh second

end Oak.SATPropagation.WatchInstallLists
