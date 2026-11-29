import Oak.SATWatchInstallLists
import Oak.SATPropagationTrail

/-! Decode watch visits from the loaded row, its physical list and the pending
trail entry. Both the linear and circular search use the same linked lists. -/
namespace Oak.SATPropagation.WatchReachability

open Oak WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics BlockedWatchList
open WatchCache

/-- A literal word at an ordinary natural address in the active database. -/
abbrev word (l : SatLayout) (m : Array UInt32) (c : UInt32) (i : Nat) :=
  m.getD (l.store_at.toNat + ActiveDB.start l m c + i) 0

def BoundedWords (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ c, c.toNat < ActiveDB.count l m → ∀ i, i < ActiveDB.width l m c →
    SATEnqueue.varIndex (word l m c i) < l.vars.toNat

/-- Eliminated variables are allowed outside the active rows. -/
def ActiveCodes (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ c, c.toNat < ActiveDB.count l m → ∀ i, i < ActiveDB.width l m c →
    (value l m (SATEnqueue.varIndex (word l m c i))).toNat ≤ 2

def Cursors (l : SatLayout) (m : Array UInt32) : Prop :=
  ∀ c, c.toNat < ActiveDB.count l m → 2 < ActiveDB.width l m c →
    let j := m.getD (l.remap_at.toNat+c.toNat) 0
    2 ≤ j ∧ j.toNat < ActiveDB.width l m c

theorem heads_fit {l m} (lay : ActiveDB.Layout l m) : Fits m l.watch_head_at (2*(l.vars.toNat+1)) := by
  have := lay.regions.heads; have := lay.regions.links; have := lay.regions.blocks
  have := lay.regions.allocated; have := l.watch_next_at.toNat_lt
  constructor <;> omega

theorem physical {l m n circ} (lay : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m)
    (live : Watched l m n) : Physical l m n circ := by
  have := lay.regions.store; have := lay.regions.heads; have := lay.regions.links
  have := lay.regions.blocks; have := lay.regions.allocated; have := l.learnt_at.toNat_lt
  have := lay.starts; have := lay.lengths; have := lay.assignments
  refine ⟨boundedNode db live,?_,?_,?_,?_,?_,?_,fun _ => lay.cursors⟩ <;> constructor <;> omega

private theorem rows {l m n circ} (p : Physical l m n circ) :
    let w := readWatch l m circ n
    ActiveDB.start l m (owner n) = w.start.toNat ∧ ActiveDB.width l m (owner n) = w.width.toNat := by
  obtain ⟨hs,hw,_⟩ := watch_words p rfl
  change m[l.starts_at.toNat+(owner n).toNat]? = some _ at hs
  change m[l.lengths_at.toNat+(owner n).toNat]? = some _ at hw
  simp only [ActiveDB.start,ActiveDB.width,Array.getD_eq_getD_getElem?,hs,hw,Option.getD_some, and_self]

private theorem literal_eq {l m n circ} (p : Physical l m n circ) (db : ActiveDB.RepresentedDB l m)
    (live : Watched l m n) (i : UInt32) (hi : i.toNat < ActiveDB.width l m (owner n)) :
    literal l m (readWatch l m circ n).start i = word l m (owner n) i.toNat := by
  have hs := (rows p).1
  have fit := db.store _ live.1
  have room := p.store.2
  unfold literal word
  rw [hs, Backtrack.addAddr _ _ (by rw [Backtrack.addAddr _ _ (by omega)]; omega),
    Backtrack.addAddr _ _ (by omega)]

theorem watched_eq {l m n circ} (p : Physical l m n circ) (db : ActiveDB.RepresentedDB l m)
    (live : Watched l m n) :
    literal l m (readWatch l m circ n).start (n &&& 1) = opposite l m (n ^^^ 1) := by
  have side := parity n
  rw [literal_eq p db live _ (by have := live.2; omega)]
  unfold opposite
  rw [sibling_owner,otherIndex,UInt32.toNat_xor,UInt32.toNat_one,side]
  have flip : ((n.toNat ^^^ 1)%2 = 1) ↔ n.toNat%2 ≠ 1 := by simp
  have k : 1 - ((n.toNat ^^^ 1)%2) = n.toNat%2 := by omega
  rw [k]

/-- All semantic premises of one watch visit follow from its membership in
a bucket for the actual watched literal and the installed cache and cursor. -/
theorem node {l m n circ f} (lay : ActiveDB.Layout l m) (db : ActiveDB.RepresentedDB l m)
    (bounded : BoundedWords l m) (codes : ActiveCodes l m) (cursors : Cursors l m)
    (cache : Exact l m) (live : Watched l m n) (bucket : opposite l m (n ^^^ 1) = f) :
    let w := readWatch l m circ n
    Physical l m n circ ∧ Represented l m w f ∧
      2 ≤ w.width ∧ (w.width = 2 ∨ (2 ≤ w.cursor ∧ w.cursor < w.width)) := by
  let w := readWatch l m circ n
  have p : Physical l m n circ := physical lay db live
  obtain ⟨hs,hw⟩ := rows p
  have fit := db.store _ live.1
  have wide := live.2
  have wideW : 2 ≤ w.width := UInt32.le_iff_toNat_le.mpr (by change 2 ≤ (readWatch _ _ _ _).width.toNat; omega)
  refine ⟨p,⟨by rw [← hs,← hw]; exact fit,(watched_eq p db live).trans bucket,
    cache.read db live p rfl,?_⟩,wideW,?_⟩
  · intro i hi
    have inside : i.toNat < ActiveDB.width l m (owner n) := by rw [hw]; exact hi
    rw [literal_eq p db live i inside]
    exact ⟨bounded _ live.1 _ inside,codes _ live.1 _ inside⟩
  · by_cases binary : w.width = 2
    · exact Or.inl binary
    · right
      have longer : 2 < w.width := UInt32.lt_of_le_of_ne wideW (Ne.symm binary)
      obtain ⟨_,_,_,_,cursor⟩ := watch_words p (w := w) rfl
      cases circ with
      | false => exact ⟨by simpa using (show (2 : UInt32) ≤ w.cursor by rw [cursor]; decide),by rw [cursor]; exact longer⟩
      | true =>
        have ok := cursors (owner n) live.1 (by rw [hw]; exact longer)
        have cr : m.getD (l.remap_at.toNat+(owner n).toNat) 0 = w.cursor := by
          change m[l.remap_at.toNat+(owner n).toNat]? = some w.cursor at cursor
          simp only [Array.getD_eq_getD_getElem?,cursor,Option.getD_some]
        rw [cr,hw] at ok
        exact ⟨ok.1,UInt32.lt_iff_toNat_lt.mpr ok.2⟩

/-- Every finite bucket either consists entirely of hits or has a first miss.
The prefix is computed from the actual blocker test. -/
private theorem first_failure {α : Type} (P : α → Prop) (xs : List α) :
    (∀ x ∈ xs, P x) ∨ ∃ pre x tail, xs = pre ++ x :: tail ∧ (∀ y ∈ pre, P y) ∧ ¬ P x := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    by_cases hit : P x
    · rcases ih with all | ⟨pre,y,tail,rfl,hits,miss⟩
      · exact Or.inl (by simpa using And.intro hit all)
      · exact Or.inr ⟨x::pre,y,tail,rfl,by simpa using And.intro hit hits,miss⟩
    · exact Or.inr ⟨[],x,xs,rfl,by simp,hit⟩

/-- At a pending dequeue, the real watch list either finishes on cache hits
or reaches a specific represented miss. The caller supplies the installed
bucket and its ownership, with no separate hypotheses about the hit prefix,
node bounds, trigger assignment or per-node reads. -/
theorem dispatch {l s circ} (lay : ActiveDB.Layout l s.mem) (db : ActiveDB.RepresentedDB l s.mem)
    (storage : PropagationTrail.Storage l s.mem.size) (trail : PropagationTrail.Coherent l s.mem)
    (bounded : BoundedWords l s.mem) (codes : ActiveCodes l s.mem) (cursors : Cursors l s.mem)
    (cache : Exact l s.mem) (running : s.conflict = SAT_NONE) (pending : s.head < Queue.length l s)
    (xs : List UInt32) (bucket : Represents l s.mem (Queue.literal l s ^^^ 1) xs)
    (members : ∀ n ∈ xs, Watched l s.mem n ∧ opposite l s.mem (n ^^^ 1) = Queue.literal l s ^^^ 1) :
    (∀ fuel, Queue.watchList l circ s (fuel+1+xs.length) =
      some (s.mem,SAT_NONE,s.visits+xs.length.toUInt32,s.hits+xs.length.toUInt32,xs.getLastD SAT_NONE,SAT_NONE)) ∨
    ∃ pre n tail, xs = pre ++ n :: tail ∧ FirstWatchMiss.Reached l s circ pre n (readWatch l s.mem circ n) ∧
      (owner n).toNat < ActiveDB.count l s.mem := by
  obtain ⟨onTrail,_,headIndex⟩ := trail.dequeued storage pending
  have each (n : UInt32) (hn : n ∈ xs) :=
    node (circ := circ) lay db bounded codes cursors cache (members n hn).1 (members n hn).2
  rcases first_failure (Hit l s.mem circ) xs with all | ⟨pre,n,tail,same,hits,miss⟩
  · left
    have links := lay.regions.links
    have blocks := lay.regions.blocks
    have size := lay.regions.allocated
    have top := l.watch_block_at.toNat_lt
    have ready : Admitted l s.mem circ (Queue.literal l s ^^^ 1) xs :=
      ⟨headIndex,bucket,all,fun n hn => ⟨(each n hn).1,(each n hn).2.1,(each n hn).2.2.1⟩⟩
    intro fuel
    exact (queue_list l s circ _ xs fuel running rfl (heads_fit lay) ⟨by omega,by omega⟩ ready).1
  · have hn : n ∈ xs := by rw [same]; simp
    obtain ⟨p,clause,_,policy⟩ := each n hn
    exact Or.inr ⟨pre,n,tail,same,⟨running,onTrail,heads_fit lay,headIndex,⟨tail,same ▸ bucket⟩,
      hits,p,rfl,clause,policy,miss⟩,(members n hn).1.1⟩

/-- Run the dequeue dichotomy using the header indexed by the falsified trail
word. Exact installed-list membership supplies every owner and watched word. -/
theorem installed_dispatch {l s circ installed lists}
    (forest : WatchInstallLists.State l s.mem installed lists)
    (lay : ActiveDB.Layout l s.mem) (db : ActiveDB.RepresentedDB l s.mem)
    (storage : PropagationTrail.Storage l s.mem.size) (trail : PropagationTrail.Coherent l s.mem)
    (bounded : BoundedWords l s.mem) (codes : ActiveCodes l s.mem) (cursors : Cursors l s.mem)
    (cache : Exact l s.mem) (running : s.conflict = SAT_NONE) (pending : s.head < Queue.length l s) :
    let xs := lists (Queue.literal l s ^^^ 1)
    (∀ fuel, Queue.watchList l circ s (fuel+1+xs.length) =
      some (s.mem,SAT_NONE,s.visits+xs.length.toUInt32,s.hits+xs.length.toUInt32,xs.getLastD SAT_NONE,SAT_NONE)) ∨
    ∃ pre n tail, xs = pre ++ n :: tail ∧ FirstWatchMiss.Reached l s circ pre n (readWatch l s.mem circ n) ∧
      (owner n).toNat < ActiveDB.count l s.mem := by
  let f := Queue.literal l s ^^^ 1
  have bound := (trail.dequeued storage pending).2.2
  apply dispatch lay db storage trail bounded codes cursors cache running pending (lists f) (forest.physical f bound)
  intro n hn
  obtain ⟨belongs,key⟩ := (forest.membership f bound n).mp hn
  exact ⟨forest.active n belongs,key⟩

end Oak.SATPropagation.WatchReachability
