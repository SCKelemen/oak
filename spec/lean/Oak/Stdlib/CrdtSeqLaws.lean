import Oak.Stdlib.CrdtLattice
import Oak.Stdlib.CrdtSetLaws

/-!
# Oak.Stdlib.CrdtSeqLaws — the sequence of the `crdt` package, as a model

A hand-written model of the state of the sequence type of
`stdlib/crdt_seq.oak` (Fugue: Weidner and Kleppmann, "The Art of the
Fugue", arXiv:2305.00583v3, section 4): a set of nodes and the set of the
deleted ones. A node stands for the whole immutable record of one inserted
element (id, parent, side, right origin, value); nothing here looks inside
it.

What is proved, all of it about this model:

* the join (union of the nodes, union of the deletions; Oak `seq_merge`) is
  a semilattice, so `Semilattice.converges` applies: replicas that have
  applied the same inserts and deletes, in any order and any number of
  times, hold the same state (`Seq.converges`), and therefore read the
  same document whatever function of the state the document order is
  (`Seq.read_converges`);
* an insert and a delete are the join with their delta and are
  inflationary; a delete is idempotent, commutes with every join and with
  every other delete, and a deleted element is never visible again;
* the invariants the Oak mutators keep: deleted nodes are held (`Wf`), and
  the state is closed under a "needs" relation (a node needs its parent
  and its right origin), which is why `seq_apply_insert` refuses a node
  whose origins have not arrived (`insert_closed`);
* the canonical layout: two node arrays strictly increasing by id that
  represent one state are equal (`layout_canonical`, by `Sorted.ext`).

What is not proved, here or anywhere: that the document order Fugue
defines on a state satisfies the strong list specification, forward
non-interleaving, or any other property of the order. The paper proves
them on paper; this repository tests them (the differential tests against
a Go model, `compiler/e2e_stdlib_crdt_seq_test.go`) and model-checks them
on bounded instances (`spec/tla/crdt/AESeq.tla`). Nor is the Oak code
(the two-pointer merge, the index, the in-place mutators) related to this
model by a theorem; the differential tests do that.
-/

namespace Oak.Stdlib.Crdt

namespace Seq

/-- A sequence state over nodes `ν`: the nodes held and the nodes deleted. -/
abbrev State (ν : Type) : Type := (ν → Prop) × (ν → Prop)

/-- The join: union of the nodes, union of the deletions (`seq_merge`: the
union by id with the deleted bits OR-ed). -/
def lattice (ν : Type) : Semilattice (State ν) :=
  Semilattice.prod (setLattice ν) (setLattice ν)

/-- The empty document. -/
def empty (ν : Type) : State ν := (fun _ => False, fun _ => False)

/-- Visible: held and not deleted. -/
def visible {ν : Type} (s : State ν) (n : ν) : Prop := s.1 n ∧ ¬ s.2 n

/-- The delta of an insert: the node (`seq_insert` returns it). -/
def insertDelta {ν : Type} (n : ν) : State ν := (single n, fun _ => False)

/-- The delta of a delete: the node's deletion (`seq_delete` returns the
id). -/
def deleteDelta {ν : Type} (n : ν) : State ν := (fun _ => False, single n)

/-- `seq_insert` and `seq_apply_insert`. -/
def insert {ν : Type} (s : State ν) (n : ν) : State ν := (lattice ν).join s (insertDelta n)

/-- `seq_delete` and `seq_apply_delete`. -/
def delete {ν : Type} (s : State ν) (n : ν) : State ν := (lattice ν).join s (deleteDelta n)

theorem join_fst {ν : Type} (s t : State ν) (x : ν) : ((lattice ν).join s t).1 x ↔ s.1 x ∨ t.1 x :=
  Iff.rfl

theorem join_snd {ν : Type} (s t : State ν) (x : ν) : ((lattice ν).join s t).2 x ↔ s.2 x ∨ t.2 x :=
  Iff.rfl

/-! ## Convergence -/

/-- **Strong eventual consistency of the sequence state.** -/
theorem converges {ν : Type} (s : State ν) (first second : List (State ν))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (lattice ν).apply s first = (lattice ν).apply s second :=
  (lattice ν).converges s first second same

/-- The document is a function of the state, so replicas that have applied
the same updates read the same document, for any reading `read` (in Oak,
the Fugue traversal of the nodes with the deleted ones skipped). -/
theorem read_converges {ν β : Type} (read : State ν → β) (s : State ν) (first second : List (State ν))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    read ((lattice ν).apply s first) = read ((lattice ν).apply s second) :=
  congrArg read (converges s first second same)

/-! ## Insert -/

theorem insert_inflationary {ν : Type} (s : State ν) (n : ν) : (lattice ν).le s (insert s n) :=
  (lattice ν).le_join_left s (insertDelta n)

theorem insert_holds {ν : Type} (s : State ν) (n : ν) : (insert s n).1 n := Or.inr rfl

/-- A fresh insert is visible. -/
theorem insert_visible {ν : Type} (s : State ν) (n : ν) (h : ¬ s.2 n) : visible (insert s n) n :=
  ⟨insert_holds s n, fun hd => hd.elim h (fun f => f)⟩

/-- An insert already applied changes nothing. -/
theorem insert_idem {ν : Type} (s : State ν) (n : ν) : insert (insert s n) n = insert s n := by
  unfold insert
  rw [(lattice ν).assoc, (lattice ν).idem]

/-- An insert leaves every other node as it was. -/
theorem insert_frame {ν : Type} (s : State ν) (n x : ν) (hx : x ≠ n) :
    ((insert s n).1 x ↔ s.1 x) ∧ ((insert s n).2 x ↔ s.2 x) :=
  ⟨⟨fun h => h.elim id (fun e => absurd e hx), Or.inl⟩, ⟨fun h => h.elim id False.elim, Or.inl⟩⟩

/-! ## Delete -/

theorem delete_inflationary {ν : Type} (s : State ν) (n : ν) : (lattice ν).le s (delete s n) :=
  (lattice ν).le_join_left s (deleteDelta n)

/-- After a delete the element is not visible. -/
theorem delete_hides {ν : Type} (s : State ν) (n : ν) : ¬ visible (delete s n) n :=
  fun h => h.2 (Or.inr rfl)

/-- **Delete is idempotent.** -/
theorem delete_idem {ν : Type} (s : State ν) (n : ν) : delete (delete s n) n = delete s n := by
  unfold delete
  rw [(lattice ν).assoc, (lattice ν).idem]

/-- **Delete commutes with every join**: deleting before or after a merge,
at either replica, gives the same state. -/
theorem delete_join {ν : Type} (s t : State ν) (n : ν) :
    delete ((lattice ν).join s t) n = (lattice ν).join (delete s n) t := by
  unfold delete
  rw [(lattice ν).assoc, (lattice ν).comm t, ← (lattice ν).assoc]

theorem delete_join_right {ν : Type} (s t : State ν) (n : ν) :
    delete ((lattice ν).join s t) n = (lattice ν).join s (delete t n) := by
  unfold delete
  rw [(lattice ν).assoc]

/-- Deletes commute with each other, and with inserts. -/
theorem delete_comm {ν : Type} (s : State ν) (n m : ν) : delete (delete s n) m = delete (delete s m) n := by
  unfold delete
  rw [(lattice ν).assoc, (lattice ν).comm (deleteDelta n), ← (lattice ν).assoc]

theorem delete_insert_comm {ν : Type} (s : State ν) (n m : ν) :
    delete (insert s m) n = insert (delete s n) m := by
  unfold delete insert
  rw [(lattice ν).assoc, (lattice ν).comm (insertDelta m), ← (lattice ν).assoc]

/-- **A deleted element never returns**, whatever is merged in later:
tombstones are permanent. -/
theorem deleted_stays {ν : Type} (s t : State ν) (n : ν) (h : s.2 n) :
    ¬ visible ((lattice ν).join s t) n :=
  fun hv => hv.2 (Or.inl h)

/-- A delete leaves the visibility of every other element as it was. -/
theorem delete_frame {ν : Type} (s : State ν) (n x : ν) (hx : x ≠ n) :
    visible (delete s n) x ↔ visible s x := by
  constructor
  · intro h
    exact ⟨h.1.elim id False.elim, fun hd => h.2 (Or.inl hd)⟩
  · intro h
    exact ⟨Or.inl h.1, fun hd => hd.elim h.2 (fun e => hx e)⟩

/-- An element is visible after a merge exactly when one side holds it and
neither side has deleted it. -/
theorem visible_join {ν : Type} (s t : State ν) (x : ν) :
    visible ((lattice ν).join s t) x ↔ (s.1 x ∨ t.1 x) ∧ ¬ s.2 x ∧ ¬ t.2 x := by
  show ((s.1 x ∨ t.1 x) ∧ ¬ (s.2 x ∨ t.2 x)) ↔ _
  rw [not_or]

/-! ## Invariants of the Oak state -/

/-- Deleted nodes are held: a tombstone is a node. -/
def Wf {ν : Type} (s : State ν) : Prop := ∀ x, s.2 x → s.1 x

theorem empty_wf (ν : Type) : Wf (empty ν) := fun _ h => h.elim

theorem join_wf {ν : Type} (s t : State ν) (hs : Wf s) (ht : Wf t) : Wf ((lattice ν).join s t) :=
  fun x h => h.elim (fun h => Or.inl (hs x h)) (fun h => Or.inr (ht x h))

theorem insert_wf {ν : Type} (s : State ν) (n : ν) (hs : Wf s) : Wf (insert s n) :=
  fun x h => h.elim (fun h => Or.inl (hs x h)) False.elim

/-- A delete keeps the invariant when the node is held: the precondition
`seq_apply_delete` checks (it refuses the id of a node that has not
arrived). -/
theorem delete_wf {ν : Type} (s : State ν) (n : ν) (hs : Wf s) (hn : s.1 n) : Wf (delete s n) := by
  intro x h
  rcases h with h | h
  · exact Or.inl (hs x h)
  · have hx : x = n := h
    rw [hx]
    exact Or.inl hn

/-- Closed under `needs`: every node a held node needs is held. In Oak a
node needs its parent and its right origin. -/
def Closed {ν : Type} (needs : ν → ν → Prop) (s : State ν) : Prop :=
  ∀ x y, s.1 x → needs x y → s.1 y

theorem empty_closed {ν : Type} (needs : ν → ν → Prop) : Closed needs (empty ν) :=
  fun _ _ h _ => h.elim

/-- The merge of closed states is closed. -/
theorem join_closed {ν : Type} (needs : ν → ν → Prop) (s t : State ν) (hs : Closed needs s)
    (ht : Closed needs t) : Closed needs ((lattice ν).join s t) :=
  fun x y hx hxy => hx.elim (fun h => Or.inl (hs x y h hxy)) (fun h => Or.inr (ht x y h hxy))

/-- An insert keeps the state closed when everything the node needs is
held: the condition under which `seq_apply_insert` accepts a node. -/
theorem insert_closed {ν : Type} (needs : ν → ν → Prop) (s : State ν) (n : ν) (hs : Closed needs s)
    (hn : ∀ y, needs n y → s.1 y) : Closed needs (insert s n) := by
  intro x y hx hxy
  rcases hx with hx | hx
  · exact Or.inl (hs x y hx hxy)
  · have hxn : x = n := hx
    rw [hxn] at hxy
    exact Or.inl (hn y hxy)

theorem delete_closed {ν : Type} (needs : ν → ν → Prop) (s : State ν) (n : ν) (hs : Closed needs s) :
    Closed needs (delete s n) :=
  fun x y hx hxy => hx.elim (fun h => Or.inl (hs x y h hxy)) False.elim

/-! ## Canonical layout -/

/-- A node array, as records `(id, rest, deleted)`, represents a state over
nodes `(id, rest)`: it lists exactly the held nodes, each with its deleted
bit. -/
def Represents {β : Type} (records : List (Nat × β × Bool)) (s : State (Nat × β)) : Prop :=
  ∀ id rest deleted,
    (id, rest, deleted) ∈ records ↔ (s.1 (id, rest) ∧ (deleted = true ↔ s.2 (id, rest)))

/-- **The node array is canonical.** Two arrays strictly increasing by id
(`seq_valid`) that represent the same state are equal, record for record:
replicas holding the same nodes and deletions hold the same bytes. -/
theorem layout_canonical {β : Type} (first second : List (Nat × β × Bool)) (s : State (Nat × β))
    (h₁ : first.Pairwise (fun x y => x.1 < y.1)) (h₂ : second.Pairwise (fun x y => x.1 < y.1))
    (r₁ : Represents first s) (r₂ : Represents second s) : first = second := by
  apply Sorted.ext_keyed first second h₁ h₂
  intro x
  obtain ⟨id, rest, deleted⟩ := x
  exact (r₁ id rest deleted).trans (r₂ id rest deleted).symm

end Seq

end Oak.Stdlib.Crdt
