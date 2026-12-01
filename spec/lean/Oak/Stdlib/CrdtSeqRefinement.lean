import Oak.Stdlib.CrdtDotsAssignRefinement

/-!
# Oak.Stdlib.CrdtSeqRefinement — the sequence of `stdlib/crdt_seq.oak`

Universal theorems over the extracted sequence functions
(`CrdtExtracted.lean`), by induction over the fuel of each extracted loop.
`CrdtSeqLaws.lean` is the hand model of the state lattice; this module is
about the code.

**The invariant.** A sequence is three caller-owned spans: the nodes, the
version vector and the derived index.

* `SeqValid nodes vv`, the state: at most `DOT_ACTOR_LIMIT` vector words,
  each a sequence number; at most `SEQ_SLOT` nodes, ids strictly
  increasing; every node one a correct replica can have created (`NodeOk`:
  a real dot as id, only the two flag bits, not its own parent or right
  origin, a parent or right origin of its own actor created before it, a
  left child under a node and with that node as right origin, a right
  child with no right origin or one other than its parent); every id an
  actor of the vector and not above its word; every parent and right
  origin but 0 held.
* `order nodes`, the document order: the Fugue traversal from the root,
  each node's left children with their subtrees in id order, the node, its
  right children the same way, deleted nodes included. `doc nodes`, the
  abstract value: the values of the nodes of `order nodes` that are not
  deleted.
* `IndexReads nodes index`, what a read needs of the index: it is long
  enough for the nodes and records their count; the order holds every node
  (the nodes are a tree under the root); order slot `q` names the array
  position of the `q`-th node of the order and carries its deleted bit;
  word 1 is the length of the document.
* `Indexed nodes index`, what the mutators keep: `IndexReads`; every node
  is named by exactly one order slot; the count of each block of 256
  slots is the number of its visible slots. The two depth columns, which
  only the inserts read, are stated in `CrdtSeqInsertRefinement.lean`
  (`Depths`).

**Proved, for every input** with span lengths below `2 ^ 32`:

* `seq_valid` decides `SeqValid` (`seq_valid_spec`, fuel above
  `2 * len(nodes) + len(vv)`). `seq_find` returns the position of a node
  with the id whenever it returns a position, on any array, and finds a
  held id on a sorted one (`seq_find_spec`).
* `seq_len` returns the length of `doc nodes` (`seq_len_spec`) and
  `seq_read` writes `doc nodes` to the front of `out`, leaves the rest of
  `out` and returns that length (`seq_read_spec`), or answers `Full` with
  `out` untouched when `out` is shorter (`seq_read_full`), under
  `IndexReads`.
* The order is a function of ids, parents and sides only (`order_map`), so
  marking a node deleted removes its element from the document and moves
  nothing (`doc_markId`), and keeps the state valid (`valid_markId`).
* `seq_apply_delete` (`seq_apply_delete_spec`, `seq_apply_delete_doc`), on
  a valid live prefix with an index that satisfies `Indexed` and node
  storage no longer than the index's capacity: the live nodes afterwards
  are the old ones with the node of the id marked, they are valid, the
  index satisfies `Indexed` for them, and the document is the old one
  without that element. An id that is not held is refused with `Invalid`,
  a node already deleted gives `Ok(false)`, both with nothing changed;
  otherwise `Ok(true)`. `seq_find_span`, `seq_slot_of` and `seq_bury` have
  their own statements (`seq_find_span_spec`, `seq_slot_of_spec`,
  `seq_bury_eq`, `bury_indexed`).
* `seq_locate` returns the slot of the visible element of a rank below
  the visible length: a visible slot with exactly that many visible slots
  before it (`seq_locate_spec`, both directions of the block search, from
  the block counts and the visible length alone: `Locatable`).
* `seq_delete` (`seq_delete_spec`), under the hypotheses of
  `seq_apply_delete` and for a position below the length of the document:
  it returns the id of a held node, the live nodes afterwards are the old
  ones with that node marked, they are valid, the index satisfies
  `Indexed` for them, and the document is the old one with the element at
  the position erased. A position at or past the end is refused with
  `Invalid` and nothing changes (`seq_delete_invalid`). The returned id is
  the delta: `seq_apply_delete` of it at a replica with the same live
  nodes answers `Ok(true)` and leaves the same live nodes
  (`seq_delete_delta`).
* Deletes converge (`applyDeletes_spec`, `applyDeletes_converges`): a run
  of delete deltas leaves the live nodes with every node of a listed id
  marked, so two replicas with the same live nodes that apply deltas of
  the same set of ids, in any order and any number of times, hold the same
  live nodes and read the same document.

**Kernel-checked instances:**

* `sample_index`: on four nodes with a left child, concurrent right
  siblings and a deletion, `order` is the order `seq_index` writes.
* `seq_valid_cycle`: a forged cycle of two nodes passes `seq_valid` (the
  source says so); `SeqValid` does not make the nodes a tree, which is why
  `IndexReads` says it.
* `seq_read_stale_index`: the read functions test only the node count the
  index records. With an index built before a deletion arrived, `seq_len`
  answers 1 and `seq_read` writes the deleted value where the document is
  empty. `IndexReads` is a precondition the code checks only in part.
* `seq_delete_stale_index`: on the same state `seq_delete` at position 0
  answers `Ok` with the id of the node that is already deleted.
* `seq_merge_disagree`: two states that pass `seq_valid` and hold
  different records under one id merge into a state `seq_valid` refuses.
  That `seq_merge` keeps `SeqValid` needs the hypothesis that records of
  one id agree in everything but the deleted bit.

**Not proved here:** any property of the order itself (the strong list
specification, non-interleaving). `seq_merge` is
`CrdtSeqMergeRefinement.lean`. The inserts are in
`CrdtSeqTreeRefinement.lean`, `CrdtSeqPlaceRefinement.lean`,
`CrdtSeqInsertRefinement.lean`, `CrdtSeqApplyRefinement.lean` and
`CrdtSeqLocalRefinement.lean`. That `seq_index` establishes `IndexReads`
and `Indexed` is `CrdtSeqIndexRefinement.lean`; that the `once` clause of
`Indexed` follows from the others on a valid state is
`CrdtSeqShapeRefinement.lean`.
-/

set_option autoImplicit false
-- `omega` over multiples of the block size 256 recurses past the default depth.
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## Nodes -/

/-- Bit 0 of the flags: the node is a right child (`seq_is_right`). -/
def isRight (n : SeqNode) : Bool := (n.flags &&& SEQ_RIGHT) != 0

/-- Bit 1 of the flags: the node is deleted (`seq_is_deleted`). -/
def isDeleted (n : SeqNode) : Bool := (n.flags &&& SEQ_DELETED) != 0

theorem seq_is_right_eq (n : SeqNode) (fuel : Nat) : seq_is_right n fuel = some (isRight n) := rfl

theorem seq_is_deleted_eq (n : SeqNode) (fuel : Nat) : seq_is_deleted n fuel = some (isDeleted n) := rfl

/-- A node a correct replica can have created (`seq_node_ok`). -/
structure NodeOk (n : SeqNode) : Prop where
  /-- The id is a real dot. -/
  seq : dotSeq n.id_ ≠ 0
  /-- Only the two flag bits. -/
  flags : n.flags ≤ SEQ_FLAGS
  parent_ne : n.parent ≠ n.id_
  right_ne : n.right ≠ n.id_
  /-- A parent of the node's own actor was created before it. -/
  parent_earlier : n.parent < n.id_ ∨ dotActor n.parent ≠ dotActor n.id_
  /-- A right origin of the node's own actor was created before it. -/
  right_earlier : n.right < n.id_ ∨ dotActor n.right ≠ dotActor n.id_
  /-- A right child's right origin is nothing or a node other than its
  parent. -/
  right_shape : isRight n = true → n.right = 0 ∨ n.right ≠ n.parent
  /-- A left child is not a child of the root, and its right origin is its
  parent. -/
  left_shape : isRight n = false → n.parent ≠ 0 ∧ n.right = n.parent

/-- `seq_node_ok` as a function. -/
def nodeOk (n : SeqNode) : Bool :=
  ((((((dotSeq n.id_ != 0) && decide (n.flags ≤ SEQ_FLAGS)) && (n.parent != n.id_)) &&
    (n.right != n.id_)) &&
    (if n.parent < n.id_ then true else dotActor n.parent != dotActor n.id_)) &&
    (if n.right < n.id_ then true else dotActor n.right != dotActor n.id_)) &&
    (if isRight n then ((n.right == 0) || (n.right != n.parent))
      else ((n.parent != 0) && (n.right == n.parent)))

theorem seq_node_ok_eq (n : SeqNode) (fuel : Nat) : seq_node_ok n fuel = some (nodeOk n) := by
  unfold seq_node_ok nodeOk
  simp only [dot_actor_eq, dot_seq_eq, seq_is_right_eq, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  by_cases h1 : n.parent < n.id_ <;> by_cases h2 : n.right < n.id_ <;>
    simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Option.bind_some, Bool.false_eq_true]

theorem nodeOk_iff (n : SeqNode) : nodeOk n = true ↔ NodeOk n := by
  unfold nodeOk
  constructor
  · intro h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
    · by_cases hp : n.parent < n.id_
      · exact Or.inl hp
      · rw [if_neg hp] at h5; exact Or.inr (bne_iff_ne.mp h5)
    · by_cases hp : n.right < n.id_
      · exact Or.inl hp
      · rw [if_neg hp] at h6; exact Or.inr (bne_iff_ne.mp h6)
    · intro hr
      rw [if_pos hr] at h7
      simpa only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] using h7
    · intro hr
      rw [if_neg (by rw [hr]; decide)] at h7
      simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] using h7
  · intro h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨h.seq, h.flags⟩, h.parent_ne⟩, h.right_ne⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hp : n.parent < n.id_
      · rw [if_pos hp]
      · rw [if_neg hp]; exact bne_iff_ne.mpr (h.parent_earlier.resolve_left hp)
    · by_cases hp : n.right < n.id_
      · rw [if_pos hp]
      · rw [if_neg hp]; exact bne_iff_ne.mpr (h.right_earlier.resolve_left hp)
    · cases hr : isRight n
      · rw [if_neg (by decide)]
        simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] using h.left_shape hr
      · rw [if_pos rfl]
        simpa only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] using h.right_shape hr

/-! ## The node array -/

/-- The id at array position `p`. -/
abbrev idAt (nodes : Array SeqNode) (p : Nat) : UInt64 := (nodes.getD p default).id_

/-- The array holds a node with this id. -/
def Holds (nodes : Array SeqNode) (id : UInt64) : Prop := ∃ j, j < nodes.size ∧ idAt nodes j = id

/-- Ids strictly increasing. -/
def IdSorted (nodes : Array SeqNode) : Prop :=
  ∀ p, 1 ≤ p → p < nodes.size → idAt nodes (p - 1) < idAt nodes p

theorem IdSorted.lt {nodes : Array SeqNode} (h : IdSorted nodes) :
    ∀ p q, p < q → q < nodes.size → idAt nodes p < idAt nodes q := by
  intro p q hpq
  induction q with
  | zero => omega
  | succ q ih =>
    intro hq
    have step := h (q + 1) (by omega) hq
    by_cases hp : p = q
    · subst hp; exact step
    · exact UInt64.lt_trans (ih (by omega) (by omega)) step

/-- The binary search of `seq_find`. It ends for every array; on a sorted
one it brackets `id`. -/
theorem seq_find_loop (nodes : Array SeqNode) (hsz : nodes.size < 2 ^ 32) (id : UInt64) (fuel : Nat) :
    ∀ (lo hi : UInt32), lo.toNat ≤ hi.toNat → hi.toNat ≤ nodes.size →
    hi.toNat - lo.toNat < fuel →
    ∃ lo' hi', seq_find.loop1 nodes id lo hi fuel = some (lo', hi') ∧ lo'.toNat ≤ nodes.size ∧
      (IdSorted nodes → (∀ p, p < lo.toNat → idAt nodes p < id) →
        (∀ p, hi.toNat ≤ p → p < nodes.size → ¬ idAt nodes p < id) →
        (∀ p, p < lo'.toNat → idAt nodes p < id) ∧
        (∀ p, lo'.toNat ≤ p → p < nodes.size → ¬ idAt nodes p < id)) := by
  induction fuel with
  | zero => intro lo hi _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hle hhi hf
    unfold seq_find.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hc : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte, Option.bind_eq_bind]
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub, show (2 : UInt32).toNat = 2 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hm1 : lo.toNat ≤ (lo + (hi - lo) / 2).toNat := by omega
      have hm2 : (lo + (hi - lo) / 2).toNat < hi.toNat := by omega
      by_cases hk : (nodes.getD (lo + (hi - lo) / 2).toNat default).id_ < id
      · simp only [hk, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some]
        have hs1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
        obtain ⟨lo', hi', heq, hb, hrest⟩ := ih (lo + (hi - lo) / 2 + 1) hi (by omega) hhi (by omega)
        refine ⟨lo', hi', heq, hb, fun hs hbelow habove => hrest hs ?_ habove⟩
        intro p hp
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact UInt64.lt_trans (hs.lt p _ (by omega) (by omega)) hk
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
          Option.bind_some]
        obtain ⟨lo', hi', heq, hb, hrest⟩ := ih lo (lo + (hi - lo) / 2) hm1 (by omega) (by omega)
        refine ⟨lo', hi', heq, hb, fun hs hbelow habove => hrest hs hbelow ?_⟩
        intro p hp hps
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact fun h => hk (UInt64.lt_trans (hs.lt _ p (by omega) hps) h)
    · have hc : decide (lo < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lo, hi, rfl, by omega, fun _ hbelow habove => ⟨hbelow, ?_⟩⟩
      intro p hp hps
      exact habove p (by omega) hps

/-- **`seq_find`**: a result below the length is the position of a node
with the id (for every array), and on a sorted array a held id is found. -/
theorem seq_find_spec (nodes : Array SeqNode) (hsz : nodes.size < 2 ^ 32) (id : UInt64) (fuel : Nat)
    (hf : nodes.size < fuel) :
    ∃ r, seq_find nodes id fuel = some r ∧ r.toNat ≤ nodes.size ∧
      (r.toNat < nodes.size → idAt nodes r.toNat = id) ∧
      (IdSorted nodes → Holds nodes id → r.toNat < nodes.size) := by
  have hn := size_toUInt32 nodes hsz
  obtain ⟨lo', hi', heq, hb, hrest⟩ := seq_find_loop nodes hsz id fuel 0 nodes.size.toUInt32
    (by simp) (by rw [hn]; exact Nat.le_refl _) (by rw [hn]; simpa using hf)
  unfold seq_find
  simp only [Option.bind_eq_bind, heq, Option.bind_some, Option.pure_def]
  by_cases hfound : lo'.toNat < nodes.size ∧ idAt nodes lo'.toNat = id
  · refine ⟨lo', ?_, hb, fun _ => hfound.2, fun _ _ => hfound.1⟩
    rw [if_pos]
    rw [Bool.and_eq_true, decide_eq_true_eq, lt_size_iff nodes hsz, beq_iff_eq]
    exact hfound
  · refine ⟨nodes.size.toUInt32, ?_, by rw [hn]; exact Nat.le_refl _, fun h => by rw [hn] at h; omega,
      fun hs hheld => ?_⟩
    · rw [if_neg]
      rw [Bool.and_eq_true, decide_eq_true_eq, lt_size_iff nodes hsz, beq_iff_eq]
      exact hfound
    · exfalso
      obtain ⟨j, hj, hid⟩ := hheld
      obtain ⟨hbelow, habove⟩ := hrest hs (by intro p hp; simp at hp)
        (by intro p hp hps; rw [hn] at hp; omega)
      have hjlo : lo'.toNat ≤ j := by
        apply Nat.le_of_not_lt
        intro hlt
        have := hbelow j hlt
        rw [hid] at this
        exact UInt64.lt_irrefl _ this
      have hlo : lo'.toNat < nodes.size := by omega
      apply hfound
      refine ⟨hlo, ?_⟩
      by_cases hjeq : j = lo'.toNat
      · rw [← hjeq]; exact hid
      · exfalso
        have h1 := hs.lt lo'.toNat j (by omega) hj
        rw [hid] at h1
        exact habove lo'.toNat (Nat.le_refl _) hlo h1


/-! ## The invariant of the state, and `seq_valid` -/

/-- **The invariant of a sequence state** (the node array and the version
vector), which is what `seq_valid` checks. -/
structure SeqValid (nodes : Array SeqNode) (vv : Array UInt64) : Prop where
  /-- At most `DOT_ACTOR_LIMIT` actors. -/
  actors : vv.size ≤ 65536
  /-- At most `SEQ_SLOT` nodes: an array index fits below the deleted bit
  of an order slot. -/
  slots : nodes.size ≤ 2147483647
  /-- Every vector word is a sequence number. -/
  seqs : ∀ p, p < vv.size → vv.getD p 0 ≤ DOT_SEQ_MAX
  /-- Ids strictly increasing. -/
  sorted : IdSorted nodes
  /-- Every node is one a correct replica can have created. -/
  node : ∀ p, p < nodes.size → NodeOk (nodes.getD p default)
  /-- Every id is a dot of an actor of the vector, not above its word. -/
  observed : ∀ p, p < nodes.size → (dotActor (idAt nodes p)).toNat < vv.size ∧
    dotSeq (idAt nodes p) ≤ vv.getD (dotActor (idAt nodes p)).toNat 0
  /-- Closed: every parent but the root is held. -/
  parent : ∀ p, p < nodes.size →
    (nodes.getD p default).parent = 0 ∨ Holds nodes (nodes.getD p default).parent
  /-- Closed: every right origin but the end of the document is held. -/
  right : ∀ p, p < nodes.size →
    (nodes.getD p default).right = 0 ∨ Holds nodes (nodes.getD p default).right

theorem seq_valid_loop1 (vv : Array UInt64) (hs : vv.size < 2 ^ 32) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), vv.size - i.toNat < fuel →
    ∃ ok' i', seq_valid.loop1 vv ok i fuel = some (ok', i') ∧
      (ok' = true ↔ ok = true ∧ ∀ p, i.toNat ≤ p → p < vv.size → vv.getD p 0 ≤ DOT_SEQ_MAX) := by
  induction fuel with
  | zero => intro ok i hf; omega
  | succ fuel ih =>
    intro ok i hf
    unfold seq_valid.loop1
    by_cases hc : ok = true ∧ i.toNat < vv.size
    · obtain ⟨hok, hlt⟩ := hc
      have hc1 : decide (i < vv.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff vv hs i).mpr hlt)
      simp only [hok, hc1, Bool.and_self, ↓reduceIte]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨ok', i', heq, hiff⟩ := ih (decide (vv.getD i.toNat 0 ≤ DOT_SEQ_MAX)) (i + 1) (by omega)
      refine ⟨ok', i', heq, ?_⟩
      rw [hiff, hi1, decide_eq_true_eq]
      exact check_step vv.size i.toNat hlt (fun p => vv.getD p 0 ≤ DOT_SEQ_MAX)
    · obtain ⟨hc', hiff⟩ := check_exit vv hs ok i hc (fun p => vv.getD p 0 ≤ DOT_SEQ_MAX)
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨ok, i, rfl, hiff⟩

/-- What the second loop of `seq_valid` checks at node position `p`. -/
structure NodeChecked (nodes : Array SeqNode) (vv : Array UInt64) (p : Nat) : Prop where
  ok : NodeOk (nodes.getD p default)
  actor : (dotActor (idAt nodes p)).toNat < vv.size
  above : 1 ≤ p → idAt nodes (p - 1) < idAt nodes p
  seq : dotSeq (idAt nodes p) ≤ vv.getD (dotActor (idAt nodes p)).toNat 0
  parent : (nodes.getD p default).parent = 0 ∨ Holds nodes (nodes.getD p default).parent
  right : (nodes.getD p default).right = 0 ∨ Holds nodes (nodes.getD p default).right

theorem ite_some {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then some a else some b) = some (if c then a else b) := by
  split <;> rfl

theorem chk_bool (A P fp R fr : Bool) :
    (if (if A = true then (if P = true then true else fp) else false) = true then
        (if R = true then true else fr) else false) = true ↔
      A = true ∧ (P = true ∨ fp = true) ∧ (R = true ∨ fr = true) := by
  cases A <;> cases P <;> cases fp <;> cases R <;> cases fr <;> decide

/-- The second loop of `seq_valid`. A true result means every remaining
position passed; on a sorted array the converse holds (the binary search
for a parent is complete only there). -/
theorem seq_valid_loop2 (nodes : Array SeqNode) (vv : Array UInt64) (hn : nodes.size < 2 ^ 32)
    (hv : vv.size < 2 ^ 32) (fuel : Nat) :
    ∀ (ok : Bool) (i : UInt32), nodes.size + (nodes.size - i.toNat) < fuel →
    ∃ ok' i', seq_valid.loop2 nodes vv ok i fuel = some (ok', i') ∧
      (ok' = true → ok = true ∧ ∀ p, i.toNat ≤ p → p < nodes.size → NodeChecked nodes vv p) ∧
      (IdSorted nodes → ok = true →
        (∀ p, i.toNat ≤ p → p < nodes.size → NodeChecked nodes vv p) → ok' = true) := by
  induction fuel with
  | zero => intro ok i hf; omega
  | succ fuel ih =>
    intro ok i hf
    unfold seq_valid.loop2
    by_cases hc : ok = true ∧ i.toNat < nodes.size
    · obtain ⟨hok, hlt⟩ := hc
      have hc1 : decide (i < nodes.size.toUInt32) = true :=
        decide_eq_true ((lt_size_iff nodes hn i).mpr hlt)
      obtain ⟨rp, hrp, _, hrp1, hrp2⟩ := seq_find_spec nodes hn (nodes.getD i.toNat default).parent
        fuel (by omega)
      obtain ⟨rr, hrr, _, hrr1, hrr2⟩ := seq_find_spec nodes hn (nodes.getD i.toNat default).right
        fuel (by omega)
      simp only [hok, hc1, Bool.and_self, ↓reduceIte, dot_actor_eq, dot_seq_eq, seq_node_ok_eq,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, hrp, hrr, ite_some]
      have hi1 := toNat_succ i (by omega)
      obtain ⟨ok', i', heq, hfwd, hbwd⟩ := ih _ (i + 1) (by omega)
      rw [chk_bool] at hfwd hbwd
      rw [hi1] at hfwd hbwd
      have hprev : 1 ≤ i.toNat → (i - 1).toNat = i.toNat - 1 := toNat_pred i
      have hA : ((((nodeOk (nodes.getD i.toNat default) &&
            decide (dotActor (nodes.getD i.toNat default).id_ < vv.size.toUInt32)) &&
            ((i == 0) || decide ((nodes.getD (i - 1).toNat default).id_ <
              (nodes.getD i.toNat default).id_))) &&
            decide (dotSeq (nodes.getD i.toNat default).id_ ≤
              vv.getD (dotActor (nodes.getD i.toNat default).id_).toNat 0)) = true) ↔
          (NodeOk (nodes.getD i.toNat default) ∧ (dotActor (idAt nodes i.toNat)).toNat < vv.size ∧
            (1 ≤ i.toNat → idAt nodes (i.toNat - 1) < idAt nodes i.toNat) ∧
            dotSeq (idAt nodes i.toNat) ≤ vv.getD (dotActor (idAt nodes i.toNat)).toNat 0) := by
        simp only [Bool.and_eq_true, first_or, decide_eq_true_eq, lt_size_iff vv hv, nodeOk_iff]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          exact ⟨h1, h2, fun hp => by rw [← hprev hp]; exact h3 hp, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨⟨⟨h1, h2⟩, fun hp => by rw [hprev hp]; exact h3 hp⟩, h4⟩
      refine ⟨ok', i', heq, ?_, ?_⟩
      · intro h
        obtain ⟨⟨hB, hP, hR⟩, hrest⟩ := hfwd h
        refine ⟨trivial, ?_⟩
        obtain ⟨c1, c2, c3, c4⟩ := hA.mp hB
        have hpar : (nodes.getD i.toNat default).parent = 0 ∨
            Holds nodes (nodes.getD i.toNat default).parent := by
          rcases hP with hP | hP
          · rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hP
            rcases hP with hP | ⟨hne, hP⟩
            · exact Or.inl hP
            · have hpos : 1 ≤ i.toNat := by
                apply Nat.pos_of_ne_zero
                intro h0; exact hne (UInt32.toNat.inj h0)
              exact Or.inr ⟨i.toNat - 1, by omega, by rw [← hprev hpos]; exact hP⟩
          · rw [decide_eq_true_eq, lt_size_iff nodes hn] at hP
            exact Or.inr ⟨rp.toNat, hP, hrp1 hP⟩
        have hright : (nodes.getD i.toNat default).right = 0 ∨
            Holds nodes (nodes.getD i.toNat default).right := by
          rcases hR with hR | hR
          · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hR
            rcases hR with hR | hR
            · exact Or.inl hR
            · rw [hR]; exact hpar
          · rw [decide_eq_true_eq, lt_size_iff nodes hn] at hR
            exact Or.inr ⟨rr.toNat, hR, hrr1 hR⟩
        intro p hp hps
        by_cases hpi : p = i.toNat
        · rw [hpi]; exact ⟨c1, c2, c3, c4, hpar, hright⟩
        · exact hrest p (by omega) hps
      · intro hs _ hall
        have hi := hall i.toNat (Nat.le_refl _) hlt
        refine hbwd hs ⟨hA.mpr ⟨hi.ok, hi.actor, hi.above, hi.seq⟩, ?_, ?_⟩
          (fun p hp hps => hall p (by omega) hps)
        · rcases hi.parent with h0 | hh
          · left; rw [Bool.or_eq_true, beq_iff_eq]; exact Or.inl h0
          · right; rw [decide_eq_true_eq, lt_size_iff nodes hn]; exact hrp2 hs hh
        · rcases hi.right with h0 | hh
          · left; rw [Bool.or_eq_true, beq_iff_eq]; exact Or.inl h0
          · right; rw [decide_eq_true_eq, lt_size_iff nodes hn]; exact hrr2 hs hh
    · obtain ⟨hc', hiff⟩ := check_exit nodes hn ok i hc (NodeChecked nodes vv)
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨ok, i, rfl, fun h => hiff.mp h, fun _ h1 h2 => hiff.mpr ⟨h1, h2⟩⟩

/-- **`seq_valid` decides the invariant** `SeqValid`, for every node array
and vector of lengths below `2 ^ 32`. -/
theorem seq_valid_spec (nodes : Array SeqNode) (vv : Array UInt64) (hn : nodes.size < 2 ^ 32)
    (hv : vv.size < 2 ^ 32) (fuel : Nat) (hf : 2 * nodes.size + vv.size < fuel) :
    ∃ ok, seq_valid nodes vv fuel = some ok ∧ (ok = true ↔ SeqValid nodes vv) := by
  obtain ⟨ok1, i1, e1, h1⟩ := seq_valid_loop1 vv hv fuel
    (decide (vv.size.toUInt32 ≤ DOT_ACTOR_LIMIT) && decide (nodes.size.toUInt32 ≤ SEQ_SLOT)) 0
    (by simp; omega)
  obtain ⟨ok2, i2, e2, hfwd, hbwd⟩ := seq_valid_loop2 nodes vv hn hv fuel ok1 0 (by simp; omega)
  refine ⟨ok2, ?_, ?_⟩
  · unfold seq_valid
    simp only [Option.bind_eq_bind, e1, Option.bind_some, e2]
    rfl
  · have hlim : vv.size.toUInt32 ≤ DOT_ACTOR_LIMIT ↔ vv.size ≤ 65536 := by
      rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hv]; rfl
    have hslot : nodes.size.toUInt32 ≤ SEQ_SLOT ↔ nodes.size ≤ 2147483647 := by
      rw [UInt32.le_iff_toNat_le, size_toUInt32 nodes hn]; rfl
    have h0 : (0 : UInt32).toNat = 0 := rfl
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hlim, hslot] at h1
    simp only [h0, Nat.zero_le, true_implies] at h1 hfwd hbwd
    constructor
    · intro h
      obtain ⟨hok1, hall⟩ := hfwd h
      obtain ⟨⟨ha, hsl⟩, hseqs⟩ := h1.mp hok1
      exact ⟨ha, hsl, hseqs, fun p hp hps => (hall p hps).above hp, fun p hp => (hall p hp).ok,
        fun p hp => ⟨(hall p hp).actor, (hall p hp).seq⟩, fun p hp => (hall p hp).parent,
        fun p hp => (hall p hp).right⟩
    · intro h
      refine hbwd h.sorted (h1.mpr ⟨⟨h.actors, h.slots⟩, h.seqs⟩) (fun p hp => ?_)
      exact ⟨h.node p hp, (h.observed p hp).1, fun hp1 => h.sorted p hp1 hp, (h.observed p hp).2,
        h.parent p hp, h.right p hp⟩

theorem seq_valid_true (nodes : Array SeqNode) (vv : Array UInt64) (hn : nodes.size < 2 ^ 32)
    (hv : vv.size < 2 ^ 32) (fuel : Nat) (hf : 2 * nodes.size + vv.size < fuel)
    (h : seq_valid nodes vv fuel = some true) : SeqValid nodes vv := by
  obtain ⟨ok, heq, hiff⟩ := seq_valid_spec nodes vv hn hv fuel hf
  rw [heq] at h
  exact hiff.mp (Option.some.inj h)

/-! ## The document: the Fugue traversal of the nodes -/

/-- The children of the node with id `parent` (0 for the root) on one side,
in array order, which is id order in a valid state. -/
def children (nodes : Array SeqNode) (parent : UInt64) (right : Bool) : List SeqNode :=
  nodes.toList.filter (fun n => n.parent == parent && isRight n == right)

/-- The in-order traversal of the subtree of `n`, to depth `depth`: the
subtrees of its left children, the node, the subtrees of its right
children. -/
def subtree (nodes : Array SeqNode) : Nat → SeqNode → List SeqNode
  | 0, _ => []
  | depth + 1, n =>
    (children nodes n.id_ false).flatMap (subtree nodes depth) ++
      n :: (children nodes n.id_ true).flatMap (subtree nodes depth)

/-- **The document order**: every node, deleted or not, in the Fugue
traversal from the root. A tree of `n` nodes has depth at most `n`. -/
def order (nodes : Array SeqNode) : List SeqNode :=
  (children nodes 0 true).flatMap (subtree nodes nodes.size)

/-- **The abstract value of a state**: the values of the visible elements
in document order. -/
def doc (nodes : Array SeqNode) : List UInt64 :=
  ((order nodes).filter (fun n => !isDeleted n)).map (·.value)

/-! ## The index -/

/-- The capacity an index of this length describes (`seq_capacity`). -/
def cap (index : Array UInt32) : Nat := (index.size - 2) / 4

/-- The word of order slot `q` (`index[seq_o(c, q)]`): the column is stored
backward. -/
def slotWord (index : Array UInt32) (q : Nat) : UInt32 := index.getD (2 + cap index - 1 - q) 0

/-- The deleted bit of a slot word. -/
def slotGone (w : UInt32) : Bool := (w &&& SEQ_GONE) != 0

/-- The array index a slot word names. -/
def slotAt (w : UInt32) : Nat := (w &&& SEQ_SLOT).toNat

/-- **What the read functions need of an index**: it is long enough for the
nodes and records their count; order slot `q` names the `q`-th node of the
document order, with the deleted bit of that node; the nodes are a tree
under the root (the order holds each of them); and word 1 is the visible
length. `seq_index` establishes it (`seq_index_spec`,
`CrdtSeqIndexRefinement.lean`) and the mutators keep it. -/
structure IndexReads (nodes : Array SeqNode) (index : Array UInt32) : Prop where
  head : 2 ≤ index.size
  fits : nodes.size ≤ cap index
  count : (index.getD 0 0).toNat = nodes.size
  rooted : (order nodes).length = nodes.size
  slot : ∀ q, q < nodes.size → slotAt (slotWord index q) < nodes.size ∧
    (order nodes)[q]? = some (nodes.getD (slotAt (slotWord index q)) default) ∧
    slotGone (slotWord index q) = isDeleted (nodes.getD (slotAt (slotWord index q)) default)
  visible : (index.getD 1 0).toNat = (doc nodes).length

/-- The slot words of the first `n` slots, in document order. -/
def slotWords (index : Array UInt32) (n : Nat) : List UInt32 := (List.range n).map (slotWord index)

/-- The values `seq_read` writes for a list of slot words. -/
def valsOf (nodes : Array SeqNode) (ws : List UInt32) : List UInt64 :=
  (ws.filter (fun w => !slotGone w)).map (fun w => (nodes.getD w.toNat default).value)

theorem slot_live (w : UInt32) (h : slotGone w = false) : w.toNat = slotAt w := by
  unfold slotGone at h
  unfold slotAt
  have h' : w &&& SEQ_GONE = 0 := by simpa using h
  have : w &&& SEQ_SLOT = w := by
    unfold SEQ_GONE at h'
    unfold SEQ_SLOT
    bv_decide (config := { timeout := 120 })
  rw [this]

/-- Slot words that name the nodes of the order denote the document. -/
theorem valsOf_slots (nodes : Array SeqNode) (index : Array UInt32)
    (hrooted : (order nodes).length = nodes.size)
    (hslot : ∀ q, q < nodes.size → slotAt (slotWord index q) < nodes.size ∧
      (order nodes)[q]? = some (nodes.getD (slotAt (slotWord index q)) default) ∧
      slotGone (slotWord index q) = isDeleted (nodes.getD (slotAt (slotWord index q)) default)) :
    valsOf nodes (slotWords index nodes.size) = doc nodes := by
  have hord : order nodes =
      (slotWords index nodes.size).map (fun w => nodes.getD (slotAt w) default) := by
    apply List.ext_getElem?
    intro q
    by_cases hq : q < nodes.size
    · rw [(hslot q hq).2.1]
      simp [slotWords, hq]
    · rw [List.getElem?_eq_none (by rw [hrooted]; omega),
        List.getElem?_eq_none (by simp [slotWords]; omega)]
  unfold doc valsOf
  rw [hord, List.filter_map, List.map_map]
  have hfilter : (slotWords index nodes.size).filter
        ((fun n => !isDeleted n) ∘ fun w => nodes.getD (slotAt w) default) =
      (slotWords index nodes.size).filter (fun w => !slotGone w) := by
    apply List.filter_congr
    intro w hw
    simp only [slotWords, List.mem_map, List.mem_range] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    simp only [Function.comp, (hslot q hq).2.2]
  rw [hfilter]
  apply List.map_congr_left
  intro w hw
  rw [List.mem_filter] at hw
  simp only [Function.comp]
  rw [slot_live w (by simpa using hw.2)]

/-- Under `IndexReads` the slot words denote the document. -/
theorem valsOf_slotWords (nodes : Array SeqNode) (index : Array UInt32) (h : IndexReads nodes index) :
    valsOf nodes (slotWords index nodes.size) = doc nodes :=
  valsOf_slots nodes index h.rooted h.slot

/-! ## Reading -/

/-- The header test of the read functions (`seq_index_reads`). -/
theorem seq_index_reads_eq (nodes : Array SeqNode) (index : Array UInt32) (hn : nodes.size < 2 ^ 32)
    (hi : index.size < 2 ^ 32) (fuel : Nat) :
    seq_index_reads nodes.size.toUInt32 index fuel =
      some (decide (2 ≤ index.size ∧ nodes.size ≤ cap index ∧ (index.getD 0 0).toNat = nodes.size)) := by
  unfold seq_index_reads seq_capacity
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hsz := size_toUInt32 index hi
  have hnz := size_toUInt32 nodes hn
  have h2 : index.size.toUInt32 ≥ SEQ_HEAD ↔ 2 ≤ index.size := by
    show SEQ_HEAD ≤ _ ↔ _
    rw [UInt32.le_iff_toNat_le, hsz]; rfl
  have hcap : 2 ≤ index.size →
      (if index.size.toUInt32 < SEQ_HEAD then (0 : UInt32)
        else (index.size.toUInt32 - SEQ_HEAD) / 4).toNat = cap index := by
    intro h
    rw [if_neg (by rw [UInt32.lt_iff_toNat_lt, hsz]; show ¬ index.size < 2; omega)]
    rw [UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ (by
      rw [UInt32.le_iff_toNat_le, hsz]; exact h), hsz]
    rfl
  rw [h2]
  constructor
  · rintro ⟨⟨h, hc⟩, he⟩
    rw [UInt32.le_iff_toNat_le, hcap h, hnz] at hc
    exact ⟨h, hc, by rw [he, hnz]⟩
  · rintro ⟨h, hc, he⟩
    refine ⟨⟨h, by rw [UInt32.le_iff_toNat_le, hcap h, hnz]; exact hc⟩, ?_⟩
    apply UInt32.toNat.inj; rw [he, hnz]

/-- **`seq_len` returns the length of the document.** -/
theorem seq_len_spec (nodes : Array SeqNode) (index : Array UInt32) (hn : nodes.size < 2 ^ 32)
    (hi : index.size < 2 ^ 32) (h : IndexReads nodes index) (fuel : Nat) :
    ∃ len, seq_len nodes index fuel = some (.Ok len) ∧ len.toNat = (doc nodes).length := by
  refine ⟨index.getD 1 0, ?_, h.visible⟩
  unfold seq_len
  rw [seq_index_reads_eq nodes index hn hi]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos (decide_eq_true ⟨h.head, h.fits, h.count⟩)]

/-- Writing a list of values from position `k` on. -/
def put (out : Array UInt64) : Nat → List UInt64 → Array UInt64
  | _, [] => out
  | k, v :: vs => put (out.setIfInBounds k v) (k + 1) vs

/-- The first `j` words of a window, last first. -/
def downFrom (order : Array UInt32) : Nat → List UInt32
  | 0 => []
  | j + 1 => order.getD j 0 :: downFrom order j

theorem valsOf_cons_gone (nodes : Array SeqNode) (w : UInt32) (ws : List UInt32)
    (h : slotGone w = true) : valsOf nodes (w :: ws) = valsOf nodes ws := by
  unfold valsOf
  rw [List.filter_cons, if_neg (by rw [h]; decide)]

theorem valsOf_cons_live (nodes : Array SeqNode) (w : UInt32) (ws : List UInt32)
    (h : ¬ slotGone w = true) :
    valsOf nodes (w :: ws) = (nodes.getD w.toNat default).value :: valsOf nodes ws := by
  unfold valsOf
  rw [List.filter_cons, if_pos (by rw [Bool.eq_false_iff.mpr h]; decide), List.map_cons]

theorem ofNat_succ_pred (j : Nat) : UInt32.ofNat (j + 1) - 1 = UInt32.ofNat j := by
  rw [UInt32.ofNat_add]
  show UInt32.ofNat j + 1 - 1 = UInt32.ofNat j
  rw [UInt32.add_sub_cancel]

/-- The loop of `seq_read`, entered with `j` window words left to visit
(`q = j - 1`, wrapping below zero when none is left). -/
theorem seq_read_loop (nodes : Array SeqNode) (order : Array UInt32) (ho : order.size < 2 ^ 32)
    (fuel : Nat) :
    ∀ (j : Nat) (out : Array UInt64) (k : UInt32), j ≤ order.size → k.toNat + j < 2 ^ 32 →
    j < fuel →
    ∃ k' q', seq_read.loop1 nodes out order k (UInt32.ofNat j - 1) fuel =
        some (put out k.toNat (valsOf nodes (downFrom order j)), k', q') ∧
      k'.toNat = k.toNat + (valsOf nodes (downFrom order j)).length := by
  induction fuel with
  | zero => intro j out k _ _ hf; omega
  | succ fuel ih =>
    intro j out k hj hk hf
    unfold seq_read.loop1
    cases j with
    | zero =>
      have hq : ¬ (UInt32.ofNat 0 - 1 < order.size.toUInt32) := by
        rw [lt_size_iff order ho]
        show ¬ (4294967295 < order.size)
        omega
      simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨k, _, rfl, rfl⟩
    | succ j =>
      rw [ofNat_succ_pred]
      have hjn : (UInt32.ofNat j).toNat = j := by
        rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hq : UInt32.ofNat j < order.size.toUInt32 := by
        rw [lt_size_iff order ho, hjn]; omega
      simp only [hq, decide_true, ↓reduceIte, hjn, Option.bind_eq_bind, Option.pure_def]
      by_cases hg : slotGone (order.getD j 0) = true
      · have hb : ((order.getD j 0 &&& SEQ_GONE) == 0) = false := by
          unfold slotGone at hg
          rw [bne_iff_ne] at hg
          exact beq_false_of_ne hg
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        obtain ⟨k', q', heq, hk'⟩ := ih j out k (by omega) (by omega) (by omega)
        refine ⟨k', q', ?_, ?_⟩
        · rw [heq, show downFrom order (j + 1) = order.getD j 0 :: downFrom order j from rfl,
            valsOf_cons_gone _ _ _ hg]
        · rw [hk', show downFrom order (j + 1) = order.getD j 0 :: downFrom order j from rfl,
            valsOf_cons_gone _ _ _ hg]
      · have hb : ((order.getD j 0 &&& SEQ_GONE) == 0) = true := by
          unfold slotGone at hg
          rw [bne_iff_ne, ne_eq, Classical.not_not] at hg
          rw [hg]; rfl
        simp only [hb, ↓reduceIte, Option.bind_some]
        have hk1 := toNat_succ k (by omega)
        obtain ⟨k', q', heq, hk'⟩ := ih j
          (out.setIfInBounds k.toNat (nodes.getD (order.getD j 0).toNat default).value) (k + 1)
          (by omega) (by omega) (by omega)
        refine ⟨k', q', ?_, ?_⟩
        · rw [heq, hk1, show downFrom order (j + 1) = order.getD j 0 :: downFrom order j from rfl,
            valsOf_cons_live _ _ _ hg]
          rfl
        · rw [hk', hk1, show downFrom order (j + 1) = order.getD j 0 :: downFrom order j from rfl,
            valsOf_cons_live _ _ _ hg, List.length_cons]
          omega

theorem downFrom_length (order : Array UInt32) (j : Nat) : (downFrom order j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => show (downFrom order j).length + 1 = j + 1; rw [ih]

theorem downFrom_getElem (order : Array UInt32) (j : Nat) :
    ∀ (q : Nat) (h : q < (downFrom order j).length),
      (downFrom order j)[q] = order.getD (j - 1 - q) 0 := by
  induction j with
  | zero => intro q h; exact absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro q h
    cases q with
    | zero => rfl
    | succ q =>
      have hq : q < (downFrom order j).length := by
        rw [downFrom_length] at h ⊢; omega
      show (downFrom order j)[q] = _
      rw [ih q hq]
      rw [downFrom_length] at hq
      congr 1
      omega

theorem take_set_succ (l : List UInt64) (k : Nat) (v : UInt64) (h : k < l.length) :
    (l.set k v).take (k + 1) = l.take k ++ [v] := by
  rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; omega)]
  simp [h]

theorem drop_set_above (l : List UInt64) (k m : Nat) (v : UInt64) :
    (l.set k v).drop (k + 1 + m) = l.drop (k + 1 + m) := by
  rw [List.drop_set, if_pos (by omega)]

theorem put_toList (vs : List UInt64) :
    ∀ (out : Array UInt64) (k : Nat), k + vs.length ≤ out.size →
      (put out k vs).toList = out.toList.take k ++ vs ++ out.toList.drop (k + vs.length) := by
  induction vs with
  | nil =>
    intro out k _
    show out.toList = _
    simp
  | cons v vs ih =>
    intro out k h
    rw [List.length_cons] at h
    show (put (out.setIfInBounds k v) (k + 1) vs).toList = _
    rw [ih _ _ (by rw [Array.size_setIfInBounds]; omega)]
    rw [Array.toList_setIfInBounds, take_set_succ _ _ _ (by rw [Array.length_toList]; omega),
      drop_set_above, List.length_cons, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [show k + (vs.length + 1) = k + 1 + vs.length by omega]
    rfl

/-- The live window of the order column that `seq_read` walks is the slot
words, last slot first. -/
theorem window_slotWords (index : Array UInt32) (n : Nat) (hc : n ≤ cap index) (h2 : 2 ≤ index.size) :
    downFrom (index.extract (2 + cap index - n) (2 + cap index)) n = slotWords index n := by
  have hle : 2 + cap index ≤ index.size := by unfold cap; omega
  apply List.ext_getElem
  · rw [downFrom_length]; simp [slotWords]
  · intro q h1 h2'
    rw [downFrom_length] at h1
    rw [downFrom_getElem, getD_extract index _ _ _ 0 hle (by omega)]
    simp only [slotWords, List.getElem_map, List.getElem_range, slotWord]
    congr 1
    omega

/-- The capacity word `seq_capacity` computes. -/
theorem capacity_toNat (index : Array UInt32) (hi : index.size < 2 ^ 32) (h2 : 2 ≤ index.size) :
    (if index.size.toUInt32 < SEQ_HEAD then (0 : UInt32)
      else (index.size.toUInt32 - SEQ_HEAD) / 4).toNat = cap index := by
  have hsz := size_toUInt32 index hi
  rw [if_neg (by rw [UInt32.lt_iff_toNat_lt, hsz]; show ¬ index.size < 2; omega)]
  rw [UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ (by
    rw [UInt32.le_iff_toNat_le, hsz]; exact h2), hsz]
  rfl

/-- `seq_read` past its header test, on any index whose header passes: the
slot words' values are written from the front of `out`. -/
theorem seq_read_words (nodes : Array SeqNode) (index : Array UInt32) (out : Array UInt64)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32) (ho : out.size < 2 ^ 32)
    (h2 : 2 ≤ index.size) (hfits : nodes.size ≤ cap index)
    (hcount : (index.getD 0 0).toNat = nodes.size)
    (hroom : (index.getD 1 0).toNat ≤ out.size) (fuel : Nat) (hf : nodes.size < fuel) :
    ∃ len, seq_read nodes index out fuel =
        some (.Ok len, put out 0 (valsOf nodes (slotWords index nodes.size))) ∧
      len.toNat = (valsOf nodes (slotWords index nodes.size)).length := by
  have hle : 2 + cap index ≤ index.size := by unfold cap; omega
  have hcapw := capacity_toNat index hi h2
  unfold seq_read
  rw [seq_index_reads_eq nodes index hn hi]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, seq_capacity]
  rw [decide_eq_true ⟨h2, hfits, hcount⟩]
  have hfull : ¬ (index.getD 1 0 > out.size.toUInt32) := by
    show ¬ (out.size.toUInt32 < index.getD 1 0)
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 out ho]; omega
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfull, decide_false, decide_eq_true_eq]
  generalize (if index.size.toUInt32 < SEQ_HEAD then (0 : UInt32)
        else (index.size.toUInt32 - SEQ_HEAD) / 4) = cw at hcapw
  have htop : (SEQ_HEAD + cw).toNat = 2 + cap index := by
    rw [UInt32.toNat_add, hcapw]
    exact Nat.mod_eq_of_lt (by show 2 + cap index < 2 ^ 32; omega)
  have hlow : (SEQ_HEAD + cw - nodes.size.toUInt32).toNat = 2 + cap index - nodes.size := by
    rw [UInt32.toNat_sub_of_le _ _ (by
      rw [UInt32.le_iff_toNat_le, htop, size_toUInt32 nodes hn]; omega), htop,
      size_toUInt32 nodes hn]
  rw [htop, hlow]
  have hwsz : (index.extract (2 + cap index - nodes.size) (2 + cap index)).size = nodes.size := by
    rw [Array.size_extract]; omega
  obtain ⟨k', q', heq, hk'⟩ := seq_read_loop nodes
    (index.extract (2 + cap index - nodes.size) (2 + cap index)) (by rw [hwsz]; exact hn) fuel
    nodes.size out 0 (by rw [hwsz]; exact Nat.le_refl _) (by show 0 + nodes.size < 2 ^ 32; omega) hf
  rw [window_slotWords index nodes.size hfits h2] at heq hk'
  rw [hwsz]
  refine ⟨k', ?_, by rw [hk']; show 0 + _ = _; omega⟩
  have heq' : seq_read.loop1 nodes out (index.extract (2 + cap index - nodes.size) (2 + cap index))
      0 (nodes.size.toUInt32 - 1) fuel = _ := heq
  rw [heq']
  rfl

/-- **`seq_read` writes the document** to the front of `out` and returns
its length, when `out` is long enough. -/
theorem seq_read_spec (nodes : Array SeqNode) (index : Array UInt32) (out : Array UInt64)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32) (ho : out.size < 2 ^ 32)
    (h : IndexReads nodes index) (hroom : (doc nodes).length ≤ out.size) (fuel : Nat)
    (hf : nodes.size < fuel) :
    ∃ len out', seq_read nodes index out fuel = some (.Ok len, out') ∧
      len.toNat = (doc nodes).length ∧
      out'.toList = doc nodes ++ out.toList.drop (doc nodes).length := by
  obtain ⟨len, heq, hlen⟩ := seq_read_words nodes index out hn hi ho h.head h.fits h.count
    (by rw [h.visible]; exact hroom) fuel hf
  rw [valsOf_slotWords nodes index h] at heq hlen
  refine ⟨len, _, heq, hlen, ?_⟩
  rw [put_toList _ _ _ (by show 0 + _ ≤ _; omega)]
  show List.take 0 out.toList ++ doc nodes ++ List.drop (0 + (doc nodes).length) out.toList = _
  simp

/-- **`seq_read` refuses a short `out`** with `Full` and leaves it
untouched. -/
theorem seq_read_full (nodes : Array SeqNode) (index : Array UInt32) (out : Array UInt64)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32) (ho : out.size < 2 ^ 32)
    (h : IndexReads nodes index) (hshort : out.size < (doc nodes).length) (fuel : Nat) :
    seq_read nodes index out fuel = some (.Err .Full, out) := by
  unfold seq_read
  rw [seq_index_reads_eq nodes index hn hi]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, seq_capacity]
  rw [decide_eq_true ⟨h.head, h.fits, h.count⟩]
  have hfull : index.getD 1 0 > out.size.toUInt32 := by
    show out.size.toUInt32 < index.getD 1 0
    rw [UInt32.lt_iff_toNat_lt, size_toUInt32 out ho, h.visible]; exact hshort
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfull, decide_true]
  rfl

/-! ## Instances -/

/-- Four nodes: `a` under the root; `b` and the deleted `d` (of another
actor) right children of `a`; `c` a left child of `b`. -/
def sample : Array SeqNode :=
  #[{ id_ := 1, parent := 0, right := 0, value := 10, flags := 1 },
    { id_ := 2, parent := 1, right := 0, value := 20, flags := 1 },
    { id_ := 3, parent := 2, right := 2, value := 30, flags := 0 },
    { id_ := 281474976710657, parent := 1, right := 0, value := 40, flags := 3 }]

/-- **The model's order agrees with `seq_index` on an instance**
(kernel-checked). The state is valid; the document order is `a c b d` and
the document `10 30 20`; `seq_index` writes the slot words `0 2 1 3` with
the deleted bit on the last and returns the visible length 3. -/
theorem sample_index :
    seq_valid sample #[3, 1] 40 = some true ∧
    (order sample).map (·.id_) = [1, 3, 2, 281474976710657] ∧
    doc sample = [10, 30, 20] ∧
    (seq_index sample (Array.replicate 18 0) (Array.replicate 26 0) 80).map
        (fun r => (r.1, slotWords r.2.1 4, r.2.1.getD 0 0, r.2.1.getD 1 0)) =
      some (.Ok 3, [0, 2, 1, 2147483651], 4, 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **A forged cycle passes `seq_valid`** (kernel-checked; the source says
so). Two nodes of two actors, each the other's parent: `seq_valid` accepts
them, no node hangs from the root, the document order is empty, and
`seq_index` answers `Invalid`. So `SeqValid` does not give the `rooted`
clause of `IndexReads`. -/
theorem seq_valid_cycle :
    seq_valid #[{ id_ := 1, parent := 281474976710657, right := 0, value := 10, flags := 1 },
        { id_ := 281474976710657, parent := 1, right := 0, value := 20, flags := 1 }] #[1, 1] 40 =
      some true ∧
    order #[{ id_ := 1, parent := 281474976710657, right := 0, value := 10, flags := 1 },
        { id_ := 281474976710657, parent := 1, right := 0, value := 20, flags := 1 }] = [] ∧
    (seq_index #[{ id_ := 1, parent := 281474976710657, right := 0, value := 10, flags := 1 },
        { id_ := 281474976710657, parent := 1, right := 0, value := 20, flags := 1 }]
        (Array.replicate 10 0) (Array.replicate 14 0) 80).map (·.1) = some (.Err .Invalid) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The header test of the read functions does not detect a stale
index** (kernel-checked). The one node is deleted, so the document is
empty; the index is the one `seq_index` built before the deletion arrived
(a caller that copies in the nodes of a replica that deleted the node,
which changes no count, and keeps its index; `seq_merge` marks the index it
is given, `seq_merge_marks` in `CrdtSeqMergeRefinement.lean`). `seq_len`
answers 1 and `seq_read` writes the deleted
value. `IndexReads` is a precondition of the read theorems that the code
checks only in part (the node count). -/
theorem seq_read_stale_index :
    doc #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] = [] ∧
    (seq_index #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 1 }]
        (Array.replicate 6 0) (Array.replicate 8 0) 40).map (·.2.1) = some #[1, 1, 0, 1, 0, 1] ∧
    seq_len #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] #[1, 1, 0, 1, 0, 1] 8 =
      some (.Ok 1) ∧
    seq_read #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] #[1, 1, 0, 1, 0, 1]
        #[0] 8 = some (.Ok 1, #[7]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Deleting a node, in the model -/

/-- A node with its deleted bit set. -/
def mark (n : SeqNode) : SeqNode := { n with flags := n.flags ||| SEQ_DELETED }

/-- Marking the node with id `id`, as a map over nodes. -/
def markId (id : UInt64) (n : SeqNode) : SeqNode := if n.id_ = id then mark n else n

theorem isRight_mark (n : SeqNode) : isRight (mark n) = isRight n := by
  unfold isRight mark
  have : (n.flags ||| SEQ_DELETED) &&& SEQ_RIGHT = n.flags &&& SEQ_RIGHT := by
    unfold SEQ_DELETED SEQ_RIGHT
    bv_decide (config := { timeout := 120 })
  show ((n.flags ||| SEQ_DELETED) &&& SEQ_RIGHT != 0) = _
  rw [this]

theorem isDeleted_mark (n : SeqNode) : isDeleted (mark n) = true := by
  unfold isDeleted mark
  show ((n.flags ||| SEQ_DELETED) &&& SEQ_DELETED != 0) = true
  rw [bne_iff_ne]
  unfold SEQ_DELETED
  bv_decide (config := { timeout := 120 })

theorem flags_mark (n : SeqNode) (h : n.flags ≤ SEQ_FLAGS) : (mark n).flags ≤ SEQ_FLAGS := by
  show n.flags ||| SEQ_DELETED ≤ SEQ_FLAGS
  unfold SEQ_FLAGS at h ⊢
  unfold SEQ_DELETED
  bv_decide (config := { timeout := 120 })

theorem nodeOk_mark (n : SeqNode) (h : NodeOk n) : NodeOk (mark n) :=
  ⟨h.seq, flags_mark n h.flags, h.parent_ne, h.right_ne, h.parent_earlier, h.right_earlier,
    fun hr => h.right_shape (by rw [← isRight_mark]; exact hr),
    fun hr => h.left_shape (by rw [← isRight_mark]; exact hr)⟩

/-- A map over nodes that keeps what the order is made from: the id, the
parent and the side. -/
structure KeepsShape (f : SeqNode → SeqNode) : Prop where
  id : ∀ n, (f n).id_ = n.id_
  parent : ∀ n, (f n).parent = n.parent
  side : ∀ n, isRight (f n) = isRight n

theorem markId_keeps (id : UInt64) : KeepsShape (markId id) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩ <;> unfold markId <;> split <;>
    first | rfl | exact isRight_mark n

theorem children_map (f : SeqNode → SeqNode) (hf : KeepsShape f) (nodes : Array SeqNode)
    (parent : UInt64) (right : Bool) :
    children (nodes.map f) parent right = (children nodes parent right).map f := by
  unfold children
  rw [Array.toList_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro n _
  simp only [Function.comp, hf.parent, hf.side]

theorem subtree_map (f : SeqNode → SeqNode) (hf : KeepsShape f) (nodes : Array SeqNode) (depth : Nat) :
    ∀ n, subtree (nodes.map f) depth (f n) = (subtree nodes depth n).map f := by
  induction depth with
  | zero => intro n; rfl
  | succ depth ih =>
    intro n
    show (children (nodes.map f) (f n).id_ false).flatMap (subtree (nodes.map f) depth) ++
        f n :: (children (nodes.map f) (f n).id_ true).flatMap (subtree (nodes.map f) depth) =
      ((children nodes n.id_ false).flatMap (subtree nodes depth) ++
        n :: (children nodes n.id_ true).flatMap (subtree nodes depth)).map f
    rw [hf.id, children_map f hf, children_map f hf, List.map_append, List.map_cons,
      List.flatMap_map, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    simp only [ih]

/-- **The order does not depend on values or deleted bits**: a map that
keeps ids, parents and sides maps the order. -/
theorem order_map (f : SeqNode → SeqNode) (hf : KeepsShape f) (nodes : Array SeqNode) :
    order (nodes.map f) = (order nodes).map f := by
  unfold order
  rw [children_map f hf, List.flatMap_map, List.map_flatMap, Array.size_map]
  simp only [subtree_map f hf]

theorem IdSorted.inj {nodes : Array SeqNode} (h : IdSorted nodes) (p q : Nat) (hp : p < nodes.size)
    (hq : q < nodes.size) (he : idAt nodes p = idAt nodes q) : p = q := by
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h.lt p q hlt hq; rw [he] at this; exact UInt64.lt_irrefl _ this
  · have := h.lt q p hlt hp; rw [he] at this; exact UInt64.lt_irrefl _ this

theorem getD_map (nodes : Array SeqNode) (f : SeqNode → SeqNode) (p : Nat) (hp : p < nodes.size) :
    (nodes.map f).getD p default = f (nodes.getD p default) := by
  rw [getD_getElem _ p default (by rw [Array.size_map]; exact hp), getD_getElem nodes p default hp,
    Array.getElem_map]

/-- Setting the deleted bit at one array position is marking by id, since
ids are distinct. -/
theorem set_mark_eq_map (nodes : Array SeqNode) (hs : IdSorted nodes) (a : Nat) (ha : a < nodes.size) :
    nodes.setIfInBounds a (mark (nodes.getD a default)) = nodes.map (markId (idAt nodes a)) := by
  apply Array.ext
  · rw [Array.size_setIfInBounds, Array.size_map]
  · intro i h1 h2
    rw [Array.size_setIfInBounds] at h1
    rw [← getD_getElem _ i default (by rw [Array.size_setIfInBounds]; exact h1),
      ← getD_getElem _ i default (by rw [Array.size_map]; exact h1), getD_set, getD_map nodes _ i h1]
    unfold markId
    by_cases hia : a = i
    · subst hia
      rw [if_pos ⟨rfl, ha⟩, if_pos rfl]
    · rw [if_neg (fun h => hia h.1), if_neg (fun he => hia (hs.inj i a h1 ha he).symm)]

/-- **The document after a deletion**: the element with the id is gone and
nothing else changes. -/
theorem doc_markId (nodes : Array SeqNode) (id : UInt64) :
    doc (nodes.map (markId id)) =
      ((order nodes).filter (fun n => !isDeleted n && n.id_ != id)).map (·.value) := by
  unfold doc
  rw [order_map _ (markId_keeps id), List.filter_map, List.map_map]
  have hfilter : (order nodes).filter ((fun n => !isDeleted n) ∘ markId id) =
      (order nodes).filter (fun n => !isDeleted n && n.id_ != id) := by
    apply List.filter_congr
    intro n _
    simp only [Function.comp, markId]
    by_cases hid : n.id_ = id
    · rw [if_pos hid, isDeleted_mark, hid]; simp
    · rw [if_neg hid, bne_iff_ne.mpr hid, Bool.and_true]
  rw [hfilter]
  apply List.map_congr_left
  intro n _
  simp only [Function.comp, markId]
  split <;> rfl

theorem markId_right (id : UInt64) (n : SeqNode) : (markId id n).right = n.right := by
  unfold markId
  by_cases hc : n.id_ = id
  · rw [if_pos hc]; rfl
  · rw [if_neg hc]

theorem markId_nodeOk (id : UInt64) (n : SeqNode) (h : NodeOk n) : NodeOk (markId id n) := by
  unfold markId
  by_cases hc : n.id_ = id
  · rw [if_pos hc]; exact nodeOk_mark n h
  · rw [if_neg hc]; exact h

/-- A deletion keeps the state valid. -/
theorem valid_markId (nodes : Array SeqNode) (vv : Array UInt64) (h : SeqValid nodes vv) (id : UInt64) :
    SeqValid (nodes.map (markId id)) vv := by
  have hk := markId_keeps id
  have hid : ∀ p, p < nodes.size → idAt (nodes.map (markId id)) p = idAt nodes p := by
    intro p hp
    show ((nodes.map (markId id)).getD p default).id_ = _
    rw [getD_map nodes _ p hp, hk.id]
  have hholds : ∀ w, Holds nodes w → Holds (nodes.map (markId id)) w := by
    rintro w ⟨j, hj, hw⟩
    exact ⟨j, by rw [Array.size_map]; exact hj, by rw [hid j hj]; exact hw⟩
  have hsz : (nodes.map (markId id)).size = nodes.size := Array.size_map ..
  refine ⟨h.actors, by rw [hsz]; exact h.slots, h.seqs, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hps
    rw [hsz] at hps
    rw [hid p hps, hid (p - 1) (by omega)]
    exact h.sorted p hp hps
  · intro p hp
    rw [hsz] at hp
    rw [getD_map nodes _ p hp]
    exact markId_nodeOk id _ (h.node p hp)
  · intro p hp
    rw [hsz] at hp
    rw [hid p hp]
    exact h.observed p hp
  · intro p hp
    rw [hsz] at hp
    rw [getD_map nodes _ p hp, hk.parent]
    exact (h.parent p hp).imp (fun x => x) (hholds _)
  · intro p hp
    rw [hsz] at hp
    rw [getD_map nodes _ p hp]
    rw [markId_right]
    exact (h.right p hp).imp (fun x => x) (hholds _)

/-! ## The index the mutators keep -/

/-- The number of visible slots among the first `m`. -/
def liveUpTo (index : Array UInt32) : Nat → Nat
  | 0 => 0
  | m + 1 => liveUpTo index m + (if slotGone (slotWord index m) then 0 else 1)

theorem liveUpTo_mono (index : Array UInt32) (m k : Nat) : liveUpTo index m ≤ liveUpTo index (m + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => show _ ≤ liveUpTo index (m + k) + _; omega

theorem liveUpTo_le (index : Array UInt32) (m m' : Nat) (h : m ≤ m') :
    liveUpTo index m ≤ liveUpTo index m' := by
  have := liveUpTo_mono index m (m' - m)
  rwa [show m + (m' - m) = m' by omega] at this

theorem slotWords_succ (index : Array UInt32) (m : Nat) :
    slotWords index (m + 1) = slotWords index m ++ [slotWord index m] := by
  unfold slotWords
  rw [List.range_succ, List.map_append]
  rfl

theorem valsOf_length (nodes : Array SeqNode) (index : Array UInt32) (m : Nat) :
    (valsOf nodes (slotWords index m)).length = liveUpTo index m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [slotWords_succ]
    unfold valsOf at ih ⊢
    rw [List.filter_append, List.map_append, List.length_append, ih]
    show _ = liveUpTo index m + _
    by_cases hg : slotGone (slotWord index m) = true
    · simp [hg]
    · simp [hg]

/-- Under `IndexReads` the visible slots count the document. -/
theorem liveUpTo_doc (nodes : Array SeqNode) (index : Array UInt32) (h : IndexReads nodes index) :
    liveUpTo index nodes.size = (doc nodes).length := by
  rw [← valsOf_length nodes, valsOf_slotWords nodes index h]

/-- **The invariant of the index that the mutators keep**: `IndexReads`;
every node is named by exactly one order slot; and the count of block `b`
of 256 slots is the number of its visible slots. (The two depth columns,
which only the inserts read, are `Depths` in
`CrdtSeqInsertRefinement.lean`.) -/
structure Indexed (nodes : Array SeqNode) (index : Array UInt32) : Prop extends
    IndexReads nodes index where
  once : ∀ a, a < nodes.size → ∃ q, q < nodes.size ∧ slotAt (slotWord index q) = a ∧
    ∀ q', q' < nodes.size → slotAt (slotWord index q') = a → q' = q
  blocks : ∀ b, b * 256 < nodes.size →
    (index.getD (2 + 3 * cap index + b) 0).toNat =
      liveUpTo index (min nodes.size (b * 256 + 256)) - liveUpTo index (b * 256)

/-- The index after `seq_bury` of slot `q`: the slot gets the deleted bit,
its block count and the visible length lose one. -/
def buried (index : Array UInt32) (q : Nat) : Array UInt32 :=
  let i1 := index.setIfInBounds (2 + cap index - 1 - q)
    (index.getD (2 + cap index - 1 - q) 0 ||| SEQ_GONE)
  let i2 := i1.setIfInBounds (2 + 3 * cap index + q / 256)
    (i1.getD (2 + 3 * cap index + q / 256) 0 - 1)
  i2.setIfInBounds 1 (i2.getD 1 0 - 1)

theorem buried_size (index : Array UInt32) (q : Nat) : (buried index q).size = index.size := by
  simp [buried]

theorem buried_cap (index : Array UInt32) (q : Nat) : cap (buried index q) = cap index := by
  unfold cap; rw [buried_size]

theorem buried_getD (index : Array UInt32) (q : Nat) (hq : q < cap index) (p : Nat) :
    (buried index q).getD p 0 =
      if p = 1 then index.getD 1 0 - 1
      else if p = 2 + 3 * cap index + q / 256 then index.getD p 0 - 1
      else if p = 2 + cap index - 1 - q then index.getD p 0 ||| SEQ_GONE
      else index.getD p 0 := by
  have hc : 2 + 4 * cap index ≤ index.size := by
    have : 0 < cap index := by omega
    unfold cap at this ⊢; omega
  unfold buried
  simp only [getD_set, Array.size_setIfInBounds]
  by_cases h1 : p = 1
  · subst h1
    rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg (fun h => h1 h.1.symm), if_neg h1]
    by_cases h2 : p = 2 + 3 * cap index + q / 256
    · subst h2
      rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, if_neg (by omega)]
    · rw [if_neg (fun h => h2 h.1.symm), if_neg h2]
      by_cases h3 : p = 2 + cap index - 1 - q
      · subst h3
        rw [if_pos ⟨rfl, by omega⟩, if_pos rfl]
      · rw [if_neg (fun h => h3 h.1.symm), if_neg h3]

theorem buried_slotWord (index : Array UInt32) (q : Nat) (hq : q < cap index) (q' : Nat)
    (hq' : q' < cap index) :
    slotWord (buried index q) q' =
      if q' = q then slotWord index q ||| SEQ_GONE else slotWord index q' := by
  unfold slotWord
  rw [buried_cap, buried_getD index q hq, if_neg (by omega), if_neg (by omega)]
  by_cases h : q' = q
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (by omega), if_neg h]

theorem slotAt_gone (w : UInt32) : slotAt (w ||| SEQ_GONE) = slotAt w := by
  unfold slotAt
  have : (w ||| SEQ_GONE) &&& SEQ_SLOT = w &&& SEQ_SLOT := by
    unfold SEQ_GONE SEQ_SLOT
    bv_decide (config := { timeout := 120 })
  rw [this]

theorem slotGone_gone (w : UInt32) : slotGone (w ||| SEQ_GONE) = true := by
  unfold slotGone
  rw [bne_iff_ne]
  unfold SEQ_GONE
  bv_decide (config := { timeout := 120 })

/-- Burying a visible slot takes one from every count that includes it. -/
theorem buried_liveUpTo (index : Array UInt32) (q : Nat) (hq : q < cap index)
    (hlive : slotGone (slotWord index q) = false) :
    ∀ m, m ≤ cap index →
      liveUpTo (buried index q) m + (if q < m then 1 else 0) = liveUpTo index m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    show liveUpTo (buried index q) m + (if slotGone (slotWord (buried index q) m) then 0 else 1) +
      _ = liveUpTo index m + (if slotGone (slotWord index m) then 0 else 1)
    rw [buried_slotWord index q hq m (by omega)]
    by_cases hmq : m = q
    · subst hmq
      rw [if_pos rfl, slotGone_gone, hlive]
      rw [if_neg (Nat.lt_irrefl _)] at ih'
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [if_pos (Nat.lt_succ_self _)]
      omega
    · rw [if_neg hmq]
      by_cases hlt : q < m
      · rw [if_pos hlt] at ih'; rw [if_pos (show q < m + 1 by omega)]; omega
      · rw [if_neg hlt] at ih'; rw [if_neg (show ¬ q < m + 1 by omega)]; omega

/-- **Deleting the node of a visible slot keeps the index invariant**: the
nodes with that node marked, and the index with the slot buried. -/
theorem bury_indexed (nodes : Array SeqNode) (index : Array UInt32) (h : Indexed nodes index)
    (hs : IdSorted nodes) (q : Nat) (hq : q < nodes.size)
    (hlive : slotGone (slotWord index q) = false) :
    Indexed (nodes.map (markId (idAt nodes (slotAt (slotWord index q))))) (buried index q) := by
  have hfits := h.fits
  have hqc : q < cap index := by omega
  have hsz : (nodes.map (markId (idAt nodes (slotAt (slotWord index q))))).size = nodes.size :=
    Array.size_map ..
  have hword : ∀ q', q' < nodes.size → slotWord (buried index q) q' =
      if q' = q then slotWord index q ||| SEQ_GONE else slotWord index q' :=
    fun q' hq' => buried_slotWord index q hqc q' (by omega)
  have hat : ∀ q', q' < nodes.size →
      slotAt (slotWord (buried index q) q') = slotAt (slotWord index q') := by
    intro q' hq'
    rw [hword q' hq']
    by_cases he : q' = q
    · rw [if_pos he, slotAt_gone, he]
    · rw [if_neg he]
  have hslot : ∀ q', q' < (nodes.map (markId (idAt nodes (slotAt (slotWord index q))))).size →
      slotAt (slotWord (buried index q) q') <
        (nodes.map (markId (idAt nodes (slotAt (slotWord index q))))).size ∧
      (order (nodes.map (markId (idAt nodes (slotAt (slotWord index q))))))[q']? =
        some ((nodes.map (markId (idAt nodes (slotAt (slotWord index q))))).getD
          (slotAt (slotWord (buried index q) q')) default) ∧
      slotGone (slotWord (buried index q) q') =
        isDeleted ((nodes.map (markId (idAt nodes (slotAt (slotWord index q))))).getD
          (slotAt (slotWord (buried index q) q')) default) := by
    intro q' hq'
    rw [hsz] at hq' ⊢
    obtain ⟨c1, c2, c3⟩ := h.slot q' hq'
    rw [hat q' hq', getD_map nodes _ _ c1]
    refine ⟨c1, ?_, ?_⟩
    · rw [order_map _ (markId_keeps _), List.getElem?_map, c2]; rfl
    · rw [hword q' hq']
      unfold markId
      by_cases he : q' = q
      · rw [if_pos he, slotGone_gone, he, if_pos rfl, isDeleted_mark]
      · rw [if_neg he, c3]
        have hne : ¬ (nodes.getD (slotAt (slotWord index q')) default).id_ =
            idAt nodes (slotAt (slotWord index q)) := by
          intro hid
          have ha := hs.inj _ _ c1 (h.slot q hq).1 hid
          obtain ⟨q0, _, _, huniq⟩ := h.once _ (h.slot q hq).1
          exact he ((huniq q' hq' ha).trans (huniq q hq rfl).symm)
        rw [if_neg hne]
  have hrooted : (order (nodes.map (markId (idAt nodes (slotAt (slotWord index q)))))).length =
      (nodes.map (markId (idAt nodes (slotAt (slotWord index q))))).size := by
    rw [order_map _ (markId_keeps _), List.length_map, hsz]; exact h.rooted
  have hlu := buried_liveUpTo index q hqc hlive
  have hold := liveUpTo_doc nodes index h.toIndexReads
  have hvis1 : 1 ≤ (index.getD 1 0).toNat := by
    rw [h.visible, ← hold]
    have h1 := liveUpTo_le index (q + 1) nodes.size (by omega)
    have h2 : liveUpTo index (q + 1) = liveUpTo index q + 1 := by
      show liveUpTo index q + _ = _
      rw [hlive]; rfl
    omega
  refine ⟨⟨by rw [buried_size]; exact h.head, by rw [buried_cap, hsz]; exact hfits, ?_, hrooted,
    hslot, ?_⟩, ?_, ?_⟩
  · rw [buried_getD index q hqc, if_neg (by omega), if_neg (by omega), if_neg (by omega), hsz]
    exact h.count
  · rw [← valsOf_slots _ _ hrooted hslot, valsOf_length, hsz, buried_getD index q hqc, if_pos rfl,
      toNat_pred _ hvis1, h.visible, ← hold]
    have := hlu nodes.size hfits
    rw [if_pos hq] at this
    omega
  · intro a ha
    rw [hsz] at ha ⊢
    obtain ⟨q0, hq0, hq0a, huniq⟩ := h.once a ha
    exact ⟨q0, hq0, by rw [hat q0 hq0]; exact hq0a,
      fun q' hq' hqa => huniq q' hq' (by rw [← hat q' hq']; exact hqa)⟩
  · intro b hb
    rw [hsz] at hb ⊢
    rw [buried_cap, buried_getD index q hqc, if_neg (by omega)]
    have hbl := h.blocks b hb
    have hlo := hlu (b * 256) (by omega)
    have hhi := hlu (min nodes.size (b * 256 + 256)) (by omega)
    by_cases hbq : b = q / 256
    · rw [if_pos (by rw [hbq])]
      have hqlo : b * 256 ≤ q := by omega
      have hqhi : q < min nodes.size (b * 256 + 256) := by omega
      rw [if_neg (by omega)] at hlo
      rw [if_pos hqhi] at hhi
      have h1 := liveUpTo_le index (b * 256) q hqlo
      have h2 : liveUpTo index (q + 1) = liveUpTo index q + 1 := by
        show liveUpTo index q + _ = _
        rw [hlive]; rfl
      have h3 := liveUpTo_le index (q + 1) (min nodes.size (b * 256 + 256)) (by omega)
      rw [toNat_pred _ (by omega), hbl]
      omega
    · rw [if_neg (by omega), if_neg (by omega), hbl]
      by_cases hbelow : b < q / 256
      · rw [if_neg (by omega)] at hlo
        rw [if_neg (by omega)] at hhi
        omega
      · rw [if_pos (by omega)] at hlo
        rw [if_pos (by omega)] at hhi
        omega

/-! ## The live prefix of node storage -/

/-- The live nodes of caller storage: its first `count` records. -/
abbrev live (nodes : Array SeqNode) (count : UInt32) : Array SeqNode := nodes.extract 0 count.toNat

theorem live_size (nodes : Array SeqNode) (count : UInt32) (hc : count.toNat ≤ nodes.size) :
    (live nodes count).size = count.toNat := by
  rw [Array.size_extract]; omega

theorem getD_live (nodes : Array SeqNode) (count : UInt32) (hc : count.toNat ≤ nodes.size) (p : Nat)
    (hp : p < count.toNat) : (live nodes count).getD p default = nodes.getD p default := by
  have := getD_extract nodes 0 count.toNat p default hc (by omega)
  rwa [Nat.zero_add] at this

theorem live_set (nodes : Array SeqNode) (count : UInt32) (hc : count.toNat ≤ nodes.size) (a : Nat)
    (ha : a < count.toNat) (v : SeqNode) :
    live (nodes.setIfInBounds a v) count = (live nodes count).setIfInBounds a v := by
  apply Array.ext
  · rw [Array.size_setIfInBounds, live_size _ _ hc,
      live_size _ _ (by rw [Array.size_setIfInBounds]; exact hc)]
  · intro i h1 h2
    have hi : i < count.toNat := by
      rw [live_size _ _ (by rw [Array.size_setIfInBounds]; exact hc)] at h1; exact h1
    rw [← getD_getElem _ i default h1, ← getD_getElem _ i default h2,
      getD_live _ _ (by rw [Array.size_setIfInBounds]; exact hc) i hi, getD_set, getD_set,
      getD_live _ _ hc i hi, live_size _ _ hc]
    by_cases hai : a = i
    · rw [if_pos ⟨hai, by omega⟩, if_pos ⟨hai, ha⟩]
    · rw [if_neg (fun h => hai h.1), if_neg (fun h => hai h.1)]

/-- The binary search of `seq_lower_span` over a sorted live prefix. -/
theorem seq_lower_loop (nodes : Array SeqNode) (n : Nat) (hsz : nodes.size < 2 ^ 32)
    (hn : n ≤ nodes.size) (hs : ∀ p q, p < q → q < n → idAt nodes p < idAt nodes q) (id : UInt64)
    (fuel : Nat) :
    ∀ (lo hi : UInt32), lo.toNat ≤ hi.toNat → hi.toNat ≤ n →
    (∀ p, p < lo.toNat → idAt nodes p < id) →
    (∀ p, hi.toNat ≤ p → p < n → ¬ idAt nodes p < id) →
    hi.toNat - lo.toNat < fuel →
    ∃ lo' hi', seq_lower_span.loop1 nodes id lo hi fuel = some (lo', hi') ∧ lo'.toNat ≤ n ∧
      (∀ p, p < lo'.toNat → idAt nodes p < id) ∧
      (∀ p, lo'.toNat ≤ p → p < n → ¬ idAt nodes p < id) := by
  induction fuel with
  | zero => intro lo hi _ _ _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hle hhi hbelow habove hf
    unfold seq_lower_span.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hc : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte, Option.bind_eq_bind]
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub, show (2 : UInt32).toNat = 2 by decide]
        exact Nat.mod_eq_of_lt (by omega)
      have hm1 : lo.toNat ≤ (lo + (hi - lo) / 2).toNat := by omega
      have hm2 : (lo + (hi - lo) / 2).toNat < hi.toNat := by omega
      by_cases hk : (nodes.getD (lo + (hi - lo) / 2).toNat default).id_ < id
      · simp only [hk, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some]
        have hs1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
        refine ih _ _ (by omega) hhi ?_ habove (by omega)
        intro p hp
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact UInt64.lt_trans (hs p _ (by omega) (by omega)) hk
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
          Option.bind_some]
        refine ih _ _ hm1 (by omega) hbelow ?_ (by omega)
        intro p hp hps
        by_cases hpm : p = (lo + (hi - lo) / 2).toNat
        · rw [hpm]; exact hk
        · exact fun h => hk (UInt64.lt_trans (hs _ p (by omega) hps) h)
    · have hc : decide (lo < hi) = false :=
        decide_eq_false (fun h => hlt (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lo, hi, rfl, by omega, hbelow, ?_⟩
      intro p hp hps
      exact habove p (by omega) hps

/-- **`seq_find_span` finds the live position of the node with `id`**, or
returns `count` when the live prefix does not hold it. -/
theorem seq_find_span_spec (nodes : Array SeqNode) (count : UInt32) (hsz : nodes.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hs : IdSorted (live nodes count)) (id : UInt64) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ at_, seq_find_span nodes count id fuel = some (at_, nodes) ∧
      ((at_.toNat < count.toNat ∧ idAt nodes at_.toNat = id) ∨
        (at_ = count ∧ ¬ Holds (live nodes count) id)) := by
  have hlt : ∀ p q, p < q → q < count.toNat → idAt nodes p < idAt nodes q := by
    intro p q hpq hq
    have := hs.lt p q hpq (by rw [live_size _ _ hc]; exact hq)
    unfold idAt at this
    rwa [getD_live _ _ hc p (by omega), getD_live _ _ hc q hq] at this
  have hlow : ∃ lo', seq_lower_span nodes count id fuel = some (lo', nodes) ∧
      lo'.toNat ≤ count.toNat ∧ (∀ p, p < lo'.toNat → idAt nodes p < id) ∧
      (∀ p, lo'.toNat ≤ p → p < count.toNat → ¬ idAt nodes p < id) := by
    unfold seq_lower_span
    by_cases hfast : count.toNat = 0 ∨ idAt nodes (count.toNat - 1) < id
    · refine ⟨count, ?_, Nat.le_refl _, ?_, fun p hp hps => absurd hps (by omega)⟩
      · have hb : ((count == 0) || decide ((nodes.getD (count - 1).toNat default).id_ < id)) = true := by
          rw [first_or, decide_eq_true_eq]
          intro h1
          rw [toNat_pred count h1]
          exact hfast.resolve_left (by omega)
        simp only [hb, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      · intro p hp
        rcases hfast with h0 | hlast
        · omega
        · by_cases hpl : p = count.toNat - 1
          · rw [hpl]; exact hlast
          · exact UInt64.lt_trans (hlt p _ (by omega) (by omega)) hlast
    · have hb : ((count == 0) || decide ((nodes.getD (count - 1).toNat default).id_ < id)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        rw [first_or, decide_eq_true_eq] at h
        have h1 : 1 ≤ count.toNat := by omega
        exact hfast (Or.inr (by rw [← toNat_pred count h1]; exact h h1))
      obtain ⟨lo', hi', heq, h1, h2, h3⟩ := seq_lower_loop nodes count.toNat hsz hc hlt id fuel 0 count
        (by simp) (Nat.le_refl _) (by simp) (by intro p hp hps; omega) (by simpa using hf)
      refine ⟨lo', ?_, h1, h2, h3⟩
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, heq,
        Option.bind_some]
  obtain ⟨lo', heq, hle, hbelow, habove⟩ := hlow
  unfold seq_find_span
  simp only [Option.bind_eq_bind, heq, Option.bind_some, Option.pure_def]
  by_cases hfound : lo'.toNat < count.toNat ∧ idAt nodes lo'.toNat = id
  · refine ⟨lo', ?_, Or.inl hfound⟩
    rw [if_pos]
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, beq_iff_eq]
    exact hfound
  · refine ⟨count, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · rw [if_neg]
      rw [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, beq_iff_eq]
      exact hfound
    · rintro ⟨j, hj, hid⟩
      rw [live_size _ _ hc] at hj
      unfold idAt at hid
      rw [getD_live _ _ hc j hj] at hid
      have hjlo : lo'.toNat ≤ j := by
        apply Nat.le_of_not_lt
        intro hl
        have := hbelow j hl
        unfold idAt at this
        rw [hid] at this
        exact UInt64.lt_irrefl _ this
      apply hfound
      refine ⟨by omega, ?_⟩
      by_cases hjeq : j = lo'.toNat
      · rw [← hjeq]; exact hid
      · exfalso
        have h1 := hlt lo'.toNat j (by omega) hj
        unfold idAt at h1
        rw [hid] at h1
        exact habove lo'.toNat (Nat.le_refl _) (by omega) h1

/-! ## The pieces of the delete functions -/

/-- The capacity `seq_capacity` returns. -/
def capWord (index : Array UInt32) : UInt32 :=
  if index.size.toUInt32 < SEQ_HEAD then 0 else (index.size.toUInt32 - SEQ_HEAD) / 4

theorem seq_capacity_eq (index : Array UInt32) (fuel : Nat) :
    seq_capacity index.size.toUInt32 fuel = some (capWord index) := by
  unfold seq_capacity capWord
  simp only [Option.pure_def, decide_eq_true_eq]

theorem capWord_toNat (index : Array UInt32) (hi : index.size < 2 ^ 32) (h2 : 2 ≤ index.size) :
    (capWord index).toNat = cap index := capacity_toNat index hi h2

theorem cap_long (index : Array UInt32) (h : 0 < cap index) : 2 + 4 * cap index ≤ index.size := by
  unfold cap at h ⊢; omega

/-- The header test of the mutators (`seq_index_fits`). -/
theorem seq_index_fits_eq (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32) (fuel : Nat) :
    seq_index_fits nodes.size.toUInt32 count index fuel =
      some (decide (2 ≤ index.size ∧ count.toNat ≤ nodes.size ∧ nodes.size ≤ cap index ∧
        (index.getD 0 0).toNat = count.toNat), index) := by
  unfold seq_index_fits
  rw [seq_capacity_eq]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hsz := size_toUInt32 index hi
  have hnz := size_toUInt32 nodes hn
  have h2 : index.size.toUInt32 ≥ SEQ_HEAD ↔ 2 ≤ index.size := by
    show SEQ_HEAD ≤ _ ↔ _
    rw [UInt32.le_iff_toNat_le, hsz]; rfl
  rw [h2]
  constructor
  · rintro ⟨⟨⟨h, hc⟩, hcap⟩, he⟩
    rw [UInt32.le_iff_toNat_le, hnz] at hc
    rw [UInt32.le_iff_toNat_le, capWord_toNat index hi h, hnz] at hcap
    exact ⟨h, hc, hcap, by rw [he]⟩
  · rintro ⟨h, hc, hcap, he⟩
    refine ⟨⟨⟨h, by rw [UInt32.le_iff_toNat_le, hnz]; exact hc⟩,
      by rw [UInt32.le_iff_toNat_le, capWord_toNat index hi h, hnz]; exact hcap⟩,
      UInt32.toNat.inj he⟩

theorem seqo_toNat (c q : UInt32) (hc : 2 + c.toNat < 2 ^ 32) (hq : q.toNat < c.toNat) :
    (SEQ_HEAD + c - 1 - q).toNat = 2 + c.toNat - 1 - q.toNat := by
  have h1 : (SEQ_HEAD + c).toNat = 2 + c.toNat := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hc
  have h2 : (SEQ_HEAD + c - 1).toNat = 2 + c.toNat - 1 := by
    rw [toNat_pred _ (by omega), h1]
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h2]; omega), h2]

theorem rank_toNat (c q : UInt32) (hc : 2 + 4 * c.toNat < 2 ^ 32) (hq : q.toNat < c.toNat) :
    (SEQ_HEAD + 3 * c + q / SEQ_BLOCK).toNat = 2 + 3 * c.toNat + q.toNat / 256 := by
  have h3 : (3 * c).toNat = 3 * c.toNat := by
    rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt (by show 3 * c.toNat < 2 ^ 32; omega)
  have hd : (q / SEQ_BLOCK).toNat = q.toNat / 256 := by rw [UInt32.toNat_div]; rfl
  rw [UInt32.toNat_add, UInt32.toNat_add, h3, hd]
  show (((2 + 3 * c.toNat) % 2 ^ 32) + q.toNat / 256) % 2 ^ 32 = _
  rw [Nat.mod_eq_of_lt (show 2 + 3 * c.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show 2 + 3 * c.toNat + q.toNat / 256 < 2 ^ 32 by omega)]

/-- `seq_bury` computes `buried`. -/
theorem seq_bury_eq (index : Array UInt32) (hi : index.size < 2 ^ 32) (c q : UInt32)
    (hc : c.toNat = cap index) (hq : q.toNat < cap index) (fuel : Nat) :
    seq_bury index c q fuel = some ((), buried index q.toNat) := by
  have hlong := cap_long index (by omega)
  unfold seq_bury seq_o buried
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [seqo_toNat c q (by omega) (by omega), rank_toNat c q (by omega) (by omega), hc]

/-- The scan of `seq_slot_of`: the first window word from `p` on that names
`at_`. -/
theorem seq_slot_of_loop (order : Array UInt32) (ho : order.size < 2 ^ 32) (at_ : UInt32) (fuel : Nat) :
    ∀ (p : UInt32), p.toNat ≤ order.size → order.size - p.toNat < fuel →
    ∃ p', seq_slot_of.loop1 at_ order p fuel = some p' ∧ p'.toNat ≤ order.size ∧
      (p'.toNat < order.size → slotAt (order.getD p'.toNat 0) = at_.toNat) ∧
      (∀ j, p.toNat ≤ j → j < p'.toNat → slotAt (order.getD j 0) ≠ at_.toNat) := by
  induction fuel with
  | zero => intro p _ hf; omega
  | succ fuel ih =>
    intro p hp hf
    unfold seq_slot_of.loop1
    have hne : ((order.getD p.toNat 0 &&& SEQ_SLOT) != at_) = true ↔
        slotAt (order.getD p.toNat 0) ≠ at_.toNat := by
      rw [bne_iff_ne]
      unfold slotAt
      exact ⟨fun h he => h (UInt32.toNat.inj he), fun h he => h (by rw [he])⟩
    by_cases hc : p.toNat < order.size ∧ slotAt (order.getD p.toNat 0) ≠ at_.toNat
    · have hb : (decide (p < order.size.toUInt32) &&
          ((order.getD p.toNat 0 &&& SEQ_SLOT) != at_)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, lt_size_iff order ho, hne]; exact hc
      simp only [hb, ↓reduceIte]
      have hp1 := toNat_succ p (by omega)
      obtain ⟨p', heq, h1, h2, h3⟩ := ih (p + 1) (by omega) (by omega)
      refine ⟨p', heq, h1, h2, fun j hj hjp => ?_⟩
      by_cases hjp' : j = p.toNat
      · rw [hjp']; exact hc.2
      · exact h3 j (by omega) hjp
    · have hb : (decide (p < order.size.toUInt32) &&
          ((order.getD p.toNat 0 &&& SEQ_SLOT) != at_)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        rw [Bool.and_eq_true, decide_eq_true_eq, lt_size_iff order ho, hne] at h
        exact hc h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨p, rfl, hp, fun hlt => ?_, fun j hj hjp => absurd hjp (by omega)⟩
      apply Classical.byContradiction
      intro hx
      exact hc ⟨hlt, hx⟩

/-- **`seq_slot_of` finds a slot that names the node**, when one of the
first `n` slots does. -/
theorem seq_slot_of_spec (index : Array UInt32) (hi : index.size < 2 ^ 32) (c n at_ : UInt32)
    (hc : c.toNat = cap index) (hn : n.toNat ≤ cap index) (h2 : 2 ≤ index.size)
    (hex : ∃ q0, q0 < n.toNat ∧ slotAt (slotWord index q0) = at_.toNat) (fuel : Nat)
    (hf : n.toNat < fuel) :
    ∃ q, seq_slot_of index c n at_ fuel = some (q, index) ∧ q ≠ SEQ_NONE ∧ q.toNat < n.toNat ∧
      slotAt (slotWord index q.toNat) = at_.toNat := by
  have hle : 2 + cap index ≤ index.size := by unfold cap; omega
  have htop : (SEQ_HEAD + c).toNat = 2 + cap index := by
    rw [UInt32.toNat_add, hc]; exact Nat.mod_eq_of_lt (by show 2 + cap index < 2 ^ 32; omega)
  have hlow : (SEQ_HEAD + c - n).toNat = 2 + cap index - n.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, htop]; omega), htop]
  unfold seq_slot_of
  simp only [Option.pure_def, Option.bind_eq_bind]
  rw [htop, hlow]
  have hwsz : (index.extract (2 + cap index - n.toNat) (2 + cap index)).size = n.toNat := by
    rw [Array.size_extract]; omega
  have hword : ∀ j, j < n.toNat →
      (index.extract (2 + cap index - n.toNat) (2 + cap index)).getD j 0 =
        slotWord index (n.toNat - 1 - j) := by
    intro j hj
    rw [getD_extract index _ _ _ 0 hle (by omega)]
    unfold slotWord
    congr 1
    omega
  obtain ⟨p', heq, h1, h2', h3⟩ := seq_slot_of_loop
    (index.extract (2 + cap index - n.toNat) (2 + cap index)) (by rw [hwsz]; omega) at_ fuel 0
    (by simp) (by rw [hwsz]; simpa using hf)
  rw [hwsz] at h1 h2'
  obtain ⟨q0, hq0, hq0a⟩ := hex
  have hp' : p'.toNat < n.toNat := by
    apply Classical.byContradiction
    intro hge
    refine h3 (n.toNat - 1 - q0) (by simp) (by omega) ?_
    rw [hword _ (by omega), show n.toNat - 1 - (n.toNat - 1 - q0) = q0 by omega]
    exact hq0a
  have hwn : (index.extract (2 + cap index - n.toNat) (2 + cap index)).size.toUInt32 = n := by
    apply UInt32.toNat.inj
    rw [size_toUInt32 _ (by rw [hwsz]; omega), hwsz]
  rw [heq, Option.bind_some, hwn]
  have hne : ¬ p' = n := fun he => by rw [he] at hp'; omega
  rw [if_neg (by rw [beq_iff_eq]; exact hne)]
  have hq : (n - 1 - p').toNat = n.toNat - 1 - p'.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by
      rw [UInt32.le_iff_toNat_le, toNat_pred n (by omega)]; omega), toNat_pred n (by omega)]
  refine ⟨n - 1 - p', rfl, ?_, by rw [hq]; omega, ?_⟩
  · intro he
    have : (n - 1 - p').toNat = 4294967295 := by rw [he]; rfl
    rw [hq] at this
    have : cap index < 2 ^ 32 := by unfold cap; omega
    omega
  · rw [hq, ← hword _ hp']
    exact h2' hp'

/-! ## `seq_apply_delete` -/

theorem mark_deleted (n : SeqNode) (h : isDeleted n = true) : mark n = n := by
  unfold isDeleted at h
  rw [bne_iff_ne] at h
  have : n.flags ||| SEQ_DELETED = n.flags := by
    unfold SEQ_DELETED at h ⊢
    bv_decide (config := { timeout := 120 })
  unfold mark
  rw [this]

theorem map_markId_same (nodes : Array SeqNode) (id : UInt64)
    (h : ∀ p, p < nodes.size → idAt nodes p = id → isDeleted (nodes.getD p default) = true) :
    nodes.map (markId id) = nodes := by
  apply Array.ext
  · rw [Array.size_map]
  · intro i h1 h2
    rw [← getD_getElem _ i default h1, ← getD_getElem _ i default h2, getD_map nodes _ i h2]
    unfold markId
    by_cases hid : (nodes.getD i default).id_ = id
    · rw [if_pos hid, mark_deleted _ (h i h2 hid)]
    · rw [if_neg hid]

/-- **`seq_apply_delete`**, on a sorted live prefix with an index that
satisfies `Indexed`. The live nodes afterwards are the old ones with the
node of `id` marked deleted, and the index satisfies `Indexed` for them.
An id that is not held is refused with `Invalid` and nothing changes; a
node already deleted gives `Ok(false)` and nothing changes; otherwise the
result is `Ok(true)`, the node's record gets the deleted bit and its slot
is buried. -/
theorem seq_apply_delete_spec (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (id : UInt64) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hs : IdSorted (live nodes count)) (hx : Indexed (live nodes count) index) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ r nodes' index', seq_apply_delete nodes count index id fuel = some (r, nodes', index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧
      live nodes' count = (live nodes count).map (markId id) ∧
      Indexed (live nodes' count) index' ∧
      (¬ Holds (live nodes count) id → r = .Err .Invalid ∧ nodes' = nodes ∧ index' = index) ∧
      (Holds (live nodes count) id → ∃ a, a < count.toNat ∧ idAt nodes a = id ∧
        (isDeleted (nodes.getD a default) = true →
          r = .Ok false ∧ nodes' = nodes ∧ index' = index) ∧
        (isDeleted (nodes.getD a default) = false →
          r = .Ok true ∧ nodes' = nodes.setIfInBounds a (mark (nodes.getD a default)) ∧
          ∃ q, q < count.toNat ∧ slotAt (slotWord index q) = a ∧ index' = buried index q)) := by
  have hL := live_size nodes count hc
  have hidL : ∀ p, p < count.toNat → idAt (live nodes count) p = idAt nodes p := by
    intro p hp
    show ((live nodes count).getD p default).id_ = _
    rw [getD_live _ _ hc p hp]
  have hcount : (index.getD 0 0).toNat = count.toNat := by rw [hx.count, hL]
  unfold seq_apply_delete
  rw [seq_index_fits_eq nodes count index hn hi]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
  obtain ⟨at_, hfind, hat⟩ := seq_find_span_spec nodes count hn hc hs id fuel hf
  simp only [hfind, Option.bind_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hat with ⟨hlt, hid⟩ | ⟨hatc, hnot⟩
  · have hne : (at_ == count) = false := by
      apply beq_false_of_ne
      intro he; rw [he] at hlt; omega
    have hheld : Holds (live nodes count) id := ⟨at_.toNat, by rw [hL]; exact hlt, by
      rw [hidL _ hlt]; exact hid⟩
    simp only [hne, Bool.false_eq_true, ↓reduceIte, seq_is_deleted_eq, Option.bind_some]
    cases hdel : isDeleted (nodes.getD at_.toNat default)
    · -- visible: find its slot, mark and bury
      have hatL : at_.toNat < (live nodes count).size := by rw [hL]; exact hlt
      obtain ⟨q0, hq0, hq0a, _⟩ := hx.once at_.toNat hatL
      rw [hL] at hq0
      obtain ⟨q, hslot, hqne, hqlt, hqa⟩ := seq_slot_of_spec index hi (capWord index) count at_
        (capWord_toNat index hi hx.head) (by have := hx.fits; omega) hx.head ⟨q0, hq0, hq0a⟩ fuel hf
      have hqc : q.toNat < cap index := by have := hx.fits; omega
      simp only [Bool.false_eq_true, ↓reduceIte, seq_capacity_eq, Option.bind_some, hslot,
        beq_false_of_ne hqne,
        seq_bury_eq index hi (capWord index) q (capWord_toNat index hi hx.head) hqc]
      have hlive' : live (nodes.setIfInBounds at_.toNat (mark (nodes.getD at_.toNat default))) count =
          (live nodes count).map (markId id) := by
        rw [live_set nodes count hc _ hlt, ← getD_live nodes count hc _ hlt,
          set_mark_eq_map _ hs _ hatL, hidL _ hlt, hid]
      have hgone : slotGone (slotWord index q.toNat) = false := by
        rw [(hx.slot q.toNat (by rw [hL]; exact hqlt)).2.2, hqa, getD_live _ _ hc _ hlt, hdel]
      have hind := bury_indexed (live nodes count) index hx hs q.toNat (by rw [hL]; exact hqlt) hgone
      rw [hqa, hidL _ hlt, hid] at hind
      refine ⟨_, _, _, rfl, Array.size_setIfInBounds .., buried_size .., hlive', ?_,
        fun h => absurd hheld h, fun _ => ⟨at_.toNat, hlt, hid, fun h => ?_, fun _ =>
          ⟨rfl, rfl, q.toNat, hqlt, hqa, rfl⟩⟩⟩
      · show Indexed (live (nodes.setIfInBounds at_.toNat (mark (nodes.getD at_.toNat default)))
          count) _
        rw [hlive']; exact hind
      · rw [hdel] at h; exact absurd h (by decide)
    · simp only [↓reduceIte, Option.bind_some]
      have hsame : (live nodes count).map (markId id) = live nodes count := by
        apply map_markId_same
        intro p hp hpid
        rw [hL] at hp
        rw [hidL p hp, ← hid] at hpid
        have hpa : p = at_.toNat := by
          apply hs.inj p at_.toNat (by rw [hL]; exact hp) (by rw [hL]; exact hlt)
          rw [hidL p hp, hidL _ hlt]; exact hpid
        rw [getD_live _ _ hc p hp, hpa]; exact hdel
      refine ⟨_, _, _, rfl, rfl, rfl, hsame.symm, hx, fun h => absurd hheld h, fun _ =>
        ⟨at_.toNat, hlt, hid, fun _ => ⟨rfl, rfl, rfl⟩, fun h => ?_⟩⟩
      rw [hdel] at h; exact absurd h (by decide)
  · subst hatc
    simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some]
    have hsame : (live nodes at_).map (markId id) = live nodes at_ := by
      apply map_markId_same
      intro p hp hpid
      exact absurd ⟨p, hp, hpid⟩ hnot
    exact ⟨_, _, _, rfl, rfl, rfl, hsame.symm, hx, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h hnot⟩

/-- **A remote delete keeps the state well formed and denotes the
deletion**: after `seq_apply_delete`, whatever it answers, the live nodes
are valid, the index satisfies `Indexed`, and the document is the old
order without the deleted nodes and without the node of `id`. -/
theorem seq_apply_delete_doc (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (vv : Array UInt64) (id : UInt64) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hv : SeqValid (live nodes count) vv) (hx : Indexed (live nodes count) index) (fuel : Nat)
    (hf : count.toNat < fuel) :
    ∃ r nodes' index', seq_apply_delete nodes count index id fuel = some (r, nodes', index') ∧
      SeqValid (live nodes' count) vv ∧ Indexed (live nodes' count) index' ∧
      doc (live nodes' count) =
        ((order (live nodes count)).filter (fun n => !isDeleted n && n.id_ != id)).map (·.value) := by
  obtain ⟨r, nodes', index', heq, _, _, hlive, hind, _⟩ :=
    seq_apply_delete_spec nodes count index id hn hi hc hcap hv.sorted hx fuel hf
  refine ⟨r, nodes', index', heq, ?_, hind, ?_⟩
  · rw [hlive]; exact valid_markId _ vv hv id
  · rw [hlive]; exact doc_markId _ id

/-! ## Deletes converge -/

/-- Marking every node whose id is in a list. -/
def markAll (ids : List UInt64) (n : SeqNode) : SeqNode := if n.id_ ∈ ids then mark n else n

theorem mark_mark (n : SeqNode) : mark (mark n) = mark n := mark_deleted _ (isDeleted_mark n)

theorem markAll_cons (i : UInt64) (ids : List UInt64) (n : SeqNode) :
    markAll ids (markId i n) = markAll (i :: ids) n := by
  unfold markAll markId
  by_cases h1 : n.id_ = i
  · rw [if_pos h1, if_pos (show n.id_ ∈ i :: ids by rw [h1]; exact List.mem_cons_self)]
    show (if n.id_ ∈ ids then mark (mark n) else mark n) = mark n
    split
    · exact mark_mark n
    · rfl
  · rw [if_neg h1]
    by_cases h2 : n.id_ ∈ ids
    · rw [if_pos h2, if_pos (List.mem_cons_of_mem _ h2)]
    · rw [if_neg h2, if_neg (by
        intro h; rcases List.mem_cons.mp h with h | h
        · exact h1 h
        · exact h2 h)]

/-- Two lists with the same ids mark the same nodes. -/
theorem markAll_congr (ids ids' : List UInt64) (h : ∀ i, i ∈ ids ↔ i ∈ ids') :
    markAll ids = markAll ids' := by
  funext n
  unfold markAll
  by_cases hm : n.id_ ∈ ids
  · rw [if_pos hm, if_pos ((h _).mp hm)]
  · rw [if_neg hm, if_neg (fun h' => hm ((h _).mpr h'))]

theorem sorted_markId (nodes : Array SeqNode) (hs : IdSorted nodes) (id : UInt64) :
    IdSorted (nodes.map (markId id)) := by
  intro p hp hps
  rw [Array.size_map] at hps
  show ((nodes.map (markId id)).getD (p - 1) default).id_ < ((nodes.map (markId id)).getD p default).id_
  rw [getD_map nodes _ p hps, getD_map nodes _ (p - 1) (by omega), (markId_keeps id).id,
    (markId_keeps id).id]
  exact hs p hp hps

/-- A run of `seq_apply_delete` over a list of delete deltas, whatever each
answers. -/
def applyDeletes (count : UInt32) (fuel : Nat) :
    Array SeqNode × Array UInt32 → List UInt64 → Option (Array SeqNode × Array UInt32)
  | s, [] => some s
  | s, i :: ids =>
    match seq_apply_delete s.1 count s.2 i fuel with
    | some (_, nodes', index') => applyDeletes count fuel (nodes', index') ids
    | none => none

/-- **A run of delete deltas**: the live nodes afterwards are the old ones
with every node of a listed id marked deleted, and the index satisfies
`Indexed`. Deltas of ids that are not held are refused and change
nothing. -/
theorem applyDeletes_spec (count : UInt32) (fuel : Nat) (ids : List UInt64) :
    ∀ (nodes : Array SeqNode) (index : Array UInt32), nodes.size < 2 ^ 32 → index.size < 2 ^ 32 →
    count.toNat ≤ nodes.size → nodes.size ≤ cap index → IdSorted (live nodes count) →
    Indexed (live nodes count) index → count.toNat < fuel →
    ∃ nodes' index', applyDeletes count fuel (nodes, index) ids = some (nodes', index') ∧
      live nodes' count = (live nodes count).map (markAll ids) ∧
      Indexed (live nodes' count) index' := by
  induction ids with
  | nil =>
    intro nodes index _ _ _ _ _ hx _
    refine ⟨nodes, index, rfl, ?_, hx⟩
    have : markAll [] = fun n => n := by
      funext n; unfold markAll; rw [if_neg (by simp)]
    rw [this]; simp
  | cons i ids ih =>
    intro nodes index hn hi hc hcap hs hx hf
    obtain ⟨r, n1, x1, heq, hsz, hxsz, hlive, hind, _⟩ :=
      seq_apply_delete_spec nodes count index i hn hi hc hcap hs hx fuel hf
    obtain ⟨n2, x2, heq2, hlive2, hind2⟩ := ih n1 x1 (by rw [hsz]; exact hn) (by rw [hxsz]; exact hi)
      (by rw [hsz]; exact hc) (by unfold cap; rw [hxsz, hsz]; exact hcap)
      (by rw [hlive]; exact sorted_markId _ hs i) hind hf
    refine ⟨n2, x2, ?_, ?_, hind2⟩
    · show (match seq_apply_delete nodes count index i fuel with
        | some (_, nodes', index') => applyDeletes count fuel (nodes', index') ids
        | none => none) = _
      rw [heq]; exact heq2
    · rw [hlive2, hlive, Array.map_map]
      congr 1
      funext n
      exact markAll_cons i ids n

/-- **Deletes converge**: two replicas that start from the same live nodes
(each with its own storage and an index that satisfies `Indexed`) and
apply delete deltas of the same set of ids, in any order and any number of
times, hold the same live nodes, hence the same document. -/
theorem applyDeletes_converges (count : UInt32) (fuel : Nat) (ids ids' : List UInt64)
    (same : ∀ i, i ∈ ids ↔ i ∈ ids') (nodes nodes₂ : Array SeqNode) (index index₂ : Array UInt32)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32) (hc : count.toNat ≤ nodes.size)
    (hcap : nodes.size ≤ cap index) (hn₂ : nodes₂.size < 2 ^ 32) (hi₂ : index₂.size < 2 ^ 32)
    (hc₂ : count.toNat ≤ nodes₂.size) (hcap₂ : nodes₂.size ≤ cap index₂)
    (hsame : live nodes count = live nodes₂ count) (hs : IdSorted (live nodes count))
    (hx : Indexed (live nodes count) index) (hx₂ : Indexed (live nodes₂ count) index₂)
    (hf : count.toNat < fuel) :
    ∃ n x n' x', applyDeletes count fuel (nodes, index) ids = some (n, x) ∧
      applyDeletes count fuel (nodes₂, index₂) ids' = some (n', x') ∧
      live n count = live n' count ∧ Indexed (live n count) x ∧ Indexed (live n' count) x' ∧
      doc (live n count) = doc (live n' count) := by
  obtain ⟨n, x, h1, hl1, hx1⟩ := applyDeletes_spec count fuel ids nodes index hn hi hc hcap hs hx hf
  obtain ⟨n', x', h2, hl2, hx2⟩ := applyDeletes_spec count fuel ids' nodes₂ index₂ hn₂ hi₂ hc₂ hcap₂
    (by rw [← hsame]; exact hs) hx₂ hf
  have heq : live n count = live n' count := by
    rw [hl1, hl2, markAll_congr ids ids' same, hsame]
  exact ⟨n, x, n', x', h1, h2, heq, hx1, hx2, by rw [heq]⟩

/-! ## `seq_locate` -/

theorem liveUpTo_succ_gone (index : Array UInt32) (q : Nat) (h : slotGone (slotWord index q) = true) :
    liveUpTo index (q + 1) = liveUpTo index q := by
  show liveUpTo index q + _ = _
  rw [h]; rfl

theorem liveUpTo_succ_live (index : Array UInt32) (q : Nat) (h : slotGone (slotWord index q) = false) :
    liveUpTo index (q + 1) = liveUpTo index q + 1 := by
  show liveUpTo index q + _ = _
  rw [h]; rfl

/-- What `seq_locate` needs of an index for `n` nodes: the capacity word,
the block counts and the visible length. -/
structure Locatable (index : Array UInt32) (c n : UInt32) : Prop where
  size : index.size < 2 ^ 32
  cap : c.toNat = cap index
  fits : n.toNat ≤ SeqRefinement.cap index
  blocks : ∀ b, b * 256 < n.toNat →
    (index.getD (2 + 3 * SeqRefinement.cap index + b) 0).toNat =
      liveUpTo index (min n.toNat (b * 256 + 256)) - liveUpTo index (b * 256)
  total : (index.getD 1 0).toNat = liveUpTo index n.toNat

theorem Locatable.rank {index : Array UInt32} {c n : UInt32} (h : Locatable index c n) (b : UInt32)
    (hb : b.toNat * 256 < n.toNat) :
    (SEQ_HEAD + 3 * c + b).toNat = 2 + 3 * SeqRefinement.cap index + b.toNat := by
  have hlong := cap_long index (by have := h.fits; omega)
  have hsz := h.size
  have h3 : (3 * c).toNat = 3 * c.toNat := by
    rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt (by show 3 * c.toNat < 2 ^ 32; rw [h.cap]; omega)
  have hf := h.fits
  rw [UInt32.toNat_add, UInt32.toNat_add, h3, h.cap]
  show (((2 + 3 * SeqRefinement.cap index) % 2 ^ 32) + b.toNat) % 2 ^ 32 = _
  rw [Nat.mod_eq_of_lt (show 2 + 3 * SeqRefinement.cap index < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show 2 + 3 * SeqRefinement.cap index + b.toNat < 2 ^ 32 by omega)]

theorem Locatable.word {index : Array UInt32} {c n : UInt32} (h : Locatable index c n) (q : UInt32)
    (hq : q.toNat < n.toNat) :
    index.getD (SEQ_HEAD + c - 1 - q).toNat 0 = slotWord index q.toNat := by
  have hlong := cap_long index (by have := h.fits; omega)
  have hsz := h.size
  have hf := h.fits
  rw [seqo_toNat c q (by rw [h.cap]; omega) (by rw [h.cap]; omega), h.cap]
  rfl

/-- The block loop from the front: whole blocks are skipped while their
visible slots do not reach the position. -/
theorem seq_locate_loop1 (index : Array UInt32) (c n : UInt32) (h : Locatable index c n) (P : Nat)
    (hP : P < liveUpTo index n.toNat) (fuel : Nat) :
    ∀ (skip b : UInt32), b.toNat * 256 < n.toNat → liveUpTo index (b.toNat * 256) + skip.toNat = P →
    n.toNat - b.toNat * 256 < fuel →
    ∃ skip' b', seq_locate.loop1 index (SEQ_HEAD + 3 * c) skip b fuel = some (skip', b') ∧
      b'.toNat * 256 < n.toNat ∧ liveUpTo index (b'.toNat * 256) + skip'.toNat = P ∧
      P < liveUpTo index (min n.toNat (b'.toNat * 256 + 256)) := by
  induction fuel with
  | zero => intro skip b _ _ hf; omega
  | succ fuel ih =>
    intro skip b hb hinv hf
    unfold seq_locate.loop1
    rw [h.rank b hb]
    have hcnt := h.blocks b.toNat hb
    have hmono := liveUpTo_le index (b.toNat * 256) (min n.toNat (b.toNat * 256 + 256)) (by omega)
    have hmono2 := liveUpTo_le index (min n.toNat (b.toNat * 256 + 256)) n.toNat (by omega)
    generalize index.getD (2 + 3 * cap index + b.toNat) 0 = w at hcnt
    by_cases hle : w.toNat ≤ skip.toNat
    · have hc : decide (w ≤ skip) = true := decide_eq_true (UInt32.le_iff_toNat_le.mpr hle)
      simp only [hc, ↓reduceIte]
      have hfit := h.fits
      have hcsz : cap index < 2 ^ 30 := by have := h.size; unfold cap; omega
      have hb1 := toNat_succ b (by omega)
      have hnext : (b.toNat + 1) * 256 < n.toNat := by
        apply Classical.byContradiction
        intro hx
        have : min n.toNat (b.toNat * 256 + 256) = n.toNat := by omega
        rw [this] at hcnt hmono
        omega
      have hmin : min n.toNat (b.toNat * 256 + 256) = (b.toNat + 1) * 256 := by omega
      rw [hmin] at hcnt hmono
      refine ih _ (b + 1) (by rw [hb1]; exact hnext) ?_ (by rw [hb1]; omega)
      rw [hb1, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)]
      omega
    · have hc : decide (w ≤ skip) = false :=
        decide_eq_false (fun hx => hle (UInt32.le_iff_toNat_le.mp hx))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨skip, b, rfl, hb, hinv, by omega⟩

/-- The slot scan from the front. -/
theorem seq_locate_loop2 (index : Array UInt32) (c n : UInt32) (h : Locatable index c n) (P hi : Nat)
    (hhi : hi ≤ n.toNat) (hP : P < liveUpTo index hi) (fuel : Nat) :
    ∀ (q skip : UInt32), q.toNat < hi → liveUpTo index q.toNat + skip.toNat = P →
    hi - q.toNat < fuel →
    ∃ q' skip', seq_locate.loop2 index c q skip false fuel = some (q', skip', true) ∧
      q'.toNat < hi ∧ slotGone (slotWord index q'.toNat) = false ∧ liveUpTo index q'.toNat = P := by
  induction fuel with
  | zero => intro q skip _ _ hf; omega
  | succ fuel ih =>
    intro q skip hq hinv hf
    unfold seq_locate.loop2
    simp only [Bool.not_false, ↓reduceIte, seq_o, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    rw [h.word q (by omega)]
    have hfit := h.fits
    have hcsz : cap index < 2 ^ 30 := by have := h.size; unfold cap; omega
    have hq1 := toNat_succ q (by omega)
    cases hg : slotGone (slotWord index q.toNat)
    · have hb : ((slotWord index q.toNat &&& SEQ_GONE) != 0) = false := hg
      have hl := liveUpTo_succ_live index q.toNat hg
      have hmono := liveUpTo_le index (q.toNat + 1) hi (by omega)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : skip = 0
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some]
        cases fuel with
        | zero => omega
        | succ fuel =>
          unfold seq_locate.loop2
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
          exact ⟨q, 0, rfl, hq, hg, by simpa using hinv⟩
      · have hsk : 1 ≤ skip.toNat := by
          apply Nat.pos_of_ne_zero
          intro h0; exact hz (UInt32.toNat.inj h0)
        simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        have hnext : q.toNat + 1 < hi := by
          apply Classical.byContradiction
          intro hx
          have hhq : hi = q.toNat + 1 := by omega
          rw [hhq] at hP
          omega
        refine ih (q + 1) (skip - 1) (by rw [hq1]; exact hnext) ?_ (by rw [hq1]; omega)
        rw [hq1, toNat_pred skip hsk]; omega
    · have hb : ((slotWord index q.toNat &&& SEQ_GONE) != 0) = true := hg
      have hl := liveUpTo_succ_gone index q.toNat hg
      have hmono := liveUpTo_le index (q.toNat + 1) hi (by omega)
      simp only [hb, ↓reduceIte, Option.bind_some]
      have hnext : q.toNat + 1 < hi := by
        apply Classical.byContradiction
        intro hx
        have hhq : hi = q.toNat + 1 := by omega
        rw [hhq] at hP
        omega
      refine ih (q + 1) skip (by rw [hq1]; exact hnext) ?_ (by rw [hq1]; omega)
      rw [hq1]; omega

/-- The block loop from the back: whole blocks are skipped while the
position lies before them. -/
theorem seq_locate_loop3 (index : Array UInt32) (c n : UInt32) (h : Locatable index c n) (P : Nat)
    (fuel : Nat) :
    ∀ (back b : UInt32), b.toNat * 256 < n.toNat →
    back.toNat + P = liveUpTo index (min n.toNat (b.toNat * 256 + 256)) → 1 ≤ back.toNat →
    b.toNat < fuel →
    ∃ back' b', seq_locate.loop3 index (SEQ_HEAD + 3 * c) back b fuel = some (back', b') ∧
      b'.toNat * 256 < n.toNat ∧
      back'.toNat + P = liveUpTo index (min n.toNat (b'.toNat * 256 + 256)) ∧ 1 ≤ back'.toNat ∧
      liveUpTo index (b'.toNat * 256) ≤ P := by
  induction fuel with
  | zero => intro back b _ _ _ hf; omega
  | succ fuel ih =>
    intro back b hb hinv hback hf
    unfold seq_locate.loop3
    rw [h.rank b hb]
    have hcnt := h.blocks b.toNat hb
    have hmono := liveUpTo_le index (b.toNat * 256) (min n.toNat (b.toNat * 256 + 256)) (by omega)
    generalize index.getD (2 + 3 * cap index + b.toNat) 0 = w at hcnt
    by_cases hlt : w.toNat < back.toNat
    · have hc : decide (w < back) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      simp only [hc, ↓reduceIte]
      have hpos : 1 ≤ b.toNat := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0] at hcnt hinv
        have : liveUpTo index (0 * 256) = 0 := rfl
        omega
      have hb1 := toNat_pred b hpos
      have hmin : min n.toNat ((b.toNat - 1) * 256 + 256) = b.toNat * 256 := by omega
      refine ih _ (b - 1) (by rw [hb1]; omega) ?_ ?_ (by rw [hb1]; omega)
      · rw [hb1, hmin, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
        omega
      · rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
        omega
    · have hc : decide (w < back) = false :=
        decide_eq_false (fun hx => hlt (UInt32.lt_iff_toNat_lt.mp hx))
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨back, b, rfl, hb, hinv, hback, by omega⟩

/-- The slot scan from the back. -/
theorem seq_locate_loop4 (index : Array UInt32) (c n : UInt32) (h : Locatable index c n) (P lo : Nat)
    (hlo : liveUpTo index lo ≤ P) (fuel : Nat) :
    ∀ (q back : UInt32), lo ≤ q.toNat → q.toNat < n.toNat →
    back.toNat + P = liveUpTo index (q.toNat + 1) → 1 ≤ back.toNat → q.toNat - lo + 1 < fuel →
    ∃ q' back', seq_locate.loop4 index c q back false fuel = some (q', back', true) ∧
      q'.toNat < n.toNat ∧ slotGone (slotWord index q'.toNat) = false ∧
      liveUpTo index q'.toNat = P := by
  induction fuel with
  | zero => intro q back _ _ _ _ hf; omega
  | succ fuel ih =>
    intro q back hql hq hinv hback hf
    unfold seq_locate.loop4
    simp only [Bool.not_false, ↓reduceIte, seq_o, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    rw [h.word q hq]
    have hstep : ∀ (v : Nat), v + P = liveUpTo index q.toNat → 1 ≤ v → lo < q.toNat := by
      intro v hv hv1
      apply Classical.byContradiction
      intro hx
      have hhq : q.toNat = lo := by omega
      rw [hhq] at hv
      omega
    cases hg : slotGone (slotWord index q.toNat)
    · have hb : ((slotWord index q.toNat &&& SEQ_GONE) != 0) = false := hg
      have hl := liveUpTo_succ_live index q.toNat hg
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : back = 1
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some]
        cases fuel with
        | zero => omega
        | succ fuel =>
          unfold seq_locate.loop4
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
          refine ⟨q, 1, rfl, hq, hg, ?_⟩
          have : (1 : UInt32).toNat = 1 := rfl
          omega
      · have hbk : 2 ≤ back.toNat := by
          apply Classical.byContradiction
          intro hx
          exact hz (UInt32.toNat.inj (by show back.toNat = 1; omega))
        simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        have hb1 := toNat_pred back (by omega)
        have hgt := hstep (back.toNat - 1) (by omega) (by omega)
        have hq1 := toNat_pred q (by omega)
        refine ih (q - 1) (back - 1) (by rw [hq1]; omega) (by rw [hq1]; omega) ?_
          (by rw [hb1]; omega) (by rw [hq1]; omega)
        rw [hq1, hb1, show q.toNat - 1 + 1 = q.toNat by omega]; omega
    · have hb : ((slotWord index q.toNat &&& SEQ_GONE) != 0) = true := hg
      have hl := liveUpTo_succ_gone index q.toNat hg
      simp only [hb, ↓reduceIte, Option.bind_some]
      have hgt := hstep back.toNat (by omega) hback
      have hq1 := toNat_pred q (by omega)
      refine ih (q - 1) back (by rw [hq1]; omega) (by rw [hq1]; omega) ?_ hback
        (by rw [hq1]; omega)
      rw [hq1, show q.toNat - 1 + 1 = q.toNat by omega]; omega

/-- **`seq_locate` returns the slot of the visible element of rank
`position`**: a visible slot with exactly `position` visible slots before
it. -/
theorem seq_locate_spec (index : Array UInt32) (c n position : UInt32) (h : Locatable index c n)
    (hP : position.toNat < liveUpTo index n.toNat) (fuel : Nat) (hf : n.toNat + 1 < fuel) :
    ∃ q, seq_locate index c n position fuel = some (q, index) ∧ q.toNat < n.toNat ∧
      slotGone (slotWord index q.toNat) = false ∧ liveUpTo index q.toNat = position.toNat := by
  have hfit := h.fits
  have hcsz : cap index < 2 ^ 30 := by have := h.size; unfold cap; omega
  have hn1 : 1 ≤ n.toNat := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0] at hP
    exact absurd hP (Nat.not_lt_zero _)
  unfold seq_locate
  simp only [Option.pure_def, Option.bind_eq_bind]
  by_cases hfront : position < index.getD 1 0 / 2
  · simp only [hfront, decide_true, ↓reduceIte]
    obtain ⟨skip', b', heq1, hb', hinv', hP'⟩ := seq_locate_loop1 index c n h position.toNat hP fuel
      position 0 (by show 0 * 256 < n.toNat; omega) (by show 0 + position.toNat = position.toNat; omega)
      (by show n.toNat - 0 * 256 < fuel; omega)
    have hq0 : (b' * SEQ_BLOCK).toNat = b'.toNat * 256 := by
      rw [UInt32.toNat_mul]
      exact Nat.mod_eq_of_lt (by show b'.toNat * 256 < 2 ^ 32; omega)
    obtain ⟨q', skip'', heq2, hq', hlive, hrank⟩ := seq_locate_loop2 index c n h position.toNat
      (min n.toNat (b'.toNat * 256 + 256)) (by omega) hP' fuel (b' * SEQ_BLOCK) skip'
      (by rw [hq0]; omega) (by rw [hq0]; exact hinv') (by rw [hq0]; omega)
    rw [heq1, Option.bind_some, heq2]
    exact ⟨q', rfl, by omega, hlive, hrank⟩
  · simp only [hfront, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hple : position ≤ index.getD 1 0 := by
      rw [UInt32.le_iff_toNat_le, h.total]; omega
    have hback : (index.getD 1 0 - position).toNat = liveUpTo index n.toNat - position.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ hple, h.total]
    have hb0 : ((n - 1) / SEQ_BLOCK).toNat = (n.toNat - 1) / 256 := by
      rw [UInt32.toNat_div, toNat_pred n hn1]; rfl
    obtain ⟨back', b', heq1, hb', hinv', hback', hlo⟩ := seq_locate_loop3 index c n h position.toNat
      fuel (index.getD 1 0 - position) ((n - 1) / SEQ_BLOCK) (by rw [hb0]; omega)
      (by
        rw [hb0, hback, show min n.toNat ((n.toNat - 1) / 256 * 256 + 256) = n.toNat by omega]
        omega)
      (by rw [hback]; omega) (by rw [hb0]; omega)
    have hb1 : (b' + 1).toNat = b'.toNat + 1 := toNat_succ b' (by omega)
    have hmul : ((b' + 1) * SEQ_BLOCK).toNat = b'.toNat * 256 + 256 := by
      rw [UInt32.toNat_mul, hb1]
      show (b'.toNat + 1) * 256 % 2 ^ 32 = _
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hq0 : (if (b' + 1) * SEQ_BLOCK > n then n - 1 else (b' + 1) * SEQ_BLOCK - 1).toNat =
        min n.toNat (b'.toNat * 256 + 256) - 1 := by
      by_cases hgt : (b' + 1) * SEQ_BLOCK > n
      · rw [if_pos hgt, toNat_pred n hn1]
        have : n.toNat < b'.toNat * 256 + 256 := by
          rw [← hmul]; exact UInt32.lt_iff_toNat_lt.mp hgt
        omega
      · rw [if_neg hgt, toNat_pred _ (by rw [hmul]; omega), hmul]
        have : ¬ n.toNat < b'.toNat * 256 + 256 := by
          rw [← hmul]; exact fun hx => hgt (UInt32.lt_iff_toNat_lt.mpr hx)
        omega
    obtain ⟨q', back'', heq2, hq', hlive, hrank⟩ := seq_locate_loop4 index c n h position.toNat
      (b'.toNat * 256) hlo fuel
      (if (b' + 1) * SEQ_BLOCK > n then n - 1 else (b' + 1) * SEQ_BLOCK - 1) back'
      (by rw [hq0]; omega) (by rw [hq0]; omega)
      (by
        rw [hq0, show min n.toNat (b'.toNat * 256 + 256) - 1 + 1 =
          min n.toNat (b'.toNat * 256 + 256) by omega]
        exact hinv')
      hback' (by rw [hq0]; omega)
    rw [heq1, Option.bind_some]
    simp only [decide_eq_true_eq]
    rw [heq2]
    exact ⟨q', rfl, hq', hlive, hrank⟩

/-! ## `seq_delete` -/

theorem valsOf_append (nodes : Array SeqNode) (a b : List UInt32) :
    valsOf nodes (a ++ b) = valsOf nodes a ++ valsOf nodes b := by
  unfold valsOf
  rw [List.filter_append, List.map_append]

theorem value_map (nodes : Array SeqNode) (id : UInt64) (k : Nat) :
    ((nodes.map (markId id)).getD k default).value = (nodes.getD k default).value := by
  by_cases hk : k < nodes.size
  · rw [getD_map nodes _ k hk]
    unfold markId
    by_cases hc : (nodes.getD k default).id_ = id
    · rw [if_pos hc]; rfl
    · rw [if_neg hc]
  · rw [getD_ge _ k default (by rw [Array.size_map]; omega), getD_ge nodes k default (by omega)]

theorem valsOf_map (nodes : Array SeqNode) (id : UInt64) (ws : List UInt32) :
    valsOf (nodes.map (markId id)) ws = valsOf nodes ws := by
  unfold valsOf
  apply List.map_congr_left
  intro w _
  exact value_map nodes id w.toNat

/-- The values read through a buried index: those read before, without
the element of the buried slot. -/
theorem buried_vals (nodes : Array SeqNode) (index : Array UInt32) (q : Nat) (hq : q < cap index)
    (hlive : slotGone (slotWord index q) = false) :
    ∀ m, m ≤ cap index → valsOf nodes (slotWords (buried index q) m) =
      if q < m then (valsOf nodes (slotWords index m)).eraseIdx (liveUpTo index q)
      else valsOf nodes (slotWords index m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [slotWords_succ, slotWords_succ, valsOf_append, valsOf_append, ih',
      buried_slotWord index q hq m (by omega)]
    by_cases hmq : m = q
    · subst hmq
      rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_pos (Nat.lt_succ_self _),
        valsOf_cons_gone _ _ _ (slotGone_gone _), valsOf_cons_live _ _ _ (by rw [hlive]; decide)]
      show _ ++ [] = (_ ++ [_]).eraseIdx _
      rw [List.append_nil, List.eraseIdx_append_of_length_le (by rw [valsOf_length]; exact Nat.le_refl _),
        valsOf_length, Nat.sub_self]
      show _ = _ ++ []
      rw [List.append_nil]
    · rw [if_neg hmq]
      by_cases hlt : q < m
      · rw [if_pos hlt, if_pos (show q < m + 1 by omega)]
        rw [List.eraseIdx_append_of_lt_length]
        rw [valsOf_length]
        have h1 := liveUpTo_succ_live index q hlive
        have h2 := liveUpTo_le index (q + 1) m (by omega)
        omega
      · rw [if_neg hlt, if_neg (show ¬ q < m + 1 by omega)]

/-- The `Locatable` facts of an index that satisfies `Indexed`. -/
theorem Indexed.locatable {nodes : Array SeqNode} {index : Array UInt32} (h : Indexed nodes index)
    (hi : index.size < 2 ^ 32) (count : UInt32) (hcount : count.toNat = nodes.size) :
    Locatable index (capWord index) count := by
  refine ⟨hi, capWord_toNat index hi h.head, by rw [hcount]; exact h.fits, ?_, ?_⟩
  · intro b hb
    rw [hcount] at hb ⊢
    exact h.blocks b hb
  · rw [hcount, h.visible, liveUpTo_doc nodes index h.toIndexReads]

/-- **`seq_delete` deletes the visible element at `position`**: on a valid
live prefix with an index that satisfies `Indexed`, for a position below
the length of the document, it returns the id of a held node, the live
nodes afterwards are the old ones with that node marked deleted, they are
valid, the index satisfies `Indexed` for them, the document is the old
one with the element at `position` erased, and the index is the old one
with one slot buried. -/
theorem seq_delete_spec (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (vv : Array UInt64) (position : UInt32) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hv : SeqValid (live nodes count) vv) (hx : Indexed (live nodes count) index)
    (hp : position.toNat < (doc (live nodes count)).length) (fuel : Nat)
    (hf : count.toNat + 1 < fuel) :
    ∃ id nodes' index', seq_delete nodes count index position fuel = some (.Ok id, nodes', index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧ Holds (live nodes count) id ∧
      live nodes' count = (live nodes count).map (markId id) ∧
      SeqValid (live nodes' count) vv ∧ Indexed (live nodes' count) index' ∧
      doc (live nodes' count) = (doc (live nodes count)).eraseIdx position.toNat ∧
      ∃ q, q < count.toNat ∧ index' = buried index q := by
  have hL := live_size nodes count hc
  have hs := hv.sorted
  have hidL : ∀ p, p < count.toNat → idAt (live nodes count) p = idAt nodes p := by
    intro p hp
    show ((live nodes count).getD p default).id_ = _
    rw [getD_live _ _ hc p hp]
  have hcount : (index.getD 0 0).toNat = count.toNat := by rw [hx.count, hL]
  have hloc := hx.locatable hi count hL.symm
  have hdoc := liveUpTo_doc _ index hx.toIndexReads
  rw [hL] at hdoc
  obtain ⟨q, hlocate, hq, hgone, hrank⟩ := seq_locate_spec index (capWord index) count position hloc
    (by rw [hdoc]; exact hp) fuel hf
  have hqc : q.toNat < cap index := by have := hx.fits; omega
  obtain ⟨ha, _, hdel⟩ := hx.slot q.toNat (by rw [hL]; exact hq)
  rw [hL] at ha
  have hat : (index.getD (SEQ_HEAD + capWord index - 1 - q).toNat 0 &&& SEQ_SLOT).toNat =
      slotAt (slotWord index q.toNat) := by rw [hloc.word q hq]; rfl
  unfold seq_delete
  rw [seq_index_fits_eq nodes count index hn hi]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
  have hpos : ¬ (position ≥ index.getD 1 0) := by
    show ¬ (index.getD 1 0 ≤ position)
    rw [UInt32.le_iff_toNat_le, hx.visible]; omega
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos, decide_false, seq_capacity_eq,
    Option.bind_some, hlocate, seq_o, Option.pure_def,
    seq_bury_eq index hi (capWord index) q (capWord_toNat index hi hx.head) hqc, hat]
  generalize hae : slotAt (slotWord index q.toNat) = a at ha hdel
  have hlive' : live (nodes.setIfInBounds a (mark (nodes.getD a default))) count =
      (live nodes count).map (markId (idAt nodes a)) := by
    rw [live_set nodes count hc _ ha, ← getD_live nodes count hc _ ha,
      set_mark_eq_map _ hs _ (by rw [hL]; exact ha), hidL _ ha]
  have hind := bury_indexed (live nodes count) index hx hs q.toNat (by rw [hL]; exact hq) hgone
  rw [hae, hidL _ ha] at hind
  have hid : ((nodes.setIfInBounds a (mark (nodes.getD a default))).getD a default).id_ =
      idAt nodes a := by
    rw [getD_set, if_pos ⟨rfl, by omega⟩]; rfl
  refine ⟨idAt nodes a, nodes.setIfInBounds a (mark (nodes.getD a default)), buried index q.toNat,
    ?_, Array.size_setIfInBounds .., buried_size .., ⟨a, by rw [hL]; exact ha, hidL a ha⟩, hlive',
    by rw [hlive']; exact valid_markId _ vv hv _, by rw [hlive']; exact hind, ?_,
    ⟨q.toNat, hq, rfl⟩⟩
  · show some (Result_u64_Error.Ok
        ((nodes.setIfInBounds a (mark (nodes.getD a default))).getD a default).id_, _, _) = _
    rw [hid]
    rfl
  · rw [hlive', ← valsOf_slotWords _ _ hind.toIndexReads, Array.size_map, hL, valsOf_map,
      buried_vals _ index q.toNat hqc hgone count.toNat (by have := hx.fits; omega), if_pos hq,
      hrank, ← hL, valsOf_slotWords _ _ hx.toIndexReads]

/-- **`seq_delete` refuses a position at or past the end** with `Invalid`
and changes nothing. -/
theorem seq_delete_invalid (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (position : UInt32) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hx : IndexReads (live nodes count) index)
    (hp : (doc (live nodes count)).length ≤ position.toNat) (fuel : Nat) :
    seq_delete nodes count index position fuel = some (.Err .Invalid, nodes, index) := by
  have hcount : (index.getD 0 0).toNat = count.toNat := by rw [hx.count, live_size nodes count hc]
  unfold seq_delete
  rw [seq_index_fits_eq nodes count index hn hi]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
  have hpos : position ≥ index.getD 1 0 := by
    show index.getD 1 0 ≤ position
    rw [UInt32.le_iff_toNat_le, hx.visible]; exact hp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos, decide_true, Option.bind_some]

/-- **The id `seq_delete` returns is the delta of the delete**: applied
with `seq_apply_delete` at a replica that holds the same live nodes, it
leaves the live nodes `seq_delete` left, hence the same document. -/
theorem seq_delete_delta (nodes nodes₂ : Array SeqNode) (count : UInt32) (index index₂ : Array UInt32)
    (vv : Array UInt64) (position : UInt32) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index) (hn₂ : nodes₂.size < 2 ^ 32)
    (hi₂ : index₂.size < 2 ^ 32) (hc₂ : count.toNat ≤ nodes₂.size) (hcap₂ : nodes₂.size ≤ cap index₂)
    (hsame : live nodes count = live nodes₂ count) (hv : SeqValid (live nodes count) vv)
    (hx : Indexed (live nodes count) index) (hx₂ : Indexed (live nodes₂ count) index₂)
    (hp : position.toNat < (doc (live nodes count)).length) (fuel : Nat)
    (hf : count.toNat + 1 < fuel) :
    ∃ id n x n' x', seq_delete nodes count index position fuel = some (.Ok id, n, x) ∧
      seq_apply_delete nodes₂ count index₂ id fuel = some (.Ok true, n', x') ∧
      live n count = live n' count ∧ Indexed (live n count) x ∧ Indexed (live n' count) x' := by
  obtain ⟨id, n, x, h1, _, _, hheld, hl1, _, hx1, hd1, _⟩ :=
    seq_delete_spec nodes count index vv position hn hi hc hcap hv hx hp fuel hf
  obtain ⟨r, n', x', h2, _, _, hl2, hx2', _, hres⟩ :=
    seq_apply_delete_spec nodes₂ count index₂ id hn₂ hi₂ hc₂ hcap₂ (by rw [← hsame]; exact hv.sorted)
      hx₂ fuel (by omega)
  obtain ⟨a, ha, hida, hwas, hnot⟩ := hres (by rw [← hsame]; exact hheld)
  have hvis : isDeleted (nodes₂.getD a default) = false := by
    -- the document lost an element, so the node was visible
    apply Classical.byContradiction
    intro hx'
    have hdel : isDeleted (nodes₂.getD a default) = true := by
      cases h : isDeleted (nodes₂.getD a default)
      · exact absurd h hx'
      · rfl
    have hunch : (live nodes count).map (markId id) = live nodes count := by
      rw [hsame]
      apply map_markId_same
      intro p hp' hpid
      rw [live_size _ _ hc₂] at hp'
      have hpa : p = a := by
        apply (show IdSorted (live nodes₂ count) by rw [← hsame]; exact hv.sorted).inj p a
          (by rw [live_size _ _ hc₂]; exact hp') (by rw [live_size _ _ hc₂]; exact ha)
        rw [hpid]
        show _ = ((live nodes₂ count).getD a default).id_
        rw [getD_live _ _ hc₂ a ha]; exact hida.symm
      rw [getD_live _ _ hc₂ p hp', hpa]; exact hdel
    rw [hl1, hunch] at hd1
    have := congrArg List.length hd1
    rw [List.length_eraseIdx, if_pos hp] at this
    omega
  obtain ⟨hr, _, _⟩ := hnot hvis
  rw [hr] at h2
  exact ⟨id, n, x, n', x', h1, h2, by rw [hl1, hl2, hsame], hx1, hx2'⟩

/-- **A stale index makes `seq_delete` return a delta for an element the
document does not have** (kernel-checked; the state of
`seq_read_stale_index`). The one node is already deleted and the document
is empty; with the index built before the deletion arrived, `seq_delete`
at position 0 answers `Ok` with that node's id. -/
theorem seq_delete_stale_index :
    doc #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] = [] ∧
    (seq_delete #[{ id_ := 1, parent := 0, right := 0, value := 7, flags := 3 }] 1
        #[1, 1, 0, 1, 0, 1] 0 8).map (·.1) = some (.Ok 1) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-! ## `seq_merge` needs states that agree -/

/-- **`seq_merge` of two valid states need not be valid** (kernel-checked).
Both states pass `seq_valid` and hold a node with id 5, as a right child of
the root in one and as a left child of node 1 in the other. The merge joins
the two records field by field into a right child whose right origin is
its parent, which `seq_valid` refuses. No correct replica produces two
records under one id; a theorem that `seq_merge` keeps `SeqValid` needs
the hypothesis that records of one id agree in everything but the deleted
bit. -/
theorem seq_merge_disagree :
    seq_valid #[{ id_ := 1, parent := 0, right := 0, value := 1, flags := 1 },
        { id_ := 5, parent := 0, right := 0, value := 9, flags := 1 }] #[5] 40 = some true ∧
    seq_valid #[{ id_ := 1, parent := 0, right := 0, value := 1, flags := 1 },
        { id_ := 5, parent := 1, right := 1, value := 9, flags := 0 }] #[5] 40 = some true ∧
    (seq_merge #[default, default] #[0] #[]
        #[{ id_ := 1, parent := 0, right := 0, value := 1, flags := 1 },
          { id_ := 5, parent := 0, right := 0, value := 9, flags := 1 }] #[5]
        #[{ id_ := 1, parent := 0, right := 0, value := 1, flags := 1 },
          { id_ := 5, parent := 1, right := 1, value := 9, flags := 0 }] #[5] 40) =
      some (.Ok 2, #[{ id_ := 1, parent := 0, right := 0, value := 1, flags := 1 },
        { id_ := 5, parent := 1, right := 1, value := 9, flags := 1 }], #[5], #[]) ∧
    seq_valid #[{ id_ := 1, parent := 0, right := 0, value := 1, flags := 1 },
        { id_ := 5, parent := 1, right := 1, value := 9, flags := 1 }] #[5] 40 = some false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Oak.Stdlib.Crdt.SeqRefinement
