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
  word 1 is the length of the document. The rest of the index (the two
  depth columns and the block counts, which only the mutators read) is not
  stated here yet.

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

**Not proved:** that `seq_index` establishes `IndexReads`, or that
`seq_insert`, `seq_delete`, `seq_apply_insert` and `seq_apply_delete` keep
it; anything about those four and `seq_merge` beyond
`seq_merge_failure_frame` (`CrdtLaws.lean`); any property of the order
itself (the strong list specification, non-interleaving).
-/

set_option autoImplicit false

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
length. `seq_index` is meant to establish this and the mutators to keep it;
neither is proved here. -/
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

/-- Under `IndexReads` the slot words denote the document. -/
theorem valsOf_slotWords (nodes : Array SeqNode) (index : Array UInt32) (h : IndexReads nodes index) :
    valsOf nodes (slotWords index nodes.size) = doc nodes := by
  have hord : order nodes =
      (slotWords index nodes.size).map (fun w => nodes.getD (slotAt w) default) := by
    apply List.ext_getElem?
    intro q
    by_cases hq : q < nodes.size
    · rw [(h.slot q hq).2.1]
      simp [slotWords, hq]
    · rw [List.getElem?_eq_none (by rw [h.rooted]; omega),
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
    simp only [Function.comp, (h.slot q hq).2.2]
  rw [hfilter]
  apply List.map_congr_left
  intro w hw
  rw [List.mem_filter] at hw
  simp only [Function.comp]
  rw [slot_live w (by simpa using hw.2)]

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
(for instance by a `seq_merge` with a replica that deleted the node, which
changes no count). `seq_len` answers 1 and `seq_read` writes the deleted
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

end Oak.Stdlib.Crdt.SeqRefinement
