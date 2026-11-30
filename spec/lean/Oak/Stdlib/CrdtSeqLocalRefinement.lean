import Oak.Stdlib.CrdtSeqApplyRefinement

/-!
# Oak.Stdlib.CrdtSeqLocalRefinement — `seq_insert` of `stdlib/crdt_seq.oak`

Universal theorems over the extracted local insert, on a valid live
prefix (`SeqValid`) whose index satisfies `Indexed` and `Depths`.

* `local_place_right`, `local_place_left`: the two cases of the Fugue
  rule in the model. A new right child of the node in slot `k - 1` (of
  the root for `k = 0`) that has no right child, and a new left child of
  the node in slot `k` that has no left child, both go to slot `k`
  (`leafPlace`); "has no right child" and "has no left child" are the
  column tests the code makes.
* **`seq_insert_spec`**: with room in the storage, an actor of the vector
  whose sequence is not exhausted and a position at most the length of
  the document, the result is `Ok(node)` with the next dot of the actor as
  id; the node is well formed, not held, with its parent and right origin
  held; the live nodes are the old ones with the node at its sorted
  position; the actor's vector word grows by one; the state is valid; the
  index satisfies both invariants; and the document is the old one with
  the value at the position.
* **`seq_insert_delta`**: the returned node, applied with
  `seq_apply_insert` at a replica with the same live nodes, answers
  `Ok(count + 1)` and leaves the same live nodes.

* **`seq_insert_refused`**: the five refusals, in the order the code
  tests them (`ShapeMismatch`, `ActorOutOfRange`, `Overflow`, `Invalid`,
  `Full`); each leaves the nodes, the vector and the index as they were.
  They need no invariant. With `seq_insert_spec` these are all the cases
  on a state that satisfies the invariants.

**Not proved:** any property of the order itself. `seq_index` is
`CrdtSeqIndexRefinement.lean` and `seq_merge` is
`CrdtSeqMergeRefinement.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## The slot of a local insert, in the model -/

/-- The depth columns of a slot are those of its entry, and no entry is
deeper than the node count. -/
theorem cols_entry (N : Array SeqNode) (index : Array UInt32) (hd : Depths N index) (q : Nat)
    (hq : q < N.size) :
    ∃ e, (orderC (children N) N.size)[q]? = some e ∧ (rWord index q).toNat = e.2.1 ∧
      (lWord index q).toNat = e.2.2 ∧ e.2.1 ≤ N.size ∧ e.2.2 ≤ N.size := by
  obtain ⟨e, he, e1, e2⟩ := hd.cols q hq
  have := orderC_depth _ _ e (List.mem_of_getElem? he)
  exact ⟨e, he, e1, e2, by omega, by omega⟩

/-- Two slots name nodes with different ids. -/
theorem slot_ids_ne (N : Array SeqNode) (index : Array UInt32) (hx : Indexed N index)
    (hs : IdSorted N) (q1 q2 : Nat) (h1 : q1 < N.size) (h2 : q2 < N.size) (hne : q1 ≠ q2) :
    idAt N (slotAt (slotWord index q1)) ≠ idAt N (slotAt (slotWord index q2)) := by
  intro h
  have ha := hs.inj _ _ (hx.slot q1 h1).1 (hx.slot q2 h2).1 h
  obtain ⟨q0, _, _, huniq⟩ := hx.once _ (hx.slot q2 h2).1
  exact hne ((huniq q1 h1 ha).trans (huniq q2 h2 rfl).symm)

/-- **A new right child of the node in slot `k - 1`** (of the root when
`k` is 0), when that node has no right child — slot `k` is past the end
or has a right-child depth at most the node's depth — goes to slot `k`. -/
theorem local_place_right (N : Array SeqNode) (vv : Array UInt64) (index : Array UInt32)
    (hv : SeqValid N vv) (hx : Indexed N index) (hd : Depths N index) (x : SeqNode) (k : Nat)
    (hk : k ≤ N.size) (hside : isRight x = true) (dL lL : Nat)
    (hpar : if k = 0 then x.parent = 0 ∧ dL = 0 ∧ lL = 0
      else x.parent = idAt N (slotAt (slotWord index (k - 1))) ∧
        dL = max (rWord index (k - 1)).toNat (lWord index (k - 1)).toNat ∧
        lL = (lWord index (k - 1)).toNat)
    (hnext : k = N.size ∨ (rWord index k).toNat ≤ dL) :
    leafPlace x (orderC (children N) N.size) = (k, dL + 1, lL) := by
  have hOlen := orderC_length N index hx.toIndexReads
  have hscan : ∀ d, d = dL → scan true d x.id_ ((orderC (children N) N.size).drop k) 0 0 false = 0 := by
    intro d hdd
    by_cases hkn : k = N.size
    · rw [List.drop_of_length_le (by omega)]; rfl
    · obtain ⟨e, he, e1, _, _, _⟩ := cols_entry N index hd k (by omega)
      have hlt : k < (orderC (children N) N.size).length := by omega
      rw [List.drop_eq_getElem_cons hlt, scan_cons, if_pos]
      have hee := List.getElem?_eq_getElem hlt
      rw [he] at hee
      rw [← Option.some.inj hee]
      show e.2.1 ≤ d
      have := hnext.resolve_left hkn
      omega
  by_cases hk0 : k = 0
  · rw [if_pos hk0] at hpar
    obtain ⟨hp0, hd0, hl0⟩ := hpar
    unfold leafPlace
    have := hscan 0 hd0.symm
    rw [hk0, List.drop_zero] at this
    rw [if_pos hp0, this, hk0, hd0, hl0]
  · rw [if_neg hk0] at hpar
    obtain ⟨hpp, hdd, hll⟩ := hpar
    have hp0 : ¬ x.parent = 0 := by
      rw [hpp]; exact nodeOk_id_ne _ (hv.node _ (hx.slot (k - 1) (by omega)).1)
    obtain ⟨e, he, hps, hpe⟩ := parent_slot_eq N index hx hv.sorted x (k - 1) (by omega) hpp.symm
    obtain ⟨e', he', e1, e2, _, _⟩ := cols_entry N index hd (k - 1) (by omega)
    rw [he] at he'
    cases he'
    unfold leafPlace
    rw [if_neg hp0, if_pos hside, hps, hpe, show k - 1 + 1 = k by omega,
      hscan (max e.2.1 e.2.2) (by rw [hdd, e1, e2]), hdd, hll, e1, e2]
    rfl

/-- **A new left child of the node in slot `k`**, when that node has no
left child — `k` is 0 or the slot before it is less deep than the node's
right-child depth — goes to slot `k`. -/
theorem local_place_left (N : Array SeqNode) (vv : Array UInt64) (index : Array UInt32)
    (hv : SeqValid N vv) (hx : Indexed N index) (hd : Depths N index) (x : SeqNode) (k : Nat)
    (hk : k < N.size) (hside : isRight x = false)
    (hpar : x.parent = idAt N (slotAt (slotWord index k)))
    (hprev : k = 0 ∨
      max (rWord index (k - 1)).toNat (lWord index (k - 1)).toNat < (rWord index k).toNat) :
    leafPlace x (orderC (children N) N.size) =
      (k, (rWord index k).toNat, max (rWord index k).toNat (lWord index k).toNat + 1) := by
  have hOlen := orderC_length N index hx.toIndexReads
  have hp0 : ¬ x.parent = 0 := by
    rw [hpar]; exact nodeOk_id_ne _ (hv.node _ (hx.slot k hk).1)
  obtain ⟨e, he, hps, hpe⟩ := parent_slot_eq N index hx hv.sorted x k hk hpar.symm
  obtain ⟨e', he', e1, e2, _, _⟩ := cols_entry N index hd k hk
  rw [he] at he'
  cases he'
  have hscan : scan false (max e.2.1 e.2.2) x.id_ ((orderC (children N) N.size).take k).reverse 0 0
      false = 0 := by
    by_cases hk0 : k = 0
    · rw [hk0, List.take_zero]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨e0, he0, f1, f2, _, _⟩ := cols_entry N index hd m (by omega)
      have hp := hprev.resolve_left hk0
      rw [Nat.add_sub_cancel] at hp
      rw [List.take_add_one, he0, List.reverse_append]
      show scan false _ x.id_ (e0 :: _) 0 0 false = 0
      rw [scan_cons, if_pos]
      show e0.2.2 ≤ _
      omega
  unfold leafPlace
  rw [if_neg hp0, if_neg (by rw [hside]; decide), hps, hpe, hscan, e1, e2]
  rfl

/-! ## The id of a local insert -/

/-- The next dot of an actor: its fields, and that the sequence number
grew. -/
theorem pack_next (actor : UInt32) (s : UInt64) (ha : actor.toNat < 65536) (hs : s < DOT_SEQ_MAX) :
    dotActor ((actor.toUInt64 <<< (48 : UInt64)) ||| ((s + 1) &&& DOT_SEQ_MAX)) = actor ∧
      dotSeq ((actor.toUInt64 <<< (48 : UInt64)) ||| ((s + 1) &&& DOT_SEQ_MAX)) = s + 1 ∧
      s < s + 1 ∧ s + 1 ≤ DOT_SEQ_MAX := by
  have h1 : (s + 1) &&& DOT_SEQ_MAX = s + 1 := by
    unfold DOT_SEQ_MAX at *
    bv_decide (config := { timeout := 120 })
  have h2 : s + 1 ≤ DOT_SEQ_MAX := by
    unfold DOT_SEQ_MAX at *
    bv_decide (config := { timeout := 120 })
  have h3 : s < s + 1 := by
    unfold DOT_SEQ_MAX at hs
    bv_decide (config := { timeout := 120 })
  have ha' : actor < DOT_ACTOR_LIMIT := by rw [UInt32.lt_iff_toNat_lt]; exact ha
  rw [h1]
  exact ⟨(dot_pack_fields actor (s + 1) ha' h2).1, (dot_pack_fields actor (s + 1) ha' h2).2, h3, h2⟩

/-- Dots of one actor order by sequence number. -/
theorem dot_lt (a b : UInt64) (h1 : dotActor a = dotActor b) (h2 : dotSeq a < dotSeq b) : a < b := by
  unfold dotActor dotSeq DOT_SEQ_MAX at *
  bv_decide (config := { timeout := 120 })

/-- A held id, or 0, is not the next dot of an actor, and is below it or
of another actor. -/
theorem earlier_of (N : Array SeqNode) (vv : Array UInt64) (hv : SeqValid N vv) (id : UInt64)
    (hS : dotSeq id = vv.getD (dotActor id).toNat 0 + 1)
    (hss : vv.getD (dotActor id).toNat 0 < vv.getD (dotActor id).toNat 0 + 1) (w : UInt64)
    (hw : w = 0 ∨ Holds N w) : w ≠ id ∧ (w < id ∨ dotActor w ≠ dotActor id) := by
  have hid0 : id ≠ 0 := by
    intro h0
    subst h0
    rw [dotSeq_zero] at hS
    rw [← hS] at hss
    exact absurd hss (by
      rw [UInt64.lt_iff_toNat_lt]
      show ¬ _ < 0
      omega)
  rcases hw with h0 | ⟨j, hj, hjw⟩
  · refine ⟨by rw [h0]; exact fun h => hid0 h.symm, Or.inl ?_⟩
    rw [h0, UInt64.lt_iff_toNat_lt]
    have : id.toNat ≠ 0 := fun h => hid0 (UInt64.toNat.inj h)
    show 0 < id.toNat
    omega
  · obtain ⟨_, o2⟩ := hv.observed j hj
    rw [hjw] at o2
    by_cases hact : dotActor w = dotActor id
    · have hlt : w < id := by
        apply dot_lt w id hact
        rw [hS, ← hact]
        exact UInt64.lt_of_le_of_lt o2 (by rw [hact]; exact hss)
      exact ⟨fun h => by rw [h] at hlt; exact UInt64.lt_irrefl _ hlt, Or.inl hlt⟩
    · exact ⟨fun h => hact (by rw [h]), Or.inr hact⟩

/-! ## `seq_insert` -/

theorem isRight_mk_right (i p r v : UInt64) :
    isRight { id_ := i, parent := p, right := r, value := v, flags := SEQ_RIGHT } = true := by
  show ((SEQ_RIGHT &&& SEQ_RIGHT) != 0) = true
  decide

theorem isRight_mk_left (i p r v : UInt64) :
    isRight { id_ := i, parent := p, right := r, value := v, flags := 0 } = false := by
  show (((0 : UInt64) &&& SEQ_RIGHT) != 0) = false
  decide

theorem isDeleted_mk_right (i p r v : UInt64) :
    isDeleted { id_ := i, parent := p, right := r, value := v, flags := SEQ_RIGHT } = false := by
  show ((SEQ_RIGHT &&& SEQ_DELETED) != 0) = false
  decide

theorem isDeleted_mk_left (i p r v : UInt64) :
    isDeleted { id_ := i, parent := p, right := r, value := v, flags := 0 } = false := by
  show (((0 : UInt64) &&& SEQ_DELETED) != 0) = false
  decide

/-- The common end of the local insert: `seq_place` of a well-formed new
node at the slot and with the columns of `leafPlace`. -/
theorem seq_insert_finish (nodes : Array SeqNode) (count : UInt32) (vv : Array UInt64)
    (index : Array UInt32) (actor position : UInt32) (node : SeqNode) (k r l : UInt32)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat < nodes.size) (hcap : nodes.size ≤ cap index)
    (hv : SeqValid (live nodes count) vv) (hx : Indexed (live nodes count) index)
    (hd : Depths (live nodes count) index) (hok : NodeOk node)
    (hfresh : ¬ Holds (live nodes count) node.id_)
    (hpar : node.parent = 0 ∨ Holds (live nodes count) node.parent)
    (hright : node.right = 0 ∨ Holds (live nodes count) node.right)
    (hA : dotActor node.id_ = actor) (hact : actor.toNat < vv.size)
    (hS : dotSeq node.id_ = vv.getD actor.toNat 0 + 1)
    (hroom : vv.getD actor.toNat 0 < DOT_SEQ_MAX) (hlive : isDeleted node = false)
    (hk : k.toNat = (leafPlace node (orderC (children (live nodes count)) (live nodes count).size)).1)
    (hr : r.toNat = (leafPlace node (orderC (children (live nodes count)) (live nodes count).size)).2.1)
    (hl : l.toNat = (leafPlace node (orderC (children (live nodes count)) (live nodes count).size)).2.2)
    (hkle : k.toNat ≤ count.toNat) (hrank : liveUpTo index k.toNat = position.toNat) (fuel : Nat)
    (hf : count.toNat + 2 < fuel) :
    ∃ nodes' index', seq_place nodes count index (capWord index) k node r l fuel =
        some ((), nodes', index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧
      InsertedAt (live nodes count) (live nodes' (count + 1)) node ∧
      SeqValid (live nodes' (count + 1))
        (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) ∧
      Indexed (live nodes' (count + 1)) index' ∧ Depths (live nodes' (count + 1)) index' ∧
      doc (live nodes' (count + 1)) = (doc (live nodes count)).take position.toNat ++
        node.value :: (doc (live nodes count)).drop position.toNat := by
  have hL := live_size nodes count (by omega)
  have hcsz : cap index < 2 ^ 30 := by unfold cap; omega
  obtain ⟨_, _, hss, hmax⟩ := pack_next actor (vv.getD actor.toNat 0)
    (by have := hv.actors; omega) hroom
  obtain ⟨nodes', index', a, hplace, hsz, hisz, hPl⟩ := seq_place_placed nodes count index k node r l hn hi
    hc hcap hv.sorted hfresh hx hkle fuel hf
  obtain ⟨hx', hd', hord, _⟩ := placed_indexed _ _ vv index index' node k.toNat a r l hv hx hd hPl hok
    hfresh hpar (by rw [hL]; omega) hk hr hl
  have hv' := valid_insert _ _ vv (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) index
    index' node k.toNat a r l hv hPl hok hpar hright (by rw [hL]; omega) (Array.size_setIfInBounds ..)
    (by
      intro q hq
      rw [getD_set]
      by_cases h : actor.toNat = q ∧ actor.toNat < vv.size
      · rw [if_pos h, ← h.1]; exact UInt64.le_of_lt hss
      · rw [if_neg h]; exact UInt64.le_refl _)
    (by
      intro q hq
      rw [getD_set]
      by_cases h : actor.toNat = q ∧ actor.toNat < vv.size
      · rw [if_pos h]; exact hmax
      · rw [if_neg h]; exact hv.seqs q hq)
    (by rw [hA]; exact hact)
    (by rw [hA, getD_set, if_pos ⟨rfl, hact⟩, hS]; exact UInt64.le_refl _)
  refine ⟨nodes', index', hplace, hsz, hisz, ⟨a, hPl.ale, hPl.below, hPl.above, hPl.toList⟩, hv', hx',
    hd', ?_⟩
  rw [doc_insert _ _ node k.toNat hord,
    ← liveUpTo_countP _ index hx.toIndexReads k.toNat (by rw [hL]; exact hkle), hrank, hlive]
  simp

/-- **`seq_insert` inserts `value` at `position`.** On a valid live prefix
whose index satisfies `Indexed` and `Depths`, with room in the storage,
for an actor of the vector whose sequence is not exhausted and a position
at most the length of the document: the result is `Ok(node)` with the
next dot of the actor as id; the node is well formed, not held, and its
parent and right origin are held; the live nodes are the old ones with
the node at its sorted position; the actor's vector word grows by one;
the state is valid, the index satisfies both invariants, and the document
is the old one with `value` at `position`. -/
theorem seq_insert_spec (nodes : Array SeqNode) (count : UInt32) (vv : Array UInt64)
    (index : Array UInt32) (actor position : UInt32) (value : UInt64) (hn : nodes.size < 2 ^ 32)
    (hi : index.size < 2 ^ 32) (hvs : vv.size < 2 ^ 32) (hc : count.toNat < nodes.size)
    (hcap : nodes.size ≤ cap index) (hv : SeqValid (live nodes count) vv)
    (hx : Indexed (live nodes count) index) (hd : Depths (live nodes count) index)
    (hact : actor.toNat < vv.size) (hroom : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hpos : position.toNat ≤ (doc (live nodes count)).length) (fuel : Nat)
    (hf : count.toNat + 2 < fuel) :
    ∃ node nodes' index', seq_insert nodes count vv index actor position value fuel =
        some (.Ok node, nodes', vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧
      dotActor node.id_ = actor ∧ dotSeq node.id_ = vv.getD actor.toNat 0 + 1 ∧
      node.value = value ∧ isDeleted node = false ∧ NodeOk node ∧
      ¬ Holds (live nodes count) node.id_ ∧
      (node.parent = 0 ∨ Holds (live nodes count) node.parent) ∧
      (node.right = 0 ∨ Holds (live nodes count) node.right) ∧
      InsertedAt (live nodes count) (live nodes' (count + 1)) node ∧
      SeqValid (live nodes' (count + 1))
        (vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1)) ∧
      Indexed (live nodes' (count + 1)) index' ∧ Depths (live nodes' (count + 1)) index' ∧
      doc (live nodes' (count + 1)) = (doc (live nodes count)).take position.toNat ++
        value :: (doc (live nodes count)).drop position.toNat := by
  have hc' : count.toNat ≤ nodes.size := by omega
  have hL := live_size nodes count hc'
  have hcount : (index.getD 0 0).toNat = count.toNat := by rw [hx.count, hL]
  have hcsz : cap index < 2 ^ 30 := by unfold cap; omega
  have hcw := capWord_toNat index hi hx.head
  have ha16 : actor.toNat < 65536 := by have := hv.actors; omega
  have hidL : ∀ p, p < count.toNat → idAt (live nodes count) p = (nodes.getD p default).id_ := by
    intro p hp
    show ((live nodes count).getD p default).id_ = _
    rw [getD_live _ _ hc' p hp]
  have hslot : ∀ q, q < count.toNat → slotAt (slotWord index q) < count.toNat := by
    intro q hq
    have := (hx.slot q (by rw [hL]; exact hq)).1
    rwa [hL] at this
  have hheldslot : ∀ q, q < count.toNat →
      Holds (live nodes count) (idAt (live nodes count) (slotAt (slotWord index q))) :=
    fun q hq => ⟨_, by rw [hL]; exact hslot q hq, rfl⟩
  -- the slot
  obtain ⟨k, hK, hkle, hrank⟩ : ∃ k : UInt32, (if (position == 0) = true then some ((0 : UInt32), index)
      else (seq_locate index (capWord index) count (position - 1) fuel).bind fun __x =>
        some (__x.fst + 1, __x.snd)) = some (k, index) ∧ k.toNat ≤ count.toNat ∧
      liveUpTo index k.toNat = position.toNat := by
    by_cases hp0 : position = 0
    · exact ⟨0, by rw [if_pos (by rw [hp0]; rfl)], Nat.zero_le _, by rw [hp0]; rfl⟩
    · have hp1 : 1 ≤ position.toNat := Nat.pos_of_ne_zero (fun h => hp0 (UInt32.toNat.inj h))
      have hpp := toNat_pred position hp1
      have hdoc := liveUpTo_doc _ index hx.toIndexReads
      rw [hL] at hdoc
      obtain ⟨q, hloc, hq, hgone, hrk⟩ := seq_locate_spec index (capWord index) count (position - 1)
        (hx.locatable hi count hL.symm) (by rw [hpp, hdoc]; omega) fuel (by omega)
      have hq1 := toNat_succ q (by omega)
      exact ⟨q + 1, by rw [if_neg (by rw [beq_iff_eq]; exact hp0), hloc]; rfl, by omega, by
        rw [hq1, liveUpTo_succ_live index _ hgone, hrk, hpp]; omega⟩
  -- what the code reads of the slot before and of slot `k`
  obtain ⟨LT, hLT⟩ : ∃ LT : UInt64 × UInt32 × UInt32, LT = (if (k != 0) = true then
      ((nodes.getD (index.getD (SEQ_HEAD + capWord index - 1 - (k - 1)).toNat 0 &&& SEQ_SLOT).toNat
          default).id_,
        if decide (index.getD (SEQ_HEAD + capWord index + capWord index - 1 - (k - 1)).toNat 0 <
            index.getD (SEQ_HEAD + capWord index + capWord index + capWord index - 1 - (k - 1)).toNat 0) =
            true then
          index.getD (SEQ_HEAD + capWord index + capWord index + capWord index - 1 - (k - 1)).toNat 0
        else index.getD (SEQ_HEAD + capWord index + capWord index - 1 - (k - 1)).toNat 0,
        index.getD (SEQ_HEAD + capWord index + capWord index + capWord index - 1 - (k - 1)).toNat 0)
      else (0, 0, 0)) := ⟨_, rfl⟩
  obtain ⟨NI, hNI⟩ : ∃ NI : UInt64, NI = (if decide (k < count) = true then
      (nodes.getD (index.getD (SEQ_HEAD + capWord index - 1 - k).toNat 0 &&& SEQ_SLOT).toNat default).id_
      else 0) := ⟨_, rfl⟩
  obtain ⟨NR, hNR⟩ : ∃ NR : UInt32, NR = (if decide (k < count) = true then
      index.getD (SEQ_HEAD + capWord index + capWord index - 1 - k).toNat 0 else 0) := ⟨_, rfl⟩
  obtain ⟨NL, hNL⟩ : ∃ NL : UInt32, NL = (if decide (k < count) = true then
      index.getD (SEQ_HEAD + capWord index + capWord index + capWord index - 1 - k).toNat 0 else 0) :=
    ⟨_, rfl⟩
  have hLT0 : k.toNat = 0 → LT = (0, 0, 0) := by
    intro h
    have hk0 : k = 0 := UInt32.toNat.inj h
    rw [hLT, hk0, if_neg (by decide)]
  have hLT1 : k.toNat ≠ 0 →
      LT.1 = idAt (live nodes count) (slotAt (slotWord index (k.toNat - 1))) ∧
      LT.2.1.toNat = max (rWord index (k.toNat - 1)).toNat (lWord index (k.toNat - 1)).toNat ∧
      LT.2.2 = lWord index (k.toNat - 1) := by
    intro h
    have hk1 : (k - 1).toNat = k.toNat - 1 := toNat_pred k (by omega)
    have hkb : (k != 0) = true := by
      rw [bne_iff_ne]; intro h0; rw [h0] at h; exact h rfl
    have hao : index.getD (SEQ_HEAD + capWord index - 1 - (k - 1)).toNat 0 =
        slotWord index (k.toNat - 1) := by
      rw [seqo_toNat (capWord index) (k - 1) (by omega) (by omega), hcw, hk1]; rfl
    have har : index.getD (SEQ_HEAD + capWord index + capWord index - 1 - (k - 1)).toNat 0 =
        rWord index (k.toNat - 1) := by
      rw [seqr_toNat (capWord index) (k - 1) (by omega) (by omega), hcw, hk1]; rfl
    have hal : index.getD (SEQ_HEAD + capWord index + capWord index + capWord index - 1 - (k - 1)).toNat 0 =
        lWord index (k.toNat - 1) := by
      rw [seql_toNat (capWord index) (k - 1) (by omega) (by omega), hcw, hk1]; rfl
    rw [hLT, if_pos hkb, hao, har, hal]
    refine ⟨?_, max32_toNat _ _, rfl⟩
    rw [hidL _ (hslot _ (by omega))]
    rfl
  have hN1 : k.toNat < count.toNat →
      NI = idAt (live nodes count) (slotAt (slotWord index k.toNat)) ∧ NR = rWord index k.toNat ∧
      NL = lWord index k.toNat := by
    intro h
    have hkb : decide (k < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr h)
    have hbo : index.getD (SEQ_HEAD + capWord index - 1 - k).toNat 0 = slotWord index k.toNat := by
      rw [seqo_toNat (capWord index) k (by omega) (by omega), hcw]; rfl
    have hbr : index.getD (SEQ_HEAD + capWord index + capWord index - 1 - k).toNat 0 =
        rWord index k.toNat := by
      rw [seqr_toNat (capWord index) k (by omega) (by omega), hcw]; rfl
    have hbl : index.getD (SEQ_HEAD + capWord index + capWord index + capWord index - 1 - k).toNat 0 =
        lWord index k.toNat := by
      rw [seql_toNat (capWord index) k (by omega) (by omega), hcw]; rfl
    rw [hNI, hNR, hNL, if_pos hkb, if_pos hkb, if_pos hkb, hbo, hbr, hbl]
    refine ⟨?_, rfl, rfl⟩
    rw [hidL _ (hslot _ h)]
    rfl
  have hN0 : ¬ k.toNat < count.toNat → NI = 0 ∧ NR = 0 ∧ NL = 0 := by
    intro h
    have hkb : decide (k < count) = false :=
      decide_eq_false (fun h' => h (UInt32.lt_iff_toNat_lt.mp h'))
    rw [hNI, hNR, hNL, hkb]
    exact ⟨rfl, rfl, rfl⟩
  -- the id
  obtain ⟨hidA, hidS, hss, _⟩ := pack_next actor (vv.getD actor.toNat 0) ha16 hroom
  generalize hID : (actor.toUInt64 <<< (48 : UInt64)) ||| ((vv.getD actor.toNat 0 + 1) &&& DOT_SEQ_MAX) =
    ID at hidA hidS
  have hearly := earlier_of (live nodes count) vv hv ID (by rw [hidS, hidA]) (by rw [hidA]; exact hss)
  have hfresh : ¬ Holds (live nodes count) ID := fun h => (hearly ID (Or.inr h)).1 rfl
  have hLTheld : LT.1 = 0 ∨ Holds (live nodes count) LT.1 := by
    by_cases h : k.toNat = 0
    · rw [hLT0 h]; exact Or.inl rfl
    · rw [(hLT1 h).1]; exact Or.inr (hheldslot _ (by omega))
  have hNIheld : NI = 0 ∨ Holds (live nodes count) NI := by
    by_cases h : k.toNat < count.toNat
    · rw [(hN1 h).1]; exact Or.inr (hheldslot _ h)
    · rw [(hN0 h).1]; exact Or.inl rfl
  have hcolle : ∀ q, q < count.toNat →
      (rWord index q).toNat ≤ count.toNat ∧ (lWord index q).toNat ≤ count.toNat := by
    intro q hq
    obtain ⟨e, _, e1, e2, b1, b2⟩ := cols_entry _ index hd q (by rw [hL]; exact hq)
    rw [hL] at b1 b2
    omega
  have hAb : (decide (actor ≥ vv.size.toUInt32) || decide (actor ≥ DOT_ACTOR_LIMIT)) = false := by
    have h1 : decide (actor ≥ vv.size.toUInt32) = false := by
      apply decide_eq_false
      show ¬ (vv.size.toUInt32 ≤ actor)
      rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hvs]; omega
    have h2 : decide (actor ≥ DOT_ACTOR_LIMIT) = false := by
      apply decide_eq_false
      show ¬ (DOT_ACTOR_LIMIT ≤ actor)
      rw [UInt32.le_iff_toNat_le]
      show ¬ 65536 ≤ actor.toNat
      omega
    rw [h1, h2]; rfl
  have hOb : decide (vv.getD actor.toNat 0 ≥ DOT_SEQ_MAX) = false := by
    apply decide_eq_false
    show ¬ (DOT_SEQ_MAX ≤ vv.getD actor.toNat 0)
    rw [UInt64.le_iff_toNat_le]
    have := UInt64.lt_iff_toNat_lt.mp hroom
    omega
  have hPb : decide (position > index.getD 1 0) = false := by
    apply decide_eq_false
    show ¬ (index.getD 1 0 < position)
    rw [UInt32.lt_iff_toNat_lt, hx.visible]; omega
  have hFull : (count == nodes.size.toUInt32) = false := beq_false_of_ne (fun h => by
    have := congrArg UInt32.toNat h
    rw [size_toUInt32 nodes hn] at this
    omega)
  have hopen : ∀ (res : Result_SeqNode_Error × Array SeqNode × Array UInt64 × Array UInt32),
      ((seq_place nodes count index (capWord index) k
          (if (!decide (k < count) || decide (NR ≤ LT.2.fst)) = true then
            { id_ := ID, parent := LT.fst, right := NI, value := value, flags := SEQ_RIGHT }
          else { id_ := ID, parent := NI, right := NI, value := value, flags := 0 })
          (if (!decide (k < count) || decide (NR ≤ LT.2.fst)) = true then LT.2.fst + 1 else NR)
          (if (!decide (k < count) || decide (NR ≤ LT.2.fst)) = true then LT.2.snd
            else (if decide (NR < NL) = true then NL else NR) + 1) fuel).bind fun __x_2 =>
          some (Result_SeqNode_Error.Ok
            (if (!decide (k < count) || decide (NR ≤ LT.2.fst)) = true then
              { id_ := ID, parent := LT.fst, right := NI, value := value, flags := SEQ_RIGHT }
            else { id_ := ID, parent := NI, right := NI, value := value, flags := 0 }),
            __x_2.2.fst, vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), __x_2.2.snd)) =
        some res →
      seq_insert nodes count vv index actor position value fuel = some res := by
    intro res hres
    unfold seq_insert
    rw [seq_index_fits_eq nodes count index hn hi]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, seq_capacity_eq, seq_max32,
      seq_r, seq_l, seq_o, dot_pack]
    rw [decide_eq_true ⟨hx.head, hc', hcap, hcount⟩]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAb, hOb, hPb, hFull]
    rw [hK]
    simp only [Option.bind_some, ite_some]
    rw [← hLT, ← hNI, ← hNR, ← hNL, hID, hres]
    rfl
  cases hasR : (!decide (k < count) || decide (NR ≤ LT.2.fst))
  · -- a left child of the node in slot `k`
    rw [hasR] at hopen
    simp only [Bool.false_eq_true, ↓reduceIte] at hopen
    have hklt : k.toNat < count.toNat := by
      apply Classical.byContradiction
      intro h
      have : decide (k < count) = false := decide_eq_false (fun h' => h (UInt32.lt_iff_toNat_lt.mp h'))
      rw [this] at hasR
      simp at hasR
    have hnle : ¬ NR ≤ LT.2.fst := by
      intro h
      rw [decide_eq_true h, Bool.or_true] at hasR
      exact absurd hasR (by simp)
    obtain ⟨hni, hnr, hnl⟩ := hN1 hklt
    have hNI0 : NI ≠ 0 := by
      rw [hni]; exact nodeOk_id_ne _ (hv.node _ (by rw [hL]; exact hslot _ hklt))
    have hok : NodeOk { id_ := ID, parent := NI, right := NI, value := value, flags := 0 } :=
      ⟨by show dotSeq ID ≠ 0; rw [hidS]; intro h0; rw [h0] at hss
          exact absurd hss (by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 0; omega),
        (by show (0 : UInt64) ≤ SEQ_FLAGS; decide), (hearly NI hNIheld).1, (hearly NI hNIheld).1,
        (hearly NI hNIheld).2, (hearly NI hNIheld).2,
        fun h => absurd h (by rw [isRight_mk_left]; decide), fun _ => ⟨hNI0, rfl⟩⟩
    have hplace := local_place_left (live nodes count) vv index hv hx hd
      { id_ := ID, parent := NI, right := NI, value := value, flags := 0 } k.toNat
      (by rw [hL]; exact hklt) (isRight_mk_left ..) hni (by
        by_cases hk0 : k.toNat = 0
        · exact Or.inl hk0
        · right
          rw [← (hLT1 hk0).2.1, ← hnr]
          exact Nat.lt_of_not_le (fun h => hnle (UInt32.le_iff_toNat_le.mpr h)))
    have hmx : ((if decide (NR < NL) = true then NL else NR) + 1).toNat =
        max (rWord index k.toNat).toNat (lWord index k.toNat).toNat + 1 := by
      have := hcolle k.toNat hklt
      rw [toNat_succ _ (by rw [max32_toNat, hnr, hnl]; omega), max32_toNat, hnr, hnl]
    obtain ⟨nodes', index', hpl, hsz, hisz, hins, hv', hx', hd', hdoc⟩ := seq_insert_finish nodes count
      vv index actor position _ k NR ((if decide (NR < NL) = true then NL else NR) + 1) hn hi hc hcap
      hv hx hd hok hfresh hNIheld hNIheld hidA hact hidS hroom (isDeleted_mk_left ..) (by rw [hplace])
      (by rw [hplace, hnr]) (by rw [hplace, hmx]) hkle hrank fuel hf
    have heq := hopen (.Ok { id_ := ID, parent := NI, right := NI, value := value, flags := 0 }, nodes',
      vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), index') (by rw [hpl]; rfl)
    exact ⟨{ id_ := ID, parent := NI, right := NI, value := value, flags := 0 }, nodes', index', heq,
      hsz, hisz, hidA, hidS, rfl, isDeleted_mk_left .., hok, hfresh, hNIheld, hNIheld, hins, hv', hx',
      hd', hdoc⟩
  · -- a right child of the node in slot `k - 1`, or of the root
    rw [hasR] at hopen
    simp only [↓reduceIte] at hopen
    have hnext : k.toNat = count.toNat ∨ (rWord index k.toNat).toNat ≤ LT.2.fst.toNat := by
      by_cases hklt : k.toNat < count.toNat
      · right
        have : decide (k < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hklt)
        rw [this] at hasR
        have hle : NR ≤ LT.2.fst := by simpa using hasR
        rw [← (hN1 hklt).2.1]
        exact UInt32.le_iff_toNat_le.mp hle
      · left; omega
    have hshape : NI = 0 ∨ NI ≠ LT.1 := by
      by_cases hklt : k.toNat < count.toNat
      · right
        rw [(hN1 hklt).1]
        by_cases hk0 : k.toNat = 0
        · rw [hLT0 hk0]
          exact nodeOk_id_ne _ (hv.node _ (by rw [hL]; exact hslot _ hklt))
        · rw [(hLT1 hk0).1]
          exact slot_ids_ne _ index hx hv.sorted _ _ (by rw [hL]; exact hklt) (by rw [hL]; omega)
            (by omega)
      · exact Or.inl (hN0 hklt).1
    have hok : NodeOk { id_ := ID, parent := LT.1, right := NI, value := value, flags := SEQ_RIGHT } :=
      ⟨by show dotSeq ID ≠ 0; rw [hidS]; intro h0; rw [h0] at hss
          exact absurd hss (by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 0; omega),
        (by show SEQ_RIGHT ≤ SEQ_FLAGS; decide), (hearly LT.1 hLTheld).1, (hearly NI hNIheld).1,
        (hearly LT.1 hLTheld).2, (hearly NI hNIheld).2, fun _ => hshape,
        fun h => absurd h (by rw [isRight_mk_right]; decide)⟩
    have hplace := local_place_right (live nodes count) vv index hv hx hd
      { id_ := ID, parent := LT.1, right := NI, value := value, flags := SEQ_RIGHT } k.toNat
      (by rw [hL]; exact hkle) (isRight_mk_right ..) LT.2.fst.toNat LT.2.snd.toNat (by
        by_cases hk0 : k.toNat = 0
        · rw [if_pos hk0, hLT0 hk0]; exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg hk0]
          obtain ⟨h1, h2, h3⟩ := hLT1 hk0
          exact ⟨h1, h2, by rw [h3]⟩)
      (by rw [hL]; exact hnext)
    have hdb : LT.2.fst.toNat + 1 < 2 ^ 32 := by
      by_cases hk0 : k.toNat = 0
      · rw [hLT0 hk0]; decide
      · have := hcolle (k.toNat - 1) (by omega)
        rw [(hLT1 hk0).2.1]; omega
    obtain ⟨nodes', index', hpl, hsz, hisz, hins, hv', hx', hd', hdoc⟩ := seq_insert_finish nodes count
      vv index actor position _ k (LT.2.fst + 1) LT.2.snd hn hi hc hcap
      hv hx hd hok hfresh hLTheld hNIheld hidA hact hidS hroom (isDeleted_mk_right ..) (by rw [hplace])
      (by rw [hplace, toNat_succ _ hdb]) (by rw [hplace]) hkle hrank fuel hf
    have heq := hopen (.Ok { id_ := ID, parent := LT.1, right := NI, value := value, flags := SEQ_RIGHT },
      nodes', vv.setIfInBounds actor.toNat (vv.getD actor.toNat 0 + 1), index') (by rw [hpl]; rfl)
    exact ⟨{ id_ := ID, parent := LT.1, right := NI, value := value, flags := SEQ_RIGHT }, nodes',
      index', heq, hsz, hisz, hidA, hidS, rfl, isDeleted_mk_right .., hok, hfresh, hLTheld, hNIheld,
      hins, hv', hx', hd', hdoc⟩

/-- **The node `seq_insert` returns is the delta of the insert**: applied
with `seq_apply_insert` at a replica that holds the same live nodes (with
its own storage, vector and index, the actor in its vector), it answers
`Ok(count + 1)` and leaves the live nodes `seq_insert` left, hence the
same document. -/
theorem seq_insert_delta (nodes nodes₂ : Array SeqNode) (count : UInt32) (vv vv₂ : Array UInt64)
    (index index₂ : Array UInt32) (actor position : UInt32) (value : UInt64)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32) (hvs : vv.size < 2 ^ 32)
    (hc : count.toNat < nodes.size) (hcap : nodes.size ≤ cap index) (hn₂ : nodes₂.size < 2 ^ 32)
    (hi₂ : index₂.size < 2 ^ 32) (hvs₂ : vv₂.size < 2 ^ 32) (hc₂ : count.toNat < nodes₂.size)
    (hcap₂ : nodes₂.size ≤ cap index₂) (hsame : live nodes count = live nodes₂ count)
    (hv : SeqValid (live nodes count) vv) (hx : Indexed (live nodes count) index)
    (hd : Depths (live nodes count) index) (hv₂ : SeqValid (live nodes₂ count) vv₂)
    (hx₂ : Indexed (live nodes₂ count) index₂) (hd₂ : Depths (live nodes₂ count) index₂)
    (hact : actor.toNat < vv.size) (hroom : vv.getD actor.toNat 0 < DOT_SEQ_MAX)
    (hact₂ : actor.toNat < vv₂.size)
    (hpos : position.toNat ≤ (doc (live nodes count)).length) (fuel : Nat)
    (hf : count.toNat + 2 < fuel) :
    ∃ node n v x n' v' x', seq_insert nodes count vv index actor position value fuel =
        some (.Ok node, n, v, x) ∧
      seq_apply_insert nodes₂ count vv₂ index₂ node fuel = some (.Ok (count + 1), n', v', x') ∧
      live n (count + 1) = live n' (count + 1) ∧
      doc (live n' (count + 1)) = (doc (live nodes₂ count)).take position.toNat ++
        value :: (doc (live nodes₂ count)).drop position.toNat := by
  obtain ⟨node, n, x, h1, _, _, hidA, _, _, _, hok, hfresh, hpar, hright, hins, _, _, _, hdoc⟩ :=
    seq_insert_spec nodes count vv index actor position value hn hi hvs hc hcap hv hx hd hact hroom
      hpos fuel hf
  rw [hsame] at hfresh hpar hright hins hdoc
  obtain ⟨n', x', k, h2, _, _, hins₂, _⟩ := seq_apply_insert_new nodes₂ count vv₂ index₂ node hn₂ hi₂
    hvs₂ hc₂ hcap₂ hv₂ hx₂ hd₂ hok (by rw [hidA]; exact hact₂) hfresh hpar hright fuel hf
  have heq := hins.unique hins₂
  exact ⟨node, n, _, x, n', _, x', h1, h2, heq, by rw [← heq]; exact hdoc⟩

/-! ## The refusals -/

/-- The header test of `seq_insert` (`seq_index_fits`), as a proposition. -/
def InsertFits (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32) : Prop :=
  2 ≤ index.size ∧ count.toNat ≤ nodes.size ∧ nodes.size ≤ cap index ∧
    (index.getD 0 0).toNat = count.toNat

/-- **The five refusals of `seq_insert`**, in the order the code tests
them; each returns its error and leaves the nodes, the vector and the
index as they were. `ShapeMismatch`: the header test fails. Then
`ActorOutOfRange`: the actor is outside the vector or at or above
`DOT_ACTOR_LIMIT`. Then `Overflow`: the actor's word is `DOT_SEQ_MAX` or
more. Then `Invalid`: the position is above the visible length the index
records. Then `Full`: the count is the storage length. -/
theorem seq_insert_refused (nodes : Array SeqNode) (count : UInt32) (vv : Array UInt64)
    (index : Array UInt32) (actor position : UInt32) (value : UInt64) (hn : nodes.size < 2 ^ 32)
    (hi : index.size < 2 ^ 32) (hvs : vv.size < 2 ^ 32) (fuel : Nat) :
    (¬ InsertFits nodes count index →
      seq_insert nodes count vv index actor position value fuel =
        some (.Err .ShapeMismatch, nodes, vv, index)) ∧
    (InsertFits nodes count index → (vv.size ≤ actor.toNat ∨ 65536 ≤ actor.toNat) →
      seq_insert nodes count vv index actor position value fuel =
        some (.Err .ActorOutOfRange, nodes, vv, index)) ∧
    (InsertFits nodes count index → actor.toNat < vv.size → actor.toNat < 65536 →
      DOT_SEQ_MAX ≤ vv.getD actor.toNat 0 →
      seq_insert nodes count vv index actor position value fuel =
        some (.Err .Overflow, nodes, vv, index)) ∧
    (InsertFits nodes count index → actor.toNat < vv.size → actor.toNat < 65536 →
      vv.getD actor.toNat 0 < DOT_SEQ_MAX → (index.getD 1 0).toNat < position.toNat →
      seq_insert nodes count vv index actor position value fuel =
        some (.Err .Invalid, nodes, vv, index)) ∧
    (InsertFits nodes count index → actor.toNat < vv.size → actor.toNat < 65536 →
      vv.getD actor.toNat 0 < DOT_SEQ_MAX → position.toNat ≤ (index.getD 1 0).toNat →
      count.toNat = nodes.size →
      seq_insert nodes count vv index actor position value fuel =
        some (.Err .Full, nodes, vv, index)) := by
  have hfe := seq_index_fits_eq nodes count index hn hi fuel
  have hvn := size_toUInt32 vv hvs
  have hnn := size_toUInt32 nodes hn
  have hlim : DOT_ACTOR_LIMIT.toNat = 65536 := rfl
  have hactor : (decide (actor ≥ vv.size.toUInt32) || decide (actor ≥ DOT_ACTOR_LIMIT)) =
      decide (vv.size ≤ actor.toNat ∨ 65536 ≤ actor.toNat) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le, hvn, hlim]
  have hover : decide (vv.getD actor.toNat 0 ≥ DOT_SEQ_MAX) =
      decide (DOT_SEQ_MAX ≤ vv.getD actor.toNat 0) := rfl
  have hpos : decide (position > index.getD 1 0) =
      decide ((index.getD 1 0).toNat < position.toNat) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt]
  have hfull : (count == nodes.size.toUInt32) = decide (count.toNat = nodes.size) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [h, hnn]
    · intro h; exact UInt32.toNat.inj (by rw [h, hnn])
  unfold InsertFits
  unfold seq_insert
  rw [hfe]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hactor, hover, hpos, hfull]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp only [Option.bind_some, decide_eq_false h, Bool.not_false,
      ↓reduceIte, Option.pure_def]
  · intro h ha
    simp only [Option.bind_some, decide_eq_true h, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Option.pure_def, decide_eq_true ha]
  · intro h ha1 ha2 ho
    simp only [Option.bind_some, decide_eq_true h, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Option.pure_def,
      decide_eq_false (show ¬ (vv.size ≤ actor.toNat ∨ 65536 ≤ actor.toNat) by omega),
      decide_eq_true ho]
  · intro h ha1 ha2 ho hp
    simp only [Option.bind_some, decide_eq_true h, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Option.pure_def,
      decide_eq_false (show ¬ (vv.size ≤ actor.toNat ∨ 65536 ≤ actor.toNat) by omega),
      decide_eq_false (UInt64.not_le.mpr ho), decide_eq_true hp]
  · intro h ha1 ha2 ho hp hc
    simp only [Option.bind_some, decide_eq_true h, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Option.pure_def,
      decide_eq_false (show ¬ (vv.size ≤ actor.toNat ∨ 65536 ≤ actor.toNat) by omega),
      decide_eq_false (UInt64.not_le.mpr ho),
      decide_eq_false (show ¬ (index.getD 1 0).toNat < position.toNat by omega),
      decide_eq_true hc]

end Oak.Stdlib.Crdt.SeqRefinement
