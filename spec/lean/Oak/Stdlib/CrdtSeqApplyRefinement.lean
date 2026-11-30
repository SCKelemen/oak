import Oak.Stdlib.CrdtSeqInsertRefinement

/-!
# Oak.Stdlib.CrdtSeqApplyRefinement — `seq_apply_insert` of `stdlib/crdt_seq.oak`

Universal theorems over the extracted `seq_apply_insert`, on a valid live
prefix (`SeqValid`) whose index satisfies `Indexed` and `Depths`, with
node storage no longer than the index's capacity and span lengths below
`2 ^ 32`.

* **`seq_apply_insert_new`**: a well-formed node that is not held, whose
  actor is in the vector and whose parent and right origin are held, with
  room in the storage, is inserted. The result is `Ok(count + 1)`; the
  live nodes are the old ones with the node at its sorted position
  (`InsertedAt`, a function of the old nodes and the node:
  `InsertedAt.unique`); the vector word of the node's actor is raised to
  its sequence number; the state is valid; the index satisfies both
  invariants; the order is the old one with the node at slot `k`, the
  slot `leafPlace` computes from the order (after the subtrees of the
  siblings on its side that sort before it: `orderC_insert`); and the
  document gains exactly the node's value, at the rank of that slot among
  the visible elements (nothing when the node arrives deleted).
* **`seq_apply_insert_held`**: a node already held whose record agrees
  with the delta in parent, right origin, value and side answers
  `Ok(count)`; the live nodes are unchanged, or have the node marked
  deleted when the delta carries a deletion; the state stays valid and the
  index keeps both invariants.
* **`seq_apply_insert_refused`**: an actor outside the vector
  (`ActorOutOfRange`), a node that is not well formed, a held node whose
  record disagrees, a missing parent or right origin (`Invalid`) and full
  storage (`Full`) are refused with nothing written. With the two theorems
  above these are all the cases.
* **The deletes keep the stronger invariant**
  (`seq_apply_delete_depths`, `seq_delete_depths`).

The local insert `seq_insert` is in `CrdtSeqLocalRefinement.lean`.

**Not proved:** that `seq_index` establishes the invariants; `seq_merge`;
any property of the order itself.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## Pieces of `seq_apply_insert` -/

theorem dotSeq_le (w : UInt64) : dotSeq w ≤ DOT_SEQ_MAX := by
  unfold dotSeq DOT_SEQ_MAX
  bv_decide (config := { timeout := 120 })

theorem maxJoin_left (a b : UInt64) : a ≤ maxJoin a b := by
  rw [UInt64.le_iff_toNat_le, maxJoin_toNat]; omega

theorem maxJoin_right (a b : UInt64) : b ≤ maxJoin a b := by
  rw [UInt64.le_iff_toNat_le, maxJoin_toNat]; omega

theorem maxJoin_le (a b m : UInt64) (ha : a ≤ m) (hb : b ≤ m) : maxJoin a b ≤ m := by
  rw [UInt64.le_iff_toNat_le] at *
  rw [maxJoin_toNat]; omega

theorem max32_toNat (a b : UInt32) :
    (if decide (a < b) = true then b else a).toNat = max a.toNat b.toNat := by
  by_cases h : a < b
  · rw [if_pos (decide_eq_true h)]
    have := UInt32.lt_iff_toNat_lt.mp h
    omega
  · rw [if_neg (by rw [decide_eq_false h]; decide)]
    have : ¬ a.toNat < b.toNat := fun h' => h (UInt32.lt_iff_toNat_lt.mpr h')
    omega

/-- The columns and the node id the searches read of each slot, from the
invariant. -/
theorem slotCols_live (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (hc : count.toNat ≤ nodes.size) (hx : IndexReads (live nodes count) index)
    (hd : Depths (live nodes count) index) :
    SlotCols nodes index (orderC (children (live nodes count)) (live nodes count).size) count.toNat := by
  have hL := live_size nodes count hc
  intro q hq
  obtain ⟨e, he, e1, e2⟩ := hd.cols q (by rw [hL]; exact hq)
  obtain ⟨_, hen⟩ := entry_node _ index hx q e he
  have hs := (hx.slot q (by rw [hL]; exact hq)).1
  rw [hL] at hs
  refine ⟨e, he, e1, e2, ?_⟩
  rw [hen, getD_live nodes count hc _ hs]

/-- The parent's slot and entry, as `leafPlace` finds them, are those of
the slot that names the parent. -/
theorem parent_slot_eq (N : Array SeqNode) (index : Array UInt32) (hx : Indexed N index)
    (hs : IdSorted N) (x : SeqNode) (p : Nat) (hp : p < N.size)
    (hid : idAt N (slotAt (slotWord index p)) = x.parent) :
    ∃ e, (orderC (children N) N.size)[p]? = some e ∧
      parentSlot x (orderC (children N) N.size) = p ∧
      parentEntry x (orderC (children N) N.size) = e := by
  have hOlen := orderC_length N index hx.toIndexReads
  have hpl : p < (orderC (children N) N.size).length := by rw [hOlen]; exact hp
  have he : (orderC (children N) N.size)[p]? = some (orderC (children N) N.size)[p] :=
    List.getElem?_eq_getElem hpl
  have hsplit : orderC (children N) N.size = (orderC (children N) N.size).take p ++
      (orderC (children N) N.size)[p] :: (orderC (children N) N.size).drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hpl, List.take_append_drop]
  have hcnt : cnt x.parent ((orderC (children N) N.size).take p) = 0 := by
    rw [cnt_zero]
    intro e' he' hid'
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he'
    rw [List.getElem?_take] at hq
    by_cases hqp : q < p
    · rw [if_pos hqp] at hq
      obtain ⟨hql, hen⟩ := entry_node N index hx.toIndexReads q e' hq
      rw [hen, ← hid] at hid'
      have := hs.inj _ _ (hx.slot q hql).1 (hx.slot p hp).1 hid'
      obtain ⟨q0, _, _, huniq⟩ := hx.once _ (hx.slot p hp).1
      have h1 := huniq q hql this
      have h2 := huniq p hp rfl
      omega
    · rw [if_neg hqp] at hq; exact absurd hq (by simp)
  have hpid : (orderC (children N) N.size)[p].1.id_ = x.parent := by
    rw [(entry_node N index hx.toIndexReads p _ he).2]; exact hid
  obtain ⟨h1, h2⟩ := parent_found x _ ((orderC (children N) N.size).drop (p + 1)) _ hcnt hpid
  rw [← hsplit] at h1 h2
  refine ⟨_, he, ?_, h2⟩
  rw [h1, List.length_take]; omega

/-- The live nodes after an insert: the old ones with the node at its
sorted position. -/
def InsertedAt (N N' : Array SeqNode) (x : SeqNode) : Prop :=
  ∃ a, a ≤ N.size ∧ (∀ p, p < a → idAt N p < x.id_) ∧
    (∀ p, a ≤ p → p < N.size → x.id_ < idAt N p) ∧
    N'.toList = N.toList.take a ++ x :: N.toList.drop a

/-- The live nodes after an insert are a function of the old ones and the
node. -/
theorem InsertedAt.unique {N N1 N2 : Array SeqNode} {x : SeqNode} (h1 : InsertedAt N N1 x)
    (h2 : InsertedAt N N2 x) : N1 = N2 := by
  obtain ⟨a1, ha1, b1, c1, e1⟩ := h1
  obtain ⟨a2, ha2, b2, c2, e2⟩ := h2
  have : a1 = a2 := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact UInt64.lt_irrefl _ (UInt64.lt_trans (b2 a1 hlt) (c1 a1 (Nat.le_refl _) (by omega)))
    · exact UInt64.lt_irrefl _ (UInt64.lt_trans (b1 a2 hlt) (c2 a2 (Nat.le_refl _) (by omega)))
  subst this
  apply Array.ext'
  rw [e1, e2]

/-! ## `seq_apply_insert` -/

/-- **`seq_apply_insert` of a new node.** On a valid live prefix whose
index satisfies `Indexed` and `Depths`, with room in the storage, for a
well-formed node (`NodeOk`) that is not held, whose actor is in the vector
and whose parent and right origin are held (or are the root and the end):
the result is `Ok(count + 1)`; the live nodes are the old ones with the
node at its sorted position; the vector word of the node's actor is raised
to its sequence number; the state is valid and the index satisfies both
invariants; the order is the old one with the node at slot `k`, the slot
`leafPlace` computes; and the document gains the node's value at the rank
of that slot among the visible elements (nothing when the node arrives
deleted). -/
theorem seq_apply_insert_new (nodes : Array SeqNode) (count : UInt32) (vv : Array UInt64)
    (index : Array UInt32) (node : SeqNode) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hvs : vv.size < 2 ^ 32) (hc : count.toNat < nodes.size) (hcap : nodes.size ≤ cap index)
    (hv : SeqValid (live nodes count) vv) (hx : Indexed (live nodes count) index)
    (hd : Depths (live nodes count) index) (hok : NodeOk node)
    (hact : (dotActor node.id_).toNat < vv.size) (hfresh : ¬ Holds (live nodes count) node.id_)
    (hpar : node.parent = 0 ∨ Holds (live nodes count) node.parent)
    (hright : node.right = 0 ∨ Holds (live nodes count) node.right) (fuel : Nat)
    (hf : count.toNat + 2 < fuel) :
    ∃ nodes' index' k, seq_apply_insert nodes count vv index node fuel =
        some (.Ok (count + 1), nodes',
          vv.setIfInBounds (dotActor node.id_).toNat
            (maxJoin (vv.getD (dotActor node.id_).toNat 0) (dotSeq node.id_)), index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧
      InsertedAt (live nodes count) (live nodes' (count + 1)) node ∧
      SeqValid (live nodes' (count + 1)) (vv.setIfInBounds (dotActor node.id_).toNat
        (maxJoin (vv.getD (dotActor node.id_).toNat 0) (dotSeq node.id_))) ∧
      Indexed (live nodes' (count + 1)) index' ∧ Depths (live nodes' (count + 1)) index' ∧
      k = (leafPlace node (orderC (children (live nodes count)) (live nodes count).size)).1 ∧
      k ≤ count.toNat ∧
      order (live nodes' (count + 1)) =
        (order (live nodes count)).take k ++ node :: (order (live nodes count)).drop k ∧
      doc (live nodes' (count + 1)) = (doc (live nodes count)).take (liveUpTo index k) ++
        (if isDeleted node then [] else [node.value]) ++
        (doc (live nodes count)).drop (liveUpTo index k) := by
  have hc' : count.toNat ≤ nodes.size := by omega
  have hL := live_size nodes count hc'
  have hcount : (index.getD 0 0).toNat = count.toNat := by rw [hx.count, hL]
  have hcsz : cap index < 2 ^ 30 := by unfold cap; omega
  have hcw := capWord_toNat index hi hx.head
  have hheld : ∀ (w : UInt64) (a : UInt32), a.toNat < count.toNat → idAt nodes a.toNat = w →
      Holds (live nodes count) w := by
    intro w a ha hw
    exact ⟨a.toNat, by rw [hL]; exact ha, by
      show ((live nodes count).getD a.toNat default).id_ = w
      rw [getD_live nodes count hc' _ ha]; exact hw⟩
  have hOlen := orderC_length _ index hx.toIndexReads
  rw [hL] at hOlen
  have hSC := slotCols_live nodes count index hc' hx.toIndexReads hd
  rw [hL] at hSC
  -- the node is not held
  obtain ⟨at_, hfind, hat⟩ := seq_find_span_spec nodes count hn hc' hv.sorted node.id_ fuel (by omega)
  have hatc : at_ = count := by
    rcases hat with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact absurd (hheld _ at_ h1 h2) hfresh
    · exact h1
  subst hatc
  -- the parent's array position
  obtain ⟨pa, hPA, hpa0, hpa1⟩ : ∃ pa, (if (node.parent == 0) = true then some (at_, nodes)
      else (seq_find_span nodes at_ node.parent fuel).bind fun __x => some (__x.fst, __x.snd)) =
        some (pa, nodes) ∧ (node.parent = 0 → pa = at_) ∧
      (node.parent ≠ 0 → pa.toNat < at_.toNat ∧ idAt nodes pa.toNat = node.parent) := by
    by_cases hp0 : node.parent = 0
    · exact ⟨at_, by rw [if_pos (by rw [hp0]; rfl)], fun _ => rfl, fun h => absurd hp0 h⟩
    · obtain ⟨pa, hfp, hpa⟩ := seq_find_span_spec nodes at_ hn hc' hv.sorted node.parent fuel (by omega)
      rcases hpa with ⟨h1, h2⟩ | ⟨_, hnot⟩
      · exact ⟨pa, by rw [if_neg (by rw [beq_iff_eq]; exact hp0), hfp]; rfl, fun h => absurd h hp0,
          fun _ => ⟨h1, h2⟩⟩
      · exact absurd (hpar.resolve_left hp0) hnot
  -- the right origin is known
  have hRK : (if (node.right == 0 || node.right == node.parent) = true then some (true, nodes)
      else (seq_find_span nodes at_ node.right fuel).bind fun __x =>
        some (decide (__x.fst < at_), __x.snd)) = some (true, nodes) := by
    by_cases hrz : (node.right == 0 || node.right == node.parent) = true
    · rw [if_pos hrz]
    · have hr0 : node.right ≠ 0 := by
        intro h; apply hrz; rw [h]; rfl
      obtain ⟨rr, hfr, hrr⟩ := seq_find_span_spec nodes at_ hn hc' hv.sorted node.right fuel (by omega)
      rcases hrr with ⟨h1, _⟩ | ⟨_, hnot⟩
      · rw [if_neg hrz, hfr]
        show some (decide (rr < at_), nodes) = _
        rw [decide_eq_true (UInt32.lt_iff_toNat_lt.mpr h1)]
      · exact absurd (hright.resolve_left hr0) hnot
  have hInv : (node.parent != 0 && pa == at_ || !true) = false := by
    by_cases hp0 : node.parent = 0
    · simp [hp0]
    · have : (pa == at_) = false := beq_false_of_ne (fun h => by
        have := (hpa1 hp0).1; rw [h] at this; omega)
      simp [this]
  have hFull : (at_ == nodes.size.toUInt32) = false := beq_false_of_ne (fun h => by
    have := congrArg UInt32.toNat h
    rw [size_toUInt32 nodes hn] at this
    omega)
  -- the parent's slot
  obtain ⟨p, hP, hp0', hp1⟩ : ∃ p, (if (node.parent == 0) = true then some (SEQ_NONE, index)
      else (seq_slot_of index (capWord index) at_ pa fuel).bind fun __x => some (__x.fst, __x.snd)) =
        some (p, index) ∧ (node.parent = 0 → p = SEQ_NONE) ∧
      (node.parent ≠ 0 → p ≠ SEQ_NONE ∧ p.toNat < at_.toNat ∧
        slotAt (slotWord index p.toNat) = pa.toNat) := by
    by_cases hp0 : node.parent = 0
    · exact ⟨SEQ_NONE, by rw [if_pos (by rw [hp0]; rfl)], fun _ => rfl, fun h => absurd hp0 h⟩
    · obtain ⟨q0, hq0, hq0a, _⟩ := hx.once pa.toNat (by rw [hL]; exact (hpa1 hp0).1)
      rw [hL] at hq0
      obtain ⟨p, hsl, h1, h2, h3⟩ := seq_slot_of_spec index hi (capWord index) at_ pa hcw (by omega)
        hx.head ⟨q0, hq0, hq0a⟩ fuel (by omega)
      exact ⟨p, by rw [if_neg (by rw [beq_iff_eq]; exact hp0), hsl]; rfl, fun h => absurd h hp0,
        fun _ => ⟨h1, h2, h3⟩⟩
  have hSM : (node.parent != 0 && p == SEQ_NONE) = false := by
    by_cases hp0 : node.parent = 0
    · simp [hp0]
    · simp [beq_false_of_ne (hp1 hp0).1]
  -- the slot and the columns
  have hKRL : ∀ (pr pl : UInt32),
      pr = (if (p == SEQ_NONE) = true then (0 : UInt32)
        else index.getD (SEQ_HEAD + capWord index + capWord index - 1 - p).toNat 0) →
      pl = (if (p == SEQ_NONE) = true then (0 : UInt32)
        else index.getD (SEQ_HEAD + capWord index + capWord index + capWord index - 1 - p).toNat 0) →
      ∃ k r l, (if isRight node = true then
          (seq_right_slot nodes at_ index (capWord index) p (if decide (pr < pl) = true then pl else pr)
            node.id_ fuel).bind fun __x =>
            (seq_place __x.2.fst at_ __x.2.snd (capWord index) __x.fst node
              ((if decide (pr < pl) = true then pl else pr) + 1) pl fuel).bind fun __x =>
              some (__x.2.fst, __x.2.snd)
        else
          (seq_left_slot nodes index (capWord index) p (if decide (pr < pl) = true then pl else pr)
            node.id_ fuel).bind fun __x =>
            (seq_place __x.2.fst at_ __x.2.snd (capWord index) __x.fst node pr
              ((if decide (pr < pl) = true then pl else pr) + 1) fuel).bind fun __x =>
              some (__x.2.fst, __x.2.snd)) =
        ((seq_place nodes at_ index (capWord index) k node r l fuel).bind fun __x =>
          some (__x.2.fst, __x.2.snd)) ∧
        k.toNat ≤ at_.toNat ∧
        k.toNat = (leafPlace node (orderC (children (live nodes at_)) (live nodes at_).size)).1 ∧
        r.toNat = (leafPlace node (orderC (children (live nodes at_)) (live nodes at_).size)).2.1 ∧
        l.toNat = (leafPlace node (orderC (children (live nodes at_)) (live nodes at_).size)).2.2 := by
    intro pr pl hpr hpl
    rw [hL]
    generalize hdp : (if decide (pr < pl) = true then pl else pr) = depth
    have hdn : depth.toNat = max pr.toNat pl.toNat := by rw [← hdp]; exact max32_toNat pr pl
    by_cases hp0 : node.parent = 0
    · -- under the root
      have hpn := hp0' hp0
      have hside : isRight node = true := by
        cases hr : isRight node
        · exact absurd hp0 (hok.left_shape hr).1
        · rfl
      have hpr0 : pr = 0 := by rw [hpr, hpn]; rfl
      have hpl0 : pl = 0 := by rw [hpl, hpn]; rfl
      subst hpr0 hpl0
      have hd0 : depth = 0 := by apply UInt32.toNat.inj; rw [hdn]; rfl
      subst hd0
      obtain ⟨k, hrs, hk⟩ := seq_right_slot_spec nodes at_ index (capWord index) p 0 node.id_ _ hOlen
        hcw (by omega) hi hSC (by decide) 0 (by rw [hpn]; rfl) (Nat.zero_le _) fuel (by omega)
      have hsc := scan_le true 0 node.id_ (orderC (children (live nodes at_)) at_.toNat) 0 0 false
        (Nat.le_refl _)
      refine ⟨k, 0 + 1, 0, by rw [if_pos hside, hrs]; rfl, ?_, ?_, ?_, ?_⟩
      · rw [hk]
        show 0 + scan true 0 node.id_ (List.drop 0 _) 0 0 false ≤ _
        rw [List.drop_zero]; omega
      · rw [hk]
        unfold leafPlace
        rw [if_pos hp0]
        show 0 + scan true 0 node.id_ (List.drop 0 _) 0 0 false = _
        rw [List.drop_zero, Nat.zero_add]
      · unfold leafPlace; rw [if_pos hp0]; rfl
      · unfold leafPlace; rw [if_pos hp0]; rfl
    · obtain ⟨hpne, hplt, hpsl⟩ := hp1 hp0
      have hpb : (p == SEQ_NONE) = false := beq_false_of_ne hpne
      rw [hpb, if_neg (by decide)] at hpr hpl
      have hprw : pr = rWord index p.toNat := by
        rw [hpr, seqr_toNat (capWord index) p (by omega) (by omega), hcw]; rfl
      have hplw : pl = lWord index p.toNat := by
        rw [hpl, seql_toNat (capWord index) p (by omega) (by omega), hcw]; rfl
      obtain ⟨e, he, hps, hpe⟩ := parent_slot_eq (live nodes at_) index hx hv.sorted node p.toNat
        (by rw [hL]; exact hplt) (by
          rw [hpsl]
          show ((live nodes at_).getD pa.toNat default).id_ = _
          rw [getD_live nodes at_ hc' _ (hpa1 hp0).1]
          exact (hpa1 hp0).2)
      rw [hL] at he hps hpe
      obtain ⟨e', he', e1, e2, _⟩ := hSC p.toNat hplt
      rw [he] at he'
      cases he'
      have hdd : depth.toNat = max e.2.1 e.2.2 := by rw [hdn, hprw, hplw, e1, e2]
      have hdb : depth.toNat < 2 ^ 32 - 1 := by
        have := orderC_depth _ _ e (List.mem_of_getElem? he)
        omega
      have hd1 : (depth + 1).toNat = depth.toNat + 1 := toNat_succ depth (by omega)
      cases hside : isRight node
      · obtain ⟨k, hls, hk⟩ := seq_left_slot_spec nodes index (capWord index) p depth node.id_ _
          at_.toNat hOlen hcw (by omega) hi hSC hdb (by omega) fuel (by omega)
        refine ⟨k, pr, depth + 1, by rw [if_neg (by decide), hls]; rfl, by omega, ?_, ?_, ?_⟩
        · rw [hk]
          unfold leafPlace
          rw [if_neg hp0, if_neg (by rw [hside]; decide), hps, hpe, hdd]
        · unfold leafPlace
          rw [if_neg hp0, if_neg (by rw [hside]; decide), hpe, hprw, e1]
        · unfold leafPlace
          rw [if_neg hp0, if_neg (by rw [hside]; decide), hpe, hd1, hdd]
      · have hp1' : (p + 1).toNat = p.toNat + 1 := toNat_succ p (by omega)
        obtain ⟨k, hrs, hk⟩ := seq_right_slot_spec nodes at_ index (capWord index) p depth node.id_ _
          hOlen hcw (by omega) hi hSC hdb (p + 1) (by rw [hpb]; rfl)
          (by omega) fuel (by omega)
        have hsc := scan_le true depth.toNat node.id_
          ((orderC (children (live nodes at_)) at_.toNat).drop (p + 1).toNat) 0 0 false (Nat.le_refl _)
        rw [List.length_drop, hOlen] at hsc
        refine ⟨k, depth + 1, pl, by rw [if_pos rfl, hrs]; rfl, by omega, ?_, ?_, ?_⟩
        · rw [hk, hp1']
          unfold leafPlace
          rw [if_neg hp0, if_pos hside, hps, hpe, hdd]
        · unfold leafPlace
          rw [if_neg hp0, if_pos hside, hpe, hd1, hdd]
        · unfold leafPlace
          rw [if_neg hp0, if_pos hside, hpe, hplw, e2]
  obtain ⟨k, r, l, hcode, hkle, hk, hr, hl⟩ := hKRL _ _ rfl rfl
  obtain ⟨nodes', index', a, hplace, hsz, hisz, hPl⟩ := seq_place_placed nodes at_ index k node r l hn hi
    hc hcap hv.sorted hfresh hx hkle fuel hf
  obtain ⟨hx', hd', hord, _⟩ := placed_indexed _ _ vv index index' node k.toNat a r l hv hx hd hPl hok
    hfresh hpar (by rw [hL]; omega) hk hr hl
  have hv' := valid_insert _ _ vv (vv.setIfInBounds (dotActor node.id_).toNat
      (maxJoin (vv.getD (dotActor node.id_).toNat 0) (dotSeq node.id_))) index index' node k.toNat a r l
    hv hPl hok hpar hright (by rw [hL]; omega) (Array.size_setIfInBounds ..)
    (by
      intro q hq
      rw [getD_set]
      by_cases h : (dotActor node.id_).toNat = q ∧ (dotActor node.id_).toNat < vv.size
      · rw [if_pos h, ← h.1]; exact maxJoin_left _ _
      · rw [if_neg h]; exact UInt64.le_refl _)
    (by
      intro q hq
      rw [getD_set]
      by_cases h : (dotActor node.id_).toNat = q ∧ (dotActor node.id_).toNat < vv.size
      · rw [if_pos h]; exact maxJoin_le _ _ _ (hv.seqs _ hact) (dotSeq_le _)
      · rw [if_neg h]; exact hv.seqs q hq)
    hact (by rw [getD_set, if_pos ⟨rfl, hact⟩]; exact maxJoin_right _ _)
  refine ⟨nodes', index', k.toNat, ?_, hsz, hisz, ⟨a, hPl.ale, hPl.below, hPl.above, hPl.toList⟩, hv',
    hx', hd', hk, hkle, hord, ?_⟩
  · have hA : decide (dotActor node.id_ ≥ vv.size.toUInt32) = false := by
      apply decide_eq_false
      show ¬ (vv.size.toUInt32 ≤ dotActor node.id_)
      rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hvs]; omega
    have hNok : nodeOk node = true := (nodeOk_iff node).mpr hok
    have hcc : decide (at_ < at_) = false := decide_eq_false (UInt32.lt_irrefl _)
    unfold seq_apply_insert
    rw [seq_index_fits_eq nodes at_ index hn hi]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
      seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
    rw [decide_eq_true ⟨hx.head, hc', hcap, hcount⟩]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA, hNok, hfind, Option.bind_some, hcc]
    rw [hPA]
    simp only [Option.bind_some]
    rw [hRK]
    simp only [Option.bind_some, hInv, hFull, Bool.false_eq_true, ↓reduceIte]
    rw [hP]
    simp only [Option.bind_some, hSM, Bool.false_eq_true, ↓reduceIte, ite_some]
    rw [hcode, hplace]
    simp only [Option.bind_some, max_merge_eq]
  · rw [doc_insert _ _ node k.toNat hord,
      ← liveUpTo_countP _ index hx.toIndexReads k.toNat (by rw [hL]; exact hkle)]

/-- **`seq_apply_insert` of a node already held**, when the delta agrees
with the held record in parent, right origin, value and side: the result
is `Ok(count)`, the vector is unchanged, and the live nodes are the old
ones with the node marked deleted when the delta carries a deletion (and
unchanged otherwise). The state stays valid and the index keeps both
invariants. -/
theorem seq_apply_insert_held (nodes : Array SeqNode) (count : UInt32) (vv : Array UInt64)
    (index : Array UInt32) (node : SeqNode) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hvs : vv.size < 2 ^ 32) (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hv : SeqValid (live nodes count) vv) (hx : Indexed (live nodes count) index)
    (hd : Depths (live nodes count) index) (hok : NodeOk node)
    (hact : (dotActor node.id_).toNat < vv.size) (a : Nat) (ha : a < count.toNat)
    (hid : idAt nodes a = node.id_)
    (hagree : (nodes.getD a default).parent = node.parent ∧ (nodes.getD a default).right = node.right ∧
      (nodes.getD a default).value = node.value ∧ isRight (nodes.getD a default) = isRight node)
    (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ nodes' index', seq_apply_insert nodes count vv index node fuel =
        some (.Ok count, nodes', vv, index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧
      live nodes' count = (if isDeleted node then (live nodes count).map (markId node.id_)
        else live nodes count) ∧
      SeqValid (live nodes' count) vv ∧ Indexed (live nodes' count) index' ∧
      Depths (live nodes' count) index' := by
  have hL := live_size nodes count hc
  have hcount : (index.getD 0 0).toNat = count.toNat := by rw [hx.count, hL]
  have hcw := capWord_toNat index hi hx.head
  have hs := hv.sorted
  have hidL : ∀ p, p < count.toNat → idAt (live nodes count) p = idAt nodes p := by
    intro p hp
    show ((live nodes count).getD p default).id_ = _
    rw [getD_live _ _ hc p hp]
  obtain ⟨at_, hfind, hat⟩ := seq_find_span_spec nodes count hn hc hs node.id_ fuel hf
  have hat' : at_.toNat < count.toNat ∧ idAt nodes at_.toNat = node.id_ := by
    rcases hat with h | ⟨_, hnot⟩
    · exact h
    · exact absurd ⟨a, by rw [hL]; exact ha, by rw [hidL a ha]; exact hid⟩ hnot
  have haa : at_.toNat = a := by
    apply hs.inj _ _ (by rw [hL]; exact hat'.1) (by rw [hL]; exact ha)
    rw [hidL _ hat'.1, hidL a ha, hat'.2, hid]
  have hA : decide (dotActor node.id_ ≥ vv.size.toUInt32) = false := by
    apply decide_eq_false
    show ¬ (vv.size.toUInt32 ≤ dotActor node.id_)
    rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hvs]; omega
  have hNok : nodeOk node = true := (nodeOk_iff node).mpr hok
  have hcc : decide (at_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hat'.1)
  have hdis : ((nodes.getD at_.toNat default).parent != node.parent ||
      (nodes.getD at_.toNat default).right != node.right ||
      (nodes.getD at_.toNat default).value != node.value ||
      isRight (nodes.getD at_.toNat default) != isRight node) = false := by
    rw [haa, hagree.1, hagree.2.1, hagree.2.2.1, hagree.2.2.2]; simp
  by_cases hkeep : (isDeleted (nodes.getD at_.toNat default) || !isDeleted node) = true
  · refine ⟨nodes, index, ?_, rfl, rfl, ?_, hv, hx, hd⟩
    · unfold seq_apply_insert
      rw [seq_index_fits_eq nodes count index hn hi]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
        seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
      rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA, hNok, hfind, Option.bind_some, hcc,
        hdis, hkeep]
    cases hdn : isDeleted node
    · rfl
    · rw [if_pos rfl]
      rw [hdn] at hkeep
      have hheld : isDeleted (nodes.getD at_.toNat default) = true := by simpa using hkeep
      symm
      apply map_markId_same
      intro p hp hpid
      rw [hL] at hp
      have hpa : p = at_.toNat := by
        apply hs.inj p at_.toNat (by rw [hL]; exact hp) (by rw [hL]; exact hat'.1)
        rw [hpid, hidL _ hat'.1, hat'.2]
      rw [getD_live _ _ hc p hp, hpa]; exact hheld
  · have hheld : isDeleted (nodes.getD at_.toNat default) = false := by
      cases h : isDeleted (nodes.getD at_.toNat default)
      · rfl
      · rw [h] at hkeep; exact absurd rfl hkeep
    have hdn : isDeleted node = true := by
      cases h : isDeleted node
      · rw [h] at hkeep; exact absurd (by simp) hkeep
      · rfl
    have hatL : at_.toNat < (live nodes count).size := by rw [hL]; exact hat'.1
    obtain ⟨q0, hq0, hq0a, _⟩ := hx.once at_.toNat hatL
    rw [hL] at hq0
    obtain ⟨q, hslot, hqne, hqlt, hqa⟩ := seq_slot_of_spec index hi (capWord index) count at_ hcw
      (by have := hx.fits; omega) hx.head ⟨q0, hq0, hq0a⟩ fuel hf
    have hqc : q.toNat < cap index := by have := hx.fits; omega
    have hlive' : live (nodes.setIfInBounds at_.toNat (mark (nodes.getD at_.toNat default))) count =
        (live nodes count).map (markId node.id_) := by
      rw [live_set nodes count hc _ hat'.1, ← getD_live nodes count hc _ hat'.1,
        set_mark_eq_map _ hs _ hatL, hidL _ hat'.1, hat'.2]
    have hgone : slotGone (slotWord index q.toNat) = false := by
      rw [(hx.slot q.toNat (by rw [hL]; exact hqlt)).2.2, hqa, getD_live _ _ hc _ hat'.1, hheld]
    have hind := bury_indexed (live nodes count) index hx hs q.toNat (by rw [hL]; exact hqlt) hgone
    rw [hqa, hidL _ hat'.1, hat'.2] at hind
    have hdep := depths_bury (live nodes count) index hd hx.fits (markId node.id_)
      (markId_keeps node.id_) q.toNat hqc
    refine ⟨nodes.setIfInBounds at_.toNat (mark (nodes.getD at_.toNat default)), buried index q.toNat,
      ?_, Array.size_setIfInBounds .., buried_size .., ?_, ?_, ?_, ?_⟩
    · have hkeep' : (isDeleted (nodes.getD at_.toNat default) || !isDeleted node) = false := by
        rw [hheld, hdn]; rfl
      unfold seq_apply_insert
      rw [seq_index_fits_eq nodes count index hn hi]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
        seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
      rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA, hNok, hfind, Option.bind_some, hcc,
        hdis, hkeep', hslot, beq_false_of_ne hqne, seq_bury_eq index hi (capWord index) q hcw hqc]
      rfl
    · rw [hlive', if_pos hdn]
    · rw [hlive']; exact valid_markId _ vv hv _
    · rw [hlive']; exact hind
    · rw [hlive']; exact hdep

/-- **What `seq_apply_insert` refuses**, with nothing written, on a valid
live prefix whose index satisfies `IndexReads`: an actor outside the
vector (`ActorOutOfRange`); a node that is not well formed (`Invalid`); a
held node whose record disagrees with the delta in parent, right origin,
value or side (`Invalid`); a new node whose parent or right origin is not
held (`Invalid`); a new node when the storage is full (`Full`). With
`seq_apply_insert_new` and `seq_apply_insert_held` these are all the
cases. -/
theorem seq_apply_insert_refused (nodes : Array SeqNode) (count : UInt32) (vv : Array UInt64)
    (index : Array UInt32) (node : SeqNode) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hvs : vv.size < 2 ^ 32) (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hs : IdSorted (live nodes count)) (hx : IndexReads (live nodes count) index) (fuel : Nat)
    (hf : count.toNat < fuel) :
    (¬ (dotActor node.id_).toNat < vv.size →
      seq_apply_insert nodes count vv index node fuel =
        some (.Err .ActorOutOfRange, nodes, vv, index)) ∧
    ((dotActor node.id_).toNat < vv.size → ¬ NodeOk node →
      seq_apply_insert nodes count vv index node fuel = some (.Err .Invalid, nodes, vv, index)) ∧
    ((dotActor node.id_).toNat < vv.size → NodeOk node → ∀ a, a < count.toNat →
      idAt nodes a = node.id_ →
      ¬ ((nodes.getD a default).parent = node.parent ∧ (nodes.getD a default).right = node.right ∧
        (nodes.getD a default).value = node.value ∧ isRight (nodes.getD a default) = isRight node) →
      seq_apply_insert nodes count vv index node fuel = some (.Err .Invalid, nodes, vv, index)) ∧
    ((dotActor node.id_).toNat < vv.size → NodeOk node → ¬ Holds (live nodes count) node.id_ →
      ¬ ((node.parent = 0 ∨ Holds (live nodes count) node.parent) ∧
        (node.right = 0 ∨ Holds (live nodes count) node.right)) →
      seq_apply_insert nodes count vv index node fuel = some (.Err .Invalid, nodes, vv, index)) ∧
    ((dotActor node.id_).toNat < vv.size → NodeOk node → ¬ Holds (live nodes count) node.id_ →
      (node.parent = 0 ∨ Holds (live nodes count) node.parent) →
      (node.right = 0 ∨ Holds (live nodes count) node.right) → count.toNat = nodes.size →
      seq_apply_insert nodes count vv index node fuel = some (.Err .Full, nodes, vv, index)) := by
  have hL := live_size nodes count hc
  have hcount : (index.getD 0 0).toNat = count.toNat := by rw [hx.count, hL]
  have hidL : ∀ p, p < count.toNat → idAt (live nodes count) p = idAt nodes p := by
    intro p hp
    show ((live nodes count).getD p default).id_ = _
    rw [getD_live _ _ hc p hp]
  have hheld : ∀ (w : UInt64) (a : Nat), a < count.toNat → idAt nodes a = w →
      Holds (live nodes count) w := fun w a ha hw => ⟨a, by rw [hL]; exact ha, by rw [hidL a ha]; exact hw⟩
  have hAt : (dotActor node.id_).toNat < vv.size →
      decide (dotActor node.id_ ≥ vv.size.toUInt32) = false := by
    intro h
    apply decide_eq_false
    show ¬ (vv.size.toUInt32 ≤ dotActor node.id_)
    rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hvs]; omega
  obtain ⟨at_, hfind, hat⟩ := seq_find_span_spec nodes count hn hc hs node.id_ fuel hf
  -- the parent's position and whether the right origin is known, in every case
  obtain ⟨pa, hPA, hpa⟩ : ∃ pa, (if (node.parent == 0) = true then some (count, nodes)
      else (seq_find_span nodes count node.parent fuel).bind fun __x => some (__x.fst, __x.snd)) =
        some (pa, nodes) ∧
      ((node.parent != 0 && pa == count) = true ↔
        ¬ (node.parent = 0 ∨ Holds (live nodes count) node.parent)) := by
    by_cases hp0 : node.parent = 0
    · exact ⟨count, by rw [if_pos (by rw [hp0]; rfl)], by simp [hp0]⟩
    · obtain ⟨pa, hfp, h⟩ := seq_find_span_spec nodes count hn hc hs node.parent fuel hf
      refine ⟨pa, by rw [if_neg (by rw [beq_iff_eq]; exact hp0), hfp]; rfl, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, hnot⟩
      · have : (pa == count) = false := beq_false_of_ne (fun h => by rw [h] at h1; omega)
        simp [this, hheld _ _ h1 h2]
      · simp [h1, hp0, hnot]
  obtain ⟨rk, hRK, hrk⟩ : ∃ rk, (if (node.right == 0 || node.right == node.parent) = true then
        some (true, nodes)
      else (seq_find_span nodes count node.right fuel).bind fun __x =>
        some (decide (__x.fst < count), __x.snd)) = some (rk, nodes) ∧
      (rk = true ↔ (node.right = 0 ∨ node.right = node.parent ∨ Holds (live nodes count) node.right)) := by
    by_cases hrz : (node.right == 0 || node.right == node.parent) = true
    · refine ⟨true, by rw [if_pos hrz], ?_⟩
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hrz
      simp only [true_iff]
      rcases hrz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨rr, hfr, h⟩ := seq_find_span_spec nodes count hn hc hs node.right fuel hf
      have hrz' := hrz
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hrz'
      refine ⟨decide (rr < count), by rw [if_neg hrz, hfr]; rfl, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, hnot⟩
      · rw [decide_eq_true (UInt32.lt_iff_toNat_lt.mpr h1)]
        simp only [true_iff]
        exact Or.inr (Or.inr (hheld _ _ h1 h2))
      · rw [h1, decide_eq_false (UInt32.lt_irrefl _)]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro (h | h | h)
          · exact absurd (Or.inl h) hrz'
          · exact absurd (Or.inr h) hrz'
          · exact absurd h hnot
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hact
    have hA : decide (dotActor node.id_ ≥ vv.size.toUInt32) = true := by
      apply decide_eq_true
      show vv.size.toUInt32 ≤ dotActor node.id_
      rw [UInt32.le_iff_toNat_le, size_toUInt32 vv hvs]; omega
    · unfold seq_apply_insert
      rw [seq_index_fits_eq nodes count index hn hi]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
        seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
      rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA, Option.bind_some]
  · intro hact hnok
    have hN : nodeOk node = false := by
      cases h : nodeOk node
      · rfl
      · exact absurd ((nodeOk_iff node).mp h) hnok
    · unfold seq_apply_insert
      rw [seq_index_fits_eq nodes count index hn hi]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
        seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
      rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAt hact, hN, Bool.not_false,
        Option.bind_some]
  · intro hact hok a ha hid hne
    have hat' : at_.toNat < count.toNat ∧ idAt nodes at_.toNat = node.id_ := by
      rcases hat with h | ⟨_, hnot⟩
      · exact h
      · exact absurd (hheld _ a ha hid) hnot
    have haa : at_.toNat = a := by
      apply hs.inj _ _ (by rw [hL]; exact hat'.1) (by rw [hL]; exact ha)
      rw [hidL _ hat'.1, hidL a ha, hat'.2, hid]
    have hcc : decide (at_ < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hat'.1)
    have hdis : ((nodes.getD at_.toNat default).parent != node.parent ||
        (nodes.getD at_.toNat default).right != node.right ||
        (nodes.getD at_.toNat default).value != node.value ||
        isRight (nodes.getD at_.toNat default) != isRight node) = true := by
      rw [haa]
      apply Classical.byContradiction
      intro hfalse
      apply hne
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hfalse
      exact ⟨hfalse.1.1.1, hfalse.1.1.2, hfalse.1.2, hfalse.2⟩
    · unfold seq_apply_insert
      rw [seq_index_fits_eq nodes count index hn hi]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
        seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
      rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAt hact, (nodeOk_iff node).mpr hok,
        hfind, Option.bind_some, hcc, hdis]
  · intro hact hok hfresh hmissing
    have hatc : at_ = count := by
      rcases hat with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact absurd (hheld _ _ h1 h2) hfresh
      · exact h1
    rw [hatc] at hfind
    have hcc : decide (count < count) = false := decide_eq_false (UInt32.lt_irrefl _)
    have hInv : (node.parent != 0 && pa == count || !rk) = true := by
      rw [Bool.or_eq_true]
      by_cases hpm : (node.parent != 0 && pa == count) = true
      · exact Or.inl hpm
      · right
        have hpok : node.parent = 0 ∨ Holds (live nodes count) node.parent := by
          apply Classical.byContradiction
          intro h; exact hpm (hpa.mpr h)
        cases hrkv : rk
        · rfl
        · exfalso
          apply hmissing
          refine ⟨hpok, ?_⟩
          rcases hrk.mp hrkv with h | h | h
          · exact Or.inl h
          · rw [h]; exact hpok
          · exact Or.inr h
    · unfold seq_apply_insert
      rw [seq_index_fits_eq nodes count index hn hi]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
        seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
      rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAt hact, (nodeOk_iff node).mpr hok,
        hfind, Option.bind_some, hcc]
      rw [hPA]
      simp only [Option.bind_some]
      rw [hRK]
      simp only [Option.bind_some, hInv, ↓reduceIte]
  · intro hact hok hfresh hpar hright hfull
    have hatc : at_ = count := by
      rcases hat with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact absurd (hheld _ _ h1 h2) hfresh
      · exact h1
    rw [hatc] at hfind
    have hcc : decide (count < count) = false := decide_eq_false (UInt32.lt_irrefl _)
    have hrkt : rk = true := by
      apply hrk.mpr
      rcases hright with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hInv : (node.parent != 0 && pa == count || !rk) = false := by
      have h1 : (node.parent != 0 && pa == count) = false := by
        cases h : (node.parent != 0 && pa == count)
        · rfl
        · exact absurd hpar (hpa.mp h)
      rw [h1, hrkt]; rfl
    have hFull : (count == nodes.size.toUInt32) = true := by
      rw [beq_iff_eq]
      apply UInt32.toNat.inj
      rw [size_toUInt32 nodes hn]; exact hfull
    · unfold seq_apply_insert
      rw [seq_index_fits_eq nodes count index hn hi]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, dot_actor_eq, seq_node_ok_eq,
        seq_capacity_eq, seq_is_right_eq, seq_is_deleted_eq, dot_seq_eq, seq_max32, seq_r, seq_l]
      rw [decide_eq_true ⟨hx.head, hc, hcap, hcount⟩]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAt hact, (nodeOk_iff node).mpr hok,
        hfind, Option.bind_some, hcc]
      rw [hPA]
      simp only [Option.bind_some]
      rw [hRK]
      simp only [Option.bind_some, hInv, hFull, Bool.false_eq_true, ↓reduceIte]

/-! ## The deletes keep the depth columns -/

/-- **`seq_apply_delete` keeps the stronger invariant**: with `Depths` as
well as `Indexed` before, both hold after, whatever it answers. -/
theorem seq_apply_delete_depths (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (id : UInt64) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hs : IdSorted (live nodes count)) (hx : Indexed (live nodes count) index)
    (hd : Depths (live nodes count) index) (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ r nodes' index', seq_apply_delete nodes count index id fuel = some (r, nodes', index') ∧
      live nodes' count = (live nodes count).map (markId id) ∧
      Indexed (live nodes' count) index' ∧ Depths (live nodes' count) index' := by
  obtain ⟨r, nodes', index', heq, _, _, hlive, hind, hnot, hheld⟩ :=
    seq_apply_delete_spec nodes count index id hn hi hc hcap hs hx fuel hf
  refine ⟨r, nodes', index', heq, hlive, hind, ?_⟩
  by_cases hh : Holds (live nodes count) id
  · obtain ⟨a, ha, _, hwas, hvis⟩ := hheld hh
    cases hdel : isDeleted (nodes.getD a default)
    · obtain ⟨_, _, q, hq, _, hi'⟩ := hvis hdel
      rw [hlive, hi']
      exact depths_bury _ _ hd hx.fits _ (markId_keeps id) q (by omega)
    · obtain ⟨_, hn', hi'⟩ := hwas hdel
      rw [hi', hn']; exact hd
  · obtain ⟨_, hn', hi'⟩ := hnot hh
    rw [hi', hn']; exact hd

/-- **`seq_delete` keeps the stronger invariant.** -/
theorem seq_delete_depths (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (vv : Array UInt64) (position : UInt32) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat ≤ nodes.size) (hcap : nodes.size ≤ cap index)
    (hv : SeqValid (live nodes count) vv) (hx : Indexed (live nodes count) index)
    (hd : Depths (live nodes count) index)
    (hp : position.toNat < (doc (live nodes count)).length) (fuel : Nat)
    (hf : count.toNat + 1 < fuel) :
    ∃ id nodes' index', seq_delete nodes count index position fuel = some (.Ok id, nodes', index') ∧
      SeqValid (live nodes' count) vv ∧ Indexed (live nodes' count) index' ∧
      Depths (live nodes' count) index' ∧
      doc (live nodes' count) = (doc (live nodes count)).eraseIdx position.toNat := by
  obtain ⟨id, nodes', index', heq, _, _, _, hlive, hv', hx', hdoc, q, hq, hi'⟩ :=
    seq_delete_spec nodes count index vv position hn hi hc hcap hv hx hp fuel hf
  refine ⟨id, nodes', index', heq, hv', hx', ?_, hdoc⟩
  rw [hlive, hi']
  exact depths_bury _ _ hd hx.fits _ (markId_keeps id) q (by omega)

end Oak.Stdlib.Crdt.SeqRefinement
