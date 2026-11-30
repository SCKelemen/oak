import Oak.Stdlib.CrdtSeqTreeRefinement
import Oak.Stdlib.CrdtSeqPlaceRefinement

/-!
# Oak.Stdlib.CrdtSeqInsertRefinement — the index after an insert, and the slot searches

Between the code-level statement of `seq_place`
(`CrdtSeqPlaceRefinement.lean`), the model of the order with its depth
columns (`CrdtSeqTreeRefinement.lean`) and the insert theorems
(`CrdtSeqApplyRefinement.lean`).

* `Depths nodes index`, the invariant of the two depth columns: slot `q`
  of each column holds the column of the `q`-th entry of the annotated
  order `orderC`, and the order is complete at depth `len(nodes)` (walking
  deeper adds nothing). The inserts need it with `Indexed`. A deletion
  keeps it (`depths_bury`).
* `Placed`, what `seq_place` leaves on the live nodes
  (`seq_place_placed`), and **`placed_indexed`**: on a valid state whose
  index satisfies `Indexed` and `Depths`, placing a well-formed new node
  whose parent is held, at the slot and with the columns of `leafPlace`,
  gives an index that satisfies both for the new nodes, and the order is
  the old one with the node at that slot (`order_insert` for the annotated
  order). `valid_insert`: the state stays valid. `doc_insert`: the
  document gains the node's value at the rank of the slot.
* `seq_right_slot_spec` and `seq_left_slot_spec`: the two searches return
  what `scan` returns on the entries after the parent's slot, and on the
  reversed entries before it.

The `deep` clause of `Depths` holds on every valid state (`order_deep`,
`CrdtSeqShapeRefinement.lean`: no node the traversal reaches is deeper
than the node count); it is kept in the structure because the theorems
here predate that proof. `seq_index` establishes both invariants
(`CrdtSeqIndexRefinement.lean`).
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## The depth columns in the invariant -/

/-- **The invariant of the two depth columns**, which the inserts read:
slot `q` of the right-child column and of the left-child column holds the
columns of the `q`-th entry of the annotated order (`orderC`), and the
order is complete at depth `len(nodes)`: walking deeper adds nothing. -/
structure Depths (nodes : Array SeqNode) (index : Array UInt32) : Prop where
  cols : ∀ q, q < nodes.size → ∃ e, (orderC (children nodes) nodes.size)[q]? = some e ∧
    (rWord index q).toNat = e.2.1 ∧ (lWord index q).toNat = e.2.2
  deep : ∀ f, nodes.size ≤ f → orderC (children nodes) f = orderC (children nodes) nodes.size

theorem children_map_fun (m : SeqNode → SeqNode) (hm : KeepsShape m) (nodes : Array SeqNode) :
    children (nodes.map m) = fun p t => (children nodes p t).map m := by
  funext p t
  exact children_map m hm nodes p t

/-- **A deletion keeps the depth columns**: marking nodes and burying a
slot touch neither column, and the order keeps its shape. -/
theorem depths_bury (nodes : Array SeqNode) (index : Array UInt32) (hd : Depths nodes index)
    (hfit : nodes.size ≤ cap index) (m : SeqNode → SeqNode) (hm : KeepsShape m) (q : Nat)
    (hq : q < cap index) : Depths (nodes.map m) (buried index q) := by
  have hsz : (nodes.map m).size = nodes.size := Array.size_map ..
  refine ⟨?_, ?_⟩
  · intro q' hq'
    rw [hsz] at hq' ⊢
    obtain ⟨e, he, h1, h2⟩ := hd.cols q' hq'
    refine ⟨(m e.1, e.2), ?_, ?_, ?_⟩
    · rw [children_map_fun m hm, orderC_map m hm.id, List.getElem?_map, he]; rfl
    · unfold rWord
      rw [buried_cap, buried_getD index q hq, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact h1
    · unfold lWord
      rw [buried_cap, buried_getD index q hq, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact h2
  · intro f hf
    rw [hsz] at hf ⊢
    rw [children_map_fun m hm, orderC_map m hm.id, orderC_map m hm.id, hd.deep f hf]

/-! ## The state after `seq_place`, in the model -/

/-- What `seq_place` leaves, on the live nodes: the node `x` at its sorted
array position `a`, the order column renumbered and opened at slot `k`
for it, the depth columns opened at `k` for `r` and `l`, and the counts
kept. -/
structure Placed (N N' : Array SeqNode) (index index' : Array UInt32) (x : SeqNode) (k a : Nat)
    (r l : UInt32) : Prop where
  size : N'.size = N.size + 1
  isize : index'.size = index.size
  ale : a ≤ N.size
  below : ∀ p, p < a → idAt N p < x.id_
  above : ∀ p, a ≤ p → p < N.size → x.id_ < idAt N p
  keep : ∀ p, p < a → N'.getD p default = N.getD p default
  new : N'.getD a default = x
  shift : ∀ p, a ≤ p → p < N.size → N'.getD (p + 1) default = N.getD p default
  count : (index'.getD 0 0).toNat = N.size + 1
  visible : (index'.getD 1 0).toNat = (index.getD 1 0).toNat + (if isDeleted x then 0 else 1)
  before : ∀ q, q < k → slotWord index' q = bump a (slotWord index q) ∧
    rWord index' q = rWord index q ∧ lWord index' q = lWord index q
  atk : slotAt (slotWord index' k) = a ∧ slotGone (slotWord index' k) = isDeleted x ∧
    rWord index' k = r ∧ lWord index' k = l
  after : ∀ q, k < q → q ≤ N.size → slotWord index' q = bump a (slotWord index (q - 1)) ∧
    rWord index' q = rWord index (q - 1) ∧ lWord index' q = lWord index (q - 1)
  blocks : ∀ b, b * 256 < N.size + 1 → (index'.getD (2 + 3 * cap index + b) 0).toNat =
    liveUpTo index' (min (N.size + 1) (b * 256 + 256)) - liveUpTo index' (b * 256)

theorem toList_getD (A : Array SeqNode) (i : Nat) (hi : i < A.size) :
    A.toList[i]? = some (A.getD i default) := by
  rw [getD_getElem A i default hi]
  simp [hi]

/-- The live nodes after the placement, as a list. -/
theorem Placed.toList {N N' : Array SeqNode} {index index' : Array UInt32} {x : SeqNode} {k a : Nat}
    {r l : UInt32} (hp : Placed N N' index index' x k a r l) :
    N'.toList = N.toList.take a ++ x :: N.toList.drop a := by
  have hale := hp.ale
  apply List.ext_getElem?
  intro i
  have hlen : (N.toList.take a).length = a := by rw [List.length_take, Array.length_toList]; omega
  by_cases hi : i < N.size + 1
  · rw [toList_getD N' i (by rw [hp.size]; exact hi)]
    by_cases h1 : i < a
    · rw [List.getElem?_append_left (by rw [hlen]; exact h1), List.getElem?_take, if_pos h1,
        toList_getD N i (by omega), hp.keep i h1]
    · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      by_cases h2 : i = a
      · subst h2
        rw [Nat.sub_self, hp.new]; rfl
      · obtain ⟨j, hj⟩ : ∃ j, i = a + j + 1 := ⟨i - a - 1, by omega⟩
        subst hj
        rw [show a + j + 1 - a = j + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
          toList_getD N (a + j) (by omega), hp.shift (a + j) (by omega) (by omega)]
  · rw [List.getElem?_eq_none (by rw [Array.length_toList, hp.size]; omega),
      List.getElem?_eq_none (by
        rw [List.length_append, hlen, List.length_cons, List.length_drop, Array.length_toList]
        omega)]

theorem dotSeq_zero : dotSeq 0 = 0 := by decide

theorem nodeOk_id_ne (n : SeqNode) (h : NodeOk n) : n.id_ ≠ 0 := by
  intro h0
  apply h.seq
  rw [h0]
  exact dotSeq_zero

/-- An entry of the annotated order is the node its slot names. -/
theorem entry_node (N : Array SeqNode) (index : Array UInt32) (hx : IndexReads N index) (q : Nat)
    (e : Entry) (he : (orderC (children N) N.size)[q]? = some e) :
    q < N.size ∧ e.1 = N.getD (slotAt (slotWord index q)) default := by
  have hmap : (order N)[q]? = some e.1 := by
    rw [← orderC_fst N, List.getElem?_map, he]; rfl
  have hq : q < N.size := by
    apply Classical.byContradiction
    intro hge
    rw [List.getElem?_eq_none (by rw [hx.rooted]; omega)] at hmap
    exact absurd hmap (by simp)
  refine ⟨hq, ?_⟩
  rw [(hx.slot q hq).2.1] at hmap
  exact (Option.some.inj hmap).symm

theorem orderC_length (N : Array SeqNode) (index : Array UInt32) (hx : IndexReads N index) :
    (orderC (children N) N.size).length = N.size := by
  have := congrArg List.length (orderC_fst N)
  rw [List.length_map, hx.rooted] at this
  exact this

/-- **The annotated order after the placement**, at every depth that
covers the new node count: the old one with the new node's entry at the
slot and with the columns of `leafPlace`. -/
theorem order_insert (N N' : Array SeqNode) (vv : Array UInt64) (index index' : Array UInt32)
    (x : SeqNode) (k a : Nat) (r l : UInt32) (hv : SeqValid N vv) (hx : Indexed N index)
    (hd : Depths N index) (hp : Placed N N' index index' x k a r l) (hok : NodeOk x)
    (hfresh : ¬ Holds N x.id_) (hpar : x.parent = 0 ∨ Holds N x.parent) (F : Nat)
    (hF : N.size + 1 ≤ F) :
    orderC (children N') F = insLeaf x (orderC (children N) N.size) ∧
      (leafPlace x (orderC (children N) N.size)).1 ≤ N.size := by
  have hlist := hp.toList
  have hOlen := orderC_length N index hx.toIndexReads
  have hmem : ∀ n, n ∈ N.toList → ∃ p, p < N.size ∧ n = N.getD p default := by
    intro n hn
    obtain ⟨p, hpn⟩ := List.mem_iff_getElem?.mp hn
    have hpl : p < N.size := by
      apply Classical.byContradiction
      intro hge
      rw [List.getElem?_eq_none (by rw [Array.length_toList]; omega)] at hpn
      exact absurd hpn (by simp)
    rw [toList_getD N p hpl] at hpn
    exact ⟨p, hpl, (Option.some.inj hpn).symm⟩
  have hsplitN : ∀ p t, children N p t =
      (N.toList.take a).filter (fun n => n.parent == p && isRight n == t) ++
        (N.toList.drop a).filter (fun n => n.parent == p && isRight n == t) := by
    intro p t
    unfold children
    rw [← List.filter_append, List.take_append_drop]
  have hsplitN' : ∀ p t, children N' p t =
      (N.toList.take a).filter (fun n => n.parent == p && isRight n == t) ++
        (x :: N.toList.drop a).filter (fun n => n.parent == p && isRight n == t) := by
    intro p t
    unfold children
    rw [hlist, List.filter_append]
  have key := orderC_insert (children N) (children N') x
    ((N.toList.take a).filter (fun n => n.parent == x.parent && isRight n == isRight x))
    ((N.toList.drop a).filter (fun n => n.parent == x.parent && isRight n == isRight x)) F
    (by
      intro p t hne
      rw [hsplitN, hsplitN', List.filter_cons, if_neg]
      intro h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      exact hne ⟨h.1.symm, h.2.symm⟩)
    (hsplitN _ _)
    (by rw [hsplitN', List.filter_cons, if_pos (by simp)])
    (by
      intro n hn
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp hn).1
      rw [List.getElem?_take] at hi
      by_cases hia : i < a
      · rw [if_pos hia, toList_getD N i (by have := hp.ale; omega)] at hi
        rw [← Option.some.inj hi]
        exact hp.below i hia
      · rw [if_neg hia] at hi; exact absurd hi (by simp))
    (by
      intro n hn
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp hn).1
      rw [List.getElem?_drop] at hi
      have hil : a + i < N.size := by
        apply Classical.byContradiction
        intro hge
        rw [List.getElem?_eq_none (by rw [Array.length_toList]; omega)] at hi
        exact absurd hi (by simp)
      rw [toList_getD N (a + i) hil] at hi
      rw [← Option.some.inj hi]
      exact hp.above (a + i) (by omega) hil)
    (by
      intro t
      rw [hsplitN', ← List.filter_append]
      apply List.filter_eq_nil_iff.mpr
      intro n hn
      rw [Bool.and_eq_true, beq_iff_eq]
      intro h
      rcases List.mem_append.mp hn with h1 | h1
      · obtain ⟨p, hpl, rfl⟩ := hmem n (List.mem_of_mem_take h1)
        rcases hv.parent p hpl with h0 | hh
        · rw [h.1] at h0; exact nodeOk_id_ne x hok h0
        · rw [h.1] at hh; exact hfresh hh
      · rcases List.mem_cons.mp h1 with h2 | h2
        · rw [h2] at h; exact hok.parent_ne h.1
        · obtain ⟨p, hpl, rfl⟩ := hmem n (List.mem_of_mem_drop h2)
          rcases hv.parent p hpl with h0 | hh
          · rw [h.1] at h0; exact nodeOk_id_ne x hok h0
          · rw [h.1] at hh; exact hfresh hh)
    (by
      unfold children
      apply List.filter_eq_nil_iff.mpr
      intro n hn
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      intro h
      obtain ⟨p, hpl, rfl⟩ := hmem n hn
      exact ((hv.node p hpl).left_shape h.2).1 h.1)
    (by
      intro h0
      cases hr : isRight x
      · exact absurd h0 (hok.left_shape hr).1
      · rfl)
    (by
      rw [hd.deep F (by omega)]
      rcases hpar with h0 | ⟨j, hj, hjid⟩
      · rw [cnt_cons, if_pos (by rw [h0]; rfl)]
        have : cnt x.parent (orderC (children N) N.size) = 0 := by
          rw [cnt_zero]
          intro e he hid
          obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
          obtain ⟨hql, hen⟩ := entry_node N index hx.toIndexReads q e hq
          rw [hen, h0] at hid
          exact nodeOk_id_ne _ (hv.node _ (hx.slot q hql).1) hid
        omega
      · obtain ⟨p, hpl, hpa, huniq⟩ := hx.once j hj
        apply cnt_one_of_unique x.parent _ (p + 1) (by rw [List.length_cons, hOlen]; omega)
        intro q e hq
        cases q with
        | zero =>
          rw [List.getElem?_cons_zero] at hq
          rw [← Option.some.inj hq]
          constructor
          · intro h
            have : idAt N j = 0 := by rw [hjid, ← h]; rfl
            exact absurd this (nodeOk_id_ne _ (hv.node j hj))
          · intro h; omega
        | succ q =>
          rw [List.getElem?_cons_succ] at hq
          obtain ⟨hql, hen⟩ := entry_node N index hx.toIndexReads q e hq
          rw [hen, ← hjid]
          constructor
          · intro h
            have := hv.sorted.inj _ _ (hx.slot q hql).1 hj h
            rw [huniq q hql this]
          · intro h
            have hqp : q = p := by omega
            rw [hqp, hpa])
    (by
      intro e he
      rw [hd.deep F (by omega)] at he
      have := orderC_depth _ _ e he
      omega)
    (by omega)
  rw [hd.deep F (by omega)] at key
  rw [hOlen] at key
  exact key

theorem insAt_getElem? (O : List Entry) (k : Nat) (e : Entry) (hk : k ≤ O.length) (q : Nat) :
    (O.take k ++ e :: O.drop k)[q]? =
      if q < k then O[q]? else if q = k then some e else O[q - 1]? := by
  have hlen : (O.take k).length = k := by rw [List.length_take]; omega
  by_cases h1 : q < k
  · rw [if_pos h1, List.getElem?_append_left (by rw [hlen]; exact h1), List.getElem?_take, if_pos h1]
  · rw [if_neg h1, List.getElem?_append_right (by rw [hlen]; omega), hlen]
    by_cases h2 : q = k
    · rw [if_pos h2, h2, Nat.sub_self]; rfl
    · rw [if_neg h2]
      obtain ⟨j, hj⟩ : ∃ j, q = k + j + 1 := ⟨q - k - 1, by omega⟩
      subst hj
      rw [show k + j + 1 - k = j + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        show k + j + 1 - 1 = k + j by omega]

/-- **The index after `seq_place` satisfies the invariant.** On a valid
state whose index satisfies `Indexed` and `Depths`, placing a well-formed
new node whose parent is held, at the slot and with the columns of
`leafPlace`, gives an index that satisfies both for the new nodes, and
the order is the old one with the node at that slot. -/
theorem placed_indexed (N N' : Array SeqNode) (vv : Array UInt64) (index index' : Array UInt32)
    (x : SeqNode) (k a : Nat) (r l : UInt32) (hv : SeqValid N vv) (hx : Indexed N index)
    (hd : Depths N index) (hp : Placed N N' index index' x k a r l) (hok : NodeOk x)
    (hfresh : ¬ Holds N x.id_) (hpar : x.parent = 0 ∨ Holds N x.parent)
    (hsmall : N.size < cap index)
    (hk : k = (leafPlace x (orderC (children N) N.size)).1)
    (hr : r.toNat = (leafPlace x (orderC (children N) N.size)).2.1)
    (hl : l.toNat = (leafPlace x (orderC (children N) N.size)).2.2) :
    Indexed N' index' ∧ Depths N' index' ∧
      order N' = (order N).take k ++ x :: (order N).drop k ∧ k ≤ N.size := by
  have hins := order_insert N N' vv index index' x k a r l hv hx hd hp hok hfresh hpar
  have hkle : k ≤ N.size := by rw [hk]; exact (hins _ (Nat.le_refl _)).2
  have hOlen := orderC_length N index hx.toIndexReads
  have hO' : ∀ F, N.size + 1 ≤ F → orderC (children N') F =
      (orderC (children N) N.size).take k ++ (x, r.toNat, l.toNat) :: (orderC (children N) N.size).drop k := by
    intro F hF
    rw [(hins F hF).1, hk, hr, hl]; rfl
  have hord : order N' = (order N).take k ++ x :: (order N).drop k := by
    rw [← orderC_fst N', hp.size, hO' _ (Nat.le_refl _), List.map_append, List.map_cons,
      List.map_take, List.map_drop, orderC_fst]
  have hcap : cap index' = cap index := by unfold cap; rw [hp.isize]
  have hbound : ∀ q, q < N.size → slotAt (slotWord index q) < 2147483647 := by
    intro q hq
    have := (hx.slot q hq).1
    have := hv.slots
    omega
  -- the node a renumbered slot word names
  have hb : ∀ q0, q0 < N.size →
      slotAt (bump a (slotWord index q0)) < N.size + 1 ∧
      N'.getD (slotAt (bump a (slotWord index q0))) default =
        N.getD (slotAt (slotWord index q0)) default ∧
      slotGone (bump a (slotWord index q0)) = slotGone (slotWord index q0) := by
    intro q0 hq0
    have hs := (hx.slot q0 hq0).1
    rw [slotAt_bump a _ (hbound q0 hq0), slotGone_bump a _ (hbound q0 hq0)]
    by_cases hle : a ≤ slotAt (slotWord index q0)
    · rw [if_pos hle]
      exact ⟨by omega, hp.shift _ hle hs, rfl⟩
    · rw [if_neg hle]
      exact ⟨by omega, hp.keep _ (by omega), rfl⟩
  have hordget : ∀ q, (order N')[q]? =
      if q < k then (order N)[q]? else if q = k then some x else (order N)[q - 1]? := by
    intro q
    have hlen : ((order N).take k).length = k := by rw [List.length_take, hx.rooted]; omega
    rw [hord]
    by_cases h1 : q < k
    · rw [if_pos h1, List.getElem?_append_left (by rw [hlen]; exact h1), List.getElem?_take, if_pos h1]
    · rw [if_neg h1, List.getElem?_append_right (by rw [hlen]; omega), hlen]
      by_cases h2 : q = k
      · rw [if_pos h2, h2, Nat.sub_self]; rfl
      · rw [if_neg h2]
        obtain ⟨j, hj⟩ : ∃ j, q = k + j + 1 := ⟨q - k - 1, by omega⟩
        subst hj
        rw [show k + j + 1 - k = j + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
          show k + j + 1 - 1 = k + j by omega]
  have hslot : ∀ q, q < N'.size → slotAt (slotWord index' q) < N'.size ∧
      (order N')[q]? = some (N'.getD (slotAt (slotWord index' q)) default) ∧
      slotGone (slotWord index' q) = isDeleted (N'.getD (slotAt (slotWord index' q)) default) := by
    intro q hq
    rw [hp.size] at hq ⊢
    rw [hordget q]
    by_cases h1 : q < k
    · obtain ⟨c1, c2, c3⟩ := hb q (by omega)
      obtain ⟨_, d2, d3⟩ := hx.slot q (by omega)
      rw [if_pos h1, (hp.before q h1).1, c2, c3]
      exact ⟨c1, d2, d3⟩
    · rw [if_neg h1]
      by_cases h2 : q = k
      · rw [if_pos h2, h2, hp.atk.1, hp.atk.2.1, hp.new]
        exact ⟨by have := hp.ale; omega, rfl, rfl⟩
      · obtain ⟨c1, c2, c3⟩ := hb (q - 1) (by omega)
        obtain ⟨_, d2, d3⟩ := hx.slot (q - 1) (by omega)
        rw [if_neg h2, (hp.after q (by omega) (by omega)).1, c2, c3]
        exact ⟨c1, d2, d3⟩
  have hrooted : (order N').length = N'.size := by
    rw [hord, hp.size, List.length_append, List.length_take, List.length_cons, List.length_drop,
      hx.rooted]
    omega
  have hgone : ∀ q, q < N.size + 1 → slotGone (slotWord index' q) =
      if q < k then slotGone (slotWord index q) else if q = k then isDeleted x
      else slotGone (slotWord index (q - 1)) := by
    intro q hq
    by_cases h1 : q < k
    · rw [if_pos h1, (hp.before q h1).1, (hb q (by omega)).2.2]
    · rw [if_neg h1]
      by_cases h2 : q = k
      · rw [if_pos h2, h2, hp.atk.2.1]
      · rw [if_neg h2, (hp.after q (by omega) (by omega)).1, (hb (q - 1) (by omega)).2.2]
  have hlive := liveUpTo_placed index index' k N.size (isDeleted x) (fun q hq => hgone q (by omega))
  have hreads : IndexReads N' index' := by
    refine ⟨by rw [hp.isize]; exact hx.head, by rw [hcap, hp.size]; omega,
      by rw [hp.count, hp.size], hrooted, hslot, ?_⟩
    rw [← valsOf_slots _ _ hrooted hslot, valsOf_length, hp.size, hp.visible, hx.visible,
      ← liveUpTo_doc N index hx.toIndexReads, hlive _ (Nat.le_refl _),
      if_neg (show ¬ N.size + 1 ≤ k by omega), Nat.add_sub_cancel]
  refine ⟨⟨hreads, ?_, ?_⟩, ⟨?_, ?_⟩, hord, hkle⟩
  · -- every node is named by exactly one slot
    intro a' ha'
    rw [hp.size] at ha' ⊢
    have hsrc : ∀ q', q' < N.size + 1 → q' ≠ k → ∃ q0, q0 < N.size ∧
        (q0 = if q' < k then q' else q' - 1) ∧
        slotWord index' q' = bump a (slotWord index q0) := by
      intro q' hq' hne
      by_cases hlt : q' < k
      · exact ⟨q', by omega, by rw [if_pos hlt], (hp.before q' hlt).1⟩
      · exact ⟨q' - 1, by omega, by rw [if_neg hlt], (hp.after q' (by omega) (by omega)).1⟩
    by_cases haa : a' = a
    · refine ⟨k, by omega, by rw [haa]; exact hp.atk.1, ?_⟩
      intro q' hq' hqa
      apply Classical.byContradiction
      intro hne
      obtain ⟨q0, hq0, _, hwq⟩ := hsrc q' hq' hne
      rw [hwq, slotAt_bump a _ (hbound q0 hq0)] at hqa
      split at hqa <;> omega
    · obtain ⟨a0, ha0, hbump⟩ : ∃ a0, a0 < N.size ∧ (if a ≤ a0 then a0 + 1 else a0) = a' := by
        have hale := hp.ale
        by_cases hlt : a' < a
        · exact ⟨a', by omega, by rw [if_neg (show ¬ a ≤ a' by omega)]⟩
        · exact ⟨a' - 1, by omega, by rw [if_pos (show a ≤ a' - 1 by omega)]; omega⟩
      obtain ⟨q0, hq0, hq0a, huniq⟩ := hx.once a0 ha0
      have hbq : ∀ q1, q1 < N.size →
          (slotAt (bump a (slotWord index q1)) = a' ↔ slotAt (slotWord index q1) = a0) := by
        intro q1 hq1
        rw [slotAt_bump a _ (hbound q1 hq1)]
        constructor
        · intro h; split at h <;> split at hbump <;> omega
        · intro h; rw [h]; exact hbump
      have hback : ∀ q', q' < N.size + 1 → slotAt (slotWord index' q') = a' →
          q' ≠ k ∧ (if q' < k then q' else q' - 1) = q0 := by
        intro q' hq' hqa
        have hne : q' ≠ k := by
          intro h; rw [h, hp.atk.1] at hqa; exact haa hqa.symm
        obtain ⟨q1, hq1, hq1e, hwq⟩ := hsrc q' hq' hne
        rw [hwq] at hqa
        have := huniq q1 hq1 ((hbq q1 hq1).mp hqa)
        exact ⟨hne, by rw [← hq1e]; exact this⟩
      by_cases hlt : q0 < k
      · refine ⟨q0, by omega, by rw [(hp.before q0 hlt).1]; exact (hbq q0 hq0).mpr hq0a, ?_⟩
        intro q' hq' hqa
        obtain ⟨hne, hq⟩ := hback q' hq' hqa
        split at hq <;> omega
      · refine ⟨q0 + 1, by omega, ?_, ?_⟩
        · rw [(hp.after (q0 + 1) (by omega) (by omega)).1, Nat.add_sub_cancel]
          exact (hbq q0 hq0).mpr hq0a
        · intro q' hq' hqa
          obtain ⟨hne, hq⟩ := hback q' hq' hqa
          split at hq <;> omega
  · intro b hb'
    rw [hp.size] at hb' ⊢
    rw [hcap]
    exact hp.blocks b hb'
  · -- the depth columns
    intro q hq
    rw [hp.size] at hq ⊢
    rw [hO' _ (Nat.le_refl _), insAt_getElem? _ _ _ (by rw [hOlen]; exact hkle)]
    by_cases h1 : q < k
    · obtain ⟨e, he, e1, e2⟩ := hd.cols q (by omega)
      rw [if_pos h1, (hp.before q h1).2.1, (hp.before q h1).2.2]
      exact ⟨e, he, e1, e2⟩
    · rw [if_neg h1]
      by_cases h2 : q = k
      · rw [if_pos h2, h2, hp.atk.2.2.1, hp.atk.2.2.2]
        exact ⟨_, rfl, rfl, rfl⟩
      · obtain ⟨e, he, e1, e2⟩ := hd.cols (q - 1) (by omega)
        rw [if_neg h2, (hp.after q (by omega) (by omega)).2.1, (hp.after q (by omega) (by omega)).2.2]
        exact ⟨e, he, e1, e2⟩
  · intro f hf
    rw [hp.size] at hf ⊢
    rw [hO' f hf, hO' _ (Nat.le_refl _)]

/-- The number of visible slots before slot `m` is the number of visible
nodes among the first `m` of the order. -/
theorem liveUpTo_countP (N : Array SeqNode) (index : Array UInt32) (hx : IndexReads N index) :
    ∀ m, m ≤ N.size → liveUpTo index m = ((order N).take m).countP (fun n => !isDeleted n) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    obtain ⟨_, h2, h3⟩ := hx.slot m (by omega)
    show liveUpTo index m + _ = _
    rw [ih (by omega), List.take_add_one, List.countP_append, h2, h3]
    congr 1
    generalize N.getD (slotAt (slotWord index m)) default = nd
    cases hdel : isDeleted nd <;> simp [hdel]

/-- **The document after an insert**: the new value at the rank of its
slot among the visible elements, or nothing when the node arrives
deleted. -/
theorem doc_insert (N N' : Array SeqNode) (x : SeqNode) (k : Nat)
    (hord : order N' = (order N).take k ++ x :: (order N).drop k) :
    doc N' = (doc N).take (((order N).take k).countP (fun n => !isDeleted n)) ++
      (if isDeleted x then [] else [x.value]) ++
      (doc N).drop (((order N).take k).countP (fun n => !isDeleted n)) := by
  have hD : doc N = (((order N).take k).filter (fun n => !isDeleted n)).map (·.value) ++
      (((order N).drop k).filter (fun n => !isDeleted n)).map (·.value) := by
    unfold doc
    rw [← List.map_append, ← List.filter_append, List.take_append_drop]
  have hlen : ((((order N).take k).filter (fun n => !isDeleted n)).map (·.value)).length =
      ((order N).take k).countP (fun n => !isDeleted n) := by
    rw [List.length_map, List.countP_eq_length_filter]
  rw [hD, List.take_left' hlen, List.drop_left' hlen]
  unfold doc
  rw [hord, List.filter_append, List.filter_cons, List.map_append]
  cases isDeleted x <;> simp

/-- `seq_place_spec` on the live nodes. -/
theorem seq_place_placed (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32) (k : UInt32)
    (node : SeqNode) (r l : UInt32) (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32)
    (hc : count.toNat < nodes.size) (hcap : nodes.size ≤ cap index)
    (hs : IdSorted (live nodes count)) (hfresh : ¬ Holds (live nodes count) node.id_)
    (hx : Indexed (live nodes count) index) (hk : k.toNat ≤ count.toNat) (fuel : Nat)
    (hf : count.toNat + 2 < fuel) :
    ∃ nodes' index' a, seq_place nodes count index (capWord index) k node r l fuel =
        some ((), nodes', index') ∧
      nodes'.size = nodes.size ∧ index'.size = index.size ∧
      Placed (live nodes count) (live nodes' (count + 1)) index index' node k.toNat a r l := by
  obtain ⟨nodes', index', a, heq, hsz, hisz, hale, hbelow, habove, hkeep, hnew, hshift, hcount, hvis,
    hbefore, hat1, hat2, hat3, hat4, hafter, hblocks⟩ :=
    seq_place_spec nodes count index k node r l hn hi hc hcap hs hfresh hx hk fuel hf
  have hc1 : (count + 1).toNat = count.toNat + 1 := toNat_succ count (by omega)
  have hL := live_size nodes count (by omega)
  have hL' : (live nodes' (count + 1)).size = count.toNat + 1 := by
    rw [live_size nodes' (count + 1) (by rw [hc1, hsz]; omega), hc1]
  have hg : ∀ p, p < count.toNat → (live nodes count).getD p default = nodes.getD p default :=
    fun p hp => getD_live nodes count (by omega) p hp
  have hg' : ∀ p, p < count.toNat + 1 →
      (live nodes' (count + 1)).getD p default = nodes'.getD p default :=
    fun p hp => getD_live nodes' (count + 1) (by rw [hc1, hsz]; omega) p (by rw [hc1]; exact hp)
  refine ⟨nodes', index', a, heq, hsz, hisz, ⟨by rw [hL', hL], hisz, by rw [hL]; exact hale, ?_, ?_, ?_,
    ?_, ?_, by rw [hL]; exact hcount, hvis, hbefore, ⟨hat1, hat2, hat3, hat4⟩, ?_, ?_⟩⟩
  · intro p hp
    show ((live nodes count).getD p default).id_ < _
    rw [hg p (by omega)]; exact hbelow p hp
  · intro p hp hpn
    rw [hL] at hpn
    show _ < ((live nodes count).getD p default).id_
    rw [hg p hpn]; exact habove p hp hpn
  · intro p hp
    rw [hg' p (by omega), hg p (by omega)]; exact hkeep p hp
  · rw [hg' a (by omega)]; exact hnew
  · intro p hp hpn
    rw [hL] at hpn
    rw [hg' (p + 1) (by omega), hg p hpn]; exact hshift p hp hpn
  · intro q hq hqn
    rw [hL] at hqn
    exact hafter q hq hqn
  · intro b hb
    rw [hL] at hb ⊢
    exact hblocks b hb

/-- **An insert keeps the state valid**: the new node is well formed, its
parent and right origin are held, and the vector covers its id. -/
theorem valid_insert (N N' : Array SeqNode) (vv vv' : Array UInt64) (index index' : Array UInt32)
    (x : SeqNode) (k a : Nat) (r l : UInt32) (hv : SeqValid N vv)
    (hp : Placed N N' index index' x k a r l) (hok : NodeOk x)
    (hpar : x.parent = 0 ∨ Holds N x.parent) (hright : x.right = 0 ∨ Holds N x.right)
    (hslots : N.size + 1 ≤ 2147483647) (hsz : vv'.size = vv.size)
    (hmono : ∀ p, p < vv.size → vv.getD p 0 ≤ vv'.getD p 0)
    (hseqs : ∀ p, p < vv.size → vv'.getD p 0 ≤ DOT_SEQ_MAX)
    (hact : (dotActor x.id_).toNat < vv.size)
    (hseq : dotSeq x.id_ ≤ vv'.getD (dotActor x.id_).toNat 0) : SeqValid N' vv' := by
  have hale := hp.ale
  have hget : ∀ p, p < N.size + 1 → (p < a ∧ N'.getD p default = N.getD p default) ∨
      (p = a ∧ N'.getD p default = x) ∨
      (a < p ∧ p - 1 < N.size ∧ N'.getD p default = N.getD (p - 1) default) := by
    intro p hp'
    by_cases h1 : p < a
    · exact Or.inl ⟨h1, hp.keep p h1⟩
    · by_cases h2 : p = a
      · exact Or.inr (Or.inl ⟨h2, by rw [h2]; exact hp.new⟩)
      · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
        have := hp.shift (p - 1) (by omega) (by omega)
        rwa [show p - 1 + 1 = p by omega] at this
  have hholds : ∀ w, Holds N w → Holds N' w := by
    rintro w ⟨j, hj, hw⟩
    by_cases h1 : j < a
    · exact ⟨j, by rw [hp.size]; omega, by show (N'.getD j default).id_ = w; rw [hp.keep j h1]; exact hw⟩
    · exact ⟨j + 1, by rw [hp.size]; omega, by
        show (N'.getD (j + 1) default).id_ = w
        rw [hp.shift j (by omega) hj]; exact hw⟩
  have hnode : ∀ p, p < N.size + 1 → N'.getD p default = x ∨
      ∃ p0, p0 < N.size ∧ N'.getD p default = N.getD p0 default := by
    intro p hp'
    rcases hget p hp' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h1, h⟩
    · exact Or.inr ⟨p, by omega, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨p - 1, h1, h⟩
  refine ⟨by rw [hsz]; exact hv.actors, by rw [hp.size]; exact hslots,
    fun p hp' => hseqs p (by rw [← hsz]; exact hp'), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp1 hpn
    rw [hp.size] at hpn
    show (N'.getD (p - 1) default).id_ < (N'.getD p default).id_
    rcases hget p hpn with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, h2, e1⟩
    · rw [e1, hp.keep (p - 1) (by omega)]
      exact hv.sorted p hp1 (by omega)
    · rw [e1, hp.keep (p - 1) (by omega)]
      exact hp.below (p - 1) (by omega)
    · rw [e1]
      by_cases h3 : p - 1 = a
      · rw [h3, hp.new]; rw [← h3]; exact hp.above (p - 1) (by omega) h2
      · have := hp.shift (p - 2) (by omega) (by omega)
        rw [show p - 2 + 1 = p - 1 by omega] at this
        rw [this]
        have hs := hv.sorted (p - 1) (by omega) h2
        rwa [show p - 1 - 1 = p - 2 by omega] at hs
  · intro p hp'
    rw [hp.size] at hp'
    rcases hnode p hp' with h | ⟨p0, hp0, h⟩
    · rw [h]; exact hok
    · rw [h]; exact hv.node p0 hp0
  · intro p hp'
    rw [hp.size] at hp'
    show (dotActor (N'.getD p default).id_).toNat < vv'.size ∧
      dotSeq (N'.getD p default).id_ ≤ vv'.getD (dotActor (N'.getD p default).id_).toNat 0
    rcases hnode p hp' with h | ⟨p0, hp0, h⟩
    · rw [h, hsz]; exact ⟨hact, hseq⟩
    · rw [h, hsz]
      obtain ⟨o1, o2⟩ := hv.observed p0 hp0
      exact ⟨o1, UInt64.le_trans o2 (hmono _ o1)⟩
  · intro p hp'
    rw [hp.size] at hp'
    rcases hnode p hp' with h | ⟨p0, hp0, h⟩
    · rw [h]; exact hpar.imp (fun h => h) (hholds _)
    · rw [h]; exact (hv.parent p0 hp0).imp (fun h => h) (hholds _)
  · intro p hp'
    rw [hp.size] at hp'
    rcases hnode p hp' with h | ⟨p0, hp0, h⟩
    · rw [h]; exact hright.imp (fun h => h) (hholds _)
    · rw [h]; exact (hv.right p0 hp0).imp (fun h => h) (hholds _)

/-! ## The slot searches -/

/-- What the searches read of slot `q`: the entry of the order with its
two columns, and the id of the node the slot names. -/
def SlotCols (nodes : Array SeqNode) (index : Array UInt32) (O : List Entry) (n : Nat) : Prop :=
  ∀ q, q < n → ∃ e, O[q]? = some e ∧ (rWord index q).toNat = e.2.1 ∧ (lWord index q).toNat = e.2.2 ∧
    (nodes.getD (slotAt (slotWord index q)) default).id_ = e.1.id_

theorem seq_right_slot_done (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (c depth : UInt32) (id : UInt64) (q start : UInt32) (passed : Bool) (fuel : Nat) :
    seq_right_slot.loop1 nodes count index c depth id q start passed true (fuel + 1) =
      some (q, start, passed, true) := rfl

/-- The loop of `seq_right_slot` is the search `scan` on the entries from
slot `q` on. -/
theorem seq_right_slot_loop (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (c depth : UInt32) (id : UInt64) (O : List Entry) (hOlen : O.length = count.toNat)
    (hc : c.toNat = cap index) (hfit : count.toNat < cap index) (hi : index.size < 2 ^ 32)
    (hcols : SlotCols nodes index O count.toNat) (hdepth : depth.toNat < 2 ^ 32 - 1) (fuel : Nat) :
    ∀ (q start : UInt32) (passed : Bool), q.toNat ≤ count.toNat → count.toNat - q.toNat + 1 < fuel →
    ∃ q' start' passed', seq_right_slot.loop1 nodes count index c depth id q start passed false fuel =
        some (q', start', passed', true) ∧
      start'.toNat = scan true depth.toNat id (O.drop q.toNat) q.toNat start.toNat passed := by
  have hlong := cap_long index (by omega)
  have hd1 : (depth + 1).toNat = depth.toNat + 1 := toNat_succ depth (by omega)
  induction fuel with
  | zero => intro q start passed _ hf; omega
  | succ fuel ih =>
    intro q start passed hq hf
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold seq_right_slot.loop1
    simp only [Bool.not_false, ↓reduceIte, seq_r, seq_l, seq_o, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    by_cases hqc : q.toNat = count.toNat
    · have hqe : (q == count) = true := by rw [beq_iff_eq]; exact UInt32.toNat.inj hqc
      simp only [hqe, Bool.true_or, ↓reduceIte, Option.bind_some, seq_right_slot_done]
      refine ⟨_, _, _, rfl, ?_⟩
      rw [List.drop_of_length_le (by omega)]; rfl
    · have hqlt : q.toNat < count.toNat := by omega
      have hqe : (q == count) = false := beq_false_of_ne (fun h => hqc (by rw [h]))
      obtain ⟨e, he, e1, e2, e3⟩ := hcols q.toNat hqlt
      have hdrop : O.drop q.toNat = e :: O.drop (q.toNat + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1
        have := List.getElem?_eq_getElem (l := O) (i := q.toNat) (by omega)
        rw [he] at this
        exact (Option.some.inj this).symm
      have hr : index.getD (SEQ_HEAD + c + c - 1 - q).toNat 0 = rWord index q.toNat := by
        rw [seqr_toNat c q (by omega) (by omega), hc]; rfl
      have hl : index.getD (SEQ_HEAD + c + c + c - 1 - q).toNat 0 = lWord index q.toNat := by
        rw [seql_toNat c q (by omega) (by omega), hc]; rfl
      have ho : (index.getD (SEQ_HEAD + c - 1 - q).toNat 0 &&& SEQ_SLOT).toNat =
          slotAt (slotWord index q.toNat) := by
        rw [seqo_toNat c q (by omega) (by omega), hc]; rfl
      have hq1 : (q + 1).toNat = q.toNat + 1 := toNat_succ q (by omega)
      rw [hdrop, scan_cons]
      simp only [hqe, Bool.false_or, hr, hl, ho, e3]
      show ∃ (q' start' : UInt32) (passed' : Bool), _ ∧ start'.toNat =
        if e.2.1 ≤ depth.toNat then q.toNat
        else if e.2.1 = depth.toNat + 1 then
          if e.2.2 < depth.toNat + 1 then
            if decide (id < e.1.id_) = true then (if passed = true then q.toNat else start.toNat)
            else scan true depth.toNat id (O.drop (q.toNat + 1)) (q.toNat + 1)
              (if passed = true then q.toNat else start.toNat) true
          else scan true depth.toNat id (O.drop (q.toNat + 1)) (q.toNat + 1)
            (if passed = true then q.toNat else start.toNat) false
        else scan true depth.toNat id (O.drop (q.toNat + 1)) (q.toNat + 1) start.toNat passed
      rw [← e1, ← e2]
      generalize rWord index q.toNat = rW
      generalize lWord index q.toNat = lW
      by_cases hA : rW ≤ depth
      · have hA' : rW.toNat ≤ depth.toNat := UInt32.le_iff_toNat_le.mp hA
        simp only [hA, decide_true, ↓reduceIte, Option.bind_some, seq_right_slot_done]
        refine ⟨_, _, _, rfl, ?_⟩
        rw [if_pos hA']
      · have hA' : ¬ rW.toNat ≤ depth.toNat := fun h => hA (UInt32.le_iff_toNat_le.mpr h)
        have hAd : decide (rW ≤ depth) = false := decide_eq_false hA
        rw [if_neg hA']
        by_cases hB : rW = depth + 1
        · have hB' : rW.toNat = depth.toNat + 1 := by rw [hB, hd1]
          have hBb : (rW == depth + 1) = true := by rw [hB]; exact beq_self_eq_true _
          rw [if_pos hB']
          by_cases hC : lW < depth + 1
          · have hC' : lW.toNat < depth.toNat + 1 := by
              rw [← hd1]; exact UInt32.lt_iff_toNat_lt.mp hC
            have hCd : decide (lW < depth + 1) = true := decide_eq_true hC
            rw [if_pos hC']
            by_cases hD : id < e.1.id_
            · have hDd : decide (e.1.id_ > id) = true := decide_eq_true hD
              rw [if_pos (decide_eq_true hD)]
              cases passed <;>
                simp only [hAd, hBb, hCd, hDd, ↓reduceIte, Bool.false_eq_true, Option.bind_some,
                  Bool.not_true, seq_right_slot_done] <;>
                exact ⟨_, _, _, rfl, rfl⟩
            · have hDd : decide (e.1.id_ > id) = false := decide_eq_false hD
              rw [if_neg (show ¬ decide (id < e.1.id_) = true by rw [decide_eq_false hD]; decide)]
              cases passed <;>
                simp only [hAd, hBb, hCd, hDd, ↓reduceIte, Bool.false_eq_true, Option.bind_some,
                  Bool.not_false]
              · obtain ⟨q', s', p', h1, h2⟩ := ih (q + 1) start true (by omega) (by omega)
                exact ⟨q', s', p', h1, by rw [h2, hq1]⟩
              · obtain ⟨q', s', p', h1, h2⟩ := ih (q + 1) q true (by omega) (by omega)
                exact ⟨q', s', p', h1, by rw [h2, hq1]⟩
          · have hC' : ¬ lW.toNat < depth.toNat + 1 := by
              rw [← hd1]; exact fun h => hC (UInt32.lt_iff_toNat_lt.mpr h)
            have hCd : decide (lW < depth + 1) = false := decide_eq_false hC
            rw [if_neg hC']
            cases passed <;>
              simp only [hAd, hBb, hCd, ↓reduceIte, Bool.false_eq_true, Option.bind_some,
                Bool.not_false]
            · obtain ⟨q', s', p', h1, h2⟩ := ih (q + 1) start false (by omega) (by omega)
              exact ⟨q', s', p', h1, by rw [h2, hq1]⟩
            · obtain ⟨q', s', p', h1, h2⟩ := ih (q + 1) q false (by omega) (by omega)
              exact ⟨q', s', p', h1, by rw [h2, hq1]⟩
        · have hB' : ¬ rW.toNat = depth.toNat + 1 := by
            rw [← hd1]; exact fun h => hB (UInt32.toNat.inj h)
          have hBb : (rW == depth + 1) = false := beq_false_of_ne hB
          rw [if_neg hB']
          simp only [hAd, hBb, ↓reduceIte, Bool.false_eq_true, Option.bind_some, Bool.not_false]
          obtain ⟨q', s', p', h1, h2⟩ := ih (q + 1) start passed (by omega) (by omega)
          exact ⟨q', s', p', h1, by rw [h2, hq1]⟩

theorem seq_left_slot_done (nodes : Array SeqNode) (index : Array UInt32)
    (c depth : UInt32) (id : UInt64) (q end_ : UInt32) (passed : Bool) (fuel : Nat) :
    seq_left_slot.loop1 nodes index c depth id q end_ passed true (fuel + 1) =
      some (q, end_, passed, true) := rfl

/-- The loop of `seq_left_slot` is the search `scan` on the entries before
slot `q`, last first, with the offsets counted down from slot `p`. -/
theorem seq_left_slot_loop (nodes : Array SeqNode) (index : Array UInt32)
    (c depth : UInt32) (id : UInt64) (O : List Entry) (n : Nat) (hOlen : O.length = n)
    (hc : c.toNat = cap index) (hfit : n < cap index) (hi : index.size < 2 ^ 32)
    (hcols : SlotCols nodes index O n) (hdepth : depth.toNat < 2 ^ 32 - 1) (p : Nat) (hp : p ≤ n)
    (fuel : Nat) :
    ∀ (q end_ : UInt32) (passed : Bool), q.toNat ≤ end_.toNat → end_.toNat ≤ p →
      q.toNat + 1 < fuel →
    ∃ q' end' passed', seq_left_slot.loop1 nodes index c depth id q end_ passed false fuel =
        some (q', end', passed', true) ∧
      end'.toNat = p - scan false depth.toNat id (O.take q.toNat).reverse (p - q.toNat)
        (p - end_.toNat) passed := by
  have hlong := cap_long index (by omega)
  have hd1 : (depth + 1).toNat = depth.toNat + 1 := toNat_succ depth (by omega)
  induction fuel with
  | zero => intro q end_ passed _ _ hf; omega
  | succ fuel ih =>
    intro q end_ passed hqe hep hf
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold seq_left_slot.loop1
    simp only [Bool.not_false, ↓reduceIte, seq_r, seq_l, seq_o, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    by_cases hq0 : q.toNat = 0
    · have hqe0 : (q == 0) = true := by rw [beq_iff_eq]; exact UInt32.toNat.inj hq0
      simp only [hqe0, Bool.true_or, ↓reduceIte, Option.bind_some, seq_left_slot_done]
      refine ⟨_, _, _, rfl, ?_⟩
      rw [hq0]
      show 0 = p - (p - 0)
      omega
    · have hq1 : (q - 1).toNat = q.toNat - 1 := toNat_pred q (by omega)
      have hqe0 : (q == 0) = false := beq_false_of_ne (fun h => hq0 (by rw [h]; rfl))
      obtain ⟨e, he, e1, e2, e3⟩ := hcols (q.toNat - 1) (by omega)
      have hrev : (O.take q.toNat).reverse = e :: (O.take (q.toNat - 1)).reverse := by
        obtain ⟨m, hm⟩ : ∃ m, q.toNat - 1 = m := ⟨_, rfl⟩
        have hqm : q.toNat = m + 1 := by omega
        rw [hm] at he ⊢
        rw [hqm, List.take_add_one, he, List.reverse_append]
        rfl
      have hr : index.getD (SEQ_HEAD + c + c - 1 - (q - 1)).toNat 0 = rWord index (q.toNat - 1) := by
        rw [seqr_toNat c (q - 1) (by omega) (by omega), hc, hq1]; rfl
      have hl : index.getD (SEQ_HEAD + c + c + c - 1 - (q - 1)).toNat 0 = lWord index (q.toNat - 1) := by
        rw [seql_toNat c (q - 1) (by omega) (by omega), hc, hq1]; rfl
      have ho : (index.getD (SEQ_HEAD + c - 1 - (q - 1)).toNat 0 &&& SEQ_SLOT).toNat =
          slotAt (slotWord index (q.toNat - 1)) := by
        rw [seqo_toNat c (q - 1) (by omega) (by omega), hc, hq1]; rfl
      rw [hrev, scan_cons]
      simp only [hqe0, Bool.false_or, hr, hl, ho, e3]
      show ∃ (q' end' : UInt32) (passed' : Bool), _ ∧ end'.toNat = p -
        if e.2.2 ≤ depth.toNat then p - q.toNat
        else if e.2.2 = depth.toNat + 1 then
          if e.2.1 < depth.toNat + 1 then
            if decide (e.1.id_ < id) = true then
              (if passed = true then p - q.toNat else p - end_.toNat)
            else scan false depth.toNat id (O.take (q.toNat - 1)).reverse (p - q.toNat + 1)
              (if passed = true then p - q.toNat else p - end_.toNat) true
          else scan false depth.toNat id (O.take (q.toNat - 1)).reverse (p - q.toNat + 1)
            (if passed = true then p - q.toNat else p - end_.toNat) false
        else scan false depth.toNat id (O.take (q.toNat - 1)).reverse (p - q.toNat + 1)
          (p - end_.toNat) passed
      rw [← e1, ← e2]
      generalize rWord index (q.toNat - 1) = rW
      generalize lWord index (q.toNat - 1) = lW
      have hoff : p - (q.toNat - 1) = p - q.toNat + 1 := by omega
      by_cases hA : lW ≤ depth
      · have hA' : lW.toNat ≤ depth.toNat := UInt32.le_iff_toNat_le.mp hA
        simp only [hA, decide_true, ↓reduceIte, Option.bind_some, seq_left_slot_done]
        refine ⟨_, _, _, rfl, ?_⟩
        rw [if_pos hA']
        omega
      · have hA' : ¬ lW.toNat ≤ depth.toNat := fun h => hA (UInt32.le_iff_toNat_le.mpr h)
        have hAd : decide (lW ≤ depth) = false := decide_eq_false hA
        rw [if_neg hA']
        by_cases hB : lW = depth + 1
        · have hB' : lW.toNat = depth.toNat + 1 := by rw [hB, hd1]
          have hBb : (lW == depth + 1) = true := by rw [hB]; exact beq_self_eq_true _
          rw [if_pos hB']
          by_cases hC : rW < depth + 1
          · have hC' : rW.toNat < depth.toNat + 1 := by
              rw [← hd1]; exact UInt32.lt_iff_toNat_lt.mp hC
            have hCd : decide (rW < depth + 1) = true := decide_eq_true hC
            rw [if_pos hC']
            by_cases hD : e.1.id_ < id
            · have hDd : decide (e.1.id_ < id) = true := decide_eq_true hD
              rw [if_pos hDd]
              cases passed <;>
                simp only [hAd, hBb, hCd, hDd, ↓reduceIte, Bool.false_eq_true, Option.bind_some,
                  Bool.not_true, seq_left_slot_done] <;>
                exact ⟨_, _, _, rfl, by omega⟩
            · have hDd : decide (e.1.id_ < id) = false := decide_eq_false hD
              rw [if_neg (show ¬ decide (e.1.id_ < id) = true by rw [hDd]; decide)]
              cases passed <;>
                simp only [hAd, hBb, hCd, hDd, ↓reduceIte, Bool.false_eq_true, Option.bind_some,
                  Bool.not_false]
              · obtain ⟨q', s', p', h1, h2⟩ := ih (q - 1) end_ true (by omega) hep (by omega)
                exact ⟨q', s', p', h1, by rw [h2, hq1, hoff]⟩
              · obtain ⟨q', s', p', h1, h2⟩ := ih (q - 1) q true (by omega) (by omega) (by omega)
                exact ⟨q', s', p', h1, by rw [h2, hq1, hoff]⟩
          · have hC' : ¬ rW.toNat < depth.toNat + 1 := by
              rw [← hd1]; exact fun h => hC (UInt32.lt_iff_toNat_lt.mpr h)
            have hCd : decide (rW < depth + 1) = false := decide_eq_false hC
            rw [if_neg hC']
            cases passed <;>
              simp only [hAd, hBb, hCd, ↓reduceIte, Bool.false_eq_true, Option.bind_some,
                Bool.not_false]
            · obtain ⟨q', s', p', h1, h2⟩ := ih (q - 1) end_ false (by omega) hep (by omega)
              exact ⟨q', s', p', h1, by rw [h2, hq1, hoff]⟩
            · obtain ⟨q', s', p', h1, h2⟩ := ih (q - 1) q false (by omega) (by omega) (by omega)
              exact ⟨q', s', p', h1, by rw [h2, hq1, hoff]⟩
        · have hB' : ¬ lW.toNat = depth.toNat + 1 := by
            rw [← hd1]; exact fun h => hB (UInt32.toNat.inj h)
          have hBb : (lW == depth + 1) = false := beq_false_of_ne hB
          rw [if_neg hB']
          simp only [hAd, hBb, ↓reduceIte, Bool.false_eq_true, Option.bind_some, Bool.not_false]
          obtain ⟨q', s', p', h1, h2⟩ := ih (q - 1) end_ passed (by omega) hep (by omega)
          exact ⟨q', s', p', h1, by rw [h2, hq1, hoff]⟩

/-- **`seq_right_slot`** returns the slot the search finds after the
parent's slot (`q0` is 0 for the root and the slot after the parent
otherwise). -/
theorem seq_right_slot_spec (nodes : Array SeqNode) (count : UInt32) (index : Array UInt32)
    (c p depth : UInt32) (id : UInt64) (O : List Entry) (hOlen : O.length = count.toNat)
    (hc : c.toNat = cap index) (hfit : count.toNat < cap index) (hi : index.size < 2 ^ 32)
    (hcols : SlotCols nodes index O count.toNat) (hdepth : depth.toNat < 2 ^ 32 - 1) (q0 : UInt32)
    (hq0 : (if p == SEQ_NONE then (0 : UInt32) else p + 1) = q0) (hq0le : q0.toNat ≤ count.toNat)
    (fuel : Nat) (hf : count.toNat + 1 < fuel) :
    ∃ k, seq_right_slot nodes count index c p depth id fuel = some (k, nodes, index) ∧
      k.toNat = q0.toNat + scan true depth.toNat id (O.drop q0.toNat) 0 0 false := by
  obtain ⟨q', k, p', h1, h2⟩ := seq_right_slot_loop nodes count index c depth id O hOlen hc hfit hi
    hcols hdepth fuel q0 q0 false hq0le (by omega)
  refine ⟨k, ?_, ?_⟩
  · unfold seq_right_slot
    simp only [Option.pure_def, Option.bind_eq_bind, hq0, h1, Option.bind_some]
  · rw [h2]
    have := scan_shift true depth.toNat id (O.drop q0.toNat) 0 0 false q0.toNat
    rw [Nat.zero_add] at this
    rw [this, Nat.add_comm]

/-- **`seq_left_slot`** returns the slot the backward search finds from
the parent's slot `p`. -/
theorem seq_left_slot_spec (nodes : Array SeqNode) (index : Array UInt32)
    (c p depth : UInt32) (id : UInt64) (O : List Entry) (n : Nat) (hOlen : O.length = n)
    (hc : c.toNat = cap index) (hfit : n < cap index) (hi : index.size < 2 ^ 32)
    (hcols : SlotCols nodes index O n) (hdepth : depth.toNat < 2 ^ 32 - 1) (hp : p.toNat ≤ n)
    (fuel : Nat) (hf : n + 1 < fuel) :
    ∃ k, seq_left_slot nodes index c p depth id fuel = some (k, nodes, index) ∧
      k.toNat = p.toNat - scan false depth.toNat id (O.take p.toNat).reverse 0 0 false := by
  obtain ⟨q', k, p', h1, h2⟩ := seq_left_slot_loop nodes index c depth id O n hOlen hc hfit hi
    hcols hdepth p.toNat hp fuel p p false (Nat.le_refl _) (Nat.le_refl _) (by omega)
  refine ⟨k, ?_, ?_⟩
  · unfold seq_left_slot
    simp only [Option.pure_def, Option.bind_eq_bind, h1, Option.bind_some]
  · rw [h2, Nat.sub_self]

end Oak.Stdlib.Crdt.SeqRefinement
