import Oak.Stdlib.CrdtSeqWalkRefinement

/-!
# Oak.Stdlib.CrdtSeqIndexRefinement — `seq_index` of `stdlib/crdt_seq.oak`

What the extracted `seq_index` (`CrdtExtracted.lean`) returns and writes,
for every valid state: it rebuilds the index of a tree and refuses
everything else.

* **`seq_index_spec`**: on a state that satisfies `SeqValid`, with an
  index that has a header and fits the nodes and a scratch of at least
  `6 * len(nodes) + 2` words, `seq_index` terminates, and
  - when the document order holds every node (`(order nodes).length =
    len(nodes)`) it answers `Ok` with the visible length
    (`(doc nodes).length`) and the index it writes satisfies `Indexed` and
    `Depths`, the invariants of the reads and of the mutators;
  - otherwise it answers `Invalid` and the index is untouched.
* **`seq_index_tree`** and **`seq_index_not_tree`** state the two cases
  with `Rooted` (every node has a chain of parents to the root), which is
  the same condition on a valid state (`rooted_iff`).
  `forgedCycle_not_rooted`: the forged cycle of `seq_valid_cycle` is a
  valid state that is not rooted.
* **`seq_index_full`**: with no header, an index that describes fewer
  records than the nodes, or a scratch that is too short, `seq_index`
  answers `Full` and touches nothing (for any nodes, valid or not).

The proof joins the three code modules to the model: the linking loops
(`CrdtSeqLinkRefinement.lean`) leave the child lists of the model
(`kidsAt`, `walkN_walkC`), the walk (`CrdtSeqWalkRefinement.lean`) writes
the annotated order `orderC` to the scratch (`flatN_orderC`), and the
copying loop (`seq_index_loop4`) moves it into the three columns and
counts the visible slots of each block of 256. That the walk is complete
and has no duplicates is `CrdtSeqShapeRefinement.lean`.

**Not proved here:** anything about `seq_index` on a state that does not
satisfy `SeqValid` (a parent that is absent, a left child of the root),
beyond `seq_index_full`. The source says it answers `Invalid` there.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Oak.Stdlib.Crdt.SeqRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

/-! ## The child lists of the model, by position -/

/-- The positions of the children of position `p` (the root for
`p = len(nodes)`) on side `s`. -/
def kidsAt (nodes : Array SeqNode) (p : Nat) (s : Bool) : List Nat :=
  kidsFrom nodes 0 (idOf nodes p) s

/-- The entry of the annotated order for an entry by position. -/
def entryOf (nodes : Array SeqNode) (e : IEntry) : Entry := (nodes.getD e.1 default, e.2.1, e.2.2)

theorem idOf_lt (nodes : Array SeqNode) (x : Nat) (hx : x < nodes.size) :
    idOf nodes x = (nodes.getD x default).id_ := by
  unfold idOf; rw [if_pos hx]

theorem mem_kidsAt (nodes : Array SeqNode) (p : Nat) (s : Bool) (j : Nat) (h : j ∈ kidsAt nodes p s) :
    j < nodes.size ∧ (nodes.getD j default).parent = idOf nodes p ∧
      isRight (nodes.getD j default) = s := by
  unfold kidsAt at h
  rw [mem_kidsFrom] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem flatN_map (nodes : Array SeqNode) (f : Nat) (js : List Nat) (r l : Nat)
    (h : ∀ c, c ∈ js → (walkN (kidsAt nodes) f c r l).map (entryOf nodes) =
      walkC (children nodes) f (nodes.getD c default) r l) :
    (flatN (kidsAt nodes) f js r l).map (entryOf nodes) =
      (js.map (fun j => nodes.getD j default)).flatMap (fun c => walkC (children nodes) f c r l) := by
  unfold flatN
  rw [List.map_flatMap, List.flatMap_map]
  exact flatMap_ext_mem js h

/-- The walk by position is the model's walk. -/
theorem walkN_walkC (nodes : Array SeqNode) : ∀ (f x r l : Nat), x < nodes.size →
    (walkN (kidsAt nodes) f x r l).map (entryOf nodes) =
      walkC (children nodes) f (nodes.getD x default) r l := by
  intro f
  induction f with
  | zero => intro x r l _; rfl
  | succ f ih =>
    intro x r l hx
    rw [walkN_succ, walkC_succ, List.map_append, List.map_cons,
      flatN_map nodes f _ _ _ (fun c hc => ih c _ _ (mem_kidsAt nodes x false c hc).1),
      flatN_map nodes f _ _ _ (fun c hc => ih c _ _ (mem_kidsAt nodes x true c hc).1),
      children_kids, children_kids]
    unfold kidsAt
    rw [idOf_lt nodes x hx]
    rfl

theorem idOf_root (nodes : Array SeqNode) : idOf nodes nodes.size = 0 := by
  unfold idOf; rw [if_neg (Nat.lt_irrefl _)]

/-- The walks of the root's children by position are the annotated order. -/
theorem flatN_orderC (nodes : Array SeqNode) (f : Nat) :
    (flatN (kidsAt nodes) f (kidsAt nodes nodes.size true) 1 0).map (entryOf nodes) =
      orderC (children nodes) f := by
  rw [flatN_map nodes f _ _ _
    (fun c hc => walkN_walkC nodes f c 1 0 (mem_kidsAt nodes nodes.size true c hc).1)]
  unfold orderC kidsAt
  rw [children_kids, idOf_root]

theorem fitsN_of_fits (nodes : Array SeqNode) : ∀ (f x : Nat), x < nodes.size →
    Fits (children nodes) f (nodes.getD x default).id_ → FitsN (kidsAt nodes) f x := by
  intro f
  induction f with
  | zero => intro x _ h; exact h
  | succ f ih =>
    intro x hx h s j hj
    have hm := mem_kidsAt nodes x s j hj
    apply ih j hm.1
    apply h s
    rw [mem_children]
    exact ⟨(mem_toList nodes _).mpr ⟨j, hm.1, rfl⟩, by rw [hm.2.1, idOf_lt nodes x hx], hm.2.2⟩

/-! ## The copying loop -/

/-- The number of visible slots among the first `m`, for a deleted-bit
function of the slots. -/
def liveG (gn : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => liveG gn m + (if gn m then 0 else 1)

theorem liveG_succ (gn : Nat → Bool) (m : Nat) :
    liveG gn (m + 1) = liveG gn m + (if gn m then 0 else 1) := rfl

theorem liveG_mono (gn : Nat → Bool) (m k : Nat) : liveG gn m ≤ liveG gn (m + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => show _ ≤ liveG gn (m + k) + _; omega

theorem liveG_le (gn : Nat → Bool) (m m' : Nat) (h : m ≤ m') : liveG gn m ≤ liveG gn m' := by
  have := liveG_mono gn m (m' - m)
  rwa [show m + (m' - m) = m' by omega] at this

theorem liveG_le_self (gn : Nat → Bool) (m : Nat) : liveG gn m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => rw [liveG_succ]; split <;> omega

theorem liveUpTo_liveG (index : Array UInt32) (gn : Nat → Bool) (m : Nat)
    (h : ∀ q, q < m → slotGone (slotWord index q) = gn q) : liveUpTo index m = liveG gn m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show liveUpTo index m + _ = liveG gn m + _
    rw [ih (fun q hq => h q (by omega)), h m (by omega)]

/-- The copying loop of `seq_index`: it moves the three output columns of
the scratch into the three columns of the index, backward, and leaves in
each block count the number of visible slots of the block and in
`visible` their total. -/
theorem seq_index_loop4 (S : Array UInt32) (N c out outr outl : UInt32) (n C : Nat)
    (hN : N.toNat = n) (hc : c.toNat = C) (hnC : n ≤ C) (hC : 2 + 4 * C < 2 ^ 32)
    (ho : out.toNat = 3 * n + 2) (hor : outr.toNat = 4 * n + 2) (hol : outl.toNat = 5 * n + 2)
    (hsm : 6 * n + 2 < 2 ^ 32) (gn : Nat → Bool)
    (hgn : ∀ q, gn q = slotGone (S.getD (3 * n + 2 + q) 0)) (fuel : Nat) :
    ∀ (I : Array UInt32) (vis qw : UInt32), qw.toNat ≤ n → 2 + 4 * C ≤ I.size →
      vis.toNat = liveG gn qw.toNat →
      (∀ q', q' < qw.toNat → I.getD (2 + C - 1 - q') 0 = S.getD (3 * n + 2 + q') 0 ∧
        I.getD (2 + 2 * C - 1 - q') 0 = S.getD (4 * n + 2 + q') 0 ∧
        I.getD (2 + 3 * C - 1 - q') 0 = S.getD (5 * n + 2 + q') 0) →
      (∀ b, b * 256 < qw.toNat → (I.getD (2 + 3 * C + b) 0).toNat =
        liveG gn (min qw.toNat (b * 256 + 256)) - liveG gn (b * 256)) →
      n - qw.toNat < fuel →
      ∃ (I' : Array UInt32) (vis' : UInt32),
        seq_index.loop4 I S N c out outr outl (SEQ_HEAD + 3 * c) vis qw fuel = some (I', vis', N) ∧
        I'.size = I.size ∧ vis'.toNat = liveG gn n ∧
        (∀ q', q' < n → I'.getD (2 + C - 1 - q') 0 = S.getD (3 * n + 2 + q') 0 ∧
          I'.getD (2 + 2 * C - 1 - q') 0 = S.getD (4 * n + 2 + q') 0 ∧
          I'.getD (2 + 3 * C - 1 - q') 0 = S.getD (5 * n + 2 + q') 0) ∧
        (∀ b, b * 256 < n → (I'.getD (2 + 3 * C + b) 0).toNat =
          liveG gn (min n (b * 256 + 256)) - liveG gn (b * 256)) := by
  induction fuel with
  | zero => intro I vis qw _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro I vis qw hq hI hvis hcols hblocks hf
    unfold seq_index.loop4
    by_cases hlt : qw < N
    · have hlt' : qw.toNat < n := by rw [← hN]; exact UInt32.lt_iff_toNat_lt.mp hlt
      simp only [decide_eq_true hlt, ↓reduceIte, seq_o, seq_r, seq_l, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
      have hq1 : (qw + 1).toNat = qw.toNat + 1 := toNat_succ qw (by omega)
      have hA1 : (SEQ_HEAD + c - 1 - qw).toNat = 2 + C - 1 - qw.toNat := by
        rw [seqo_toNat c qw (by omega) (by omega), hc]
      have hA2 : (SEQ_HEAD + c + c - 1 - qw).toNat = 2 + 2 * C - 1 - qw.toNat := by
        rw [seqr_toNat c qw (by omega) (by omega), hc]
      have hA3 : (SEQ_HEAD + c + c + c - 1 - qw).toNat = 2 + 3 * C - 1 - qw.toNat := by
        rw [seql_toNat c qw (by omega) (by omega), hc]
      have hR : (SEQ_HEAD + 3 * c + qw / SEQ_BLOCK).toNat = 2 + 3 * C + qw.toNat / 256 := by
        rw [rank_toNat c qw (by omega) (by omega), hc]
      have hoq : (out + qw).toNat = 3 * n + 2 + qw.toNat := by
        rw [add_toNat _ _ (by omega), ho]
      have horq : (outr + qw).toNat = 4 * n + 2 + qw.toNat := by
        rw [add_toNat _ _ (by omega), hor]
      have holq : (outl + qw).toNat = 5 * n + 2 + qw.toNat := by
        rw [add_toNat _ _ (by omega), hol]
      rw [hA1, hA2, hA3, hR, hoq, horq, holq]
      obtain ⟨q, hqdef⟩ : ∃ q, q = qw.toNat := ⟨_, rfl⟩
      rw [← hqdef] at hlt' hq1 hvis hcols hblocks hf ⊢
      obtain ⟨B, hBdef⟩ : ∃ B, B = q / 256 := ⟨_, rfl⟩
      rw [← hBdef]
      have hB1 : B * 256 ≤ q := by rw [hBdef]; exact Nat.div_mul_le_self q 256
      have hB2 : q < B * 256 + 256 := by
        rw [hBdef]; have := Nat.div_add_mod q 256; have := Nat.mod_lt q (show 0 < 256 by decide); omega
      have hB3 : q % 256 = 0 ↔ B * 256 = q := by
        rw [hBdef]; have := Nat.div_add_mod q 256; omega
      obtain ⟨I3, hI3⟩ : ∃ I3, I3 = ((I.setIfInBounds (2 + C - 1 - q)
          (S.getD (3 * n + 2 + q) 0)).setIfInBounds (2 + 2 * C - 1 - q)
          (S.getD (4 * n + 2 + q) 0)).setIfInBounds (2 + 3 * C - 1 - q)
          (S.getD (5 * n + 2 + q) 0) := ⟨_, rfl⟩
      rw [← hI3]
      have hI3sz : I3.size = I.size := by rw [hI3]; simp only [Array.size_setIfInBounds]
      have hI3get : ∀ a, I3.getD a 0 =
          if a = 2 + 3 * C - 1 - q then S.getD (5 * n + 2 + q) 0
          else if a = 2 + 2 * C - 1 - q then S.getD (4 * n + 2 + q) 0
          else if a = 2 + C - 1 - q then S.getD (3 * n + 2 + q) 0 else I.getD a 0 := by
        intro a
        rw [hI3, getD_set]
        by_cases h3 : a = 2 + 3 * C - 1 - q
        · rw [if_pos ⟨h3.symm, by simp only [Array.size_setIfInBounds]; omega⟩, if_pos h3]
        · rw [if_neg (fun h => h3 h.1.symm), if_neg h3, getD_set]
          by_cases h2 : a = 2 + 2 * C - 1 - q
          · rw [if_pos ⟨h2.symm, by simp only [Array.size_setIfInBounds]; omega⟩, if_pos h2]
          · rw [if_neg (fun h => h2 h.1.symm), if_neg h2, getD_set]
            by_cases h1 : a = 2 + C - 1 - q
            · rw [if_pos ⟨h1.symm, by omega⟩, if_pos h1]
            · rw [if_neg (fun h => h1 h.1.symm), if_neg h1]
      have hmod : (qw % SEQ_BLOCK == 0) = decide (q % 256 = 0) := by
        have h1 : (qw % SEQ_BLOCK).toNat = q % 256 := by rw [UInt32.toNat_mod, hqdef]; rfl
        by_cases hm : q % 256 = 0
        · rw [decide_eq_true hm, beq_iff_eq]
          exact UInt32.toNat.inj (by rw [h1, hm]; rfl)
        · rw [decide_eq_false hm, beq_eq_false_iff_ne]
          intro h
          rw [h] at h1
          exact hm h1.symm
      have hgone : (S.getD (3 * n + 2 + q) 0 &&& SEQ_GONE == 0) = !gn q := by
        rw [hgn q]; unfold slotGone; simp [bne]
      -- The index after this slot, in all four cases.
      obtain ⟨I5, vis5, heq5, hI5sz, hI5get, hvis5⟩ : ∃ (I5 : Array UInt32) (vis5 : UInt32),
          ((if (qw % SEQ_BLOCK == 0) = true then some (I3.setIfInBounds (2 + 3 * C + B) 0)
              else some I3).bind fun index =>
            (if (S.getD (3 * n + 2 + q) 0 &&& SEQ_GONE == 0) = true then
                some (index.setIfInBounds (2 + 3 * C + B) (index.getD (2 + 3 * C + B) 0 + 1), vis + 1)
              else some (index, vis)).bind fun __x =>
              seq_index.loop4 __x.fst S N c out outr outl (SEQ_HEAD + 3 * c) __x.snd (qw + 1) fuel) =
            seq_index.loop4 I5 S N c out outr outl (SEQ_HEAD + 3 * c) vis5 (qw + 1) fuel ∧
          I5.size = I.size ∧
          (∀ a, I5.getD a 0 = if a = 2 + 3 * C + B then
              (if q % 256 = 0 then 0 else I.getD (2 + 3 * C + B) 0) + (if gn q then 0 else 1)
            else I3.getD a 0) ∧
          vis5 = vis + (if gn q then 0 else 1) := by
        have hIR : I3.getD (2 + 3 * C + B) 0 = I.getD (2 + 3 * C + B) 0 := by
          rw [hI3get, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hRlt : 2 + 3 * C + B < I3.size := by omega
        rw [hmod, hgone]
        by_cases hm : q % 256 = 0 <;> cases hg : gn q
        · simp only [decide_eq_true hm, Bool.not_false, ↓reduceIte, Option.bind_some]
          refine ⟨_, _, rfl, by simp only [Array.size_setIfInBounds]; exact hI3sz, fun a => ?_, rfl⟩
          have h0 : (I3.setIfInBounds (2 + 3 * C + B) 0).getD (2 + 3 * C + B) 0 = 0 := by
            rw [getD_set, if_pos ⟨rfl, hRlt⟩]
          rw [h0, getD_set]
          by_cases ha : a = 2 + 3 * C + B
          · rw [if_pos ⟨ha.symm, by rw [Array.size_setIfInBounds]; exact hRlt⟩, if_pos ha, if_pos hm]
            rfl
          · rw [if_neg (fun h => ha h.1.symm), getD_set, if_neg (fun h => ha h.1.symm), if_neg ha]
        · simp only [decide_eq_true hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some]
          refine ⟨_, _, rfl, by simp only [Array.size_setIfInBounds]; exact hI3sz, fun a => ?_,
            (UInt32.add_zero _).symm⟩
          rw [getD_set]
          by_cases ha : a = 2 + 3 * C + B
          · rw [if_pos ⟨ha.symm, hRlt⟩, if_pos ha, if_pos hm]; rfl
          · rw [if_neg (fun h => ha h.1.symm), if_neg ha]
        · simp only [decide_eq_false hm, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some]
          refine ⟨_, _, rfl, by simp only [Array.size_setIfInBounds]; exact hI3sz, fun a => ?_, rfl⟩
          rw [getD_set]
          by_cases ha : a = 2 + 3 * C + B
          · rw [if_pos ⟨ha.symm, hRlt⟩, if_pos ha, if_neg hm, hIR]
          · rw [if_neg (fun h => ha h.1.symm), if_neg ha]
        · simp only [decide_eq_false hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some]
          refine ⟨_, _, rfl, hI3sz, fun a => ?_, (UInt32.add_zero _).symm⟩
          by_cases ha : a = 2 + 3 * C + B
          · rw [if_pos ha, if_neg hm, ha, hIR]; exact (UInt32.add_zero _).symm
          · rw [if_neg ha]
      rw [heq5]
      have hinc : ((if gn q then (0 : UInt32) else 1)).toNat = if gn q then 0 else 1 := by
        cases gn q <;> rfl
      have hlq := liveG_le_self gn q
      obtain ⟨I', vis', heq, hsz, hvis', hcols', hblocks'⟩ := ih I5 vis5 (qw + 1)
        (by rw [hq1]; omega) (by rw [hI5sz]; exact hI)
        (by
          rw [hq1, liveG_succ, hvis5, add_toNat _ _ (by rw [hvis, hinc]; split <;> omega), hvis,
            hinc])
        (by
          rw [hq1]
          intro q' hq'
          rw [hI5get, if_neg (by omega), hI5get, if_neg (by omega), hI5get, if_neg (by omega),
            hI3get, hI3get, hI3get]
          by_cases hqq : q' = q
          · rw [hqq, if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega),
              if_pos rfl, if_pos rfl]
            exact ⟨rfl, rfl, rfl⟩
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega)]
            exact hcols q' (by omega))
        (by
          rw [hq1]
          intro b hb
          rw [hI5get]
          by_cases hbB : b = B
          · rw [hbB, if_pos rfl, show min (q + 1) (B * 256 + 256) = q + 1 by omega, liveG_succ]
            have hmono := liveG_le gn (B * 256) q hB1
            by_cases hm : q % 256 = 0
            · rw [if_pos hm, UInt32.zero_add, hinc, hB3.mp hm]; omega
            · rw [if_neg hm]
              have hold := hblocks B (by have := hB3; omega)
              rw [show min q (B * 256 + 256) = q by omega] at hold
              rw [add_toNat _ _ (by rw [hold, hinc]; split <;> omega), hold, hinc]
              omega
          · rw [if_neg (by omega), hI3get, if_neg (by omega), if_neg (by omega), if_neg (by omega),
              show min (q + 1) (b * 256 + 256) = min q (b * 256 + 256) by omega]
            exact hblocks b (by omega))
        (by rw [hq1]; omega)
      exact ⟨I', vis', heq, by rw [hsz, hI5sz], hvis', hcols', hblocks'⟩
    · have hge : n ≤ qw.toNat := by
        rw [← hN]; exact Nat.le_of_not_lt (fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h))
      have hqe : qw = N := UInt32.toNat.inj (by omega)
      have hqn : qw.toNat = n := by omega
      simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      rw [hqn] at hvis hcols hblocks
      exact ⟨I, vis, by rw [hqe]; rfl, rfl, hvis, hcols, hblocks⟩

/-- The order word of a position names it and carries the node's deleted
bit. -/
theorem outWord_spec (nodes : Array SeqNode) (j : Nat) (hj : j < 2147483648) :
    slotAt (outWord nodes j) = j ∧ slotGone (outWord nodes j) = isDeleted (nodes.getD j default) := by
  have hs := slot_small (UInt32.ofNat j) (by rw [ofNat_toNat_lt j (by omega)]; exact hj)
  rw [ofNat_toNat_lt j (by omega)] at hs
  unfold outWord
  cases hd : isDeleted (nodes.getD j default) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hs
  | true => simp only [↓reduceIte]; exact ⟨by rw [slotAt_gone]; exact hs.1, slotGone_gone _⟩

/-! ## `seq_index` -/

/-- **`seq_index` on a valid state.** With an index that has a header and
fits the nodes, and a scratch of `seq_scratch_words(len(nodes))` words, it
terminates within `3 * len(nodes) + 3` units of fuel per loop. When the
document order holds every node it answers `Ok` with the visible length
and the index it writes satisfies `Indexed` and `Depths`; otherwise it
answers `Invalid` and leaves the index untouched. The scratch keeps its
length. -/
theorem seq_index_spec {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (index scratch : Array UInt32) (hi : index.size < 2 ^ 32) (hs : scratch.size < 2 ^ 32)
    (h2 : 2 ≤ index.size) (hcap : nodes.size ≤ cap index)
    (hscr : 6 * nodes.size + 2 ≤ scratch.size) (fuel : Nat) (hf : 3 * nodes.size + 3 ≤ fuel) :
    ∃ (res : Result_u32_Error) (index' scratch' : Array UInt32),
      seq_index nodes index scratch fuel = some (res, index', scratch') ∧
      scratch'.size = scratch.size ∧
      ((order nodes).length = nodes.size → ∃ v : UInt32, res = .Ok v ∧
        v.toNat = (doc nodes).length ∧ index'.size = index.size ∧ Indexed nodes index' ∧
        Depths nodes index') ∧
      ((order nodes).length ≠ nodes.size → res = .Err .Invalid ∧ index' = index) := by
  have hsm : 6 * nodes.size + 2 < 2 ^ 32 := by omega
  have hN : nodes.size.toUInt32.toNat = nodes.size := size_toUInt32 nodes (by omega)
  have hIs : index.size.toUInt32.toNat = index.size := size_toUInt32 index hi
  have hSs : scratch.size.toUInt32.toNat = scratch.size := size_toUInt32 scratch hs
  have hcw := capWord_toNat index hi h2
  obtain ⟨N, hNdef⟩ : ∃ N, N = nodes.size.toUInt32 := ⟨_, rfl⟩
  rw [← hNdef] at hN
  have hfr : (N + 1).toNat = nodes.size + 1 := by rw [toNat_succ N (by omega), hN]
  have hnx : (N + 1 + N + 1).toNat = 2 * nodes.size + 2 := by
    rw [toNat_succ _ (by rw [add_toNat _ _ (by omega)]; omega), add_toNat _ _ (by omega), hfr, hN]
    omega
  have hout : (N + 1 + N + 1 + N).toNat = 3 * nodes.size + 2 := by
    rw [add_toNat _ _ (by omega), hnx, hN]; omega
  have houtr : (N + 1 + N + 1 + N + N).toNat = 4 * nodes.size + 2 := by
    rw [add_toNat _ _ (by omega), hout, hN]; omega
  have houtl : (N + 1 + N + 1 + N + N + N).toNat = 5 * nodes.size + 2 := by
    rw [add_toNat _ _ (by omega), houtr, hN]; omega
  have hguard : ((decide (index.size.toUInt32 < SEQ_HEAD) || decide (N > capWord index)) ||
      decide (scratch.size.toUInt32.toUInt64 < 6 * N.toUInt64 + 2)) = false := by
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
      decide_eq_false_iff_not]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [hIs] at this
      have h3 : SEQ_HEAD.toNat = 2 := rfl
      omega
    · intro h
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [hcw, hN] at this
      omega
    · intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt32.toNat_toUInt64, hSs, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64,
        hN] at this
      have h6 : (6 : UInt64).toNat = 6 := rfl
      have h2' : (2 : UInt64).toNat = 2 := rfl
      rw [h6, h2', Nat.mod_eq_of_lt (a := 6 * nodes.size) (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      omega
  unfold seq_index
  simp only [seq_capacity_eq, seq_scratch_words, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]
  rw [← hNdef, hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨S1, S2, heq1, heq2, hsz2, hL⟩ := seq_index_links hv hsm N (N + 1) (N + 1 + N + 1) hN hfr
    hnx scratch hscr fuel (by omega)
  rw [heq1]
  simp only [Option.bind_some]
  rw [heq2]
  simp only [Option.bind_some]
  have hFN : (N + 1 + N).toNat = nodes.size + 1 + nodes.size := by
    rw [add_toNat _ _ (by omega), hfr, hN]
  rw [hFN]
  obtain ⟨g, hg⟩ : ∃ g : Nat → UInt32, g = fun j => S2.getD (2 * nodes.size + 2 + j) 0 := ⟨_, rfl⟩
  have env : WalkEnv nodes (kidsAt nodes) g N (N + 1) (N + 1 + N + 1) (N + 1 + N + 1 + N)
      (N + 1 + N + 1 + N + N) (N + 1 + N + 1 + N + N + N) :=
    { small := hsm, hN := hN, hfr := hfr, hnx := hnx, hout := hout, houtr := houtr, houtl := houtl,
      kid := fun p s j hj => ⟨(mem_kidsAt nodes p s j hj).1, (mem_kidsAt nodes p s j hj).2.2⟩,
      link := fun p s hp => by rw [hg]; exact hL.chain p s hp }
  have hfirstL : ∀ y, y < nodes.size → S2.getD y 0 = firstW (kidsAt nodes y false) :=
    fun y hy => hL.first y false (Nat.le_of_lt hy)
  have hfirstR : ∀ y, y ≤ nodes.size →
      S2.getD (nodes.size + 1 + y) 0 = firstW (kidsAt nodes y true) :=
    fun y hy => hL.first y true hy
  obtain ⟨F, hF⟩ : ∃ F, F = flatN (kidsAt nodes) nodes.size (kidsAt nodes nodes.size true) 1 0 :=
    ⟨_, rfl⟩
  have hFo : F.map (entryOf nodes) = orderC (children nodes) nodes.size := by
    rw [hF]; exact flatN_orderC nodes nodes.size
  have hFlen : F.length = (order nodes).length := by
    have := congrArg List.length hFo
    rw [List.length_map] at this
    rw [this, ← orderC_fst nodes, List.length_map]
  have hole := order_length_le hv
  have hpw : F.Pairwise NeI := by
    have := orderC_pairwise hv nodes.size
    rw [← hFo, List.pairwise_map] at this
    exact this.imp (fun h he => h (by unfold entryOf; rw [he]))
  have hFlt : ∀ e, e ∈ F → e.1 < nodes.size := by
    rw [hF]
    exact fun e he => flatN_lt (kidsAt nodes) nodes.size
      (fun p s c hc => (mem_kidsAt nodes p s c hc).1) nodes.size _ _ _
      (fun c hc => (mem_kidsAt nodes _ _ c hc).1) e he
  have hwalk : ∃ (S3 : Array UInt32) (k3 x3 r3 l3 st3 : UInt32),
      seq_index.loop3 nodes S2 N (N + 1) (N + 1 + N + 1) (N + 1 + N + 1 + N) (N + 1 + N + 1 + N + N)
          (N + 1 + N + 1 + N + N + N) 0 (S2.getD (nodes.size + 1 + nodes.size) 0) 1 0
          (if (true && S2.getD (nodes.size + 1 + nodes.size) 0 != SEQ_NONE) = true then 0 else 3)
          fuel = some (S3, k3, x3, r3, l3, st3) ∧
        k3.toNat = F.length ∧ S3.size = S2.size ∧ Wrote nodes 0 F S3 := by
    have hroot := hfirstR nodes.size (Nat.le_refl _)
    cases hk : kidsAt nodes nodes.size true with
    | nil =>
      rw [hk] at hroot
      have hF0 : F = [] := by rw [hF, hk]; rfl
      obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      refine ⟨S2, 0, S2.getD (nodes.size + 1 + nodes.size) 0, 1, 0, 3, ?_, by rw [hF0]; rfl, rfl,
        by rw [hF0]; exact Wrote.nil _ _ _⟩
      rw [hroot]
      have hb : (true && firstW [] != SEQ_NONE) = false := by decide
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact walk_step3 nodes S2 N _ _ _ _ _ 0 _ 1 0 fuel'
    | cons j rest =>
      rw [hk] at hroot
      have hjlt := (mem_kidsAt nodes nodes.size true j (by rw [hk]; exact List.mem_cons_self)).1
      have hx : (S2.getD (nodes.size + 1 + nodes.size) 0).toNat = j := by
        rw [hroot]; exact ofNat_toNat_lt j (by omega)
      have hne : (true && S2.getD (nodes.size + 1 + nodes.size) 0 != SEQ_NONE) = true := by
        rw [hroot, Bool.true_and, bne_iff_ne]
        exact ofNat_ne_none j (by omega)
      rw [hne]
      simp only [↓reduceIte]
      obtain ⟨S3, k3, x3, r3, l3, heq, hk3, hsz3, Wr⟩ := walk_root env nodes.size (by omega) j rest
        hk
        (fun c hc => by
          have hm := mem_kidsAt nodes nodes.size true c hc
          apply fitsN_of_fits nodes nodes.size c hm.1
          have hch : nodes.getD c default ∈ children nodes 0 true := by
            rw [mem_children]
            exact ⟨(mem_toList nodes _).mpr ⟨c, hm.1, rfl⟩, by rw [hm.2.1, idOf_root], hm.2.2⟩
          exact fits_of_chain hv nodes.size _ [] (root_child_chain nodes _ hch).2 (by simp))
        (by rw [← hF]; exact hpw) (by rw [← hF, hFlen]; exact hole) S2
        (by rw [hsz2]; exact hscr) (fun j hj => by rw [hg])
        (fun y hy => ⟨hfirstL y hy, hfirstR y (Nat.le_of_lt hy)⟩) _ hx fuel
        (by rw [← hF, hFlen]; omega)
      exact ⟨S3, k3, x3, r3, l3, 3, heq, by rw [hk3, hF], hsz3, by rw [hF]; exact Wr⟩
  obtain ⟨S3, k3, x3, r3, l3, st3, heq3, hk3, hsz3, Wr⟩ := hwalk
  rw [heq3]
  simp only [Option.bind_some, Bool.not_true, Bool.false_or]
  by_cases hlen : (order nodes).length = nodes.size
  · have hkN : k3 = N := UInt32.toNat.inj (by rw [hk3, hFlen, hlen, hN])
    rw [hkN]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨gn, hgn⟩ : ∃ gn : Nat → Bool,
        gn = fun q => slotGone (S3.getD (3 * nodes.size + 2 + q) 0) := ⟨_, rfl⟩
    have hC4 : 2 + 4 * cap index ≤ index.size := by unfold cap; omega
    obtain ⟨I', vis', heq4, hsz4, hvis4, hcols4, hblocks4⟩ := seq_index_loop4 S3 N (capWord index)
      (N + 1 + N + 1 + N) (N + 1 + N + 1 + N + N) (N + 1 + N + 1 + N + N + N) nodes.size (cap index)
      hN hcw hcap (by omega) hout houtr houtl hsm gn (fun q => by rw [hgn]) fuel index 0 0
      (Nat.zero_le _) hC4 rfl (fun q' hq' => absurd hq' (Nat.not_lt_zero _))
      (fun b hb => absurd hb (Nat.not_lt_zero _)) (by show nodes.size - 0 < fuel; omega)
    rw [heq4]
    simp only [Option.bind_some]
    obtain ⟨X, hX⟩ : ∃ X, X = (I'.setIfInBounds 0 N).setIfInBounds 1 vis' := ⟨_, rfl⟩
    rw [← hX]
    have hXsz : X.size = index.size := by
      rw [hX, Array.size_setIfInBounds, Array.size_setIfInBounds, hsz4]
    have hXcap : cap X = cap index := by unfold cap; rw [hXsz]
    have hXget : ∀ a, 2 ≤ a → X.getD a 0 = I'.getD a 0 := by
      intro a ha
      rw [hX, getD_set, if_neg (by omega), getD_set, if_neg (by omega)]
    have hX0 : X.getD 0 0 = N := by
      rw [hX, getD_set, if_neg (by omega), getD_set, if_pos ⟨rfl, by omega⟩]
    have hX1 : X.getD 1 0 = vis' := by
      rw [hX, getD_set, if_pos ⟨rfl, by rw [Array.size_setIfInBounds]; omega⟩]
    have hFn : F.length = nodes.size := by rw [hFlen, hlen]
    have hslotW : ∀ q, q < nodes.size → ∃ e, F[q]? = some e ∧ e.1 < nodes.size ∧
        slotWord X q = outWord nodes e.1 ∧ (rWord X q).toNat = e.2.1 ∧ (lWord X q).toNat = e.2.2 := by
      intro q hq
      have hqF : q < F.length := by rw [hFn]; exact hq
      have hFq : F[q]? = some F[q] := List.getElem?_eq_getElem hqF
      have hw := Wr q F[q] hFq
      rw [Nat.zero_add] at hw
      have hc := hcols4 q hq
      refine ⟨F[q], hFq, hFlt _ (List.getElem_mem hqF), ?_, ?_, ?_⟩
      · unfold slotWord
        rw [hXcap, hXget _ (by omega), hc.1]; exact hw.1
      · unfold rWord
        rw [hXcap, hXget _ (by omega), hc.2.1]; exact hw.2.1
      · unfold lWord
        rw [hXcap, hXget _ (by omega), hc.2.2]; exact hw.2.2
    have hslot : ∀ q, q < nodes.size → slotAt (slotWord X q) < nodes.size ∧
        (order nodes)[q]? = some (nodes.getD (slotAt (slotWord X q)) default) ∧
        slotGone (slotWord X q) = isDeleted (nodes.getD (slotAt (slotWord X q)) default) := by
      intro q hq
      obtain ⟨e, hFq, helt, hsw, _, _⟩ := hslotW q hq
      have hos := outWord_spec nodes e.1 (by omega)
      rw [hsw, hos.1]
      refine ⟨helt, ?_, hos.2⟩
      rw [← orderC_fst nodes, ← hFo, List.getElem?_map, List.getElem?_map, hFq]
      rfl
    have hgone : ∀ q, q < nodes.size → slotGone (slotWord X q) = gn q := by
      intro q hq
      have hc := hcols4 q hq
      unfold slotWord
      rw [hXcap, hXget _ (by omega), hc.1, hgn]
    have hvis : (X.getD 1 0).toNat = (doc nodes).length := by
      rw [hX1, hvis4, ← liveUpTo_liveG X gn nodes.size hgone, ← valsOf_length nodes X nodes.size,
        valsOf_slots nodes X hlen hslot]
    have hreads : IndexReads nodes X :=
      { head := by rw [hXsz]; exact h2, fits := by rw [hXcap]; exact hcap,
        count := by rw [hX0, hN], rooted := hlen, slot := hslot, visible := hvis }
    refine ⟨.Ok vis', X, S3, rfl, by rw [hsz3, hsz2], fun _ => ?_, fun h => absurd hlen h⟩
    refine ⟨vis', rfl, by rw [← hX1]; exact hvis, hXsz, Indexed.of_reads hv hreads ?_,
      Depths.of_cols hv ?_⟩
    · intro b hb
      rw [hXcap, hXget _ (by omega), hblocks4 b hb,
        liveUpTo_liveG X gn _ (fun q hq => hgone q (by omega)),
        liveUpTo_liveG X gn _ (fun q hq => hgone q (by omega))]
    · intro q hq
      obtain ⟨e, hFq, _, _, hr, hl⟩ := hslotW q hq
      refine ⟨entryOf nodes e, ?_, hr, hl⟩
      rw [← hFo, List.getElem?_map, hFq]
      rfl
  · have hkN : (k3 != N) = true := by
      rw [bne_iff_ne]
      intro h
      apply hlen
      rw [← hFlen, ← hk3, h, hN]
    rw [hkN]
    simp only [↓reduceIte, Option.bind_some]
    exact ⟨_, _, _, rfl, by rw [hsz3, hsz2], fun h => absurd h hlen, fun _ => ⟨rfl, rfl⟩⟩

/-- **`seq_index` on a tree**: on a valid state whose nodes are a tree
under the root (`Rooted`: every node has a chain of parents to the root),
with an index that fits the nodes and enough scratch, `seq_index` answers
`Ok` with the visible length, and the index it writes satisfies `Indexed`
and `Depths` (so also `IndexReads`). -/
theorem seq_index_tree {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (hr : Rooted nodes) (index scratch : Array UInt32) (hi : index.size < 2 ^ 32)
    (hs : scratch.size < 2 ^ 32) (h2 : 2 ≤ index.size) (hcap : nodes.size ≤ cap index)
    (hscr : 6 * nodes.size + 2 ≤ scratch.size) (fuel : Nat) (hf : 3 * nodes.size + 3 ≤ fuel) :
    ∃ (v : UInt32) (index' scratch' : Array UInt32),
      seq_index nodes index scratch fuel = some (.Ok v, index', scratch') ∧
      v.toNat = (doc nodes).length ∧ index'.size = index.size ∧ scratch'.size = scratch.size ∧
      Indexed nodes index' ∧ Depths nodes index' := by
  obtain ⟨res, index', scratch', heq, hsz, hok, _⟩ :=
    seq_index_spec hv index scratch hi hs h2 hcap hscr fuel hf
  obtain ⟨v, rfl, hv', hisz, hx, hd⟩ := hok ((rooted_iff hv).mp hr)
  exact ⟨v, index', scratch', heq, hv', hisz, hsz, hx, hd⟩

/-- **`seq_index` refuses a state that is not a tree**: on a valid state
in which some node has no chain of parents to the root (the parent links
form a cycle), `seq_index` answers `Invalid` and leaves the index
untouched. -/
theorem seq_index_not_tree {nodes : Array SeqNode} {vv : Array UInt64} (hv : SeqValid nodes vv)
    (hr : ¬ Rooted nodes) (index scratch : Array UInt32) (hi : index.size < 2 ^ 32)
    (hs : scratch.size < 2 ^ 32) (h2 : 2 ≤ index.size) (hcap : nodes.size ≤ cap index)
    (hscr : 6 * nodes.size + 2 ≤ scratch.size) (fuel : Nat) (hf : 3 * nodes.size + 3 ≤ fuel) :
    ∃ scratch' : Array UInt32,
      seq_index nodes index scratch fuel = some (.Err .Invalid, index, scratch') ∧
      scratch'.size = scratch.size := by
  obtain ⟨res, index', scratch', heq, hsz, _, hbad⟩ :=
    seq_index_spec hv index scratch hi hs h2 hcap hscr fuel hf
  obtain ⟨rfl, rfl⟩ := hbad (fun h => hr ((rooted_iff hv).mpr h))
  exact ⟨scratch', heq, hsz⟩

/-- **`seq_index` with too little room** answers `Full` and touches
nothing: the index has no header, or describes fewer records than the
nodes, or the scratch is shorter than `seq_scratch_words(len(nodes))`. -/
theorem seq_index_full (nodes : Array SeqNode) (index scratch : Array UInt32)
    (hn : nodes.size < 2 ^ 32) (hi : index.size < 2 ^ 32) (hs : scratch.size < 2 ^ 32)
    (h : index.size < 2 ∨ cap index < nodes.size ∨ scratch.size < 6 * nodes.size + 2) (fuel : Nat) :
    seq_index nodes index scratch fuel = some (.Err .Full, index, scratch) := by
  have hN : nodes.size.toUInt32.toNat = nodes.size := size_toUInt32 nodes hn
  have hIs : index.size.toUInt32.toNat = index.size := size_toUInt32 index hi
  have hSs : scratch.size.toUInt32.toNat = scratch.size := size_toUInt32 scratch hs
  have hguard : ((decide (index.size.toUInt32 < SEQ_HEAD) ||
      decide (nodes.size.toUInt32 > capWord index)) ||
      decide (scratch.size.toUInt32.toUInt64 < 6 * nodes.size.toUInt32.toUInt64 + 2)) = true := by
    have h3 : SEQ_HEAD.toNat = 2 := rfl
    by_cases h1 : index.size < 2
    · rw [Bool.or_eq_true, Bool.or_eq_true]
      exact Or.inl (Or.inl (decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by rw [hIs, h3]; exact h1))))
    · by_cases hc : cap index < nodes.size
      · rw [Bool.or_eq_true, Bool.or_eq_true]
        exact Or.inl (Or.inr (decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by
          rw [capWord_toNat index hi (by omega), hN]; exact hc))))
      · rw [Bool.or_eq_true]
        refine Or.inr (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_))
        have h6 : (6 : UInt64).toNat = 6 := rfl
        have h2' : (2 : UInt64).toNat = 2 := rfl
        rw [UInt32.toNat_toUInt64, hSs, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64,
          hN, h6, h2', Nat.mod_eq_of_lt (a := 6 * nodes.size) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
  unfold seq_index
  simp only [seq_capacity_eq, seq_scratch_words, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]
  rw [hguard]
  rfl

/-! ## The forged cycle -/

/-- The forged state of `seq_valid_cycle`: two nodes of two actors, each
the other's parent. -/
def forgedCycle : Array SeqNode :=
  #[{ id_ := 1, parent := 281474976710657, right := 0, value := 10, flags := 1 },
    { id_ := 281474976710657, parent := 1, right := 0, value := 20, flags := 1 }]

/-- **The forged cycle is a valid state that is not a tree**, so
`seq_index_not_tree` applies to it: `seq_valid` accepts it, and no node of
it has a chain of parents to the root. (`seq_valid_cycle` runs `seq_index`
on it.) -/
theorem forgedCycle_not_rooted : SeqValid forgedCycle #[1, 1] ∧ ¬ Rooted forgedCycle := by
  have hv : SeqValid forgedCycle #[1, 1] :=
    seq_valid_true forgedCycle #[1, 1] (by decide) (by decide) 40 (by decide) seq_valid_cycle.1
  refine ⟨hv, fun hr => ?_⟩
  have hlen := (rooted_iff hv).mp hr
  have hord : order forgedCycle = [] := seq_valid_cycle.2.1
  rw [hord] at hlen
  exact absurd hlen (by decide)

end Oak.Stdlib.Crdt.SeqRefinement
