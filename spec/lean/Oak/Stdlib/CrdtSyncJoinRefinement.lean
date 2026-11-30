import Oak.Stdlib.CrdtSyncStateRefinement

/-!
# Oak.Stdlib.CrdtSyncJoinRefinement — the in-place join of two states

The extracted `sync_join` and `sync_join_count` of `stdlib/crdt_sync.oak`
against the join `dots_merge` is proved to compute (`dotsJoinState` of
`CrdtMergeRefinement.lean`, which denotes `DotStore.join`), for two states
without clouds.

`sync_join` does not build the join in a third array. It compacts the
receiver's entries in place (the ones the other side holds or has not
seen), collects at the front of the scratch the other side's entries the
receiver has not seen, merges the two runs from the back into the
receiver's array, and joins the vectors. Each loop is characterized on
lists:

* `keepL`, `addL`: the two runs, as functions of the two entry lists
  (`join_loop1`, `join_loop2`, `join_loop3_eq`: the three scanning loops
  leave `keepL` at the front of the entries and `addL` at the front of the
  scratch; the unread suffixes are not touched because a write never passes
  the read position).
* `bmerge`: the merge from the back (`join_loop4`).
* `join_loop5`: the vector becomes the pointwise maximum, and the flag is
  raised exactly when a word grows.
* `merge_eq_join`: for sorted entry lists the merge of the two runs is
  `dotsJoin`: both are strictly increasing lists with the same members
  (`sorted_ext`).
* `sync_join_spec`: **`sync_join` computes the join.** On two prefixes with
  sorted entries, vectors of one length and a join that fits the receiver's
  array, it returns the join's count; the first `count` entries are the
  join's entries; the vector is the join's; the array keeps its size; and
  `changed` is false exactly when the join is the receiver's state.
* `sync_join_checked`: so on two states `dots_valid` accepts the result is
  again one, and denotes `DotStore.join` of the two.
* `sync_join_count_spec`: `sync_join_count` returns the length of the
  join's entries and writes nothing.

Lengths are `u32` in Oak: each array length below `2 ^ 32` is a hypothesis.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Crdt.CodecRefinement

/-! ## The two runs -/

/-- Whether a vector covers a dot: the context lookup of a state without a
cloud, as `sync_join` writes it. -/
def covV (vv : Array UInt64) (w : UInt64) : Bool :=
  decide (dotActor w < vv.size.toUInt32) && decide (dotSeq w ≤ vv.getD (dotActor w).toNat 0)

theorem covV_eq (vv : Array UInt64) (hv : vv.size < 2 ^ 32) (w : UInt64) :
    covV vv w = (⟨[], vv, []⟩ : DotsState).covers w := by
  unfold covV DotsState.covers ctxHas
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, lt_size_iff vv hv, List.not_mem_nil, or_false]

theorem covers_entries (l l' : List Dotted) (vv : Array UInt64) (cl : List UInt64) :
    (⟨l, vv, cl⟩ : DotsState).covers = (⟨l', vv, cl⟩ : DotsState).covers := rfl

/-- The entries of the first list that the join keeps: the ones the second
list holds too, and the ones whose dot the second context does not
contain. -/
def keepL (cb : UInt64 → Bool) : List Dotted → List Dotted → List Dotted
  | [], _ => []
  | x :: la, [] => (x :: la).filter (fun x => !cb x.dot)
  | x :: la, y :: lb =>
    if dottedLess x y then
      if cb x.dot then keepL cb la (y :: lb) else x :: keepL cb la (y :: lb)
    else if dottedLess y x then keepL cb (x :: la) lb
    else x :: keepL cb la lb
termination_by la lb => la.length + lb.length

/-- The entries of the second list that the join adds: the ones the first
list does not hold whose dot the first context does not contain. -/
def addL (ca : UInt64 → Bool) : List Dotted → List Dotted → List Dotted
  | [], lb => lb.filter (fun y => !ca y.dot)
  | _ :: _, [] => []
  | x :: la, y :: lb =>
    if dottedLess x y then addL ca la (y :: lb)
    else if dottedLess y x then
      if ca y.dot then addL ca (x :: la) lb else y :: addL ca (x :: la) lb
    else addL ca la lb
termination_by la lb => la.length + lb.length

theorem keepL_nil_right (cb : UInt64 → Bool) (la : List Dotted) :
    keepL cb la [] = la.filter (fun x => !cb x.dot) := by
  cases la <;> simp [keepL]

theorem addL_nil_right (ca : UInt64 → Bool) (la : List Dotted) : addL ca la [] = [] := by
  cases la <;> simp [addL]

/-- The join has as many entries as the two runs together. -/
theorem dotsJoin_length (ca cb : UInt64 → Bool) (la lb : List Dotted) :
    (dotsJoin ca cb la lb).length = (keepL cb la lb).length + (addL ca la lb).length := by
  fun_induction dotsJoin ca cb la lb with
  | case1 lb => simp [keepL, addL]
  | case2 x la => simp [keepL, addL]
  | case3 x la y lb hxy hcov ih => rw [keepL, addL, if_pos hxy, if_pos hcov, if_pos hxy, ih]
  | case4 x la y lb hxy hcov ih =>
    rw [keepL, addL, if_pos hxy, if_neg hcov, if_pos hxy, List.length_cons, List.length_cons, ih]; omega
  | case5 x la y lb hxy hyx hcov ih =>
    rw [keepL, addL, if_neg hxy, if_pos hyx, if_neg hxy, if_pos hyx, if_pos hcov, ih]
  | case6 x la y lb hxy hyx hcov ih =>
    rw [keepL, addL, if_neg hxy, if_pos hyx, if_neg hxy, if_pos hyx, if_neg hcov, List.length_cons,
      List.length_cons, ih]; omega
  | case7 x la y lb hxy hyx ih =>
    rw [keepL, addL, if_neg hxy, if_neg hyx, if_neg hxy, if_neg hyx, List.length_cons, List.length_cons, ih]
    omega

theorem keepL_sublist (cb : UInt64 → Bool) (la lb : List Dotted) : (keepL cb la lb).Sublist la := by
  fun_induction keepL cb la lb with
  | case1 => exact List.Sublist.refl _
  | case2 x la => exact List.filter_sublist
  | case3 x la y lb hxy hcov ih => exact List.Sublist.cons x ih
  | case4 x la y lb hxy hcov ih => exact List.Sublist.cons_cons x ih
  | case5 x la y lb hxy hyx ih => exact ih
  | case6 x la y lb hxy hyx ih => exact List.Sublist.cons_cons x ih

theorem addL_sublist (ca : UInt64 → Bool) (la lb : List Dotted) : (addL ca la lb).Sublist lb := by
  fun_induction addL ca la lb with
  | case1 lb => exact List.filter_sublist
  | case2 => exact List.nil_sublist _
  | case3 x la y lb hxy ih => exact ih
  | case4 x la y lb hxy hyx hcov ih => exact List.Sublist.cons y ih
  | case5 x la y lb hxy hyx hcov ih => exact List.Sublist.cons_cons y ih
  | case6 x la y lb hxy hyx ih => exact List.Sublist.cons y ih

/-- The kept entries, for sorted lists. -/
theorem keepL_mem (cb : UInt64 → Bool) (la lb : List Dotted) (sa : EntriesSorted la)
    (sb : EntriesSorted lb) (e : Dotted) :
    e ∈ keepL cb la lb ↔ e ∈ la ∧ (e ∈ lb ∨ cb e.dot = false) := by
  fun_induction keepL cb la lb with
  | case1 => simp
  | case2 x la => simp [List.mem_filter]
  | case3 x la y lb hxy hcov ih =>
    have hn := not_mem_of_less x y lb sb hxy
    rw [ih (List.pairwise_cons.mp sa).2 sb]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case4 x la y lb hxy hcov ih =>
    have hn := not_mem_of_less x y lb sb hxy
    rw [List.mem_cons, ih (List.pairwise_cons.mp sa).2 sb]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case5 x la y lb hxy hyx ih =>
    have hn := not_mem_of_less y x la sa hyx
    rw [ih sa (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case6 x la y lb hxy hyx ih =>
    have hxe : x = y := dottedLess_total x y hxy hyx
    subst hxe
    have hna : ¬ x ∈ la := fun h => dottedLess_irrefl x ((List.pairwise_cons.mp sa).1 x h)
    have hnb : ¬ x ∈ lb := fun h => dottedLess_irrefl x ((List.pairwise_cons.mp sb).1 x h)
    rw [List.mem_cons, ih (List.pairwise_cons.mp sa).2 (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons]
    grind

/-- The added entries, for sorted lists. -/
theorem addL_mem (ca : UInt64 → Bool) (la lb : List Dotted) (sa : EntriesSorted la)
    (sb : EntriesSorted lb) (e : Dotted) :
    e ∈ addL ca la lb ↔ e ∈ lb ∧ ¬ e ∈ la ∧ ca e.dot = false := by
  fun_induction addL ca la lb with
  | case1 lb => simp [List.mem_filter]
  | case2 => simp
  | case3 x la y lb hxy ih =>
    have hn := not_mem_of_less x y lb sb hxy
    rw [ih (List.pairwise_cons.mp sa).2 sb]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case4 x la y lb hxy hyx hcov ih =>
    have hn := not_mem_of_less y x la sa hyx
    rw [ih sa (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case5 x la y lb hxy hyx hcov ih =>
    have hn := not_mem_of_less y x la sa hyx
    rw [List.mem_cons, ih sa (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons] at hn ⊢
    grind
  | case6 x la y lb hxy hyx ih =>
    have hxe : x = y := dottedLess_total x y hxy hyx
    subst hxe
    have hna : ¬ x ∈ la := fun h => dottedLess_irrefl x ((List.pairwise_cons.mp sa).1 x h)
    have hnb : ¬ x ∈ lb := fun h => dottedLess_irrefl x ((List.pairwise_cons.mp sb).1 x h)
    rw [ih (List.pairwise_cons.mp sa).2 (List.pairwise_cons.mp sb).2]
    simp only [List.mem_cons]
    grind

/-! ## The merge from the back -/

/-- The merge of two decreasing lists (the two runs, read from the back):
the greater head first. -/
def bmerge : List Dotted → List Dotted → List Dotted
  | ra, [] => ra
  | [], y :: rb => y :: rb
  | x :: ra, y :: rb =>
    if dottedLess y x then x :: bmerge ra (y :: rb) else y :: bmerge (x :: ra) rb
termination_by ra rb => ra.length + rb.length

theorem bmerge_nil_right (ra : List Dotted) : bmerge ra [] = ra := by
  cases ra <;> simp [bmerge]

theorem bmerge_nil_left (rb : List Dotted) : bmerge [] rb = rb := by
  cases rb <;> simp [bmerge]

theorem bmerge_mem (ra rb : List Dotted) (e : Dotted) : e ∈ bmerge ra rb ↔ e ∈ ra ∨ e ∈ rb := by
  fun_induction bmerge ra rb with
  | case1 ra => simp
  | case2 y rb => simp
  | case3 x ra y rb h ih => rw [List.mem_cons, ih]; simp only [List.mem_cons]; grind
  | case4 x ra y rb h ih => rw [List.mem_cons, ih]; simp only [List.mem_cons]; grind

/-- Decreasing: each entry is above the ones after it. -/
def Desc (l : List Dotted) : Prop := l.Pairwise (fun x y => dottedLess y x = true)

theorem bmerge_desc (ra rb : List Dotted) (da : Desc ra) (db : Desc rb)
    (hdis : ∀ e, e ∈ ra → ¬ e ∈ rb) : Desc (bmerge ra rb) := by
  unfold Desc at *
  fun_induction bmerge ra rb with
  | case1 ra => exact da
  | case2 y rb => exact db
  | case3 x ra y rb h ih =>
    have ha' := List.pairwise_cons.mp da
    have hb' := List.pairwise_cons.mp db
    refine List.pairwise_cons.mpr ⟨?_, ih ha'.2 db (fun e he => hdis e (List.mem_cons_of_mem x he))⟩
    intro z hz
    rcases (bmerge_mem _ _ z).mp hz with hz | hz
    · exact ha'.1 z hz
    · rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]; exact h
      · exact dottedLess_trans z y x (hb'.1 z hz) h
  | case4 x ra y rb h ih =>
    have ha' := List.pairwise_cons.mp da
    have hb' := List.pairwise_cons.mp db
    have hne : x ≠ y := fun hxy => hdis x List.mem_cons_self (hxy ▸ List.mem_cons_self)
    have hxy : dottedLess x y = true := by
      apply Classical.byContradiction
      intro hn
      exact hne (dottedLess_total x y hn h)
    refine List.pairwise_cons.mpr ⟨?_, ih da hb'.2 (fun e he hr => hdis e he (List.mem_cons_of_mem y hr))⟩
    intro z hz
    rcases (bmerge_mem _ _ z).mp hz with hz | hz
    · rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]; exact hxy
      · exact dottedLess_trans z x y (ha'.1 z hz) hxy
    · exact hb'.1 z hz

/-- Two strictly increasing lists with the same members are equal. -/
theorem sorted_ext : ∀ (l₁ l₂ : List Dotted), EntriesSorted l₁ → EntriesSorted l₂ →
    (∀ e, e ∈ l₁ ↔ e ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => rfl
    | cons y l₂ => exact absurd ((h y).mpr List.mem_cons_self) (by simp)
  | cons x l₁ ih =>
    intro l₂ s₁ s₂ h
    cases l₂ with
    | nil => exact absurd ((h x).mp List.mem_cons_self) (by simp)
    | cons y l₂ =>
      have h₁ := List.pairwise_cons.mp s₁
      have h₂ := List.pairwise_cons.mp s₂
      have hxy : x = y := by
        have hx := (h x).mp List.mem_cons_self
        have hy := (h y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx with hx | hx
        · exact hx
        · rcases List.mem_cons.mp hy with hy | hy
          · exact hy.symm
          · exact absurd (dottedLess_trans x y x (h₁.1 y hy) (h₂.1 x hx)) (dottedLess_irrefl x)
      subst hxy
      congr 1
      apply ih l₂ h₁.2 h₂.2
      intro e
      constructor
      · intro he
        rcases List.mem_cons.mp ((h e).mp (List.mem_cons_of_mem x he)) with hx | hx
        · rw [hx] at he; exact absurd (h₁.1 x he) (dottedLess_irrefl x)
        · exact hx
      · intro he
        rcases List.mem_cons.mp ((h e).mpr (List.mem_cons_of_mem x he)) with hx | hx
        · rw [hx] at he; exact absurd (h₂.1 x he) (dottedLess_irrefl x)
        · exact hx

/-- **The merge of the two runs is the join**, for sorted entry lists. -/
theorem merge_eq_join (ca cb : UInt64 → Bool) (la lb : List Dotted) (sa : EntriesSorted la)
    (sb : EntriesSorted lb) :
    (bmerge (keepL cb la lb).reverse (addL ca la lb).reverse).reverse = dotsJoin ca cb la lb := by
  have sk : EntriesSorted (keepL cb la lb) := List.Pairwise.sublist (keepL_sublist cb la lb) sa
  have sd : EntriesSorted (addL ca la lb) := List.Pairwise.sublist (addL_sublist ca la lb) sb
  apply sorted_ext _ _ ?_ (dotsJoin_sorted ca cb la lb sa sb)
  · intro e
    rw [List.mem_reverse, bmerge_mem, List.mem_reverse, List.mem_reverse, keepL_mem cb la lb sa sb,
      addL_mem ca la lb sa sb, dotsJoin_mem ca cb la lb sa sb]
    grind
  · unfold EntriesSorted
    rw [List.pairwise_reverse]
    apply bmerge_desc
    · unfold Desc; rw [List.pairwise_reverse]; exact sk
    · unfold Desc; rw [List.pairwise_reverse]; exact sd
    · intro e he hd
      rw [List.mem_reverse] at he hd
      exact ((addL_mem ca la lb sa sb e).mp hd).2.1 ((keepL_sublist cb la lb).subset he)

/-! ## Segments of an array -/

/-- The entries of `X` from `i` up to `c`. -/
def seg (X : Array Dotted) (i c : Nat) : List Dotted := (X.toList.drop i).take (c - i)

theorem seg_cons (X : Array Dotted) (i c : Nat) (hi : i < c) (hc : c ≤ X.size) :
    seg X i c = X.getD i default :: seg X (i + 1) c := by
  unfold seg
  rw [drop_cons_getD X i default (by omega), show c - i = (c - (i + 1)) + 1 by omega, List.take_succ_cons]

theorem seg_end (X : Array Dotted) (i c : Nat) (h : c ≤ i) : seg X i c = [] := by
  unfold seg; rw [show c - i = 0 by omega, List.take_zero]

theorem seg_zero (X : Array Dotted) (c : Nat) : seg X 0 c = X.toList.take c := by
  unfold seg; simp

theorem seg_set (X : Array Dotted) (w : Nat) (d : Dotted) (i c : Nat) (h : w < i) :
    seg (X.setIfInBounds w d) i c = seg X i c := by
  unfold seg
  rw [Array.toList_setIfInBounds, drop_set_lt d X.toList w i h]

theorem take_set (X : Array Dotted) (w : Nat) (d : Dotted) (h : w < X.size) :
    (X.setIfInBounds w d).toList.take (w + 1) = X.toList.take w ++ [d] := by
  rw [Array.toList_setIfInBounds, take_set_succ d X.toList w (by simpa using h)]

theorem take_set_le (X : Array Dotted) (w : Nat) (d : Dotted) (n : Nat) (h : n ≤ w) :
    (X.setIfInBounds w d).toList.take n = X.toList.take n := by
  rw [Array.toList_setIfInBounds, List.take_set_of_le h]

theorem take_succ_getD (X : Array Dotted) (k : Nat) (h : k < X.size) :
    X.toList.take (k + 1) = X.toList.take k ++ [X.getD k default] := by
  rw [List.take_add_one, toList_getElem? X default k h]; rfl

/-- The context lookup as the loops write it. -/
theorem cov_if (vv : Array UInt64) (w : UInt64) :
    (if decide (dotActor w < vv.size.toUInt32) = true
      then some (decide (dotSeq w ≤ vv.getD (dotActor w).toNat 0)) else some false) = some (covV vv w) := by
  unfold covV
  by_cases h : dotActor w < vv.size.toUInt32 <;> simp [h]

/-! ## The three scanning loops -/

/-- What the entries hold and will hold of the kept run. -/
def keptV (cb : UInt64 → Bool) (count n : Nat) (E O : Array Dotted) (i j kept : Nat) : List Dotted :=
  E.toList.take kept ++ keepL cb (seg E i count) (seg O j n)

/-- What the scratch holds and will hold of the added run. -/
def addV (ca : UInt64 → Bool) (count n : Nat) (E O : Array Dotted) (i j added : Nat) : List Dotted :=
  O.toList.take added ++ addL ca (seg E i count) (seg O j n)

/-- The outcome of the first loop from a state `(E, O, i, j, kept, added)`. -/
def Loop1Post (vv ovv : Array UInt64) (count n : UInt32) (E O : Array Dotted) (i j kept added : UInt32)
    (r : Option (Array Dotted × Array Dotted × UInt32 × UInt32 × UInt32 × UInt32)) : Prop :=
  ∃ E' O' i' j' kept' added', r = some (E', O', i', j', kept', added') ∧
    E'.size = E.size ∧ O'.size = O.size ∧ kept'.toNat ≤ i'.toNat ∧ i'.toNat ≤ count.toNat ∧
    added'.toNat ≤ j'.toNat ∧ j'.toNat ≤ n.toNat ∧ (i'.toNat = count.toNat ∨ j'.toNat = n.toNat) ∧
    keptV (covV ovv) count.toNat n.toNat E' O' i'.toNat j'.toNat kept'.toNat =
      keptV (covV ovv) count.toNat n.toNat E O i.toNat j.toNat kept.toNat ∧
    addV (covV vv) count.toNat n.toNat E' O' i'.toNat j'.toNat added'.toNat =
      addV (covV vv) count.toNat n.toNat E O i.toNat j.toNat added.toNat

theorem Loop1Post.of_step {vv ovv : Array UInt64} {count n : UInt32} {E O E2 O2 : Array Dotted}
    {i j kept added i2 j2 kept2 added2 : UInt32}
    {r : Option (Array Dotted × Array Dotted × UInt32 × UInt32 × UInt32 × UInt32)}
    (h : Loop1Post vv ovv count n E2 O2 i2 j2 kept2 added2 r) (hE : E2.size = E.size) (hO : O2.size = O.size)
    (hK : keptV (covV ovv) count.toNat n.toNat E2 O2 i2.toNat j2.toNat kept2.toNat =
      keptV (covV ovv) count.toNat n.toNat E O i.toNat j.toNat kept.toNat)
    (hA : addV (covV vv) count.toNat n.toNat E2 O2 i2.toNat j2.toNat added2.toNat =
      addV (covV vv) count.toNat n.toNat E O i.toNat j.toNat added.toNat) :
    Loop1Post vv ovv count n E O i j kept added r := by
  obtain ⟨E', O', i', j', kept', added', heq, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨E', O', i', j', kept', added', heq, by rw [h1, hE], by rw [h2, hO], h3, h4, h5, h6, h7,
    by rw [h8, hK], by rw [h9, hA]⟩

/-- **The first loop of `sync_join`.** It ends with one side read to its
end; what the entries and the scratch hold at their fronts, with what the
rest of the two runs will add, is what it was at the start. A write is at
or below the read position, so the unread entries are as they were. -/
theorem join_loop1 (vv ovv : Array UInt64) (count n : UInt32) (fuel : Nat) :
    ∀ (E O : Array Dotted) (i j kept added : UInt32),
    E.size < 2 ^ 32 → O.size < 2 ^ 32 → count.toNat ≤ E.size → n.toNat ≤ O.size →
    kept.toNat ≤ i.toNat → i.toNat ≤ count.toNat → added.toNat ≤ j.toNat → j.toNat ≤ n.toNat →
    (count.toNat - i.toNat) + (n.toNat - j.toNat) < fuel →
    Loop1Post vv ovv count n E O i j kept added (sync_join.loop1 E count vv O n ovv i j kept added fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro E O i j kept added hE hO hcE hnO hki hic haj hjn hf
    unfold sync_join.loop1
    by_cases hc : i.toNat < count.toNat ∧ j.toNat < n.toNat
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hia)
      have hc2 : decide (j < n) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hjb)
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte, MergeRefinement.dotted_less_eq, MergeRefinement.dot_actor_eq,
        MergeRefinement.dot_seq_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def, cov_if]
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      have hk1 := toNat_succ kept (by omega)
      have ha1 := toNat_succ added (by omega)
      have sE := seg_cons E i.toNat count.toNat hia hcE
      have sO := seg_cons O j.toNat n.toNat hjb hnO
      by_cases hxy : dottedLess (E.getD i.toNat default) (O.getD j.toNat default) = true
      · by_cases hcov : covV ovv (E.getD i.toNat default).dot = true
        · simp only [hxy, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Option.bind_some]
          refine (ih E O (i + 1) j kept added hE hO hcE hnO (by omega) (by omega) haj hjn (by omega)).of_step
            rfl rfl ?_ ?_
          · unfold keptV; rw [hi1, sE, sO, keepL.eq_3, if_pos hxy, if_pos hcov]
          · unfold addV; rw [hi1, sE, sO, addL.eq_3, if_pos hxy]
        · have hcov' : covV ovv (E.getD i.toNat default).dot = false := by simpa using hcov
          simp only [hxy, hcov', ↓reduceIte, Bool.not_false, Option.bind_some]
          refine (ih (E.setIfInBounds kept.toNat (E.getD i.toNat default)) O (i + 1) j (kept + 1) added
            (by rw [Array.size_setIfInBounds]; exact hE) hO (by rw [Array.size_setIfInBounds]; exact hcE) hnO
            (by omega) (by omega) haj hjn (by omega)).of_step (Array.size_setIfInBounds ..) rfl ?_ ?_
          · unfold keptV
            rw [hi1, hk1, seg_set E _ _ _ _ (by omega), take_set E _ _ (by omega), sE, sO, keepL.eq_3,
              if_pos hxy, if_neg hcov]
            simp
          · unfold addV; rw [hi1, seg_set E _ _ _ _ (by omega), sE, sO, addL.eq_3, if_pos hxy]
      · have hxy' : dottedLess (E.getD i.toNat default) (O.getD j.toNat default) = false := by
          simpa using hxy
        by_cases hyx : dottedLess (O.getD j.toNat default) (E.getD i.toNat default) = true
        · by_cases hcov : covV vv (O.getD j.toNat default).dot = true
          · simp only [hxy', hyx, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Option.bind_some]
            refine (ih E O i (j + 1) kept added hE hO hcE hnO hki hic (by omega) (by omega)
              (by omega)).of_step rfl rfl ?_ ?_
            · unfold keptV; rw [hj1, sE, sO, keepL.eq_3, if_neg hxy, if_pos hyx]
            · unfold addV; rw [hj1, sE, sO, addL.eq_3, if_neg hxy, if_pos hyx, if_pos hcov]
          · have hcov' : covV vv (O.getD j.toNat default).dot = false := by simpa using hcov
            simp only [hxy', hyx, hcov', ↓reduceIte, Bool.not_false, Bool.false_eq_true, Option.bind_some]
            refine (ih E (O.setIfInBounds added.toNat (O.getD j.toNat default)) i (j + 1) kept (added + 1)
              hE (by rw [Array.size_setIfInBounds]; exact hO) hcE (by rw [Array.size_setIfInBounds]; exact hnO)
              hki hic (by omega) (by omega) (by omega)).of_step rfl (Array.size_setIfInBounds ..) ?_ ?_
            · unfold keptV
              rw [hj1, seg_set O _ _ _ _ (by omega), sE, sO, keepL.eq_3, if_neg hxy, if_pos hyx]
            · unfold addV
              rw [hj1, ha1, seg_set O _ _ _ _ (by omega), take_set O _ _ (by omega), sE, sO, addL.eq_3,
                if_neg hxy, if_pos hyx, if_neg hcov]
              simp
        · have hyx' : dottedLess (O.getD j.toNat default) (E.getD i.toNat default) = false := by
            simpa using hyx
          simp only [hxy', hyx', ↓reduceIte, Bool.false_eq_true, Option.bind_some]
          refine (ih (E.setIfInBounds kept.toNat (E.getD i.toNat default)) O (i + 1) (j + 1) (kept + 1) added
            (by rw [Array.size_setIfInBounds]; exact hE) hO (by rw [Array.size_setIfInBounds]; exact hcE) hnO
            (by omega) (by omega) (by omega) (by omega) (by omega)).of_step (Array.size_setIfInBounds ..) rfl
            ?_ ?_
          · unfold keptV
            rw [hi1, hj1, hk1, seg_set E _ _ _ _ (by omega), take_set E _ _ (by omega), sE, sO, keepL.eq_3,
              if_neg hxy, if_neg hyx]
            simp
          · unfold addV
            rw [hi1, hj1, seg_set E _ _ _ _ (by omega), sE, sO, addL.eq_3, if_neg hxy, if_neg hyx]
    · have hc' : (decide (i < count) && decide (j < n)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨E, O, i, j, kept, added, rfl, rfl, rfl, hki, hic, haj, hjn, by omega, rfl, rfl⟩

/-- **The second loop of `sync_join`**: the rest of the receiver's entries
that the other vector does not cover are moved down. -/
theorem join_loop2 (ovv : Array UInt64) (count : UInt32) (fuel : Nat) :
    ∀ (E : Array Dotted) (i kept : UInt32),
    E.size < 2 ^ 32 → count.toNat ≤ E.size → kept.toNat ≤ i.toNat → i.toNat ≤ count.toNat →
    count.toNat - i.toNat < fuel →
    ∃ E' i' kept', sync_join.loop2 E count ovv i kept fuel = some (E', i', kept') ∧
      E'.size = E.size ∧ kept'.toNat ≤ count.toNat ∧
      E'.toList.take kept'.toNat =
        E.toList.take kept.toNat ++ (seg E i.toNat count.toNat).filter (fun x => !covV ovv x.dot) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro E i kept hE hcE hki hic hf
    unfold sync_join.loop2
    by_cases hia : i.toNat < count.toNat
    · have hc1 : decide (i < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hia)
      simp only [hc1, ↓reduceIte, MergeRefinement.dot_actor_eq, MergeRefinement.dot_seq_eq,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, cov_if]
      have hi1 := toNat_succ i (by omega)
      have hk1 := toNat_succ kept (by omega)
      have sE := seg_cons E i.toNat count.toNat hia hcE
      by_cases hcov : covV ovv (E.getD i.toNat default).dot = true
      · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        obtain ⟨E', i', kept', heq, h1, h2, h3⟩ := ih E (i + 1) kept hE hcE (by omega) (by omega) (by omega)
        refine ⟨E', i', kept', heq, h1, h2, ?_⟩
        rw [h3, hi1, sE, List.filter_cons, hcov]
        simp
      · have hcov' : covV ovv (E.getD i.toNat default).dot = false := by simpa using hcov
        simp only [hcov', Bool.not_false, ↓reduceIte, Option.bind_some]
        obtain ⟨E', i', kept', heq, h1, h2, h3⟩ := ih (E.setIfInBounds kept.toNat (E.getD i.toNat default))
          (i + 1) (kept + 1) (by rw [Array.size_setIfInBounds]; exact hE)
          (by rw [Array.size_setIfInBounds]; exact hcE) (by omega) (by omega) (by omega)
        refine ⟨E', i', kept', heq, by rw [h1, Array.size_setIfInBounds], h2, ?_⟩
        rw [h3, hi1, hk1, seg_set E _ _ _ _ (by omega), take_set E _ _ (by omega), sE, List.filter_cons, hcov']
        simp
    · have hc1 : decide (i < count) = false :=
        decide_eq_false (fun h => hia (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨E, i, kept, rfl, rfl, by omega, ?_⟩
      rw [seg_end E _ _ (by omega)]; simp

/-- The third loop is the second, on the scratch and the receiver's
vector. -/
theorem join_loop3_eq (fuel : Nat) : ∀ (vv : Array UInt64) (O : Array Dotted) (n j added : UInt32),
    sync_join.loop3 vv O n j added fuel = sync_join.loop2 O n vv j added fuel := by
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel ih =>
    intro vv O n j added
    unfold sync_join.loop3 sync_join.loop2
    simp only [ih]

/-! ## The merge loop -/

theorem bmerge_cons_left (x y : Dotted) (ra rb : List Dotted) (h : dottedLess y x = true) :
    bmerge (x :: ra) (y :: rb) = x :: bmerge ra (y :: rb) := by
  rw [bmerge]; simp [h]

theorem bmerge_right (y : Dotted) (ra rb : List Dotted)
    (h : ∀ x ra', ra = x :: ra' → ¬ dottedLess y x = true) : bmerge ra (y :: rb) = y :: bmerge ra rb := by
  cases ra with
  | nil => rw [bmerge_nil_left, bmerge_nil_left]
  | cons x ra' =>
    have := h x ra' rfl
    rw [bmerge]; simp [this]

theorem toNat_pred (b : UInt32) (h : 0 < b.toNat) : (b - 1).toNat = b.toNat - 1 := by
  rw [UInt32.toNat_sub_of_le b 1 (by rw [UInt32.le_iff_toNat_le]; exact h)]; rfl

theorem take_reverse_succ (X : Array Dotted) (k : Nat) (h : 0 < k) (hk : k ≤ X.size) :
    (X.toList.take k).reverse = X.getD (k - 1) default :: (X.toList.take (k - 1)).reverse := by
  have := take_succ_getD X (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at this
  rw [this, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- **The fourth loop of `sync_join`**: the first `a` entries and the first
`b` entries of the scratch, merged from the back into the first `a + b`
entries. The loop writes at `a + b - 1`, at or above every entry it has
not read. -/
theorem join_loop4 (O : Array Dotted) (fuel : Nat) :
    ∀ (E : Array Dotted) (a b : UInt32), E.size < 2 ^ 32 → a.toNat + b.toNat ≤ E.size →
    b.toNat ≤ O.size → a.toNat + b.toNat < fuel →
    ∃ E' a', sync_join.loop4 E O a b fuel = some (E', a', 0) ∧ E'.size = E.size ∧
      (∀ k, a.toNat + b.toNat ≤ k → E'.getD k default = E.getD k default) ∧
      E'.toList.take (a.toNat + b.toNat) =
        (bmerge (E.toList.take a.toNat).reverse (O.toList.take b.toNat).reverse).reverse := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro E a b hE hab hbO hf
    unfold sync_join.loop4
    by_cases hb : 0 < b.toNat
    · have hc : decide (b > 0) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hb)
      have hb1 := toNat_pred b hb
      have hsum : (a + b).toNat = a.toNat + b.toNat := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hab1 : (a + b - 1).toNat = a.toNat + b.toNat - 1 := by
        rw [toNat_pred (a + b) (by omega), hsum]
      have hOy := take_reverse_succ O b.toNat hb hbO
      simp only [hc, ↓reduceIte, MergeRefinement.dotted_less_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, hb1, hab1]
      by_cases hcond : 0 < a.toNat ∧
          dottedLess (O.getD (b.toNat - 1) default) (E.getD (a.toNat - 1) default) = true
      · obtain ⟨ha, hless⟩ := hcond
        have ha1 := toNat_pred a ha
        have hca : decide (a > 0) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr ha)
        rw [ha1]
        simp only [hca, hless, Bool.and_self, ↓reduceIte, Option.bind_some]
        obtain ⟨E', a', heq, hsz, hfr, htk⟩ := ih
          (E.setIfInBounds (a.toNat + b.toNat - 1) (E.getD (a.toNat - 1) default)) (a - 1) b
          (by rw [Array.size_setIfInBounds]; exact hE) (by rw [Array.size_setIfInBounds, ha1]; omega) hbO
          (by rw [ha1]; omega)
        rw [Array.size_setIfInBounds] at hsz
        rw [ha1] at hfr htk
        refine ⟨E', a', heq, hsz, fun k hk => ?_, ?_⟩
        · rw [hfr k (by omega), getD_set, if_neg (by omega)]
        · have hlast : E'.getD (a.toNat - 1 + b.toNat) default = E.getD (a.toNat - 1) default := by
            rw [hfr _ (Nat.le_refl _), getD_set, if_pos ⟨by omega, by omega⟩]
          have hEx := take_reverse_succ E a.toNat ha (by omega)
          rw [show a.toNat + b.toNat = (a.toNat - 1 + b.toNat) + 1 by omega,
            take_succ_getD E' _ (by omega), htk, hlast, take_set_le E _ _ _ (by omega), hEx, hOy,
            bmerge_cons_left _ _ _ _ hless, List.reverse_cons]
      · have hcd : (decide (a > 0) &&
            dottedLess (O.getD (b.toNat - 1) default) (E.getD (a - 1).toNat default)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases ha : 0 < a.toNat
          · right
            rw [toNat_pred a ha]
            have : ¬ dottedLess (O.getD (b.toNat - 1) default) (E.getD (a.toNat - 1) default) = true :=
              fun h => hcond ⟨ha, h⟩
            simpa using this
          · left
            intro h
            exact ha (UInt32.lt_iff_toNat_lt.mp h)
        simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        obtain ⟨E', a', heq, hsz, hfr, htk⟩ := ih
          (E.setIfInBounds (a.toNat + b.toNat - 1) (O.getD (b.toNat - 1) default)) a (b - 1)
          (by rw [Array.size_setIfInBounds]; exact hE) (by rw [Array.size_setIfInBounds, hb1]; omega)
          (by rw [hb1]; omega) (by rw [hb1]; omega)
        rw [Array.size_setIfInBounds] at hsz
        rw [hb1] at hfr htk
        refine ⟨E', a', heq, hsz, fun k hk => ?_, ?_⟩
        · rw [hfr k (by omega), getD_set, if_neg (by omega)]
        · have hlast : E'.getD (a.toNat + (b.toNat - 1)) default = O.getD (b.toNat - 1) default := by
            rw [hfr _ (Nat.le_refl _), getD_set, if_pos ⟨by omega, by omega⟩]
          rw [show a.toNat + b.toNat = (a.toNat + (b.toNat - 1)) + 1 by omega,
            take_succ_getD E' _ (by omega), htk, hlast, take_set_le E _ _ _ (by omega), hOy,
            bmerge_right, List.reverse_cons]
          intro x ra' hra hless
          by_cases ha : 0 < a.toNat
          · have hEx := take_reverse_succ E a.toNat ha (by omega)
            rw [hEx] at hra
            have hx : E.getD (a.toNat - 1) default = x := (List.cons.inj hra).1
            exact hcond ⟨ha, by rw [hx]; exact hless⟩
          · rw [show a.toNat = 0 by omega] at hra
            simp at hra
    · have hb0 : b = 0 := UInt32.toNat.inj (by show b.toNat = 0; omega)
      subst hb0
      have hc : decide ((0 : UInt32) > 0) = false := by decide
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      refine ⟨E, a, rfl, rfl, fun _ _ => rfl, ?_⟩
      have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h0, Nat.add_zero, List.take_zero, List.reverse_nil, bmerge_nil_right, List.reverse_reverse]

/-! ## The vector loop -/

/-- **The fifth loop of `sync_join`**: the vector becomes the pointwise
maximum, and the flag is raised exactly when a word grows. -/
theorem join_loop5 (ovv : Array UInt64) (fuel : Nat) :
    ∀ (vv : Array UInt64) (i : UInt32) (changed : Bool), vv.size < 2 ^ 32 → i.toNat ≤ vv.size →
    vv.size - i.toNat < fuel →
    ∃ vv' i' changed', sync_join.loop5 vv ovv i changed fuel = some (vv', i', changed') ∧
      vv'.size = vv.size ∧
      (∀ k, vv'.getD k 0 =
        if i.toNat ≤ k ∧ k < vv.size then maxJoin (vv.getD k 0) (ovv.getD k 0) else vv.getD k 0) ∧
      (changed' = true ↔
        changed = true ∨ ∃ k, i.toNat ≤ k ∧ k < vv.size ∧ vv.getD k 0 < ovv.getD k 0) := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro vv i changed hv hi hf
    unfold sync_join.loop5
    by_cases hlt : i.toNat < vv.size
    · have hc : decide (i < vv.size.toUInt32) = true := decide_eq_true ((lt_size_iff vv hv i).mpr hlt)
      have hi1 := toNat_succ i (by omega)
      simp only [hc, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
      by_cases hgrow : vv.getD i.toNat 0 < ovv.getD i.toNat 0
      · simp only [hgrow, decide_true, ↓reduceIte, Option.bind_some]
        obtain ⟨vv', i', ch', heq, hsz, hget, hch⟩ := ih (vv.setIfInBounds i.toNat (ovv.getD i.toNat 0))
          (i + 1) true (by rw [Array.size_setIfInBounds]; exact hv)
          (by rw [Array.size_setIfInBounds]; omega) (by rw [Array.size_setIfInBounds]; omega)
        rw [Array.size_setIfInBounds] at hsz hget
        refine ⟨vv', i', ch', heq, hsz, fun k => ?_, ?_⟩
        · rw [hget k, hi1, getD_setIfInBounds]
          by_cases hk : i.toNat = k
          · subst hk
            rw [if_neg (by omega), if_pos ⟨rfl, hlt⟩, if_pos ⟨Nat.le_refl _, hlt⟩]
            unfold maxJoin; rw [if_pos hgrow]
          · by_cases hk2 : i.toNat + 1 ≤ k ∧ k < vv.size
            · rw [if_pos hk2, if_neg (by omega), if_pos (by omega)]
            · rw [if_neg hk2, if_neg (by omega), if_neg (by omega)]
        · exact ⟨fun _ => Or.inr ⟨i.toNat, Nat.le_refl _, hlt, hgrow⟩, fun _ => hch.mpr (Or.inl rfl)⟩
      · simp only [hgrow, decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        obtain ⟨vv', i', ch', heq, hsz, hget, hch⟩ := ih vv (i + 1) changed hv (by omega) (by omega)
        refine ⟨vv', i', ch', heq, hsz, fun k => ?_, ?_⟩
        · rw [hget k, hi1]
          by_cases hk : i.toNat = k
          · subst hk
            rw [if_neg (by omega), if_pos ⟨Nat.le_refl _, hlt⟩]
            unfold maxJoin; rw [if_neg hgrow]
          · by_cases hk2 : i.toNat + 1 ≤ k ∧ k < vv.size
            · rw [if_pos hk2, if_pos (by omega)]
            · rw [if_neg hk2, if_neg (by omega)]
        · rw [hch, hi1]
          constructor
          · rintro (h | ⟨k, h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨k, by omega, h2, h3⟩
          · rintro (h | ⟨k, h1, h2, h3⟩)
            · exact Or.inl h
            · refine Or.inr ⟨k, ?_, h2, h3⟩
              by_cases hk : i.toNat = k
              · subst hk; exact absurd h3 hgrow
              · omega
    · have hc : decide (i < vv.size.toUInt32) = false :=
        decide_eq_false (fun h => hlt ((lt_size_iff vv hv i).mp h))
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      refine ⟨vv, i, changed, rfl, rfl, fun k => by rw [if_neg (by omega)], ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨k, h1, h2, _⟩)
        · exact h
        · omega

/-! ## `sync_join` -/

/-- The join of two states without clouds: the entry join under the two
vectors, the pointwise maximum of the vectors, and no cloud. -/
theorem joinState_nil (la lb : List Dotted) (va vb : Array UInt64) (hva : va.size < 2 ^ 32)
    (hvb : vb.size < 2 ^ 32) :
    dotsJoinState ⟨la, va, []⟩ ⟨lb, vb, []⟩ = ⟨dotsJoin (covV va) (covV vb) la lb, vvJoin va vb, []⟩ := by
  have h1 : (⟨la, va, []⟩ : DotsState).covers = covV va := by
    funext w; rw [covV_eq va hva]; rfl
  have h2 : (⟨lb, vb, []⟩ : DotsState).covers = covV vb := by
    funext w; rw [covV_eq vb hvb]; rfl
  unfold dotsJoinState
  simp only [h1, h2, gsetUnion, compactL]

/-- **`sync_join` computes the join.** For two prefixes with sorted
entries, vectors of one length, lengths inside the 32-bit span range and a
join that fits the receiver's array: the call returns the join's count; the
first `count` entries are the join's entries, the vector is the join's, the
arrays keep their sizes and the other vector is returned as given; and
`changed` is false exactly when the join is the receiver's state. -/
theorem sync_join_spec (entries other : Array Dotted) (vv ovv : Array UInt64) (count n : UInt32)
    (he : entries.size < 2 ^ 32) (ho : other.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hvo : ovv.size = vv.size)
    (hc : count.toNat ≤ entries.size) (hn : n.toNat ≤ other.size)
    (sa : EntriesSorted (entries.toList.take count.toNat)) (sb : EntriesSorted (other.toList.take n.toNat))
    (hfit : (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
      ⟨other.toList.take n.toNat, ovv, []⟩).entries.length ≤ entries.size)
    (fuel : Nat) (hf : entries.size + other.size + vv.size + 2 ≤ fuel) :
    ∃ r entries' other', sync_join entries count vv other n ovv fuel =
        some (r, entries', (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
          ⟨other.toList.take n.toNat, ovv, []⟩).vv, other', ovv) ∧
      entries'.size = entries.size ∧ other'.size = other.size ∧
      r.count.toNat = (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
        ⟨other.toList.take n.toNat, ovv, []⟩).entries.length ∧
      entries'.toList.take r.count.toNat = (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
        ⟨other.toList.take n.toNat, ovv, []⟩).entries ∧
      (r.changed = false ↔ dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
        ⟨other.toList.take n.toNat, ovv, []⟩ = ⟨entries.toList.take count.toNat, vv, []⟩) := by
  have hJ := joinState_nil (entries.toList.take count.toNat) (other.toList.take n.toNat) vv ovv hv (by omega)
  rw [hJ] at hfit ⊢
  dsimp only at hfit ⊢
  generalize hla : entries.toList.take count.toNat = la at sa hfit ⊢
  generalize hlb : other.toList.take n.toNat = lb at sb hfit ⊢
  have h00 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨E1, O1, i1, j1, k1, a1, e1, sE1, sO1, hki1, hic1, haj1, hjn1, hor, hK, hA⟩ :=
    join_loop1 vv ovv count n fuel entries other 0 0 0 0 he ho hc hn (by simp) (by simp) (by simp) (by simp)
      (by rw [h00]; omega)
  obtain ⟨E2, i2, k2, e2, sE2, hk2c, hT2⟩ := join_loop2 ovv count fuel E1 i1 k1 (by omega) (by omega) hki1 hic1
    (by omega)
  obtain ⟨O3, j3, a3, e3, sO3, ha3n, hT3⟩ := join_loop2 vv n fuel O1 j1 a1 (by omega) (by omega) haj1 hjn1
    (by omega)
  unfold keptV at hK
  unfold addV at hA
  rw [h00, List.take_zero, List.nil_append, seg_zero, seg_zero, hla, hlb] at hK hA
  have hKeep : E2.toList.take k2.toNat = keepL (covV ovv) la lb := by
    rw [hT2, ← hK]
    rcases hor with h | h
    · rw [seg_end E1 _ _ (by omega)]; simp [keepL]
    · rw [seg_end O1 _ _ (by omega), keepL_nil_right]
  have hAdd : O3.toList.take a3.toNat = addL (covV vv) la lb := by
    rw [hT3, ← hA]
    rcases hor with h | h
    · rw [seg_end E1 _ _ (by omega)]; simp [addL]
    · rw [seg_end O1 _ _ (by omega), addL_nil_right]; simp
  have hk2len : k2.toNat = (keepL (covV ovv) la lb).length := by
    rw [← hKeep, List.length_take, Array.length_toList]; omega
  have ha3len : a3.toNat = (addL (covV vv) la lb).length := by
    rw [← hAdd, List.length_take, Array.length_toList]; omega
  have hlen := dotsJoin_length (covV vv) (covV ovv) la lb
  obtain ⟨E4, a4, e4, sE4, _, hT4⟩ := join_loop4 O3 fuel E2 k2 a3 (by omega) (by omega) (by omega) (by omega)
  rw [hKeep, hAdd, merge_eq_join (covV vv) (covV ovv) la lb sa sb] at hT4
  obtain ⟨vv5, i5, ch5, e5, sv5, hget5, hch5⟩ := join_loop5 ovv fuel vv 0 ((k2 != count) || (a3 != 0)) hv
    (by simp) (by rw [h00]; omega)
  have hvv : vv5 = vvJoin vv ovv := by
    apply ext_getD (by rw [sv5, vvJoin_size])
    intro k hk
    rw [hget5 k, vvJoin_getD vv ovv k (by omega), h00, if_pos ⟨Nat.zero_le _, by omega⟩]
  have hsumN : (k2 + a3).toNat = k2.toNat + a3.toNat := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hlal : la.length = count.toNat := by
    rw [← hla, List.length_take, Array.length_toList]; omega
  unfold sync_join
  simp only [e1, e2, join_loop3_eq, e3, e4, e5, hvv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨_, _, _, rfl, by rw [sE4, sE2, sE1], by rw [sO3, sO1], ?_, ?_, ?_⟩
  · show (k2 + a3).toNat = _
    rw [hsumN, hlen]; omega
  · show E4.toList.take (k2 + a3).toNat = _
    rw [hsumN]; exact hT4
  · show ch5 = false ↔ _
    rw [DotsState.mk.injEq]
    constructor
    · intro hfalse
      have hnot : ¬ (ch5 = true) := by rw [hfalse]; simp
      rw [hch5] at hnot
      have hkc : k2 = count := by
        apply Classical.byContradiction
        intro hne
        exact hnot (Or.inl (by simp [hne]))
      have ha0 : a3 = 0 := by
        apply Classical.byContradiction
        intro hne
        exact hnot (Or.inl (by simp [hne]))
      have hK' : keepL (covV ovv) la lb = la :=
        List.Sublist.eq_of_length (keepL_sublist _ _ _) (by rw [← hk2len, hkc, hlal])
      have hA' : addL (covV vv) la lb = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← ha3len, ha0]; rfl)
      refine ⟨?_, ?_, rfl⟩
      · rw [← merge_eq_join (covV vv) (covV ovv) la lb sa sb, hK', hA', List.reverse_nil, bmerge_nil_right,
          List.reverse_reverse]
      · apply ext_getD (vvJoin_size _ _)
        intro k hk
        rw [vvJoin_size] at hk
        rw [vvJoin_getD _ _ k hk]
        unfold maxJoin
        rw [if_neg (fun h => hnot (Or.inr ⟨k, by rw [h00]; omega, hk, h⟩))]
    · rintro ⟨hE, hV, _⟩
      have hA' : addL (covV vv) la lb = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        have hm := (addL_mem (covV vv) la lb sa sb e).mp he
        have : e ∈ dotsJoin (covV vv) (covV ovv) la lb :=
          (dotsJoin_mem _ _ _ _ sa sb e).mpr (Or.inr (Or.inr ⟨hm.1, hm.2.2⟩))
        rw [hE] at this
        exact hm.2.1 this
      have ha0 : a3.toNat = 0 := by rw [ha3len, hA']; rfl
      have hk : k2.toNat = count.toNat := by
        have := congrArg List.length hE
        rw [hlen, hlal] at this
        omega
      cases hc5 : ch5 with
      | false => rfl
      | true =>
        exfalso
        rcases hch5.mp hc5 with h | ⟨k, _, hk', hlt⟩
        · have e1' : k2 = count := UInt32.toNat.inj hk
          have e2' : a3 = 0 := UInt32.toNat.inj ha0
          rw [e1', e2'] at h
          simp at h
        · have : (vvJoin vv ovv).getD k 0 = vv.getD k 0 := congrArg (fun v => v.getD k 0) hV
          rw [vvJoin_getD vv ovv k hk'] at this
          unfold maxJoin at this
          rw [if_pos hlt] at this
          rw [this] at hlt
          exact absurd hlt (UInt64.lt_irrefl _)

/-- **The state `sync_join` leaves is the join**, as a state: for two
prefixes with sorted entries, vectors of one length and a join that fits,
the first `count` entries with the returned vector are `dotsJoinState` of
the two states (the join `dots_merge` computes), and `changed` is false
exactly when that is the receiver's state. -/
theorem sync_join_live (entries other : Array Dotted) (vv ovv : Array UInt64) (count n : UInt32)
    (he : entries.size < 2 ^ 32) (ho : other.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hvo : ovv.size = vv.size)
    (hc : count.toNat ≤ entries.size) (hn : n.toNat ≤ other.size)
    (sa : EntriesSorted (entries.toList.take count.toNat)) (sb : EntriesSorted (other.toList.take n.toNat))
    (hfit : (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
      ⟨other.toList.take n.toNat, ovv, []⟩).entries.length ≤ entries.size)
    (fuel : Nat) (hf : entries.size + other.size + vv.size + 2 ≤ fuel) :
    ∃ r entries' vv' other', sync_join entries count vv other n ovv fuel = some (r, entries', vv', other', ovv) ∧
      entries'.size = entries.size ∧ vv'.size = vv.size ∧ other'.size = other.size ∧
      (⟨entries'.toList.take r.count.toNat, vv', []⟩ : DotsState) =
        dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ ⟨other.toList.take n.toNat, ovv, []⟩ ∧
      (r.changed = false ↔
        (⟨entries'.toList.take r.count.toNat, vv', []⟩ : DotsState) = ⟨entries.toList.take count.toNat, vv, []⟩) := by
  obtain ⟨r, entries', other', heq, h1, h2, h3, h4, h5⟩ := sync_join_spec entries other vv ovv count n he ho hv
    hvo hc hn sa sb hfit fuel hf
  have hlive : (⟨entries'.toList.take r.count.toNat, (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
      ⟨other.toList.take n.toNat, ovv, []⟩).vv, []⟩ : DotsState) =
      dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ ⟨other.toList.take n.toNat, ovv, []⟩ := by
    rw [h4, joinState_nil _ _ vv ovv hv (by omega)]
  refine ⟨r, entries', _, other', heq, h1, ?_, h2, hlive, ?_⟩
  · rw [dotsJoinState_vv_size]
  · rw [hlive]; exact h5

/-- **`sync_join` on two valid states.** For two states `dots_valid`
accepts, held without clouds in prefixes of their arrays, with vectors of
one length and a join that fits: the state `sync_join` leaves is the join
`dots_merge` computes (`dotsJoinState`), is again one `dots_valid` accepts,
and denotes `DotStore.join` of the two states. -/
theorem sync_join_checked (entries other : Array Dotted) (vv ovv : Array UInt64) (count n : UInt32)
    (he : entries.size < 2 ^ 32) (ho : other.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hvo : ovv.size = vv.size)
    (hc : count.toNat ≤ entries.size) (hn : n.toNat ≤ other.size)
    (ca : DotsChecked ⟨entries.toList.take count.toNat, vv, []⟩)
    (cb : DotsChecked ⟨other.toList.take n.toNat, ovv, []⟩)
    (hfit : (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
      ⟨other.toList.take n.toNat, ovv, []⟩).entries.length ≤ entries.size)
    (fuel : Nat) (hf : entries.size + other.size + vv.size + 2 ≤ fuel) :
    ∃ r entries' vv' other', sync_join entries count vv other n ovv fuel = some (r, entries', vv', other', ovv) ∧
      entries'.size = entries.size ∧ vv'.size = vv.size ∧ other'.size = other.size ∧
      (⟨entries'.toList.take r.count.toNat, vv', []⟩ : DotsState) =
        dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩ ⟨other.toList.take n.toNat, ovv, []⟩ ∧
      DotsChecked ⟨entries'.toList.take r.count.toNat, vv', []⟩ ∧
      dotsOf ⟨entries'.toList.take r.count.toNat, vv', []⟩ =
        DotStore.join (dotsOf ⟨entries.toList.take count.toNat, vv, []⟩)
          (dotsOf ⟨other.toList.take n.toNat, ovv, []⟩) ∧
      (r.changed = false ↔
        (⟨entries'.toList.take r.count.toNat, vv', []⟩ : DotsState) = ⟨entries.toList.take count.toNat, vv, []⟩) := by
  obtain ⟨r, entries', vv', other', heq, h1, h2, h3, hlive, h5⟩ := sync_join_live entries other vv ovv count n he
    ho hv hvo hc hn ca.1.entries_sorted cb.1.entries_sorted hfit fuel hf
  refine ⟨r, entries', vv', other', heq, h1, h2, h3, hlive, ?_, ?_, h5⟩
  · rw [hlive]; exact dotsJoinState_checked _ _ ca cb hvo.symm
  · rw [hlive]; exact dotsJoinState_refines _ _ ca.1.entries_sorted cb.1.entries_sorted hvo.symm

/-! ## `sync_join_count` -/

theorem seg_length_le (X : Array Dotted) (i c : Nat) : (seg X i c).length ≤ c - i := by
  unfold seg; rw [List.length_take]; omega

/-- The first loop of `sync_join_count`: the count grows by the entries of
the join decided so far. -/
theorem count_loop1 (vv ovv : Array UInt64) (E O : Array Dotted) (count n : UInt32) (fuel : Nat) :
    ∀ (i j : UInt32) (k : UInt64), count.toNat ≤ E.size → n.toNat ≤ O.size →
    i.toNat ≤ count.toNat → j.toNat ≤ n.toNat →
    k.toNat + (count.toNat - i.toNat) + (n.toNat - j.toNat) < 2 ^ 64 →
    (count.toNat - i.toNat) + (n.toNat - j.toNat) < fuel →
    ∃ i' j' k', sync_join_count.loop1 E count vv O n ovv i j k fuel = some (i', j', k') ∧
      i'.toNat ≤ count.toNat ∧ j'.toNat ≤ n.toNat ∧ (i'.toNat = count.toNat ∨ j'.toNat = n.toNat) ∧
      i.toNat ≤ i'.toNat ∧ j.toNat ≤ j'.toNat ∧
      k'.toNat ≤ k.toNat + (i'.toNat - i.toNat) + (j'.toNat - j.toNat) ∧
      k'.toNat + (dotsJoin (covV vv) (covV ovv) (seg E i'.toNat count.toNat) (seg O j'.toNat n.toNat)).length =
        k.toNat + (dotsJoin (covV vv) (covV ovv) (seg E i.toNat count.toNat) (seg O j.toNat n.toNat)).length := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro i j k hcE hnO hic hjn hk hf
    have hcb := count.toNat_lt
    have hnb := n.toNat_lt
    unfold sync_join_count.loop1
    by_cases hc : i.toNat < count.toNat ∧ j.toNat < n.toNat
    · obtain ⟨hia, hjb⟩ := hc
      have hc1 : decide (i < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hia)
      have hc2 : decide (j < n) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hjb)
      simp only [hc1, hc2, Bool.and_self, ↓reduceIte, MergeRefinement.dotted_less_eq,
        MergeRefinement.dot_actor_eq, MergeRefinement.dot_seq_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, cov_if]
      have hi1 := toNat_succ i (by omega)
      have hj1 := toNat_succ j (by omega)
      have hk1 := toNat_succ64 k (by omega)
      have sE := seg_cons E i.toNat count.toNat hia hcE
      have sO := seg_cons O j.toNat n.toNat hjb hnO
      by_cases hxy : dottedLess (E.getD i.toNat default) (O.getD j.toNat default) = true
      · by_cases hcov : covV ovv (E.getD i.toNat default).dot = true
        · simp only [hxy, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Option.bind_some]
          obtain ⟨i', j', k', heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih (i + 1) j k hcE hnO (by omega) hjn
            (by omega) (by omega)
          refine ⟨i', j', k', heq, h1, h2, h3, by omega, h5, by omega, ?_⟩
          rw [h7, hi1, sE, sO, dotsJoin.eq_3, if_pos hxy, if_pos hcov]
        · have hcov' : covV ovv (E.getD i.toNat default).dot = false := by simpa using hcov
          simp only [hxy, hcov', ↓reduceIte, Bool.not_false, Option.bind_some]
          obtain ⟨i', j', k', heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih (i + 1) j (k + 1) hcE hnO (by omega) hjn
            (by omega) (by omega)
          refine ⟨i', j', k', heq, h1, h2, h3, by omega, h5, by omega, ?_⟩
          rw [h7, hi1, hk1, sE, sO, dotsJoin.eq_3, if_pos hxy, if_neg hcov, List.length_cons]; omega
      · have hxy' : dottedLess (E.getD i.toNat default) (O.getD j.toNat default) = false := by
          simpa using hxy
        by_cases hyx : dottedLess (O.getD j.toNat default) (E.getD i.toNat default) = true
        · by_cases hcov : covV vv (O.getD j.toNat default).dot = true
          · simp only [hxy', hyx, hcov, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Option.bind_some]
            obtain ⟨i', j', k', heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih i (j + 1) k hcE hnO hic (by omega)
              (by omega) (by omega)
            refine ⟨i', j', k', heq, h1, h2, h3, h4, by omega, by omega, ?_⟩
            rw [h7, hj1, sE, sO, dotsJoin.eq_3, if_neg hxy, if_pos hyx, if_pos hcov]
          · have hcov' : covV vv (O.getD j.toNat default).dot = false := by simpa using hcov
            simp only [hxy', hyx, hcov', ↓reduceIte, Bool.not_false, Bool.false_eq_true, Option.bind_some]
            obtain ⟨i', j', k', heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih i (j + 1) (k + 1) hcE hnO hic (by omega)
              (by omega) (by omega)
            refine ⟨i', j', k', heq, h1, h2, h3, h4, by omega, by omega, ?_⟩
            rw [h7, hj1, hk1, sE, sO, dotsJoin.eq_3, if_neg hxy, if_pos hyx, if_neg hcov, List.length_cons]
            omega
        · have hyx' : dottedLess (O.getD j.toNat default) (E.getD i.toNat default) = false := by
            simpa using hyx
          simp only [hxy', hyx', ↓reduceIte, Bool.false_eq_true, Option.bind_some]
          obtain ⟨i', j', k', heq, h1, h2, h3, h4, h5, h6, h7⟩ := ih (i + 1) (j + 1) (k + 1) hcE hnO (by omega)
            (by omega) (by omega) (by omega)
          refine ⟨i', j', k', heq, h1, h2, h3, by omega, by omega, by omega, ?_⟩
          rw [h7, hi1, hj1, hk1, sE, sO, dotsJoin.eq_3, if_neg hxy, if_neg hyx, List.length_cons]; omega
    · have hc' : (decide (i < count) && decide (j < n)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
          UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt]
        omega
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨i, j, k, rfl, hic, hjn, by omega, Nat.le_refl _, Nat.le_refl _, by omega, rfl⟩

/-- The second loop of `sync_join_count`: the rest of one side, counted
when the other vector does not cover the dot. -/
theorem count_loop2 (ovv : Array UInt64) (E : Array Dotted) (count : UInt32) (fuel : Nat) :
    ∀ (i : UInt32) (k : UInt64), count.toNat ≤ E.size → i.toNat ≤ count.toNat →
    k.toNat + (count.toNat - i.toNat) < 2 ^ 64 → count.toNat - i.toNat < fuel →
    ∃ i' k', sync_join_count.loop2 E count ovv i k fuel = some (i', k') ∧
      k'.toNat = k.toNat + ((seg E i.toNat count.toNat).filter (fun x => !covV ovv x.dot)).length := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro i k hcE hic hk hf
    have hcb := count.toNat_lt
    unfold sync_join_count.loop2
    by_cases hia : i.toNat < count.toNat
    · have hc1 : decide (i < count) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hia)
      simp only [hc1, ↓reduceIte, MergeRefinement.dot_actor_eq, MergeRefinement.dot_seq_eq,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, cov_if]
      have hi1 := toNat_succ i (by omega)
      have hk1 := toNat_succ64 k (by omega)
      have sE := seg_cons E i.toNat count.toNat hia hcE
      by_cases hcov : covV ovv (E.getD i.toNat default).dot = true
      · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        obtain ⟨i', k', heq, h1⟩ := ih (i + 1) k hcE (by omega) (by omega) (by omega)
        refine ⟨i', k', heq, ?_⟩
        rw [h1, hi1, sE, List.filter_cons, hcov]
        simp
      · have hcov' : covV ovv (E.getD i.toNat default).dot = false := by simpa using hcov
        simp only [hcov', Bool.not_false, ↓reduceIte, Option.bind_some]
        obtain ⟨i', k', heq, h1⟩ := ih (i + 1) (k + 1) hcE (by omega) (by omega) (by omega)
        refine ⟨i', k', heq, ?_⟩
        rw [h1, hi1, hk1, sE, List.filter_cons, hcov']
        simp; omega
    · have hc1 : decide (i < count) = false :=
        decide_eq_false (fun h => hia (UInt32.lt_iff_toNat_lt.mp h))
      simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨i, k, rfl, ?_⟩
      rw [seg_end E _ _ (by omega)]; simp

theorem count_loop3_eq (fuel : Nat) : ∀ (vv : Array UInt64) (O : Array Dotted) (n j : UInt32) (k : UInt64),
    sync_join_count.loop3 vv O n j k fuel = sync_join_count.loop2 O n vv j k fuel := by
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel ih =>
    intro vv O n j k
    unfold sync_join_count.loop3 sync_join_count.loop2
    simp only [ih]

/-- **`sync_join_count` is the entry count of the join**, and it returns
the four arrays as given. -/
theorem sync_join_count_spec (entries other : Array Dotted) (vv ovv : Array UInt64) (count n : UInt32)
    (hv : vv.size < 2 ^ 32) (hvo : ovv.size < 2 ^ 32) (hc : count.toNat ≤ entries.size)
    (hn : n.toNat ≤ other.size) (fuel : Nat) (hf : count.toNat + n.toNat < fuel) :
    ∃ k, sync_join_count entries count vv other n ovv fuel = some (k, entries, vv, other, ovv) ∧
      k.toNat = (dotsJoinState ⟨entries.toList.take count.toNat, vv, []⟩
        ⟨other.toList.take n.toNat, ovv, []⟩).entries.length := by
  rw [joinState_nil _ _ vv ovv hv hvo]
  dsimp only
  have h00 : (0 : UInt32).toNat = 0 := rfl
  have h064 : (0 : UInt64).toNat = 0 := rfl
  have hcb := count.toNat_lt
  have hnb := n.toNat_lt
  obtain ⟨i1, j1, k1, e1, hi1, hj1, hor, _, _, hkb, hk1⟩ := count_loop1 vv ovv entries other count n fuel 0 0 0
    hc hn (by simp) (by simp) (by rw [h00, h064]; omega) (by rw [h00]; omega)
  rw [h00, h064] at hkb
  rw [h00, h064, seg_zero, seg_zero, Nat.zero_add] at hk1
  obtain ⟨i2, k2, e2, hk2⟩ := count_loop2 ovv entries count fuel i1 k1 hc hi1 (by omega) (by omega)
  have hfl := List.length_filter_le (fun x : Dotted => !covV ovv x.dot) (seg entries i1.toNat count.toNat)
  have hsl := seg_length_le entries i1.toNat count.toNat
  obtain ⟨j3, k3, e3, hk3⟩ := count_loop2 vv other n fuel j1 k2 hn hj1 (by omega) (by omega)
  unfold sync_join_count
  simp only [e1, e2, count_loop3_eq, e3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨k3, rfl, ?_⟩
  rw [hk3, hk2, ← hk1]
  rcases hor with h | h
  · rw [seg_end entries _ _ (by omega)]; simp [dotsJoin]
  · rw [seg_end other _ _ (by omega), dotsJoin_nil_right]; simp

end Oak.Stdlib.Crdt.SyncRefinement
