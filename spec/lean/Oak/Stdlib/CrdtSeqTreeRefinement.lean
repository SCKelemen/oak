import Oak.Stdlib.CrdtSeqRefinement

/-!
# Oak.Stdlib.CrdtSeqTreeRefinement — the order of a sequence with its depth columns

The model side of the sequence's inserts (`stdlib/crdt_seq.oak`): the Fugue
traversal with the two depth columns the index stores, what adding a leaf
does to it, and the slot searches of `seq_right_slot` and `seq_left_slot`
as a function on lists. Nothing here mentions the extracted code;
`CrdtSeqInsertRefinement.lean` connects it.

* `walkC ch f n r l` is the traversal of the subtree of `n` to depth `f`,
  each node with its two columns: `r`, the depth of the nearest
  ancestor-or-self that is a right child, and `l`, the same for a left
  child. The node's own depth is `max r l`; a left child of a node with
  columns `(r, l)` has `(r, max r l + 1)` and a right child
  `(max r l + 1, l)`. `ch` gives the children of an id on a side, so the
  same definition serves two node arrays. `orderC ch f` is the traversal
  from the root, whose children have columns `(1, 0)`; its nodes are
  `order` (`orderC_fst`).
* Columns bound subtrees (`walkC_ge`, `walkC_head`, `walkC_last`): every
  entry of a walk has columns at least the walk's; the first entry has the
  walk's right column and the last its left column.
* `walkC_locate`: when two children functions differ only under one id and
  a walk holds exactly one node with that id, the two walks differ only in
  the sub-walk of that node; the entry after the sub-walk has a right
  column at most the node's, and the entry before it a left column at most
  the node's.
* `scan` is the search of `seq_right_slot` (and, on the reversed prefix,
  of `seq_left_slot`) on a list of entries, and `scan_blocks` what it
  returns on the subtrees of the siblings: the length of the subtrees of
  the siblings that sort before the new id.
* `insLeaf x O` inserts the entry of a new leaf `x` into an order `O` at
  the slot the searches find. **`orderC_insert`**: when the children
  functions of two states differ by the leaf `x` alone, the order of the
  second is `insLeaf x` of the order of the first.
-/

set_option autoImplicit false

namespace Oak.Stdlib.Crdt.SeqRefinement

/-- A node of the order with its right-child and left-child depth columns. -/
abbrev Entry : Type := SeqNode × Nat × Nat

/-- The traversal of the subtree of `n`, to depth `f`, with the depth
columns; `ch id side` lists the children of `id` on a side. -/
def walkC (ch : UInt64 → Bool → List SeqNode) : Nat → SeqNode → Nat → Nat → List Entry
  | 0, _, _, _ => []
  | f + 1, n, r, l =>
    (ch n.id_ false).flatMap (fun c => walkC ch f c r (max r l + 1)) ++
      (n, r, l) :: (ch n.id_ true).flatMap (fun c => walkC ch f c (max r l + 1) l)

/-- The traversal from the root: its children are right children at depth 1. -/
def orderC (ch : UInt64 → Bool → List SeqNode) (f : Nat) : List Entry :=
  (ch 0 true).flatMap (fun c => walkC ch f c 1 0)

theorem walkC_succ (ch : UInt64 → Bool → List SeqNode) (f : Nat) (n : SeqNode) (r l : Nat) :
    walkC ch (f + 1) n r l =
      (ch n.id_ false).flatMap (fun c => walkC ch f c r (max r l + 1)) ++
        (n, r, l) :: (ch n.id_ true).flatMap (fun c => walkC ch f c (max r l + 1) l) := rfl

theorem walkC_fst (nodes : Array SeqNode) (f : Nat) : ∀ n r l,
    (walkC (children nodes) f n r l).map (·.1) = subtree nodes f n := by
  induction f with
  | zero => intro n r l; rfl
  | succ f ih =>
    intro n r l
    show ((children nodes n.id_ false).flatMap _ ++
        (n, r, l) :: (children nodes n.id_ true).flatMap _).map _ =
      (children nodes n.id_ false).flatMap (subtree nodes f) ++
        n :: (children nodes n.id_ true).flatMap (subtree nodes f)
    rw [List.map_append, List.map_cons, List.map_flatMap, List.map_flatMap]
    simp only [ih]

/-- The nodes of the annotated order are the order. -/
theorem orderC_fst (nodes : Array SeqNode) :
    (orderC (children nodes) nodes.size).map (·.1) = order nodes := by
  unfold orderC order
  rw [List.map_flatMap]
  simp only [walkC_fst]

theorem flatMap_ext_mem {α β : Type} {f g : α → List β} :
    ∀ (L : List α), (∀ a, a ∈ L → f a = g a) → L.flatMap f = L.flatMap g := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a L ih =>
    intro h
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-! ## Columns bound subtrees -/

/-- Every entry of a walk has columns at least the walk's. -/
theorem walkC_ge (ch : UInt64 → Bool → List SeqNode) (f : Nat) :
    ∀ n r l e, e ∈ walkC ch f n r l → r ≤ e.2.1 ∧ l ≤ e.2.2 := by
  induction f with
  | zero => intro n r l e h; exact absurd h List.not_mem_nil
  | succ f ih =>
    intro n r l e h
    rw [walkC_succ, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_flatMap] at h
    rcases h with ⟨c, _, hc⟩ | rfl | ⟨c, _, hc⟩
    · have := ih c r (max r l + 1) e hc; omega
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have := ih c (max r l + 1) l e hc; omega

theorem head_flatMap {g : SeqNode → List Entry} {P : Entry → Prop}
    (hg : ∀ c e, (g c).head? = some e → P e) :
    ∀ (L : List SeqNode) (T : List Entry) (e : Entry),
      (L.flatMap g ++ T).head? = some e → P e ∨ T.head? = some e := by
  intro L
  induction L with
  | nil => intro T e h; exact Or.inr h
  | cons c L ih =>
    intro T e h
    rw [List.flatMap_cons, List.append_assoc] at h
    cases hc : g c with
    | nil => rw [hc] at h; exact ih T e h
    | cons a t =>
      rw [hc] at h
      have hae : a = e := by simpa using h
      subst hae
      exact Or.inl (hg c a (by rw [hc]; rfl))

theorem last_flatMap {g : SeqNode → List Entry} {P : Entry → Prop}
    (hg : ∀ c e, (g c).getLast? = some e → P e) (L : List SeqNode) (T : List Entry) (e : Entry)
    (h : (T ++ L.flatMap g).getLast? = some e) : P e ∨ T.getLast? = some e := by
  rw [← List.head?_reverse, List.reverse_append, List.reverse_flatMap] at h
  have := head_flatMap (g := List.reverse ∘ g) (P := P)
    (fun c e h => hg c e (by rw [← List.head?_reverse]; exact h)) L.reverse T.reverse e h
  rw [List.head?_reverse] at this
  exact this

/-- The first entry of a walk has the walk's right column. -/
theorem walkC_head (ch : UInt64 → Bool → List SeqNode) (f : Nat) :
    ∀ n r l e, (walkC ch f n r l).head? = some e → e.2.1 = r := by
  induction f with
  | zero => intro n r l e h; simp [walkC] at h
  | succ f ih =>
    intro n r l e h
    rw [walkC_succ] at h
    rcases head_flatMap (P := fun e => e.2.1 = r) (fun c e h => ih c r _ e h) _ _ e h with h1 | h1
    · exact h1
    · rw [List.head?_cons] at h1; cases h1; rfl

/-- The last entry of a walk has the walk's left column. -/
theorem walkC_last (ch : UInt64 → Bool → List SeqNode) (f : Nat) :
    ∀ n r l e, (walkC ch f n r l).getLast? = some e → e.2.2 = l := by
  induction f with
  | zero => intro n r l e h; simp [walkC] at h
  | succ f ih =>
    intro n r l e h
    rw [walkC_succ, List.append_cons] at h
    rcases last_flatMap (P := fun e => e.2.2 = l) (fun c e h => ih c _ l e h) _ _ e h with h1 | h1
    · exact h1
    · rw [List.getLast?_concat] at h1; cases h1; rfl

/-- The depth of an entry of a walk is within the walk's fuel. -/
theorem walkC_depth (ch : UInt64 → Bool → List SeqNode) (f : Nat) :
    ∀ n r l e, e ∈ walkC ch f n r l → max e.2.1 e.2.2 + 1 ≤ max r l + f := by
  induction f with
  | zero => intro n r l e h; exact absurd h List.not_mem_nil
  | succ f ih =>
    intro n r l e h
    rw [walkC_succ, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_flatMap] at h
    rcases h with ⟨c, _, hc⟩ | rfl | ⟨c, _, hc⟩
    · have := ih c r (max r l + 1) e hc; omega
    · show max r l + 1 ≤ max r l + (f + 1); omega
    · have := ih c (max r l + 1) l e hc; omega

/-- No entry of the order to depth `f` is deeper than `f`. -/
theorem orderC_depth (ch : UInt64 → Bool → List SeqNode) (f : Nat) (e : Entry)
    (h : e ∈ orderC ch f) : max e.2.1 e.2.2 ≤ f := by
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
  have := walkC_depth ch f c 1 0 e hc
  omega

/-- A map over nodes that keeps ids maps the walk, columns unchanged. -/
theorem walkC_map (m : SeqNode → SeqNode) (hid : ∀ n, (m n).id_ = n.id_)
    (ch : UInt64 → Bool → List SeqNode) (f : Nat) : ∀ n r l,
    walkC (fun p t => (ch p t).map m) f (m n) r l =
      (walkC ch f n r l).map (fun e => (m e.1, e.2)) := by
  induction f with
  | zero => intro n r l; rfl
  | succ f ih =>
    intro n r l
    show ((ch (m n).id_ false).map m).flatMap _ ++ (m n, r, l) :: ((ch (m n).id_ true).map m).flatMap _ =
      ((ch n.id_ false).flatMap _ ++ (n, r, l) :: (ch n.id_ true).flatMap _).map _
    rw [hid, List.map_append, List.map_cons, List.flatMap_map, List.flatMap_map, List.map_flatMap,
      List.map_flatMap]
    simp only [ih]

theorem orderC_map (m : SeqNode → SeqNode) (hid : ∀ n, (m n).id_ = n.id_)
    (ch : UInt64 → Bool → List SeqNode) (f : Nat) :
    orderC (fun p t => (ch p t).map m) f = (orderC ch f).map (fun e => (m e.1, e.2)) := by
  unfold orderC
  rw [List.flatMap_map, List.map_flatMap]
  simp only [walkC_map m hid]

/-! ## Two children functions that differ under one id -/

/-- The number of entries of a list whose node has the id. -/
def cnt (pid : UInt64) (W : List Entry) : Nat := W.countP (fun e => e.1.id_ == pid)

theorem cnt_append (pid : UInt64) (A B : List Entry) : cnt pid (A ++ B) = cnt pid A + cnt pid B :=
  List.countP_append

theorem cnt_cons (pid : UInt64) (e : Entry) (A : List Entry) :
    cnt pid (e :: A) = cnt pid A + if e.1.id_ = pid then 1 else 0 := by
  unfold cnt
  rw [List.countP_cons]
  simp only [beq_iff_eq]

theorem cnt_zero (pid : UInt64) (W : List Entry) : cnt pid W = 0 ↔ ∀ e, e ∈ W → e.1.id_ ≠ pid := by
  unfold cnt
  rw [List.countP_eq_zero]
  simp only [beq_iff_eq, ne_eq]

/-- A walk without the id is the same under both children functions. -/
theorem walkC_congr (ch ch' : UInt64 → Bool → List SeqNode) (pid : UInt64)
    (hsame : ∀ p t, p ≠ pid → ch' p t = ch p t) (f : Nat) :
    ∀ n r l, (∀ e, e ∈ walkC ch f n r l → e.1.id_ ≠ pid) →
      walkC ch' f n r l = walkC ch f n r l := by
  induction f with
  | zero => intro n r l _; rfl
  | succ f ih =>
    intro n r l h
    have hn : n.id_ ≠ pid := h (n, r, l) (by rw [walkC_succ]; simp)
    have hL : ∀ c, c ∈ ch n.id_ false →
        walkC ch' f c r (max r l + 1) = walkC ch f c r (max r l + 1) := by
      intro c hc
      apply ih
      intro e he
      apply h
      rw [walkC_succ]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, he⟩)
    have hR : ∀ c, c ∈ ch n.id_ true →
        walkC ch' f c (max r l + 1) l = walkC ch f c (max r l + 1) l := by
      intro c hc
      apply ih
      intro e he
      apply h
      rw [walkC_succ]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))
    rw [walkC_succ, walkC_succ, hsame _ _ hn, hsame _ _ hn, flatMap_ext_mem _ hL,
      flatMap_ext_mem _ hR]

theorem flat_cnt_one (pid : UInt64) (g : SeqNode → List Entry) :
    ∀ (L : List SeqNode), cnt pid (L.flatMap g) = 1 →
      ∃ L1 m L2, L = L1 ++ m :: L2 ∧ cnt pid (g m) = 1 ∧ cnt pid (L1.flatMap g) = 0 ∧
        cnt pid (L2.flatMap g) = 0 := by
  intro L
  induction L with
  | nil => intro h; exact absurd h Nat.zero_ne_one
  | cons c L ih =>
    intro h
    rw [List.flatMap_cons, cnt_append] at h
    by_cases hc : cnt pid (g c) = 0
    · obtain ⟨L1, m, L2, hL, h1, h2, h3⟩ := ih (by omega)
      refine ⟨c :: L1, m, L2, by rw [hL]; rfl, h1, ?_, h3⟩
      rw [List.flatMap_cons, cnt_append, hc, h2]
    · exact ⟨[], c, L, rfl, by omega, rfl, by omega⟩

theorem head_append_some {A B : List Entry} {e : Entry} (h : (A ++ B).head? = some e) :
    A.head? = some e ∨ (A = [] ∧ B.head? = some e) := by
  cases A with
  | nil => exact Or.inr ⟨rfl, h⟩
  | cons a t => exact Or.inl h

theorem last_append_some {A B : List Entry} {e : Entry} (h : (A ++ B).getLast? = some e) :
    B.getLast? = some e ∨ (B = [] ∧ A.getLast? = some e) := by
  cases B with
  | nil => rw [List.append_nil] at h; exact Or.inr ⟨rfl, h⟩
  | cons b t =>
    left
    rw [List.getLast?_append, List.getLast?_cons] at h
    rw [List.getLast?_cons]
    exact h

/-- A list in which exactly the entry at `p` has the id counts it once. -/
theorem cnt_one_of_unique (pid : UInt64) : ∀ (O : List Entry) (p : Nat), p < O.length →
    (∀ q e, O[q]? = some e → (e.1.id_ = pid ↔ q = p)) → cnt pid O = 1 := by
  intro O
  induction O with
  | nil => intro p hp; exact absurd hp (Nat.not_lt_zero _)
  | cons e O ih =>
    intro p hp h
    rw [cnt_cons]
    cases p with
    | zero =>
      rw [if_pos ((h 0 e rfl).mpr rfl)]
      have : cnt pid O = 0 := by
        rw [cnt_zero]
        intro e' he' hid
        obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he'
        have := (h (q + 1) e' (by rw [List.getElem?_cons_succ]; exact hq)).mp hid
        omega
      omega
    | succ p =>
      rw [if_neg (fun hid => by have := (h 0 e rfl).mp hid; omega)]
      have := ih p (by simpa using hp) (fun q e' hq =>
        (h (q + 1) e' (by rw [List.getElem?_cons_succ]; exact hq)).trans
          ⟨fun h => by omega, fun h => by omega⟩)
      omega

/-- **Two walks that differ under one id differ in one sub-walk.** When
`ch'` agrees with `ch` except under the id `pid` and the walk under `ch`
holds exactly one node with that id, both walks are the same prefix, the
sub-walk of that node under the respective function, and the same suffix.
The suffix starts with a right column at most the node's and the prefix
ends with a left column at most the node's. -/
theorem walkC_locate (ch ch' : UInt64 → Bool → List SeqNode) (pid : UInt64)
    (hsame : ∀ p t, p ≠ pid → ch' p t = ch p t) (f : Nat) :
    ∀ n r l, cnt pid (walkC ch f n r l) = 1 →
    ∃ pre post P rP lP g, P.id_ = pid ∧ max rP lP + g + 1 = max r l + f ∧ r ≤ rP ∧ l ≤ lP ∧
      walkC ch f n r l = pre ++ walkC ch (g + 1) P rP lP ++ post ∧
      walkC ch' f n r l = pre ++ walkC ch' (g + 1) P rP lP ++ post ∧
      (∀ e, post.head? = some e → e.2.1 ≤ rP) ∧ (∀ e, pre.getLast? = some e → e.2.2 ≤ lP) := by
  induction f with
  | zero => intro n r l h; exact absurd h Nat.zero_ne_one
  | succ f ih =>
    intro n r l h
    by_cases hn : n.id_ = pid
    · exact ⟨[], [], n, r, l, f, hn, by omega, Nat.le_refl _, Nat.le_refl _, by simp, by simp,
        by simp, by simp⟩
    · rw [walkC_succ, cnt_append, cnt_cons, if_neg hn] at h
      have hzero : ∀ (L : List SeqNode) (g g' : SeqNode → List Entry), cnt pid (L.flatMap g) = 0 →
          (∀ c, (∀ e, e ∈ g c → e.1.id_ ≠ pid) → g' c = g c) → L.flatMap g' = L.flatMap g := by
        intro L g g' hz hgg
        apply flatMap_ext_mem
        intro c hc
        apply hgg
        intro e he
        exact (cnt_zero pid _).mp hz e (List.mem_flatMap.mpr ⟨c, hc, he⟩)
      by_cases hl : cnt pid ((ch n.id_ false).flatMap (fun c => walkC ch f c r (max r l + 1))) = 0
      · -- the node is in the subtree of a right child
        obtain ⟨R1, m, R2, hRs, hm, hz1, hz2⟩ := flat_cnt_one pid _ _
          (show cnt pid ((ch n.id_ true).flatMap (fun c => walkC ch f c (max r l + 1) l)) = 1 by omega)
        obtain ⟨pre, post, P, rP, lP, g, hP, hfuel, hr, hll, hW, hW', hpost, hpre⟩ :=
          ih m (max r l + 1) l hm
        have e1 := hzero _ _ (fun c => walkC ch' f c r (max r l + 1)) hl
          (fun c hc => walkC_congr ch ch' pid hsame f c _ _ hc)
        have e2 := hzero _ _ (fun c => walkC ch' f c (max r l + 1) l) hz1
          (fun c hc => walkC_congr ch ch' pid hsame f c _ _ hc)
        have e3 := hzero _ _ (fun c => walkC ch' f c (max r l + 1) l) hz2
          (fun c hc => walkC_congr ch ch' pid hsame f c _ _ hc)
        refine ⟨(ch n.id_ false).flatMap (fun c => walkC ch f c r (max r l + 1)) ++
            (n, r, l) :: R1.flatMap (fun c => walkC ch f c (max r l + 1) l) ++ pre,
          post ++ R2.flatMap (fun c => walkC ch f c (max r l + 1) l), P, rP, lP, g, hP, by omega,
          by omega, hll, ?_, ?_, ?_, ?_⟩
        · rw [walkC_succ, hRs, List.flatMap_append, List.flatMap_cons, hW]
          simp only [List.append_assoc, List.cons_append]
        · rw [walkC_succ, hsame _ _ hn, hsame _ _ hn, hRs, List.flatMap_append, List.flatMap_cons,
            hW', e1, e2, e3]
          simp only [List.append_assoc, List.cons_append]
        · intro e he
          rcases head_append_some he with h1 | ⟨_, h1⟩
          · exact hpost e h1
          · rcases head_flatMap (P := fun e => e.2.1 = max r l + 1)
              (fun c e h => walkC_head ch f c _ _ e h) R2 [] e (by rw [List.append_nil]; exact h1)
              with h2 | h2
            · rw [h2]; exact hr
            · exact absurd h2 (by simp)
        · intro e he
          rcases last_append_some he with h1 | ⟨_, h1⟩
          · exact hpre e h1
          · rw [List.append_cons] at h1
            rcases last_flatMap (P := fun e => e.2.2 = l)
              (fun c e h => walkC_last ch f c _ _ e h) R1 _ e h1 with h2 | h2
            · rw [h2]; exact hll
            · rw [List.getLast?_concat] at h2; cases h2; exact hll
      · -- the node is in the subtree of a left child
        have hrz : cnt pid ((ch n.id_ true).flatMap (fun c => walkC ch f c (max r l + 1) l)) = 0 := by
          omega
        obtain ⟨L1, m, L2, hLs, hm, hz1, hz2⟩ := flat_cnt_one pid _ _
          (show cnt pid ((ch n.id_ false).flatMap (fun c => walkC ch f c r (max r l + 1))) = 1 by omega)
        obtain ⟨pre, post, P, rP, lP, g, hP, hfuel, hr, hll, hW, hW', hpost, hpre⟩ :=
          ih m r (max r l + 1) hm
        have e1 := hzero _ _ (fun c => walkC ch' f c (max r l + 1) l) hrz
          (fun c hc => walkC_congr ch ch' pid hsame f c _ _ hc)
        have e2 := hzero _ _ (fun c => walkC ch' f c r (max r l + 1)) hz1
          (fun c hc => walkC_congr ch ch' pid hsame f c _ _ hc)
        have e3 := hzero _ _ (fun c => walkC ch' f c r (max r l + 1)) hz2
          (fun c hc => walkC_congr ch ch' pid hsame f c _ _ hc)
        refine ⟨L1.flatMap (fun c => walkC ch f c r (max r l + 1)) ++ pre,
          post ++ L2.flatMap (fun c => walkC ch f c r (max r l + 1)) ++
            (n, r, l) :: (ch n.id_ true).flatMap (fun c => walkC ch f c (max r l + 1) l),
          P, rP, lP, g, hP, by omega, hr, by omega, ?_, ?_, ?_, ?_⟩
        · rw [walkC_succ, hLs, List.flatMap_append, List.flatMap_cons, hW]
          simp only [List.append_assoc]
        · rw [walkC_succ, hsame _ _ hn, hsame _ _ hn, hLs, List.flatMap_append, List.flatMap_cons,
            hW', e1, e2, e3]
          simp only [List.append_assoc]
        · intro e he
          rw [List.append_assoc] at he
          rcases head_append_some he with h1 | ⟨_, h1⟩
          · exact hpost e h1
          · rcases head_flatMap (P := fun e => e.2.1 = r)
              (fun c e h => walkC_head ch f c _ _ e h) L2 _ e h1 with h2 | h2
            · rw [h2]; exact hr
            · rw [List.head?_cons] at h2; cases h2; exact hr
        · intro e he
          rcases last_append_some he with h1 | ⟨_, h1⟩
          · exact hpre e h1
          · rcases last_flatMap (P := fun e => e.2.2 = max r l + 1)
              (fun c e h => walkC_last ch f c _ _ e h) L1 [] e (by rw [List.nil_append]; exact h1)
              with h2 | h2
            · rw [h2]; exact hll
            · exact absurd h2 (by simp)

/-! ## The slot search, on a list -/

/-- The column the search for a side compares with the parent's depth: the
right column for a new right child, the left column for a left child. -/
def keyCol (right : Bool) (e : Entry) : Nat := if right then e.2.1 else e.2.2

/-- The other column, which tells a sibling from its descendants. -/
def offCol (right : Bool) (e : Entry) : Nat := if right then e.2.2 else e.2.1

/-- The sibling lies beyond the new node in the direction of the search:
a greater id among right children, a smaller one among left children. -/
def beyond (right : Bool) (id : UInt64) (e : Entry) : Bool :=
  if right then decide (id < e.1.id_) else decide (e.1.id_ < id)

/-- **The search of `seq_right_slot`** (and of `seq_left_slot`, on the
reversed prefix, with the columns exchanged) over the entries from the
parent on: `q` entries consumed, `start` the candidate offset, `passed`
set once a sibling that sorts before the new node was met. Returns the
offset of the new node from the parent. -/
def scan (right : Bool) (d : Nat) (id : UInt64) : List Entry → Nat → Nat → Bool → Nat
  | [], q, _, _ => q
  | e :: rest, q, start, passed =>
    if keyCol right e ≤ d then q
    else if keyCol right e = d + 1 then
      if offCol right e < d + 1 then
        if beyond right id e = true then (if passed = true then q else start)
        else scan right d id rest (q + 1) (if passed = true then q else start) true
      else scan right d id rest (q + 1) (if passed = true then q else start) false
    else scan right d id rest (q + 1) start passed

theorem scan_cons (right : Bool) (d : Nat) (id : UInt64) (e : Entry) (rest : List Entry)
    (q start : Nat) (passed : Bool) :
    scan right d id (e :: rest) q start passed =
      if keyCol right e ≤ d then q
      else if keyCol right e = d + 1 then
        if offCol right e < d + 1 then
          if beyond right id e = true then (if passed = true then q else start)
          else scan right d id rest (q + 1) (if passed = true then q else start) true
        else scan right d id rest (q + 1) (if passed = true then q else start) false
      else scan right d id rest (q + 1) start passed := rfl

/-- The search does not depend on where the count of entries starts. -/
theorem scan_shift (right : Bool) (d : Nat) (id : UInt64) :
    ∀ (L : List Entry) (q start : Nat) (passed : Bool) (c : Nat),
      scan right d id L (q + c) (start + c) passed = scan right d id L q start passed + c := by
  intro L
  induction L with
  | nil => intro q start passed c; rfl
  | cons e L ih =>
    intro q start passed c
    have hs : (if passed = true then q + c else start + c) =
        (if passed = true then q else start) + c := by split <;> rfl
    rw [scan_cons, scan_cons, hs, show q + c + 1 = q + 1 + c by omega, ih, ih, ih]
    by_cases h1 : keyCol right e ≤ d
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : keyCol right e = d + 1
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : offCol right e < d + 1
        · rw [if_pos h3, if_pos h3]
          by_cases h4 : beyond right id e = true
          · rw [if_pos h4, if_pos h4]
          · rw [if_neg h4, if_neg h4]
        · rw [if_neg h3, if_neg h3]
      · rw [if_neg h2, if_neg h2]

/-- The search returns an offset within the entries it was given. -/
theorem scan_le (right : Bool) (d : Nat) (id : UInt64) :
    ∀ (L : List Entry) (q start : Nat) (passed : Bool), start ≤ q →
      scan right d id L q start passed ≤ q + L.length := by
  intro L
  induction L with
  | nil => intro q start passed _; exact Nat.le_refl _
  | cons e L ih =>
    intro q start passed hs
    have hs' : (if passed = true then q else start) ≤ q := by split <;> omega
    have i1 := ih (q + 1) (if passed = true then q else start) true (by omega)
    have i2 := ih (q + 1) (if passed = true then q else start) false (by omega)
    have i3 := ih (q + 1) start passed (by omega)
    rw [scan_cons, List.length_cons]
    by_cases h1 : keyCol right e ≤ d
    · rw [if_pos h1]; omega
    · rw [if_neg h1]
      by_cases h2 : keyCol right e = d + 1
      · rw [if_pos h2]
        by_cases h3 : offCol right e < d + 1
        · rw [if_pos h3]
          by_cases h4 : beyond right id e = true
          · rw [if_pos h4]; omega
          · rw [if_neg h4]; omega
        · rw [if_neg h3]; omega
      · rw [if_neg h2]; omega

/-- Descendants of a sibling met before the sibling change nothing. -/
theorem scan_before (right : Bool) (d : Nat) (id : UInt64) :
    ∀ (X T : List Entry) (q start : Nat),
      (∀ u, u ∈ X → d + 1 ≤ keyCol right u ∧ d + 1 ≤ offCol right u) →
      scan right d id (X ++ T) q start false = scan right d id T (q + X.length) start false := by
  intro X
  induction X with
  | nil => intro T q start _; rfl
  | cons u X ih =>
    intro T q start h
    have hu := h u List.mem_cons_self
    rw [List.cons_append, scan_cons, if_neg (by omega)]
    have hrest := ih T (q + 1) start (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.length_cons, show q + (X.length + 1) = q + 1 + X.length by omega]
    by_cases hk : keyCol right u = d + 1
    · rw [if_pos hk, if_neg (by omega)]
      simpa using hrest
    · rw [if_neg hk]; exact hrest

/-- Descendants of a sibling met after the sibling change nothing. -/
theorem scan_after (right : Bool) (d : Nat) (id : UInt64) :
    ∀ (Y T : List Entry) (q start : Nat) (passed : Bool),
      (∀ u, u ∈ Y → d + 2 ≤ keyCol right u) →
      scan right d id (Y ++ T) q start passed = scan right d id T (q + Y.length) start passed := by
  intro Y
  induction Y with
  | nil => intro T q start passed _; rfl
  | cons u Y ih =>
    intro T q start passed h
    have hu := h u List.mem_cons_self
    rw [List.cons_append, scan_cons, if_neg (by omega), if_neg (by omega),
      ih T (q + 1) start passed (fun v hv => h v (List.mem_cons_of_mem _ hv)), List.length_cons,
      show q + (Y.length + 1) = q + 1 + Y.length by omega]

/-- The entries of one sibling's subtree, as the search meets them: first
descendants with the key column at depth `d + 1` or more and the other
column above `d` (the first of them at exactly `d + 1`), then the sibling
itself, then descendants with the key column above `d + 1`. -/
def IsBlock (right : Bool) (d : Nat) (blk : List Entry) (key : Entry) : Prop :=
  ∃ X Y, blk = X ++ key :: Y ∧ keyCol right key = d + 1 ∧ offCol right key < d + 1 ∧
    (∀ u, u ∈ X → d + 1 ≤ keyCol right u ∧ d + 1 ≤ offCol right u) ∧
    (∀ e0, (X ++ [key]).head? = some e0 → keyCol right e0 = d + 1) ∧
    (∀ u, u ∈ Y → d + 2 ≤ keyCol right u)

/-- The search across one sibling's subtree: it stops at the start of the
subtree when the sibling lies beyond the new node and otherwise goes on
after it, with `passed` set. -/
theorem scan_block (right : Bool) (d : Nat) (id : UInt64) (blk : List Entry) (key : Entry)
    (hb : IsBlock right d blk key) (T : List Entry) (q start : Nat) (passed : Bool)
    (hst : passed = true ∨ start = q) :
    scan right d id (blk ++ T) q start passed =
      if beyond right id key = true then q
      else scan right d id T (q + blk.length) q true := by
  obtain ⟨X, Y, hblk, hk, ho, hX, hhead, hY⟩ := hb
  have hstart : (if passed = true then q else start) = q := by
    rcases hst with h | h
    · rw [if_pos h]
    · split
      · rfl
      · exact h
  subst hblk
  cases X with
  | nil =>
    rw [List.nil_append, List.cons_append, scan_cons, if_neg (by omega), if_pos hk, if_pos ho,
      hstart]
    by_cases hbe : beyond right id key = true
    · rw [if_pos hbe, if_pos hbe]
    · rw [if_neg hbe, if_neg hbe, scan_after right d id Y T _ _ _ hY, List.length_cons,
        show q + 1 + Y.length = q + (Y.length + 1) by omega]
  | cons u X =>
    have hu := hX u List.mem_cons_self
    have huk : keyCol right u = d + 1 := hhead u rfl
    rw [List.cons_append, List.cons_append, scan_cons, if_neg (by omega), if_pos huk,
      if_neg (by omega), hstart, List.append_assoc,
      scan_before right d id X _ _ _ (fun v hv => hX v (List.mem_cons_of_mem _ hv)),
      List.cons_append, scan_cons, if_neg (by omega), if_pos hk, if_pos ho]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hbe : beyond right id key = true
    · rw [if_pos hbe, if_pos hbe]
    · rw [if_neg hbe, if_neg hbe, scan_after right d id Y T _ _ _ hY]
      simp only [List.length_cons, List.length_append]
      rw [show q + 1 + X.length + 1 + Y.length = q + (X.length + (Y.length + 1) + 1) by omega]

/-- The search across the subtrees of siblings that sort before the new
node. -/
theorem scan_blocks (right : Bool) (d : Nat) (id : UInt64) (w : SeqNode → List Entry)
    (kf : SeqNode → Entry) :
    ∀ (A : List SeqNode), (∀ a, a ∈ A → IsBlock right d (w a) (kf a) ∧ beyond right id (kf a) = false) →
    ∀ (T : List Entry) (q start : Nat) (passed : Bool), (passed = true ∨ start = q) →
    ∃ start' passed', (passed' = true ∨ start' = q + (A.flatMap w).length) ∧
      scan right d id (A.flatMap w ++ T) q start passed =
        scan right d id T (q + (A.flatMap w).length) start' passed' := by
  intro A
  induction A with
  | nil => intro _ T q start passed hst; exact ⟨start, passed, hst, rfl⟩
  | cons a A ih =>
    intro h T q start passed hst
    obtain ⟨hb, hbe⟩ := h a List.mem_cons_self
    obtain ⟨start', passed', hst', heq⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) T
      (q + (w a).length) q true (Or.inl rfl)
    refine ⟨start', passed', ?_, ?_⟩
    · rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc]; exact hst'
    · rw [List.flatMap_cons, List.append_assoc, scan_block right d id _ _ hb _ q start passed hst,
        if_neg (by rw [hbe]; decide), heq, List.length_append, Nat.add_assoc]

/-- **What the search returns**: with the subtrees of the siblings that
sort before the new node, then those that lie beyond it, then an entry
that ends the parent's subtree (or nothing), the offset found is the
length of the first group. -/
theorem scan_siblings (right : Bool) (d : Nat) (id : UInt64) (w : SeqNode → List Entry)
    (kf : SeqNode → Entry) (A B : List SeqNode) (post : List Entry)
    (hA : ∀ a, a ∈ A → IsBlock right d (w a) (kf a) ∧ beyond right id (kf a) = false)
    (hB : ∀ b, b ∈ B → IsBlock right d (w b) (kf b) ∧ beyond right id (kf b) = true)
    (hpost : ∀ e, post.head? = some e → keyCol right e ≤ d) :
    scan right d id (A.flatMap w ++ (B.flatMap w ++ post)) 0 0 false = (A.flatMap w).length := by
  obtain ⟨start', passed', hst', heq⟩ := scan_blocks right d id w kf A hA (B.flatMap w ++ post) 0 0
    false (Or.inr rfl)
  rw [heq, Nat.zero_add]
  rw [Nat.zero_add] at hst'
  cases B with
  | nil =>
    cases post with
    | nil => rfl
    | cons e t =>
      show scan right d id (e :: t) _ _ _ = _
      rw [scan_cons, if_pos (hpost e rfl)]
  | cons b B =>
    obtain ⟨hb, hbe⟩ := hB b List.mem_cons_self
    rw [List.flatMap_cons, List.append_assoc, scan_block right d id _ _ hb _ _ _ _ hst', if_pos hbe]

/-- The subtree of a right child of a node at depth `d` is a block of the
search for a right child. -/
theorem walkC_block_right (ch : UInt64 → Bool → List SeqNode) (g : Nat) (c : SeqNode) (d lP : Nat)
    (hl : lP ≤ d) : IsBlock true d (walkC ch (g + 1) c (d + 1) lP) (c, d + 1, lP) := by
  have hmax : max (d + 1) lP = d + 1 := by omega
  refine ⟨_, _, walkC_succ ch g c (d + 1) lP, rfl, by show lP < d + 1; omega, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp hu
    have := walkC_ge ch g c' _ _ u hc'
    show d + 1 ≤ u.2.1 ∧ d + 1 ≤ u.2.2
    omega
  · intro e0 he0
    rcases head_flatMap (P := fun e => e.2.1 = d + 1) (fun c e h => walkC_head ch g c _ _ e h) _ _
      e0 he0 with h | h
    · exact h
    · cases h; rfl
  · intro u hu
    obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp hu
    have := walkC_ge ch g c' _ _ u hc'
    show d + 2 ≤ u.2.1
    omega

/-- The reversed subtree of a left child of a node at depth `d` is a block
of the search for a left child. -/
theorem walkC_block_left (ch : UInt64 → Bool → List SeqNode) (g : Nat) (c : SeqNode) (d rP : Nat)
    (hr : rP ≤ d) : IsBlock false d (walkC ch (g + 1) c rP (d + 1)).reverse (c, rP, d + 1) := by
  have hmax : max rP (d + 1) = d + 1 := by omega
  refine ⟨((ch c.id_ true).flatMap (fun c' => walkC ch g c' (max rP (d + 1) + 1) (d + 1))).reverse,
    ((ch c.id_ false).flatMap (fun c' => walkC ch g c' rP (max rP (d + 1) + 1))).reverse, ?_, rfl,
    by show rP < d + 1; omega, ?_, ?_, ?_⟩
  · rw [walkC_succ, List.reverse_append, List.reverse_cons, List.append_assoc]
    rfl
  · intro u hu
    obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hu)
    have := walkC_ge ch g c' _ _ u hc'
    show d + 1 ≤ u.2.2 ∧ d + 1 ≤ u.2.1
    omega
  · intro e0 he0
    rw [← List.reverse_cons, List.head?_reverse] at he0
    rcases last_flatMap (P := fun e => e.2.2 = d + 1) (fun c e h => walkC_last ch g c _ _ e h) _
      [(c, rP, d + 1)] e0 he0 with h | h
    · exact h
    · cases h; rfl
  · intro u hu
    obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hu)
    have := walkC_ge ch g c' _ _ u hc'
    show d + 2 ≤ u.2.2
    omega

/-! ## Adding a leaf -/

/-- The slot of the parent of `x` in an order: the first entry with the
parent's id. -/
def parentSlot (x : SeqNode) (O : List Entry) : Nat := O.findIdx (fun e => e.1.id_ == x.parent)

/-- The entry of the parent of `x`. -/
def parentEntry (x : SeqNode) (O : List Entry) : Entry := O.getD (parentSlot x O) (x, 0, 0)

/-- **The slot and the depth columns of a new leaf** `x` in an order `O`,
as the code computes them: under the root, the search from slot 0 at depth
0; as a right child, the search from the slot after the parent; as a left
child, the search backward from the parent's slot. -/
def leafPlace (x : SeqNode) (O : List Entry) : Nat × Nat × Nat :=
  if x.parent = 0 then (scan true 0 x.id_ O 0 0 false, 1, 0)
  else if isRight x = true then
    (parentSlot x O + 1 +
        scan true (max (parentEntry x O).2.1 (parentEntry x O).2.2) x.id_
          (O.drop (parentSlot x O + 1)) 0 0 false,
      max (parentEntry x O).2.1 (parentEntry x O).2.2 + 1, (parentEntry x O).2.2)
  else
    (parentSlot x O -
        scan false (max (parentEntry x O).2.1 (parentEntry x O).2.2) x.id_
          (O.take (parentSlot x O)).reverse 0 0 false,
      (parentEntry x O).2.1, max (parentEntry x O).2.1 (parentEntry x O).2.2 + 1)

/-- The order with the entry of the leaf `x` at its slot. -/
def insLeaf (x : SeqNode) (O : List Entry) : List Entry :=
  O.take (leafPlace x O).1 ++ (x, (leafPlace x O).2.1, (leafPlace x O).2.2) :: O.drop (leafPlace x O).1

theorem insLeaf_of (x : SeqNode) (O U V : List Entry) (rc lc : Nat)
    (hplace : leafPlace x O = (U.length, rc, lc)) (hO : O = U ++ V) :
    insLeaf x O = U ++ (x, rc, lc) :: V ∧ (leafPlace x O).1 ≤ O.length := by
  unfold insLeaf
  rw [hplace, hO]
  refine ⟨?_, ?_⟩
  · show List.take U.length (U ++ V) ++ (x, rc, lc) :: List.drop U.length (U ++ V) = _
    rw [List.take_left' rfl, List.drop_left' rfl]
  · show U.length ≤ (U ++ V).length
    rw [List.length_append]; omega

theorem findIdx_split (pid : UInt64) :
    ∀ (U : List Entry) (e : Entry) (T : List Entry), cnt pid U = 0 → e.1.id_ = pid →
      (U ++ e :: T).findIdx (fun e => e.1.id_ == pid) = U.length := by
  intro U
  induction U with
  | nil => intro e T _ he; rw [List.nil_append, List.findIdx_cons]; simp [he]
  | cons u U ih =>
    intro e T hU he
    rw [cnt_cons] at hU
    have hu : ¬ u.1.id_ = pid := by intro h; rw [if_pos h] at hU; omega
    rw [List.cons_append, List.findIdx_cons, ih e T (by omega) he,
      show (u.1.id_ == pid) = false from beq_false_of_ne hu]
    rfl

theorem parent_found (x : SeqNode) (U T : List Entry) (e : Entry) (hU : cnt x.parent U = 0)
    (he : e.1.id_ = x.parent) :
    parentSlot x (U ++ e :: T) = U.length ∧ parentEntry x (U ++ e :: T) = e := by
  have h1 : parentSlot x (U ++ e :: T) = U.length := findIdx_split x.parent U e T hU he
  refine ⟨h1, ?_⟩
  unfold parentEntry
  rw [h1]
  simp

/-- The first entry of both orders is the root's, or the parent is. -/
theorem root_split {O O' U T T' : List Entry} {root Pe : Entry} (hs : root :: O = U ++ Pe :: T)
    (hs' : root :: O' = U ++ Pe :: T') :
    (U = [] ∧ Pe = root ∧ O = T ∧ O' = T') ∨
      ∃ U0, U = root :: U0 ∧ O = U0 ++ Pe :: T ∧ O' = U0 ++ Pe :: T' := by
  cases U with
  | nil =>
    left
    rw [List.nil_append] at hs hs'
    injection hs with h1 h2
    injection hs' with h3 h4
    exact ⟨rfl, h1.symm, h2, h4⟩
  | cons u U0 =>
    right
    rw [List.cons_append] at hs hs'
    injection hs with h1 h2
    injection hs' with h3 h4
    exact ⟨U0, by rw [h1], h2, h4⟩

/-- **The order after adding a leaf.** `ch'` is `ch` with the node `x`
added to the children of its parent on its side, between the siblings `A`
with smaller ids and the siblings `B` with greater ids; `x` has no child;
the root has no left child; the order under `ch` to depth `F` holds the
parent exactly once and no entry at depth `F`. Then the order under `ch'`
is the old one with `x` at the slot and with the columns of `leafPlace`. -/
theorem orderC_insert (ch ch' : UInt64 → Bool → List SeqNode) (x : SeqNode) (A B : List SeqNode)
    (F : Nat) (hsame : ∀ p t, ¬ (p = x.parent ∧ t = isRight x) → ch' p t = ch p t)
    (hold : ch x.parent (isRight x) = A ++ B) (hnew : ch' x.parent (isRight x) = A ++ x :: B)
    (hA : ∀ a, a ∈ A → a.id_ < x.id_) (hB : ∀ b, b ∈ B → x.id_ < b.id_)
    (hleaf : ∀ t, ch' x.id_ t = []) (hroot : ch 0 false = [])
    (hxroot : x.parent = 0 → isRight x = true)
    (huniq : cnt x.parent ((default, 0, 0) :: orderC ch F) = 1)
    (hdepth : ∀ e, e ∈ orderC ch F → max e.2.1 e.2.2 < F) (hF : 0 < F) :
    orderC ch' F = insLeaf x (orderC ch F) ∧ (leafPlace x (orderC ch F)).1 ≤ (orderC ch F).length := by
  have hsame' : ∀ p t, p ≠ x.parent → ch' p t = ch p t := fun p t hp => hsame p t (fun h => hp h.1)
  have hroot' : ch' 0 false = [] := by
    rw [hsame 0 false (fun h => by
      have := hxroot h.1.symm
      rw [this] at h
      exact absurd h.2 (by decide)), hroot]
  have hW : walkC ch (F + 1) default 0 0 = (default, 0, 0) :: orderC ch F := by
    rw [walkC_succ]
    show (ch 0 false).flatMap _ ++ _ = _
    rw [hroot]; rfl
  have hW' : walkC ch' (F + 1) default 0 0 = (default, 0, 0) :: orderC ch' F := by
    rw [walkC_succ]
    show (ch' 0 false).flatMap _ ++ _ = _
    rw [hroot']; rfl
  obtain ⟨pre, post, P, rP, lP, g, hP, hfuel, _, _, hsplit, hsplit', hpost, hpre⟩ :=
    walkC_locate ch ch' x.parent hsame' (F + 1) default 0 0 (by rw [hW]; exact huniq)
  rw [hW] at hsplit
  rw [hW'] at hsplit'
  have hPmem : (P, rP, lP) ∈ (default, 0, 0) :: orderC ch F := by
    rw [hsplit, walkC_succ]; simp
  have hg : 1 ≤ g := by
    rcases List.mem_cons.mp hPmem with h | h
    · cases h; omega
    · have : max rP lP < F := hdepth _ h
      omega
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hcnt := huniq
  rw [hsplit, cnt_append, cnt_append, walkC_succ, cnt_append, cnt_cons, if_pos hP] at hcnt
  have hpre0 : cnt x.parent pre = 0 := by omega
  have hL0 : cnt x.parent
      ((ch P.id_ false).flatMap (fun c => walkC ch (g' + 1) c rP (max rP lP + 1))) = 0 := by omega
  have hR0 : cnt x.parent
      ((ch P.id_ true).flatMap (fun c => walkC ch (g' + 1) c (max rP lP + 1) lP)) = 0 := by omega
  have hcong : ∀ (L : List SeqNode) (r l : Nat),
      cnt x.parent (L.flatMap (fun c => walkC ch (g' + 1) c r l)) = 0 →
      L.flatMap (fun c => walkC ch' (g' + 1) c r l) = L.flatMap (fun c => walkC ch (g' + 1) c r l) := by
    intro L r l hz
    apply flatMap_ext_mem
    intro c hc
    apply walkC_congr ch ch' x.parent hsame'
    intro e he
    exact (cnt_zero _ _).mp hz e (List.mem_flatMap.mpr ⟨c, hc, he⟩)
  have hxw : ∀ r l, walkC ch' (g' + 1) x r l = [(x, r, l)] := by
    intro r l; rw [walkC_succ, hleaf, hleaf]; rfl
  have hrootid : ((default : SeqNode), (0 : Nat), (0 : Nat)).1.id_ = 0 := rfl
  generalize hd : max rP lP = d at *
  cases hr : isRight x with
  | true =>
    have hchL : ch' P.id_ false = ch P.id_ false := by
      rw [hP]
      exact hsame _ _ (fun h => by rw [hr] at h; exact absurd h.2 (by decide))
    have hchR : ch' P.id_ true = A ++ x :: B := by rw [hP, ← hr]; exact hnew
    have hchR0 : ch P.id_ true = A ++ B := by rw [hP, ← hr]; exact hold
    rw [hchR0, List.flatMap_append, cnt_append] at hR0
    rw [walkC_succ, hd, hchR0, List.flatMap_append] at hsplit
    rw [walkC_succ, hd, hchL, hchR, List.flatMap_append, List.flatMap_cons, hxw, hcong _ _ _ hL0,
      hcong A _ _ (by omega), hcong B _ _ (by omega)] at hsplit'
    have hs : (default, 0, 0) :: orderC ch F =
        (pre ++ (ch P.id_ false).flatMap (fun c => walkC ch (g' + 1) c rP (d + 1))) ++
          (P, rP, lP) :: (A.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++
            (B.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ post)) := by
      rw [hsplit]; simp only [List.append_assoc, List.cons_append]
    have hs' : (default, 0, 0) :: orderC ch' F =
        (pre ++ (ch P.id_ false).flatMap (fun c => walkC ch (g' + 1) c rP (d + 1))) ++
          (P, rP, lP) :: (A.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ (x, d + 1, lP) ::
            (B.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ post)) := by
      rw [hsplit']; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hscan : scan true d x.id_ (A.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++
        (B.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ post)) 0 0 false =
        (A.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP)).length :=
      scan_siblings true d x.id_ (fun c => walkC ch (g' + 1) c (d + 1) lP)
        (fun c => (c, d + 1, lP)) A B post
        (fun a ha => ⟨walkC_block_right ch g' a d lP (by omega), decide_eq_false (fun h =>
          UInt64.lt_irrefl _ (UInt64.lt_trans h (hA a ha)))⟩)
        (fun b hb => ⟨walkC_block_right ch g' b d lP (by omega), decide_eq_true (hB b hb)⟩)
        (fun e he => by
          have := hpost e he
          show e.2.1 ≤ d
          omega)
    have hU0 : cnt x.parent
        (pre ++ (ch P.id_ false).flatMap (fun c => walkC ch (g' + 1) c rP (d + 1))) = 0 := by
      rw [cnt_append, hpre0, hL0]
    rcases root_split hs hs' with ⟨hU, hPe, hO, hO'⟩ | ⟨U0, hU, hO, hO'⟩
    · -- the parent is the root
      have hp0 : x.parent = 0 := by rw [← hP]; cases hPe; rfl
      cases hPe
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨h1, h2⟩ := insLeaf_of x _ _ _ 1 0 (by
        unfold leafPlace
        rw [if_pos hp0, hO, hscan]) hO
      refine ⟨?_, h2⟩
      rw [hO', h1]
    · have hp0 : ¬ x.parent = 0 := by
        intro h0
        rw [hU, cnt_cons, hrootid, if_pos h0.symm] at hU0
        omega
      have hU00 : cnt x.parent U0 = 0 := by
        rw [hU, cnt_cons] at hU0; omega
      obtain ⟨hps, hpe⟩ := parent_found x U0 _ (P, rP, lP) hU00 hP
      rw [← hO] at hps hpe
      have hdrop : (orderC ch F).drop (U0.length + 1) =
          A.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++
            (B.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ post) := by
        rw [hO, List.append_cons, List.drop_left' (by simp)]
      have hOO : orderC ch F = (U0 ++ (P, rP, lP) :: A.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP)) ++
          (B.flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ post) := by
        rw [hO]; simp only [List.append_assoc, List.cons_append]
      obtain ⟨h1, h2⟩ := insLeaf_of x (orderC ch F) _ _ (d + 1) lP (by
        unfold leafPlace
        rw [if_neg hp0, if_pos hr, hps, hpe]
        show (U0.length + 1 + scan true (max rP lP) x.id_ _ 0 0 false, max rP lP + 1, lP) = _
        rw [hd, hdrop, hscan]
        congr 1
        simp only [List.length_append, List.length_cons]
        omega) hOO
      refine ⟨?_, h2⟩
      rw [hO', h1]
      simp only [List.append_assoc, List.cons_append]
  | false =>
    have hp0 : ¬ x.parent = 0 := fun h0 => by
      have := hxroot h0; rw [hr] at this; exact absurd this (by decide)
    have hchR : ch' P.id_ true = ch P.id_ true := by
      rw [hP]
      exact hsame _ _ (fun h => by rw [hr] at h; exact absurd h.2 (by decide))
    have hchL : ch' P.id_ false = A ++ x :: B := by rw [hP, ← hr]; exact hnew
    have hchL0 : ch P.id_ false = A ++ B := by rw [hP, ← hr]; exact hold
    rw [hchL0, List.flatMap_append, cnt_append] at hL0
    rw [walkC_succ, hd, hchL0, List.flatMap_append] at hsplit
    rw [walkC_succ, hd, hchR, hchL, List.flatMap_append, List.flatMap_cons, hxw, hcong _ _ _ hR0,
      hcong A _ _ (by omega), hcong B _ _ (by omega)] at hsplit'
    -- the prefix before the parent's subtree is not empty: it starts with the root
    have hLge : ∀ u, u ∈ A.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) ++
        B.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) → d + 1 ≤ u.2.2 := by
      intro u hu
      rw [← List.flatMap_append] at hu
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hu
      exact (walkC_ge ch (g' + 1) c _ _ u hc).2
    cases pre with
    | nil =>
      exfalso
      rw [List.nil_append] at hsplit
      cases hAB : A.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) ++
          B.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) with
      | nil =>
        rw [hAB] at hsplit
        injection hsplit with h1 _
        apply hp0
        injection h1 with hPd _
        rw [← hP, ← hPd]
        rfl
      | cons u t =>
        rw [hAB] at hsplit hLge
        injection hsplit with h1 _
        have := hLge u List.mem_cons_self
        rw [← h1] at this
        exact absurd this (by show ¬ d + 1 ≤ 0; omega)
    | cons u pre0 =>
      rw [List.cons_append, List.cons_append] at hsplit hsplit'
      injection hsplit with h1 hO
      injection hsplit' with _ hO'
      subst h1
      have hpre00 : cnt x.parent pre0 = 0 := by rw [cnt_cons] at hpre0; omega
      have hU00 : cnt x.parent (pre0 ++ (A.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) ++
          B.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)))) = 0 := by
        rw [cnt_append, cnt_append, hpre00]; omega
      have hOs : orderC ch F = (pre0 ++ (A.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) ++
          B.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)))) ++ (P, rP, lP) ::
          ((ch P.id_ true).flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ post) := by
        rw [hO]; simp only [List.append_assoc, List.cons_append]
      obtain ⟨hps, hpe⟩ := parent_found x _ ((ch P.id_ true).flatMap (fun c =>
        walkC ch (g' + 1) c (d + 1) lP) ++ post) (P, rP, lP) hU00 hP
      rw [← hOs] at hps hpe
      have htake : ((orderC ch F).take (pre0 ++ (A.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) ++
          B.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)))).length).reverse =
          B.reverse.flatMap (List.reverse ∘ fun c => walkC ch (g' + 1) c rP (d + 1)) ++
            (A.reverse.flatMap (List.reverse ∘ fun c => walkC ch (g' + 1) c rP (d + 1)) ++
              pre0.reverse) := by
        rw [hOs, List.take_left' rfl, List.reverse_append, List.reverse_append, List.reverse_flatMap,
          List.reverse_flatMap, List.append_assoc]
      have hscan := scan_siblings false d x.id_
        (List.reverse ∘ fun c => walkC ch (g' + 1) c rP (d + 1)) (fun c => (c, rP, d + 1))
        B.reverse A.reverse pre0.reverse
        (fun b hb => ⟨walkC_block_left ch g' b d rP (by omega), decide_eq_false (fun h =>
          UInt64.lt_irrefl _ (UInt64.lt_trans h (hB b (List.mem_reverse.mp hb))))⟩)
        (fun a ha => ⟨walkC_block_left ch g' a d rP (by omega),
          decide_eq_true (hA a (List.mem_reverse.mp ha))⟩)
        (fun e he => by
          rw [List.head?_reverse] at he
          have := hpre e (by rw [List.getLast?_cons, he]; rfl)
          show e.2.2 ≤ d
          omega)
      have hlen : (B.reverse.flatMap (List.reverse ∘ fun c => walkC ch (g' + 1) c rP (d + 1))).length =
          (B.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1))).length := by
        rw [← List.reverse_flatMap, List.length_reverse]
      have hOO : orderC ch F = (pre0 ++ A.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1))) ++
          (B.flatMap (fun c => walkC ch (g' + 1) c rP (d + 1)) ++ (P, rP, lP) ::
          ((ch P.id_ true).flatMap (fun c => walkC ch (g' + 1) c (d + 1) lP) ++ post)) := by
        rw [hO]; simp only [List.append_assoc, List.cons_append]
      obtain ⟨h1, h2⟩ := insLeaf_of x (orderC ch F) _ _ rP (d + 1) (by
        unfold leafPlace
        rw [if_neg hp0, if_neg (by rw [hr]; decide), hps, hpe]
        show (_ - scan false (max rP lP) x.id_ _ 0 0 false, rP, max rP lP + 1) = _
        rw [hd, htake, hscan, hlen]
        congr 1
        simp only [List.length_append]
        omega) hOO
      refine ⟨?_, h2⟩
      rw [hO', h1]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

end Oak.Stdlib.Crdt.SeqRefinement
