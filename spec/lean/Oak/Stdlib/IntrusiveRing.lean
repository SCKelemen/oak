/-!
# Oak.Stdlib.IntrusiveRing — the abstract model of index-linked rings

The doubly linked lists of the `intrusive` package (stdlib/intrusive.oak)
keep two index arrays, `next` and `prev`, over one hook array. This file is
the model the extraction is proved against (`IntrusiveListLaws.lean`): it
knows nothing about arrays or machine integers.

* `WF n N P`: on the indices below `n`, `N` and `P` are inverse bijections.
  This is the whole-array invariant "the hook array is a disjoint union of
  rings"; an unlinked hook and an empty list are rings of one.
* `IsList N s xs`: following `N` from the sentinel `s` visits exactly the
  elements `xs`, in order, and returns to `s`. `xs` is the abstract
  sequence the list denotes.

Every list operation is the composition of the ring with one or two
transpositions (`swap`), which is why each preserves `WF` (`wf_swap`), and
the three `isList_*` theorems say what an update of `N` does to the
sequence: insertion after a member is insertion into the sequence, removal
of a member is removal from the sequence, and a list none of whose hooks
changed denotes the same sequence (the frame).
-/

namespace Oak.Stdlib.IntrusiveRing

/-- `N` and `P` are inverse bijections on the indices below `n`. -/
structure WF (n : Nat) (N P : Nat → Nat) : Prop where
  nlt : ∀ j, j < n → N j < n
  plt : ∀ j, j < n → P j < n
  pn : ∀ j, j < n → P (N j) = j
  np : ∀ j, j < n → N (P j) = j

/-- The transposition of `x` and `y`. -/
def swap (x y : Nat) (j : Nat) : Nat := if j = x then y else if j = y then x else j

theorem swap_lt {n x y j : Nat} (hx : x < n) (hy : y < n) (hj : j < n) : swap x y j < n := by
  unfold swap
  split
  · exact hy
  · split
    · exact hx
    · exact hj

theorem swap_swap (x y j : Nat) : swap x y (swap x y j) = j := by
  unfold swap
  by_cases h1 : j = x
  · by_cases h2 : y = x <;> simp [h1, h2]
  · by_cases h2 : j = y
    · simp [h2]
    · simp [h1, h2]

/-- Composing a ring with a transposition of two of its indices is a ring:
the one fact behind the invariant preservation of insert, unlink and
splice. -/
theorem wf_swap {n : Nat} {N P : Nat → Nat} (h : WF n N P) {x y : Nat} (hx : x < n) (hy : y < n) :
    WF n (fun j => N (swap x y j)) (fun j => swap x y (P j)) where
  nlt := fun j hj => h.nlt _ (swap_lt hx hy hj)
  plt := fun j hj => swap_lt hx hy (h.plt _ hj)
  pn := fun j hj => by
    show swap x y (P (N (swap x y j))) = j
    rw [h.pn _ (swap_lt hx hy hj), swap_swap]
  np := fun j hj => by
    show N (swap x y (swap x y (P j))) = j
    rw [swap_swap, h.np _ hj]

theorem WF.n_inj {n : Nat} {N P : Nat → Nat} (h : WF n N P) {a b : Nat} (ha : a < n) (hb : b < n)
    (hab : N a = N b) : a = b := by
  have := h.pn a ha
  rw [hab, h.pn b hb] at this
  exact this.symm

/-- `Chain N a xs`: the links `a → x₁ → … → xₙ` all hold. -/
def Chain (N : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | a, x :: xs => N a = x ∧ Chain N x xs

/-- The last hook of the walk `a, xs`. -/
def lastOf (a : Nat) : List Nat → Nat
  | [] => a
  | x :: xs => lastOf x xs

@[simp] theorem lastOf_nil (a : Nat) : lastOf a [] = a := rfl
@[simp] theorem lastOf_cons (a x : Nat) (xs : List Nat) : lastOf a (x :: xs) = lastOf x xs := rfl

theorem lastOf_append (a : Nat) (xs ys : List Nat) :
    lastOf a (xs ++ ys) = lastOf (lastOf a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem lastOf_mem (a : Nat) (xs : List Nat) : lastOf a xs = a ∨ lastOf a xs ∈ xs := by
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih x with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])

theorem lastOf_mem_cons (x : Nat) (xs : List Nat) : lastOf x xs ∈ x :: xs := by
  rcases lastOf_mem x xs with h | h
  · simp [h]
  · simp [h]

theorem chain_append (N : Nat → Nat) (a : Nat) (xs ys : List Nat) :
    Chain N a (xs ++ ys) ↔ Chain N a xs ∧ Chain N (lastOf a xs) ys := by
  induction xs generalizing a with
  | nil => simp [Chain]
  | cons x xs ih =>
    show (N a = x ∧ Chain N x (xs ++ ys)) ↔ (N a = x ∧ Chain N x xs) ∧ Chain N (lastOf x xs) ys
    rw [ih x, and_assoc]

/-- A chain survives any update that leaves all of its hooks alone. -/
theorem chain_congr_all {N N' : Nat → Nat} {a : Nat} {xs : List Nat}
    (hagree : ∀ x, x ∈ a :: xs → N' x = N x) (h : Chain N a xs) : Chain N' a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih (fun y hy => hagree y (List.mem_cons_of_mem a hy)) h.2⟩
    rw [hagree a (by simp)]
    exact h.1

/-- A chain survives an update of its last hook: the last hook's own link
is not part of the chain. Needs the walk to be duplicate-free. -/
theorem chain_congr {N N' : Nat → Nat} {a : Nat} {xs : List Nat}
    (hnodup : (a :: xs).Nodup)
    (hagree : ∀ x, x ∈ a :: xs → x ≠ lastOf a xs → N' x = N x) (h : Chain N a xs) :
    Chain N' a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hnodup
    refine ⟨?_, ih hnd.2 (fun y hy hne => hagree y (List.mem_cons_of_mem a hy) hne) h.2⟩
    have hne : a ≠ lastOf a (x :: xs) := by
      intro heq
      apply hnd.1
      rw [heq]
      exact lastOf_mem_cons x xs
    rw [hagree a (by simp) hne]
    exact h.1

/-- Following `N` from the sentinel `s` visits exactly `xs`, in order, and
returns to `s`. -/
structure IsList (N : Nat → Nat) (s : Nat) (xs : List Nat) : Prop where
  chain : Chain N s xs
  close : N (lastOf s xs) = s
  fresh : s ∉ xs
  nodup : xs.Nodup

theorem IsList.nodup_cons {N : Nat → Nat} {s : Nat} {xs : List Nat} (h : IsList N s xs) :
    (s :: xs).Nodup := List.nodup_cons.mpr ⟨h.fresh, h.nodup⟩

/-- The empty list is a sentinel linked to itself. -/
theorem isList_nil {N : Nat → Nat} {s : Nat} : IsList N s [] ↔ N s = s :=
  ⟨fun h => h.close, fun h => ⟨trivial, h, by simp, List.nodup_nil⟩⟩

/-- The first element is the sentinel's successor. -/
theorem IsList.head {N : Nat → Nat} {s x : Nat} {xs : List Nat} (h : IsList N s (x :: xs)) :
    N s = x := h.chain.1

/-- The successor of the hook before a split point is the hook after it. -/
theorem IsList.next_at_split {N : Nat → Nat} {s : Nat} {l1 l2 : List Nat} (h : IsList N s (l1 ++ l2)) :
    N (lastOf s l1) = (l2 ++ [s]).head (by simp) := by
  cases l2 with
  | nil =>
    have := h.close
    simp only [List.append_nil] at this
    simpa using this
  | cons y l2 =>
    have := ((chain_append N s l1 (y :: l2)).mp h.chain).2
    simpa using this.1

/-- The successor of a member (or of the sentinel) is a member or the
sentinel: a ring is closed under `N`. -/
theorem IsList.next_mem {N : Nat → Nat} {s : Nat} {xs : List Nat} (h : IsList N s xs) {x : Nat}
    (hx : x ∈ s :: xs) : N x ∈ s :: xs := by
  have key : ∀ (a : Nat) (ys : List Nat), Chain N a ys → N (lastOf a ys) = s →
      ∀ x, x ∈ a :: ys → N x ∈ s :: ys := by
    intro a ys
    induction ys generalizing a with
    | nil =>
      intro _ hclose x hx
      have : x = a := by simpa using hx
      subst this
      simp [show N x = s from hclose]
    | cons y ys ih =>
      intro hchain hclose x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hchain.1]
      · rcases List.mem_cons.mp (ih y hchain.2 hclose x hx) with h | h
        · simp [h]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  exact key s xs h.chain h.close x hx

/-- The frame: a list none of whose hooks changed denotes the same
sequence. -/
theorem isList_frame {N N' : Nat → Nat} {s : Nat} {xs : List Nat}
    (hagree : ∀ x, x ∈ s :: xs → N' x = N x) (h : IsList N s xs) : IsList N' s xs where
  chain := chain_congr_all hagree h.chain
  close := by
    rw [hagree _ (lastOf_mem_cons s xs)]
    exact h.close
  fresh := h.fresh
  nodup := h.nodup

/-- Insertion: linking a fresh hook `i` after the hook at a split point of
the list inserts `i` into the sequence at that point. With `l1 = []` this
is push_front (cons); with `l2 = []` it is push_back (snoc). -/
theorem isList_insert {N N' : Nat → Nat} {s i : Nat} {l1 l2 : List Nat}
    (h : IsList N s (l1 ++ l2)) (hi : i ∉ s :: (l1 ++ l2))
    (hpos : N' (lastOf s l1) = i) (hnew : N' i = N (lastOf s l1))
    (hother : ∀ j, j ≠ i → j ≠ lastOf s l1 → N' j = N j) :
    IsList N' s (l1 ++ i :: l2) := by
  have his : i ≠ s := fun e => hi (by simp [e])
  have hil : i ∉ l1 ++ l2 := fun e => hi (List.mem_cons_of_mem _ e)
  have hi1 : i ∉ l1 := fun e => hil (List.mem_append_left _ e)
  have hi2 : i ∉ l2 := fun e => hil (List.mem_append_right _ e)
  have hnd := h.nodup_cons
  have hsplit := (chain_append N s l1 l2).mp h.chain
  have hnd1 : (s :: l1).Nodup := by
    have : (s :: l1 ++ l2).Nodup := hnd
    exact (List.nodup_append.mp this).1
  -- No hook of `l2` is the split hook or the new hook.
  have hl2 : ∀ x, x ∈ l2 → x ≠ lastOf s l1 ∧ x ≠ i := by
    intro x hx
    refine ⟨?_, fun e => hi2 (e ▸ hx)⟩
    intro e
    have hmem : lastOf s l1 ∈ s :: l1 := lastOf_mem_cons s l1
    have : (s :: l1 ++ l2).Nodup := hnd
    exact (List.nodup_append.mp this).2.2 _ hmem _ hx e.symm
  constructor
  · refine (chain_append N' s l1 (i :: l2)).mpr ⟨?_, hpos, ?_⟩
    · refine chain_congr hnd1 (fun x hx hne => hother x ?_ hne) hsplit.1
      intro e
      rcases List.mem_cons.mp hx with h0 | hx
      · exact his (e.symm.trans h0)
      · exact hi1 (e ▸ hx)
    · cases l2 with
      | nil => trivial
      | cons y l2 =>
        refine ⟨?_, chain_congr_all (fun x hx => ?_) hsplit.2.2⟩
        · rw [hnew]
          exact hsplit.2.1
        · have := hl2 x hx
          exact hother x this.2 this.1
  · rw [lastOf_append]
    cases l2 with
    | nil =>
      show N' i = s
      rw [hnew]
      have := h.close
      simpa using this
    | cons y l2 =>
      have hmem : lastOf y l2 ∈ y :: l2 := lastOf_mem_cons y l2
      have := hl2 _ hmem
      show N' (lastOf y l2) = s
      rw [hother _ this.2 this.1]
      have hc := h.close
      rw [lastOf_append] at hc
      exact hc
  · intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact h.fresh (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h2 with e | h2
      · exact his e.symm
      · exact h.fresh (List.mem_append_right _ h2)
  · have hx := List.nodup_append.mp h.nodup
    refine List.nodup_append.mpr ⟨hx.1, List.nodup_cons.mpr ⟨hi2, hx.2.1⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with e | hb
    · intro e2
      exact hi1 (e ▸ e2 ▸ ha)
    · exact hx.2.2 a ha b hb

/-- Removal: bypassing a member `i` removes it from the sequence. With
`l1 = []` this is pop_front; with `l2 = []` it is pop_back. -/
theorem isList_remove {N N' : Nat → Nat} {s i : Nat} {l1 l2 : List Nat}
    (h : IsList N s (l1 ++ i :: l2))
    (hpos : N' (lastOf s l1) = N i)
    (hother : ∀ j, j ≠ i → j ≠ lastOf s l1 → N' j = N j) :
    IsList N' s (l1 ++ l2) := by
  have hnd := h.nodup_cons
  have hsplit := (chain_append N s l1 (i :: l2)).mp h.chain
  have hndapp : (s :: l1 ++ i :: l2).Nodup := hnd
  have hx := List.nodup_append.mp hndapp
  have hnd1 : (s :: l1).Nodup := hx.1
  have hi1 : i ∉ s :: l1 := fun e => hx.2.2 i e i (by simp) rfl
  have hi2 : i ∉ l2 := (List.nodup_cons.mp hx.2.1).1
  have hl2 : ∀ x, x ∈ l2 → x ≠ lastOf s l1 ∧ x ≠ i := by
    intro x hxm
    refine ⟨?_, fun e => hi2 (e ▸ hxm)⟩
    intro e
    exact hx.2.2 _ (lastOf_mem_cons s l1) _ (List.mem_cons_of_mem _ hxm) e.symm
  constructor
  · refine (chain_append N' s l1 l2).mpr ⟨?_, ?_⟩
    · refine chain_congr hnd1 (fun x hxm hne => hother x ?_ hne) hsplit.1
      intro e
      exact hi1 (e ▸ hxm)
    · cases l2 with
      | nil => trivial
      | cons y l2 =>
        refine ⟨?_, chain_congr_all (fun x hxm => ?_) hsplit.2.2.2⟩
        · rw [hpos]
          exact hsplit.2.2.1
        · have := hl2 x hxm
          exact hother x this.2 this.1
  · rw [lastOf_append]
    have hc := h.close
    rw [lastOf_append] at hc
    cases l2 with
    | nil =>
      show N' (lastOf s l1) = s
      rw [hpos]
      exact hc
    | cons y l2 =>
      have := hl2 _ (lastOf_mem_cons y l2)
      show N' (lastOf y l2) = s
      rw [hother _ this.2 this.1]
      exact hc
  · intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact h.fresh (List.mem_append_left _ h1)
    · exact h.fresh (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
  · have hy := List.nodup_append.mp h.nodup
    refine List.nodup_append.mpr ⟨hy.1, (List.nodup_cons.mp hy.2.1).2, ?_⟩
    intro a ha b hb
    exact hy.2.2 a ha b (List.mem_cons_of_mem _ hb)

theorem WF.congr {n : Nat} {N P N' P' : Nat → Nat} (h : WF n N P)
    (hN : ∀ j, j < n → N' j = N j) (hP : ∀ j, j < n → P' j = P j) : WF n N' P' where
  nlt := fun j hj => by rw [hN j hj]; exact h.nlt j hj
  plt := fun j hj => by rw [hP j hj]; exact h.plt j hj
  pn := fun j hj => by rw [hN j hj, hP _ (h.nlt j hj)]; exact h.pn j hj
  np := fun j hj => by rw [hP j hj, hN _ (h.plt j hj)]; exact h.np j hj

theorem WF.p_inj {n : Nat} {N P : Nat → Nat} (h : WF n N P) {a b : Nat} (ha : a < n) (hb : b < n)
    (hab : P a = P b) : a = b := by
  have := h.np a ha
  rw [hab, h.np b hb] at this
  exact this.symm

/-- A hook whose successor is itself is its own predecessor. -/
theorem WF.self_prev {n : Nat} {N P : Nat → Nat} (h : WF n N P) {i : Nat} (hi : i < n)
    (hself : N i = i) : P i = i := by
  have := h.pn i hi
  rw [hself] at this
  exact this

/-- A hook that is its own predecessor is its own successor. -/
theorem WF.self_next {n : Nat} {N P : Nat → Nat} (h : WF n N P) {i : Nat} (hi : i < n)
    (hself : P i = i) : N i = i := by
  have := h.np i hi
  rw [hself] at this
  exact this

/-- Closes a goal that is a case analysis over nested `if`s on indices:
split every `if`, then decide each leaf by linear arithmetic over the atoms. -/
macro "ring_cases" : tactic =>
  `(tactic| ((repeat' split) <;> first | rfl | omega))

/-- Linking the self-linked hook `i` after `pos` keeps the ring structure:
it is the composition with the transposition of `i` and `pos`. -/
theorem wf_insert {n : Nat} {N P N' P' : Nat → Nat} (h : WF n N P) {pos i : Nat}
    (hpos : pos < n) (hi : i < n) (hself : N i = i) (hne : i ≠ pos)
    (hN : ∀ j, N' j = if j = pos then i else if j = i then N pos else N j)
    (hP : ∀ j, P' j = if j = N pos then i else if j = i then pos else P j) : WF n N' P' := by
  have hPi : P i = i := h.self_prev hi hself
  have hpn : P (N pos) = pos := h.pn pos hpos
  refine (wf_swap h hi hpos).congr (fun j hj => ?_) (fun j hj => ?_)
  · rw [hN]
    unfold swap
    by_cases h1 : j = pos
    · subst h1
      ring_cases
    · by_cases h2 : j = i
      · subst h2
        ring_cases
      · ring_cases
  · rw [hP]
    unfold swap
    by_cases h1 : j = N pos
    · subst h1
      ring_cases
    · by_cases h2 : j = i
      · subst h2
        ring_cases
      · have h3 : P j ≠ i := by
          intro e
          apply h2
          have := h.np j hj
          rw [e, hself] at this
          exact this.symm
        have h4 : P j ≠ pos := by
          intro e
          apply h1
          have := h.np j hj
          rw [e] at this
          exact this.symm
        ring_cases

/-- Unlinking hook `i` (bypassing it and linking it to itself) keeps the
ring structure: the transposition of `i` and its predecessor. On a
self-linked hook it changes nothing. -/
theorem wf_unlink {n : Nat} {N P N' P' : Nat → Nat} (h : WF n N P) {i : Nat} (hi : i < n)
    (hN : ∀ j, N' j = if j = i then i else if j = P i then N i else N j)
    (hP : ∀ j, P' j = if j = i then i else if j = N i then P i else P j) : WF n N' P' := by
  have hp : P i < n := h.plt i hi
  have hnp : N (P i) = i := h.np i hi
  have hpn : P (N i) = i := h.pn i hi
  refine (wf_swap h hp hi).congr (fun j hj => ?_) (fun j hj => ?_)
  · rw [hN]
    unfold swap
    by_cases h1 : j = i
    · subst h1
      by_cases h2 : P j = j
      · have hNi : N j = j := h.self_next hj h2
        ring_cases
      · ring_cases
    · by_cases h2 : j = P i
      · subst h2
        ring_cases
      · ring_cases
  · rw [hP]
    unfold swap
    by_cases h1 : j = i
    · subst h1
      ring_cases
    · by_cases h2 : j = N i
      · subst h2
        ring_cases
      · have h3 : P j ≠ P i := fun e => h1 (h.p_inj hj hi e)
        have h4 : P j ≠ i := by
          intro e
          apply h2
          have := h.np j hj
          rw [e] at this
          exact this.symm
        ring_cases

/-- Every member of a list rooted at an in-range sentinel is in range. -/
theorem IsList.lt {n : Nat} {N P : Nat → Nat} (hwf : WF n N P) {s : Nat} {xs : List Nat}
    (h : IsList N s xs) (hs : s < n) : ∀ x, x ∈ s :: xs → x < n := by
  have key : ∀ (a : Nat) (ys : List Nat), a < n → Chain N a ys → ∀ x, x ∈ a :: ys → x < n := by
    intro a ys
    induction ys generalizing a with
    | nil =>
      intro ha _ x hx
      have : x = a := by simpa using hx
      exact this ▸ ha
    | cons y ys ih =>
      intro ha hchain x hx
      rcases List.mem_cons.mp hx with e | hx
      · exact e ▸ ha
      · exact ih y (hchain.1 ▸ hwf.nlt a ha) hchain.2 x hx
  exact key s xs hs h.chain

/-- A self-linked hook other than the sentinel is not a member. -/
theorem IsList.not_mem_of_self {N : Nat → Nat} {s i : Nat} {xs : List Nat} (h : IsList N s xs)
    (hself : N i = i) (hne : i ≠ s) : i ∉ xs := by
  intro hmem
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
  have h' : IsList N s ((l1 ++ [i]) ++ l2) := by simpa using h
  have hnext := h'.next_at_split
  rw [lastOf_append] at hnext
  simp only [lastOf_cons, lastOf_nil] at hnext
  rw [hself] at hnext
  have hnd := List.nodup_append.mp h.nodup
  cases l2 with
  | nil => exact hne (by simpa using hnext)
  | cons y l2 =>
    have : i = y := by simpa using hnext
    exact (List.nodup_cons.mp hnd.2.1).1 (this ▸ List.mem_cons_self)

/-- Splice: moving every element of a non-empty list `src` to a split point
of a disjoint list `dst` inserts the sequence there and empties `src`.
With `l2 = []` this is append. -/
theorem isList_splice {N N' : Nat → Nat} {src dst y : Nat} {ys l1 l2 : List Nat}
    (hsrc : IsList N src (y :: ys)) (hdst : IsList N dst (l1 ++ l2))
    (hdisj : ∀ x, x ∈ src :: y :: ys → x ∉ dst :: (l1 ++ l2))
    (hN : ∀ j, N' j = if j = src then src else if j = lastOf y ys then N (lastOf dst l1)
      else if j = lastOf dst l1 then y else N j) :
    IsList N' dst (l1 ++ (y :: ys) ++ l2) ∧ IsList N' src [] := by
  have hsrcN : N' src = src := by rw [hN]; simp
  refine ⟨?_, isList_nil.mpr hsrcN⟩
  have hndd := hdst.nodup_cons
  have hnds := hsrc.nodup_cons
  have hsplit := (chain_append N dst l1 l2).mp hdst.chain
  have hndapp : (dst :: l1 ++ l2).Nodup := hndd
  have hxd := List.nodup_append.mp hndapp
  have hlast_mem : lastOf y ys ∈ src :: y :: ys := List.mem_cons_of_mem _ (lastOf_mem_cons y ys)
  have hbefore_mem : lastOf dst l1 ∈ dst :: (l1 ++ l2) := by
    have := lastOf_mem_cons dst l1
    rcases List.mem_cons.mp this with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
  -- Hooks of dst are not src, and not the last hook of src.
  have hd : ∀ x, x ∈ dst :: (l1 ++ l2) → x ≠ src ∧ x ≠ lastOf y ys := by
    intro x hx
    exact ⟨fun e => hdisj src (by simp) (e ▸ hx), fun e => hdisj _ hlast_mem (e ▸ hx)⟩
  have hlast_ne_src : lastOf y ys ≠ src := by
    intro e
    exact hsrc.fresh (e ▸ lastOf_mem_cons y ys)
  -- N' on the hooks of dst other than the split hook.
  have hdN : ∀ x, x ∈ dst :: (l1 ++ l2) → x ≠ lastOf dst l1 → N' x = N x := by
    intro x hx hne
    have := hd x hx
    rw [hN]
    simp [this.1, this.2, hne]
  -- N' on the hooks of src other than its sentinel and its last hook.
  have hsN : ∀ x, x ∈ y :: ys → x ≠ lastOf y ys → N' x = N x := by
    intro x hx hne
    have h1 : x ≠ src := fun e => hsrc.fresh (e ▸ hx)
    have h2 : x ≠ lastOf dst l1 := fun e => hdisj x (List.mem_cons_of_mem _ hx) (e ▸ hbefore_mem)
    rw [hN]
    simp [h1, hne, h2]
  have hNbefore : N' (lastOf dst l1) = y := by
    have := hd _ hbefore_mem
    rw [hN]
    simp [this.1, this.2]
  have hNlast : N' (lastOf y ys) = N (lastOf dst l1) := by
    rw [hN]
    simp [hlast_ne_src]
  have hl2 : ∀ x, x ∈ l2 → x ∈ dst :: (l1 ++ l2) ∧ x ≠ lastOf dst l1 := by
    intro x hx
    refine ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hx), fun e => ?_⟩
    exact hxd.2.2 _ (lastOf_mem_cons dst l1) _ hx e.symm
  constructor
  · rw [List.append_assoc]
    refine (chain_append N' dst l1 _).mpr ⟨?_, ?_⟩
    · refine chain_congr hxd.1 (fun x hx hne => hdN x ?_ hne) hsplit.1
      rcases List.mem_cons.mp hx with e | e
      · simp [e]
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
    · show Chain N' (lastOf dst l1) (y :: (ys ++ l2))
      refine ⟨hNbefore, (chain_append N' y ys l2).mpr ⟨?_, ?_⟩⟩
      · exact chain_congr (List.nodup_cons.mp hnds).2 hsN hsrc.chain.2
      · cases l2 with
        | nil => trivial
        | cons z l2 =>
          refine ⟨?_, chain_congr_all (fun x hx => ?_) hsplit.2.2⟩
          · rw [hNlast]
            exact hsplit.2.1
          · have := hl2 x hx
            exact hdN x this.1 this.2
  · rw [List.append_assoc, lastOf_append]
    show N' (lastOf (lastOf dst l1) (y :: (ys ++ l2))) = dst
    rw [lastOf_cons, lastOf_append]
    have hc := hdst.close
    rw [lastOf_append] at hc
    cases l2 with
    | nil =>
      show N' (lastOf y ys) = dst
      rw [hNlast]
      exact hc
    | cons z l2 =>
      have := hl2 _ (lastOf_mem_cons z l2)
      show N' (lastOf z l2) = dst
      rw [hdN _ this.1 this.2]
      exact hc
  · intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact hdst.fresh (List.mem_append_left _ h1)
      · exact hdisj dst (List.mem_cons_of_mem _ h1) (by simp)
    · exact hdst.fresh (List.mem_append_right _ h2)
  · have hy := List.nodup_append.mp hdst.nodup
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hy.1, hsrc.nodup, ?_⟩, hy.2.1, ?_⟩
    · intro a ha b hb e
      exact hdisj b (List.mem_cons_of_mem _ hb) (e ▸ List.mem_cons_of_mem _ (List.mem_append_left _ ha))
    · intro a ha b hb
      rcases List.mem_append.mp ha with ha | ha
      · exact hy.2.2 a ha b hb
      · intro e
        exact hdisj a (List.mem_cons_of_mem _ ha) (e ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hb))

/-- Splice keeps the ring structure whenever the insertion point is not
the source sentinel or its first element: two transpositions. -/
theorem wf_splice {n : Nat} {N P N' P' : Nat → Nat} (h : WF n N P) {pos src : Nat}
    (hpos : pos < n) (hsrc : src < n) (hne : pos ≠ src) (hfirst : pos ≠ N src) (hnonempty : N src ≠ src)
    (hN : ∀ j, N' j = if j = src then src else if j = P src then pos else if j = P pos then N src else N j)
    (hP : ∀ j, P' j = if j = src then src else if j = pos then P src else if j = N src then P pos else P j) :
    WF n N' P' := by
  have hb : P pos < n := h.plt pos hpos
  have hl : P src < n := h.plt src hsrc
  have hbl : P pos ≠ P src := fun e => hne (h.p_inj hpos hsrc e)
  have hbs : P pos ≠ src := by
    intro e
    apply hfirst
    have := h.np pos hpos
    rw [e] at this
    exact this.symm
  have hls : P src ≠ src := by
    intro e
    apply hnonempty
    have := h.np src hsrc
    rw [e] at this
    exact this
  have hnps : N (P src) = src := h.np src hsrc
  have hnpp : N (P pos) = pos := h.np pos hpos
  have hpns : P (N src) = src := h.pn src hsrc
  have h1 := wf_swap h hb hl
  have h2 := wf_swap h1 hb hsrc
  refine h2.congr (fun j hj => ?_) (fun j hj => ?_)
  · rw [hN]
    show _ = N (swap (P pos) (P src) (swap (P pos) src j))
    unfold swap
    by_cases c1 : j = src
    · subst c1
      ring_cases
    · by_cases c2 : j = P src
      · subst c2
        ring_cases
      · by_cases c3 : j = P pos
        · subst c3
          ring_cases
        · ring_cases
  · rw [hP]
    show _ = swap (P pos) src (swap (P pos) (P src) (P j))
    unfold swap
    by_cases c1 : j = src
    · subst c1
      ring_cases
    · by_cases c2 : j = pos
      · subst c2
        ring_cases
      · by_cases c3 : j = N src
        · subst c3
          ring_cases
        · have d1 : P j ≠ P pos := fun e => c2 (h.p_inj hj hpos e)
          have d2 : P j ≠ P src := fun e => c1 (h.p_inj hj hsrc e)
          have d3 : P j ≠ src := by
            intro e
            apply c3
            have := h.np j hj
            rw [e] at this
            exact this.symm
          ring_cases

/-- The predecessor of a member is the hook before it in the walk. -/
theorem IsList.prev_at_split {n : Nat} {N P : Nat → Nat} (hwf : WF n N P) {s i : Nat}
    {l1 l2 : List Nat} (h : IsList N s (l1 ++ i :: l2)) (hlt : lastOf s l1 < n) :
    P i = lastOf s l1 := by
  have := ((chain_append N s l1 (i :: l2)).mp h.chain).2.1
  rw [← this]
  exact hwf.pn _ hlt

end Oak.Stdlib.IntrusiveRing
