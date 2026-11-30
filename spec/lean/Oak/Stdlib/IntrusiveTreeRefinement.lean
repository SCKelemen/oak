import Oak.Stdlib.IntrusiveExtracted
import Oak.Stdlib.IntrusiveTreeLaws

/-!
# Oak.Stdlib.IntrusiveTreeRefinement — the intrusive tree refines its model

`IntrusiveTreeLaws.lean` proves laws of hand-written models and decides the
extracted red-black tree (`stdlib/intrusive_tree.oak`, `intrusive_bulk.oak`)
on every order of up to five elements. This file proves statements about
the *extracted* functions (`IntrusiveExtracted.lean`) for every hook array,
by induction; nothing here is evaluated on a bounded instance.

## The abstraction

`T` is a binary tree of hook indices. `Tree ns h t` says the hook array
`ns` with header `h` spells `t`: following the left and right links from
the header's root link gives the shape of `t`, a missing child is the
header, every index is in range and is not the header, the parent links
are the inverse of the child links, no hook occurs twice (no sharing, no
cycle), and the array has fewer than `2 ^ 32` hooks. `Sorted ns t` is the
search order (in-order keys non-decreasing), `Counted ns t` the count
invariant without overflow (every stored count is the total weight of the
hook's subtree, as a natural number), `FirstCached ns h t` the header's
cached leftmost element. Statements are about `t.inorder`, the hook
indices in order.

A context (`List Frame`, `plug`) is a tree with a hole, read from the hole
up to the root. Descents are proved by induction on `t`, walks to the
root by induction on a context. Every fuel bound is in the height of `t`
(the number of hooks on the longest path from the root): `t.height < fuel`,
or `t.height + 1 < fuel` for an insert.

## What is proved

1. **Queries.** `tree_first_spec`, `tree_last_spec`, `tree_next_spec`,
   `tree_prev_spec`: the first, last, next and previous hook in order, or
   `NIL`. On a `Sorted` tree, `tree_find_spec` (a hook with the key exactly
   when one exists), `tree_lower_bound_spec`, `tree_upper_bound_spec` (the
   first hook in order whose key is not less, or is greater). On a
   `Counted` tree with a zero header count, `tree_select_spec` (the hook
   at the index `CTree.selectList` gives on the in-order weights, `NIL`
   past the total) and `tree_rank_spec` (the total weight before the
   hook; `rankList_weights` relates it to `CTree.rankList`), for arbitrary
   weights.
2. **Rotations.** `tree_rotate_left_spec`, `tree_rotate_right_spec` (and
   `rotL_tree`, `rotR_tree` with the explicit shapes): well-formedness,
   the in-order sequence and the count invariant are kept, and every hook
   after the rotation is given field by field by `rotLAt`/`rotRAt` — the
   frame.
3. **Links and weights.** `tree_attach_after_spec`, `tree_attach_before_spec`
   and their `_nil` forms, and `tree_link_equal_spec`: the result is
   `Inserted` — well-formed, exactly one new element at the stated
   position, keys, weights and hooks outside the tree untouched, the
   cached leftmost element and the count invariant kept (the latter when
   the new total weight is below `2 ^ 32`) — and for the key-ordered link
   the result is `Sorted`. `tree_set_weight_spec`: one weight changes and
   the count invariant is kept.
4. **Insert.** `rb_insert_fixup_spec`, and with the link steps
   `rb_link_after_spec`, `rb_link_before_spec` (and `_nil` forms) and
   `rb_insert_equal_spec`: the result is `Fixed` — well-formed, exactly
   one new element at the stated position, search order and count
   invariant kept, header and root black.

## What is not proved

The fix-up theorems of this file assume only a black header and a black
root and conclude nothing about the other colors. That `rb_insert_fixup`
restores the red-black coloring invariant (no red hook has a red child;
every path from the root to a missing child passes the same number of
black hooks), and with it the height bound `rb_height_bound` of the hand
model for the extracted insert, is proved in `IntrusiveTreeColoring.lean`,
which also restates the theorems of this file with fuel in the number of
elements. `tree_link_unique`, `rb_insert_unique` and the hinted
`rb_insert_after` are in `IntrusiveTreeUnique.lean`. That `tree_validate`
and `rb_validate` decide `Tree`, `Sorted`, the coloring and the count
equations modulo `2 ^ 32` is proved in `IntrusiveTreeValidate.lean`.
`tree_unlink` is proved in `IntrusiveTreeErase.lean` and the erase fix-up
in `IntrusiveTreeEraseFixup.lean`, whose header says what is and is not
proved about `rb_erase`. The bulk operations are in
`IntrusiveTreeBuild.lean` (`rb_build_sorted`) and `IntrusiveTreeBulk.lean`
(`tree_clear_unlink`, `tree_find_batch`). Not proved: the frame of the
insert fix-up outside the tree.

The count invariant here is stronger than the one `tree_validate` checks:
the code adds counts modulo `2 ^ 32`, and a tree whose total weight
reaches `2 ^ 32` passes `tree_validate` while `tree_select` and `tree_rank`
no longer agree with the weights. `Counted` excludes that case;
`IntrusiveTreeValidate.lean` states the gap exactly (`Valid.counted_iff`).
-/

namespace Oak.Stdlib.Intrusive.TreeRefinement

open Oak.Stdlib.IntrusiveTree (CTree)

/-! ## Reading and writing hooks -/

/-- Hook `i` of the hook array, as every extracted function reads it. -/
def rd (ns : Array TreeNode) (i : UInt32) : TreeNode := ns.getD i.toNat default

theorem getD_rd (ns : Array TreeNode) (i : UInt32) : ns.getD i.toNat (default : TreeNode) = rd ns i := rfl

/-- A store to an in-range hook changes that hook and no other. -/
theorem rd_set (ns : Array TreeNode) (i j : UInt32) (v : TreeNode) (hi : i.toNat < ns.size) :
    rd (ns.setIfInBounds i.toNat v) j = if j = i then v else rd ns j := by
  unfold rd
  by_cases hji : j = i
  · subst hji
    simp [Array.getD_eq_getD_getElem?, hi]
  · have hne : ¬ i.toNat = j.toNat := fun e => hji (UInt32.toNat_inj.mp e).symm
    simp [Array.getD_eq_getD_getElem?, hne, hji]

/-! ## The abstraction: a binary tree of hook indices -/

/-- The shape reachable from a root through the left and right links. -/
inductive T where
  | nil : T
  | node (l : T) (i : UInt32) (r : T) : T

namespace T

/-- The hook indices in order. -/
def inorder : T → List UInt32
  | nil => []
  | node l i r => l.inorder ++ i :: r.inorder

/-- The number of hooks on the longest path from the root. -/
def height : T → Nat
  | nil => 0
  | node l _ r => max l.height r.height + 1

end T

/-- `Shape ns h t p x`: the links of `ns` below index `x` spell the tree
`t`, a missing child is the header `h`, every index is in range and is not
the header, and the parent link of the root of `t` is `p`. -/
def Shape (ns : Array TreeNode) (h : UInt32) : T → UInt32 → UInt32 → Prop
  | .nil, _, x => x = h
  | .node l i r, p, x => x = i ∧ i ≠ h ∧ i.toNat < ns.size ∧ (rd ns i).parent = p ∧
      Shape ns h l i (rd ns i).left ∧ Shape ns h r i (rd ns i).right

/-- Well-formedness: the header is in range, the links from the header's
root link spell `t` with consistent parent links, and no hook occurs twice
(the links form a tree: no sharing and no cycle). The size bound is the
bound of a span length (`u32`); it makes `NIL` distinct from every hook. -/
structure Tree (ns : Array TreeNode) (h : UInt32) (t : T) : Prop where
  size : ns.size < 4294967296
  header : h.toNat < ns.size
  shape : Shape ns h t h (rd ns h).left
  nodup : t.inorder.Nodup

/-- The cached leftmost element of the header is exact. -/
def FirstCached (ns : Array TreeNode) (h : UInt32) (t : T) : Prop :=
  (rd ns h).right = t.inorder.head?.getD h

/-- The search-tree order: keys are non-decreasing in order. -/
def Sorted (ns : Array TreeNode) (t : T) : Prop :=
  t.inorder.Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key)

/-- The total weight of a list of hooks. -/
def wl (ns : Array TreeNode) (l : List UInt32) : Nat :=
  (l.map (fun j => (rd ns j).weight.toNat)).sum

/-- The total weight of a tree. -/
def wsum (ns : Array TreeNode) : T → Nat
  | .nil => 0
  | .node l i r => wsum ns l + (rd ns i).weight.toNat + wsum ns r

/-- The count invariant, without overflow: every stored count is the total
weight of the hook's subtree. -/
def Counted (ns : Array TreeNode) : T → Prop
  | .nil => True
  | .node l i r => (rd ns i).count.toNat = wsum ns (.node l i r) ∧ Counted ns l ∧ Counted ns r

/-- The weights in order: the sequence `tree_select` and `tree_rank` index. -/
def weights (ns : Array TreeNode) (t : T) : List Nat :=
  t.inorder.map (fun j => (rd ns j).weight.toNat)

/-! ## Lists -/

theorem head?_append_cons (a b : List UInt32) (i d : UInt32) :
    (a ++ i :: b).head?.getD d = a.head?.getD i := by
  cases a <;> simp

theorem getLast?_append_cons (a b : List UInt32) (i d : UInt32) :
    (a ++ i :: b).getLast?.getD d = b.getLast?.getD i := by
  rw [List.getLast?_append, List.getLast?_cons]
  simp

/-- In a list without repetition an element splits it in one way only. -/
theorem nodup_split_unique {i : UInt32} : ∀ {a b a' b' : List UInt32},
    (a ++ i :: b).Nodup → a ++ i :: b = a' ++ i :: b' → a = a' ∧ b = b' := by
  intro a
  induction a with
  | nil =>
    intro b a' b' hn he
    cases a' with
    | nil => simpa using he
    | cons y a'' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp at hn
  | cons z a1 ih =>
    intro b a' b' hn he
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, _⟩ := he
      simp at hn
    | cons y a'' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hn' : (a1 ++ i :: b).Nodup := by
        simp only [List.cons_append, List.nodup_cons] at hn
        exact hn.2
      obtain ⟨rfl, rfl⟩ := ih hn' he
      exact ⟨rfl, rfl⟩

/-! ## Shape facts -/

theorem wsum_eq_wl (ns : Array TreeNode) (t : T) : wsum ns t = wl ns t.inorder := by
  induction t with
  | nil => rfl
  | node l i r ihl ihr =>
    simp only [wsum, T.inorder, wl, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at *
    omega

theorem wl_append (ns : Array TreeNode) (a b : List UInt32) : wl ns (a ++ b) = wl ns a + wl ns b := by
  simp [wl]

theorem wl_cons (ns : Array TreeNode) (i : UInt32) (b : List UInt32) :
    wl ns (i :: b) = (rd ns i).weight.toNat + wl ns b := by
  simp [wl]

theorem wl_nil (ns : Array TreeNode) : wl ns [] = 0 := rfl

theorem weights_sum (ns : Array TreeNode) (t : T) : (weights ns t).sum = wsum ns t := by
  rw [wsum_eq_wl]
  rfl

/-- Every hook of a shape is an element in range. -/
theorem shape_mem {ns : Array TreeNode} {h : UInt32} : ∀ {t : T} {p x : UInt32},
    Shape ns h t p x → ∀ j ∈ t.inorder, j ≠ h ∧ j.toNat < ns.size := by
  intro t
  induction t with
  | nil => intro p x _ j hj; simp [T.inorder] at hj
  | node l i r ihl ihr =>
    intro p x hs j hj
    simp only [Shape] at hs
    obtain ⟨_, hih, hisz, _, hl, hr⟩ := hs
    simp only [T.inorder, List.mem_append, List.mem_cons] at hj
    rcases hj with hj | rfl | hj
    · exact ihl hl j hj
    · exact ⟨hih, hisz⟩
    · exact ihr hr j hj

/-- The root index of a shape is its first-level hook, or the header. -/
theorem shape_root_mem {ns : Array TreeNode} {h : UInt32} {t : T} {p x : UInt32}
    (hs : Shape ns h t p x) : x = h ∨ x ∈ t.inorder := by
  cases t with
  | nil => exact Or.inl hs
  | node l i r =>
    simp only [Shape] at hs
    right
    simp [T.inorder, hs.1]

/-- `NIL` is not a hook of a well-formed tree. -/
theorem Tree.nil_not_mem {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t) :
    NIL ∉ t.inorder := by
  intro hm
  have := (shape_mem ht.shape NIL hm).2
  have hs := ht.size
  simp only [NIL] at this
  have e : (4294967295 : UInt32).toNat = 4294967295 := rfl
  omega

/-- The stored count of a root index is the total weight below it; the
header stands for the empty tree and stores 0. -/
theorem count_root {ns : Array TreeNode} {h : UInt32} {t : T} {p x : UInt32}
    (hs : Shape ns h t p x) (hc : Counted ns t) (h0 : (rd ns h).count = 0) :
    (rd ns x).count.toNat = wsum ns t := by
  cases t with
  | nil =>
    simp only [Shape] at hs
    subst hs
    simp [h0, wsum]
  | node l i r =>
    simp only [Shape] at hs
    obtain ⟨rfl, _⟩ := hs
    exact hc.1

/-! ## `tree_first`, `tree_last` -/

theorem tree_first_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (fuel : Nat) :
    tree_first ns h fuel = some (t.inorder.head?.getD NIL, ns) := by
  unfold FirstCached at hf
  simp only [tree_first, getD_rd, hf]
  cases hi : t.inorder with
  | nil => simp
  | cons a l =>
    have := (shape_mem ht.shape a (by simp [hi])).1
    simp [this]

theorem last_loop (ns : Array TreeNode) (h : UInt32) : ∀ (t : T) (p r x : UInt32) (fuel : Nat),
    Shape ns h t p r → t.height < fuel →
    tree_last.loop1 ns h x r fuel = some (t.inorder.getLast?.getD x, h) := by
  intro t
  induction t with
  | nil =>
    intro p r x fuel hs hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel => simp [tree_last.loop1, T.inorder]
  | node l i rr ihl ihr =>
    intro p r x fuel hs hf
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hr⟩ := hs
    simp only [T.height] at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold tree_last.loop1
      have hne : (r != h) = true := by simpa using hih
      simp only [hne, ↓reduceIte, getD_rd]
      rw [ihr _ _ _ fuel hr (by omega)]
      simp only [T.inorder, getLast?_append_cons]

/-- `tree_last` returns the last hook in order, or `NIL` for the empty
tree. Fuel: more than the height. -/
theorem tree_last_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (fuel : Nat) (hfuel : t.height < fuel) :
    tree_last ns h fuel = some (t.inorder.getLast?.getD NIL, ns) := by
  have hs := ht.shape
  cases t with
  | nil =>
    simp only [Shape] at hs
    simp only [tree_last, getD_rd, hs]
    simp [T.inorder]
  | node l i r =>
    simp only [Shape] at hs
    obtain ⟨hx, hih, hisz, hp, hl, hr⟩ := hs
    simp only [T.height] at hfuel
    have hne : (i == h) = false := by simpa using hih
    simp only [tree_last, getD_rd, hx, hne, Bool.false_eq_true, ↓reduceIte]
    rw [last_loop ns h r i _ i fuel hr (by omega)]
    simp only [T.inorder, getLast?_append_cons]
    rfl

/-! ## Contexts: a tree with a hole, read from the hole up to the root -/

/-- One step up from a hole: the hole is the left child of `j` (whose right
subtree is `r`), or the right child of `j` (whose left subtree is `l`). -/
inductive Frame where
  | L (j : UInt32) (r : T) : Frame
  | R (l : T) (j : UInt32) : Frame

/-- Fill the hole of a context, innermost frame first. -/
def plug : List Frame → T → T
  | [], s => s
  | .L j r :: c, s => plug c (.node s j r)
  | .R l j :: c, s => plug c (.node l j s)

/-- The hooks of a context before the hole, in order. -/
def before : List Frame → List UInt32
  | [] => []
  | .L _ _ :: c => before c
  | .R l j :: c => before c ++ (l.inorder ++ [j])

/-- The hooks of a context after the hole, in order. -/
def after : List Frame → List UInt32
  | [] => []
  | .L j r :: c => j :: r.inorder ++ after c
  | .R _ _ :: c => after c

theorem inorder_plug : ∀ (c : List Frame) (s : T),
    (plug c s).inorder = before c ++ (s.inorder ++ after c) := by
  intro c
  induction c with
  | nil => intro s; simp [plug, before, after]
  | cons f c ih =>
    intro s
    cases f with
    | L j r => simp [plug, before, after, ih, T.inorder]
    | R l j => simp [plug, before, after, ih, T.inorder]

theorem plug_append : ∀ (c d : List Frame) (s : T), plug (c ++ d) s = plug d (plug c s) := by
  intro c
  induction c with
  | nil => intro d s; rfl
  | cons f c ih =>
    intro d s
    cases f with
    | L j r => simp [plug, ih]
    | R l j => simp [plug, ih]

theorem height_plug : ∀ (c : List Frame) (s : T), c.length + s.height ≤ (plug c s).height := by
  intro c
  induction c with
  | nil => intro s; simp [plug]
  | cons f c ih =>
    intro s
    cases f with
    | L j r =>
      have := ih (.node s j r)
      simp only [plug, T.height, List.length_cons] at this ⊢
      omega
    | R l j =>
      have := ih (.node l j s)
      simp only [plug, T.height, List.length_cons] at this ⊢
      omega

/-- Every hook of a tree is the root of a subtree in a context. -/
theorem exists_plug : ∀ (t : T) (i : UInt32), i ∈ t.inorder →
    ∃ c l r, t = plug c (.node l i r) := by
  intro t
  induction t with
  | nil => intro i hi; simp [T.inorder] at hi
  | node l j r ihl ihr =>
    intro i hi
    simp only [T.inorder, List.mem_append, List.mem_cons] at hi
    rcases hi with hi | rfl | hi
    · obtain ⟨c, a, b, e⟩ := ihl i hi
      exact ⟨c ++ [.L j r], a, b, by rw [plug_append, ← e]; rfl⟩
    · exact ⟨[], l, r, rfl⟩
    · obtain ⟨c, a, b, e⟩ := ihr i hi
      exact ⟨c ++ [.R l j], a, b, by rw [plug_append, ← e]; rfl⟩

/-- `Path ns h c p x p0 x0`: the links of the context `c`, whose hole has
root index `x` and parent `p`, below the index `x0` with parent `p0`. -/
def Path (ns : Array TreeNode) (h : UInt32) : List Frame → UInt32 → UInt32 → UInt32 → UInt32 → Prop
  | [], p, x, p0, x0 => p = p0 ∧ x = x0
  | .L j r :: c, p, x, p0, x0 => p = j ∧ j ≠ h ∧ j.toNat < ns.size ∧ (rd ns j).left = x ∧
      Shape ns h r j (rd ns j).right ∧ Path ns h c (rd ns j).parent j p0 x0
  | .R l j :: c, p, x, p0, x0 => p = j ∧ j ≠ h ∧ j.toNat < ns.size ∧ (rd ns j).right = x ∧
      Shape ns h l j (rd ns j).left ∧ Path ns h c (rd ns j).parent j p0 x0

/-- A shape with a filled hole is a context around a shape. -/
theorem shape_plug {ns : Array TreeNode} {h : UInt32} : ∀ (c : List Frame) (s : T) (p0 x0 : UInt32),
    Shape ns h (plug c s) p0 x0 ↔ ∃ p x, Shape ns h s p x ∧ Path ns h c p x p0 x0 := by
  intro c
  induction c with
  | nil =>
    intro s p0 x0
    simp only [plug, Path]
    constructor
    · intro hs; exact ⟨p0, x0, hs, rfl, rfl⟩
    · rintro ⟨p, x, hs, rfl, rfl⟩; exact hs
  | cons f c ih =>
    intro s p0 x0
    cases f with
    | L j r =>
      simp only [plug, Path, ih, Shape]
      constructor
      · rintro ⟨p, x, ⟨rfl, h1, h2, h3, h4, h5⟩, hp⟩
        exact ⟨x, _, h4, rfl, h1, h2, rfl, h5, by rw [h3]; exact hp⟩
      · rintro ⟨p, x, hs, rfl, h1, h2, rfl, h5, hp⟩
        exact ⟨_, p, ⟨rfl, h1, h2, rfl, hs, h5⟩, hp⟩
    | R l j =>
      simp only [plug, Path, ih, Shape]
      constructor
      · rintro ⟨p, x, ⟨rfl, h1, h2, h3, h4, h5⟩, hp⟩
        exact ⟨x, _, h5, rfl, h1, h2, rfl, h4, by rw [h3]; exact hp⟩
      · rintro ⟨p, x, hs, rfl, h1, h2, rfl, h5, hp⟩
        exact ⟨_, p, ⟨rfl, h1, h2, rfl, h5, hs⟩, hp⟩

/-- A hook of a well-formed tree, with its context and the split of the
in-order sequence around it. -/
theorem Tree.at {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest) :
    ∃ c l r, t = plug c (.node l i r) ∧ pre = before c ++ l.inorder ∧
      rest = r.inorder ++ after c ∧ Shape ns h (.node l i r) (rd ns i).parent i ∧
      Path ns h c (rd ns i).parent i h (rd ns h).left := by
  obtain ⟨c, l, r, e⟩ := exists_plug t i (by simp [he])
  have hn := ht.nodup
  have hsh := ht.shape
  rw [e] at hsh
  obtain ⟨p, x, hs, hp⟩ := (shape_plug c _ _ _).mp hsh
  have hs' := hs
  simp only [Shape] at hs'
  obtain ⟨rfl, _, _, rfl, _, _⟩ := hs'
  have e2 : t.inorder = (before c ++ l.inorder) ++ x :: (r.inorder ++ after c) := by
    rw [e, inorder_plug]; simp [T.inorder]
  rw [he] at hn
  obtain ⟨e3, e4⟩ := nodup_split_unique hn (he.symm.trans e2)
  exact ⟨c, l, r, e, e3, e4, hs, hp⟩

/-! ## `tree_next`, `tree_prev`: the in-order successor and predecessor -/

theorem first_loop (ns : Array TreeNode) (h : UInt32) : ∀ (t : T) (p l x : UInt32) (fuel : Nat),
    Shape ns h t p l → t.height < fuel →
    tree_after.loop1 ns h x l fuel = some (t.inorder.head?.getD x, h) := by
  intro t
  induction t with
  | nil =>
    intro p l x fuel hs hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel => simp [tree_after.loop1, T.inorder]
  | node ll i rr ihl ihr =>
    intro p l x fuel hs hf
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hr⟩ := hs
    simp only [T.height] at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold tree_after.loop1
      have hne : (l != h) = true := by simpa using hih
      simp only [hne, ↓reduceIte, getD_rd]
      rw [ihl _ _ _ fuel hl (by omega)]
      simp only [T.inorder, head?_append_cons]

/-- The climb of `tree_after`: from a hole whose root is `x`, up while `x`
is a right child; it stops at the first hook after the hole, or at the
header. Fuel: more than the depth of the hole. -/
theorem after_climb (ns : Array TreeNode) (h : UInt32) : ∀ (c : List Frame) (p x : UInt32) (fuel : Nat),
    Path ns h c p x h (rd ns h).left → x ≠ h → (before c ++ x :: after c).Nodup → c.length < fuel →
    ∃ c', tree_after.loop2 ns h x p fuel = some (c', (after c).head?.getD h) := by
  intro c
  induction c with
  | nil =>
    intro p x fuel hp hx hn hf
    simp only [Path] at hp
    obtain ⟨rfl, _⟩ := hp
    cases fuel with
    | zero => simp at hf
    | succ fuel => exact ⟨x, by simp [tree_after.loop2, after]⟩
  | cons f c ih =>
    intro p x fuel hp hx hn hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hf
      cases f with
      | L j r =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjsz, hl, hr, hp⟩ := hp
        have hxr : (rd ns p).right ≠ x := by
          intro e
          rcases shape_root_mem hr with e2 | e2
          · exact hx (e ▸ e2)
          · rw [e] at e2
            simp only [before, after] at hn
            grind
        refine ⟨x, ?_⟩
        unfold tree_after.loop2
        have hc : ((p != h) && ((rd ns p).right == x)) = false := by simp [hxr]
        simp only [getD_rd, hc, Bool.false_eq_true, ↓reduceIte, after]
        rfl
      | R l j =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjsz, hr, hl, hp⟩ := hp
        have hn' : (before c ++ p :: after c).Nodup := by
          simp only [before, after] at hn
          refine hn.sublist ?_
          simp
        obtain ⟨c', hc'⟩ := ih _ p fuel hp hjh hn' hf
        refine ⟨c', ?_⟩
        unfold tree_after.loop2
        have hc : ((p != h) && ((rd ns p).right == x)) = true := by simp [hjh, hr]
        simp only [getD_rd, hc, ↓reduceIte, after]
        exact hc'

/-- The hooks around a subtree's root are distinct from it and each other. -/
theorem ctx_nodup {c : List Frame} {l r : T} {i : UInt32}
    (hn : (plug c (.node l i r)).inorder.Nodup) : (before c ++ i :: after c).Nodup := by
  rw [inorder_plug] at hn
  refine hn.sublist ?_
  refine List.Sublist.append (List.Sublist.refl _) ?_
  simp only [T.inorder, List.append_assoc, List.cons_append]
  exact (List.Sublist.cons_cons i (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)

/-- `tree_after` returns the hook after `i` in order, or the header when
`i` is the last. Fuel: more than the height. -/
theorem tree_after_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest)
    (fuel : Nat) (hfuel : t.height < fuel) :
    tree_after ns h i fuel = some (rest.head?.getD h, ns) := by
  obtain ⟨c, l, r, e, _, hrest, hs, hp⟩ := ht.at he
  have hht := height_plug c (.node l i r)
  rw [← e] at hht
  simp only [T.height] at hht
  have hn := ht.nodup
  rw [e] at hn
  simp only [Shape] at hs
  obtain ⟨_, hih, _, _, _, hr⟩ := hs
  unfold tree_after
  simp only [getD_rd]
  cases r with
  | nil =>
    simp only [Shape] at hr
    obtain ⟨c', hc'⟩ := after_climb ns h c _ i fuel hp hih (ctx_nodup hn) (by omega)
    have hx : ((rd ns i).right != h) = false := by simp [hr]
    simp only [hx, Bool.false_eq_true, ↓reduceIte, hc']
    simp [hrest, T.inorder]
  | node rl ri rr =>
    simp only [Shape] at hr
    obtain ⟨hri, hrih, _, _, hrl, _⟩ := hr
    simp only [T.height] at hht
    have hx : (ri != h) = true := by simpa using hrih
    have e2 : rest.head?.getD h = rl.inorder.head?.getD ri := by
      rw [hrest]
      simp only [T.inorder, List.append_assoc, List.cons_append, head?_append_cons]
    simp only [hri, hx, ↓reduceIte]
    rw [first_loop ns h rl ri _ ri fuel hrl (by omega), e2]
    rfl

/-- `tree_next` returns the in-order successor of `i`, or `NIL` when `i`
is the last. Fuel: more than the height. -/
theorem tree_next_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest)
    (fuel : Nat) (hfuel : t.height < fuel) :
    tree_next ns h i fuel = some (rest.head?.getD NIL, ns) := by
  simp only [tree_next, tree_after_spec ht he fuel hfuel]
  cases rest with
  | nil => simp
  | cons a rest =>
    have := (shape_mem ht.shape a (by simp [he])).1
    simp [this]

theorem before_loop1_eq (ns : Array TreeNode) (h : UInt32) (fuel : Nat) : ∀ (x r : UInt32),
    tree_before.loop1 ns h x r fuel = tree_last.loop1 ns h x r fuel := by
  induction fuel with
  | zero => intro x r; rfl
  | succ fuel ih =>
    intro x r
    unfold tree_before.loop1 tree_last.loop1
    simp only [ih]

/-- The climb of `tree_before`: up while the hole is a left child. -/
theorem before_climb (ns : Array TreeNode) (h : UInt32) : ∀ (c : List Frame) (p x : UInt32) (fuel : Nat),
    Path ns h c p x h (rd ns h).left → x ≠ h → (before c ++ x :: after c).Nodup → c.length < fuel →
    ∃ c', tree_before.loop2 ns h x p fuel = some (c', (before c).getLast?.getD h) := by
  intro c
  induction c with
  | nil =>
    intro p x fuel hp hx hn hf
    simp only [Path] at hp
    obtain ⟨rfl, _⟩ := hp
    cases fuel with
    | zero => simp at hf
    | succ fuel => exact ⟨x, by simp [tree_before.loop2, before]⟩
  | cons f c ih =>
    intro p x fuel hp hx hn hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hf
      cases f with
      | R l j =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjsz, hr, hl, hp⟩ := hp
        have hxl : (rd ns p).left ≠ x := by
          intro e
          rcases shape_root_mem hl with e2 | e2
          · exact hx (e ▸ e2)
          · rw [e] at e2
            simp only [before, after] at hn
            grind
        refine ⟨x, ?_⟩
        unfold tree_before.loop2
        have hc : ((p != h) && ((rd ns p).left == x)) = false := by simp [hxl]
        simp only [getD_rd, hc, Bool.false_eq_true, ↓reduceIte, before]
        simp
      | L j r =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjsz, hl, hr, hp⟩ := hp
        have hn' : (before c ++ p :: after c).Nodup := by
          simp only [before, after] at hn
          refine hn.sublist ?_
          simp
        obtain ⟨c', hc'⟩ := ih _ p fuel hp hjh hn' hf
        refine ⟨c', ?_⟩
        unfold tree_before.loop2
        have hc : ((p != h) && ((rd ns p).left == x)) = true := by simp [hjh, hl]
        simp only [getD_rd, hc, ↓reduceIte, before]
        exact hc'

/-- `tree_before` returns the hook before `i` in order, or the header when
`i` is the first. Fuel: more than the height. -/
theorem tree_before_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest)
    (fuel : Nat) (hfuel : t.height < fuel) :
    tree_before ns h i fuel = some (pre.getLast?.getD h, ns) := by
  obtain ⟨c, l, r, e, hpre, _, hs, hp⟩ := ht.at he
  have hht := height_plug c (.node l i r)
  rw [← e] at hht
  simp only [T.height] at hht
  have hn := ht.nodup
  rw [e] at hn
  simp only [Shape] at hs
  obtain ⟨_, hih, _, _, hl, _⟩ := hs
  unfold tree_before
  simp only [getD_rd]
  cases l with
  | nil =>
    simp only [Shape] at hl
    obtain ⟨c', hc'⟩ := before_climb ns h c _ i fuel hp hih (ctx_nodup hn) (by omega)
    have hx : ((rd ns i).left != h) = false := by simp [hl]
    simp only [hx, Bool.false_eq_true, ↓reduceIte, hc']
    simp [hpre, T.inorder]
  | node ll li lr =>
    simp only [Shape] at hl
    obtain ⟨hli, hlih, _, _, _, hlr⟩ := hl
    simp only [T.height] at hht
    have hx : (li != h) = true := by simpa using hlih
    have e2 : pre.getLast?.getD h = lr.inorder.getLast?.getD li := by
      rw [hpre]
      simp only [T.inorder, ← List.append_assoc, getLast?_append_cons]
    simp only [hli, hx, ↓reduceIte, before_loop1_eq]
    rw [last_loop ns h lr li _ li fuel hlr (by omega), e2]
    rfl

/-- `tree_prev` returns the in-order predecessor of `i`, or `NIL` when `i`
is the first. Fuel: more than the height. -/
theorem tree_prev_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest)
    (fuel : Nat) (hfuel : t.height < fuel) :
    tree_prev ns h i fuel = some (pre.getLast?.getD NIL, ns) := by
  simp only [tree_prev, tree_before_spec ht he fuel hfuel]
  cases hl : pre.getLast? with
  | none => simp
  | some a =>
    have hm : a ∈ pre := List.mem_of_getLast? hl
    have := (shape_mem ht.shape a (by simp [he, hm])).1
    simp [this]

/-! ## `tree_find`, `tree_lower_bound`, `tree_upper_bound` -/

theorem sorted_node {ns : Array TreeNode} {l r : T} {i : UInt32} (hs : Sorted ns (.node l i r)) :
    Sorted ns l ∧ Sorted ns r ∧ (∀ a ∈ l.inorder, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ r.inorder, (rd ns i).key ≤ (rd ns b).key) := by
  unfold Sorted at *
  simp only [T.inorder, List.pairwise_append, List.pairwise_cons] at hs
  exact ⟨hs.1, hs.2.1.2, fun a ha => hs.2.2 a ha i (by simp), hs.2.1.1⟩

theorem find_loop (ns : Array TreeNode) (h : UInt32) (key : UInt64) :
    ∀ (t : T) (p x : UInt32) (fuel : Nat),
    Shape ns h t p x → Sorted ns t → t.height < fuel →
    ∃ res b, tree_find.loop1 ns h key x (x != h) fuel = some (res, b) ∧
      ((res = h ∧ ∀ j ∈ t.inorder, (rd ns j).key ≠ key) ∨
        (res ∈ t.inorder ∧ (rd ns res).key = key)) := by
  intro t
  induction t with
  | nil =>
    intro p x fuel hs _ hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel => exact ⟨x, false, by simp [tree_find.loop1], Or.inl ⟨rfl, by simp [T.inorder]⟩⟩
  | node l i r ihl ihr =>
    intro p x fuel hs hso hf
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hr⟩ := hs
    obtain ⟨hsl, hsr, hle, hge⟩ := sorted_node hso
    simp only [T.height] at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : (x != h) = true := by simpa using hih
      unfold tree_find.loop1
      simp only [hne, ↓reduceIte, getD_rd]
      by_cases hk : key = (rd ns x).key
      · cases fuel with
        | zero => omega
        | succ fuel =>
          refine ⟨x, false, ?_, Or.inr ⟨by simp [T.inorder], hk.symm⟩⟩
          simp only [tree_find.loop1, getD_rd]
          simp [hk]
      · by_cases hlt : key < (rd ns x).key
        · obtain ⟨res, b, e, hres⟩ := ihl _ _ fuel hl hsl (by omega)
          refine ⟨res, b, by simpa [hk, hlt] using e, ?_⟩
          rcases hres with ⟨rfl, hall⟩ | ⟨hm, hkk⟩
          · left
            refine ⟨rfl, ?_⟩
            intro j hj
            simp only [T.inorder, List.mem_append, List.mem_cons] at hj
            rcases hj with hj | rfl | hj
            · exact hall j hj
            · exact fun e => hk e.symm
            · intro e
              have h1 := hge j hj
              rw [e] at h1
              rw [UInt64.lt_iff_toNat_lt] at hlt
              rw [UInt64.le_iff_toNat_le] at h1
              omega
          · right
            exact ⟨by simp [T.inorder, hm], hkk⟩
        · obtain ⟨res, b, e, hres⟩ := ihr _ _ fuel hr hsr (by omega)
          refine ⟨res, b, by simpa [hk, hlt] using e, ?_⟩
          rcases hres with ⟨rfl, hall⟩ | ⟨hm, hkk⟩
          · left
            refine ⟨rfl, ?_⟩
            intro j hj
            simp only [T.inorder, List.mem_append, List.mem_cons] at hj
            rcases hj with hj | rfl | hj
            · intro e
              have h1 := hle j hj
              rw [e] at h1
              have h2 : key.toNat ≠ (rd ns x).key.toNat := fun e2 => hk (UInt64.toNat_inj.mp e2)
              rw [UInt64.lt_iff_toNat_lt] at hlt
              rw [UInt64.le_iff_toNat_le] at h1
              omega
            · exact fun e => hk e.symm
            · exact hall j hj
          · right
            exact ⟨by simp [T.inorder, hm], hkk⟩

/-- `tree_find` on a search tree returns a hook with the key when one
exists, and `NIL` otherwise. Fuel: more than the height. -/
theorem tree_find_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (key : UInt64) (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ res, tree_find ns h key fuel = some (res, ns) ∧
      ((res = NIL ∧ ∀ j ∈ t.inorder, (rd ns j).key ≠ key) ∨
        (res ∈ t.inorder ∧ (rd ns res).key = key)) := by
  obtain ⟨res, b, e, hres⟩ := find_loop ns h key t h _ fuel ht.shape hso hfuel
  simp only [tree_find, getD_rd, e]
  rcases hres with ⟨rfl, hall⟩ | ⟨hm, hk⟩
  · exact ⟨NIL, by simp, Or.inl ⟨rfl, hall⟩⟩
  · have := (shape_mem ht.shape res hm).1
    exact ⟨res, by simp [this], Or.inr ⟨hm, hk⟩⟩

theorem or_some_getD (o : Option UInt32) (i d : UInt32) : (o.or (some i)).getD d = o.getD i := by
  cases o <;> simp

theorem lower_loop (ns : Array TreeNode) (h : UInt32) (key : UInt64) :
    ∀ (t : T) (p x best : UInt32) (fuel : Nat),
    Shape ns h t p x → Sorted ns t → t.height < fuel →
    tree_lower_bound.loop1 ns h key x best fuel =
      some (h, (t.inorder.find? (fun j => !decide ((rd ns j).key < key))).getD best) := by
  intro t
  induction t with
  | nil =>
    intro p x best fuel hs _ hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel => simp [tree_lower_bound.loop1, T.inorder]
  | node l i r ihl ihr =>
    intro p x best fuel hs hso hf
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hr⟩ := hs
    obtain ⟨hsl, hsr, hle, _⟩ := sorted_node hso
    simp only [T.height] at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : (x != h) = true := by simpa using hih
      unfold tree_lower_bound.loop1
      simp only [hne, ↓reduceIte, getD_rd]
      by_cases hlt : (rd ns x).key < key
      · have hnone : l.inorder.find? (fun j => !decide ((rd ns j).key < key)) = none := by
          rw [List.find?_eq_none]
          intro a ha
          have h1 := hle a ha
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [UInt64.le_iff_toNat_le] at h1
          have : (rd ns a).key < key := by rw [UInt64.lt_iff_toNat_lt]; omega
          simp [this]
        have := ihr _ _ best fuel hr hsr (by omega)
        simp only [T.inorder, List.find?_append, hnone, List.find?_cons]
        simpa [hlt] using this
      · have := ihl _ _ x fuel hl hsl (by omega)
        simp only [T.inorder, List.find?_append, List.find?_cons]
        simpa [hlt, or_some_getD] using this

/-- `tree_lower_bound` on a search tree returns the first hook in order
whose key is not less than `key`, or `NIL`. Fuel: more than the height. -/
theorem tree_lower_bound_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (key : UInt64) (fuel : Nat) (hfuel : t.height < fuel) :
    tree_lower_bound ns h key fuel =
      some ((t.inorder.find? (fun j => !decide ((rd ns j).key < key))).getD NIL, ns) := by
  simp only [tree_lower_bound, getD_rd, lower_loop ns h key t h _ h fuel ht.shape hso hfuel]
  cases hf : t.inorder.find? (fun j => !decide ((rd ns j).key < key)) with
  | none => simp
  | some a =>
    have := (shape_mem ht.shape a (List.mem_of_find?_eq_some hf)).1
    simp [this]

theorem upper_loop (ns : Array TreeNode) (h : UInt32) (key : UInt64) :
    ∀ (t : T) (p x best : UInt32) (fuel : Nat),
    Shape ns h t p x → Sorted ns t → t.height < fuel →
    tree_upper_bound.loop1 ns h key x best fuel =
      some (h, (t.inorder.find? (fun j => decide (key < (rd ns j).key))).getD best) := by
  intro t
  induction t with
  | nil =>
    intro p x best fuel hs _ hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel => simp [tree_upper_bound.loop1, T.inorder]
  | node l i r ihl ihr =>
    intro p x best fuel hs hso hf
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hr⟩ := hs
    obtain ⟨hsl, hsr, hle, _⟩ := sorted_node hso
    simp only [T.height] at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : (x != h) = true := by simpa using hih
      unfold tree_upper_bound.loop1
      simp only [hne, ↓reduceIte, getD_rd]
      by_cases hlt : key < (rd ns x).key
      · have := ihl _ _ x fuel hl hsl (by omega)
        simp only [T.inorder, List.find?_append, List.find?_cons]
        simpa [hlt, or_some_getD] using this
      · have hnone : l.inorder.find? (fun j => decide (key < (rd ns j).key)) = none := by
          rw [List.find?_eq_none]
          intro a ha
          have h1 := hle a ha
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [UInt64.le_iff_toNat_le] at h1
          have : ¬ key < (rd ns a).key := by rw [UInt64.lt_iff_toNat_lt]; omega
          simp [this]
        have := ihr _ _ best fuel hr hsr (by omega)
        simp only [T.inorder, List.find?_append, hnone, List.find?_cons]
        simpa [hlt] using this

/-- `tree_upper_bound` on a search tree returns the first hook in order
whose key is greater than `key`, or `NIL`. Fuel: more than the height. -/
theorem tree_upper_bound_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (key : UInt64) (fuel : Nat) (hfuel : t.height < fuel) :
    tree_upper_bound ns h key fuel =
      some ((t.inorder.find? (fun j => decide (key < (rd ns j).key))).getD NIL, ns) := by
  simp only [tree_upper_bound, getD_rd, upper_loop ns h key t h _ h fuel ht.shape hso hfuel]
  cases hf : t.inorder.find? (fun j => decide (key < (rd ns j).key)) with
  | none => simp
  | some a =>
    have := (shape_mem ht.shape a (List.mem_of_find?_eq_some hf)).1
    simp [this]

/-! ## Order statistics: `tree_select`, `tree_rank` -/

theorem sub_toNat {a b : UInt32} (hle : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hle)

theorem add_toNat {a b : UInt32} (hlt : a.toNat + b.toNat < 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt hlt

/-- `selectList` on the weights of a node: the three branches of the
descent of `tree_select`. -/
theorem selectList_node (a b : List Nat) (w k : Nat) :
    CTree.selectList (a ++ w :: b) k =
      if k < a.sum then CTree.selectList a k
      else if k - a.sum < w then some a.length
      else (CTree.selectList b (k - a.sum - w)).map (· + (a.length + 1)) := by
  rw [CTree.selectList_append]
  by_cases h1 : k < a.sum
  · simp [h1]
  · by_cases h2 : k - a.sum < w
    · simp [h1, h2, CTree.selectList]
    · simp only [h1, h2, CTree.selectList, if_false, Option.map_map]
      congr 1
      funext n
      simp only [Function.comp]
      omega

theorem selectList_none (ws : List Nat) : ∀ (k : Nat), ws.sum ≤ k → CTree.selectList ws k = none := by
  induction ws with
  | nil => intro k _; rfl
  | cons w ws ih =>
    intro k hk
    simp only [List.sum_cons] at hk
    have h1 : ¬ k < w := by omega
    simp [CTree.selectList, h1, ih (k - w) (by omega)]

theorem select_loop (ns : Array TreeNode) (h : UInt32) (h0 : (rd ns h).count = 0) :
    ∀ (t : T) (p x r : UInt32) (fuel : Nat),
    Shape ns h t p x → Counted ns t → NIL ∉ t.inorder → r.toNat < wsum ns t → t.height < fuel →
    ∃ x' r' found idx, tree_select.loop1 ns x r NIL fuel = some (x', r', found) ∧
      CTree.selectList (weights ns t) r.toNat = some idx ∧ t.inorder[idx]? = some found := by
  intro t
  induction t with
  | nil =>
    intro p x r fuel _ _ _ hr _
    simp [wsum] at hr
  | node l i rr ihl ihr =>
    intro p x r fuel hs hc hnil hr hf
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hrs⟩ := hs
    obtain ⟨_, hcl, hcr⟩ := hc
    simp only [T.height] at hf
    simp only [wsum] at hr
    have hxnil : x ≠ NIL := fun e => hnil (by simp [T.inorder, e])
    have hnl : NIL ∉ l.inorder := fun e => hnil (by simp [T.inorder, e])
    have hnr : NIL ∉ rr.inorder := fun e => hnil (by simp [T.inorder, e])
    have hb := count_root hl hcl h0
    have hw : weights ns (.node l x rr) = weights ns l ++ (rd ns x).weight.toNat :: weights ns rr := by
      simp [weights, T.inorder]
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold tree_select.loop1
      simp only [beq_self_eq_true, ↓reduceIte, getD_rd]
      rw [hw, selectList_node, weights_sum]
      by_cases h1 : r.toNat < wsum ns l
      · have hd : r < (rd ns (rd ns x).left).count := UInt32.lt_iff_toNat_lt.mpr (by omega)
        obtain ⟨x', r', found, idx, e, hsel, hget⟩ := ihl _ _ r fuel hl hcl hnl h1 (by omega)
        refine ⟨x', r', found, idx, by simpa [hd] using e, by simp [h1, hsel], ?_⟩
        obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
        simp only [T.inorder]
        rw [List.getElem?_append_left hlt]
        exact hget
      · have hd : ¬ r < (rd ns (rd ns x).left).count :=
          fun hh => h1 (by have := UInt32.lt_iff_toNat_lt.mp hh; omega)
        have hsub : (r - (rd ns (rd ns x).left).count).toNat = r.toNat - wsum ns l := by
          rw [sub_toNat (by omega), hb]
        by_cases h2 : r.toNat - wsum ns l < (rd ns x).weight.toNat
        · have hd2 : r - (rd ns (rd ns x).left).count < (rd ns x).weight :=
            UInt32.lt_iff_toNat_lt.mpr (by omega)
          cases fuel with
          | zero => omega
          | succ fuel =>
            refine ⟨x, r, x, l.inorder.length, ?_, by simp [h1, h2, weights], by simp [T.inorder]⟩
            unfold tree_select.loop1
            simp [hd, hd2, hxnil]
        · have hd2 : ¬ r - (rd ns (rd ns x).left).count < (rd ns x).weight :=
            fun hh => h2 (by have := UInt32.lt_iff_toNat_lt.mp hh; omega)
          have hsub2 : (r - (rd ns (rd ns x).left).count - (rd ns x).weight).toNat =
              r.toNat - wsum ns l - (rd ns x).weight.toNat := by
            rw [sub_toNat (by omega), hsub]
          obtain ⟨x', r', found, idx, e, hsel, hget⟩ :=
            ihr _ _ (r - (rd ns (rd ns x).left).count - (rd ns x).weight) fuel hrs hcr hnr
              (by omega) (by omega)
          rw [hsub2] at hsel
          have hlen : (weights ns l).length = l.inorder.length := by simp [weights]
          refine ⟨x', r', found, idx + (l.inorder.length + 1), by simpa [hd, hd2] using e,
            by simp [h1, h2, hsel, hlen], ?_⟩
          simp only [T.inorder]
          rw [List.getElem?_append_right (by omega)]
          have e3 : idx + (l.inorder.length + 1) - l.inorder.length = idx + 1 := by omega
          rw [e3]
          simpa using hget

/-- `tree_select` returns the hook whose weight covers position `k` of the
in-order weight sequence — the hook at the index the model's `selectList`
gives — or `NIL` when `k` is not below the total weight. Weights are
arbitrary; the count invariant is the one without overflow. Fuel: more
than the height. -/
theorem tree_select_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hc : Counted ns t) (h0 : (rd ns h).count = 0) (k : UInt32) (fuel : Nat)
    (hfuel : t.height < fuel) :
    tree_select ns h k fuel =
      some ((match CTree.selectList (weights ns t) k.toNat with
        | some idx => t.inorder.getD idx NIL
        | none => NIL), ns) := by
  have hroot := count_root ht.shape hc h0
  unfold tree_select
  simp only [getD_rd]
  by_cases h1 : k.toNat < wsum ns t
  · have hd : k < (rd ns (rd ns h).left).count := UInt32.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨x', r', found, idx, e, hsel, hget⟩ :=
      select_loop ns h h0 t h _ k fuel ht.shape hc ht.nil_not_mem h1 hfuel
    simp [hd, e, hsel, hget]
  · have hd : ¬ k < (rd ns (rd ns h).left).count :=
      fun hh => h1 (by have := UInt32.lt_iff_toNat_lt.mp hh; omega)
    have hsel := selectList_none (weights ns t) k.toNat (by rw [weights_sum]; omega)
    simp [hd, hsel]

/-- The count invariant of a context around a hole of total weight `n`. -/
def CountedCtx (ns : Array TreeNode) : List Frame → Nat → Prop
  | [], _ => True
  | .L j r :: c, n => (rd ns j).count.toNat = n + (rd ns j).weight.toNat + wsum ns r ∧
      Counted ns r ∧ CountedCtx ns c (n + (rd ns j).weight.toNat + wsum ns r)
  | .R l j :: c, n => (rd ns j).count.toNat = wsum ns l + (rd ns j).weight.toNat + n ∧
      Counted ns l ∧ CountedCtx ns c (wsum ns l + (rd ns j).weight.toNat + n)

theorem counted_plug {ns : Array TreeNode} : ∀ (c : List Frame) (s : T),
    Counted ns (plug c s) ↔ Counted ns s ∧ CountedCtx ns c (wsum ns s) := by
  intro c
  induction c with
  | nil => intro s; simp [plug, CountedCtx]
  | cons f c ih =>
    intro s
    cases f with
    | L j r =>
      simp only [plug, ih, Counted, CountedCtx, wsum]
      constructor
      · rintro ⟨⟨a, b, d⟩, e⟩; exact ⟨b, a, d, e⟩
      · rintro ⟨b, a, d, e⟩; exact ⟨⟨a, b, d⟩, e⟩
    | R l j =>
      simp only [plug, ih, Counted, CountedCtx, wsum]
      constructor
      · rintro ⟨⟨a, b, d⟩, e⟩; exact ⟨d, a, b, e⟩
      · rintro ⟨d, a, b, e⟩; exact ⟨⟨a, b, d⟩, e⟩

/-- The climb of `tree_rank`: every time the hole is a right child, the
left sibling's count and the parent's weight are added. -/
theorem rank_climb (ns : Array TreeNode) (h : UInt32) (h0 : (rd ns h).count = 0) :
    ∀ (c : List Frame) (p x r : UInt32) (n fuel : Nat),
    Path ns h c p x h (rd ns h).left → x ≠ h → (before c ++ x :: after c).Nodup →
    CountedCtx ns c n → r.toNat + wl ns (before c) < 4294967296 → c.length < fuel →
    ∃ r' x' p', tree_rank.loop1 ns h r x p fuel = some (r', x', p') ∧
      r'.toNat = r.toNat + wl ns (before c) := by
  intro c
  induction c with
  | nil =>
    intro p x r n fuel hp hx hn _ _ hf
    simp only [Path] at hp
    obtain ⟨rfl, _⟩ := hp
    cases fuel with
    | zero => simp at hf
    | succ fuel => exact ⟨r, x, p, by simp [tree_rank.loop1], by simp [before, wl]⟩
  | cons f c ih =>
    intro p x r n fuel hp hx hn hcc hb hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hf
      have hph : (p != h) = true := by
        cases f with
        | L j r => simp only [Path] at hp; simpa [hp.1] using hp.2.1
        | R l j => simp only [Path] at hp; simpa [hp.1] using hp.2.1
      unfold tree_rank.loop1
      simp only [hph, ↓reduceIte, getD_rd]
      cases f with
      | L j rr =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjsz, hl, hr, hp⟩ := hp
        have hxr : (rd ns p).right ≠ x := by
          intro e
          rcases shape_root_mem hr with e2 | e2
          · exact hx (e ▸ e2)
          · rw [e] at e2
            simp only [before, after] at hn
            grind
        have hn' : (before c ++ p :: after c).Nodup := by
          simp only [before, after] at hn
          refine hn.sublist ?_
          simp
        simp only [CountedCtx] at hcc
        simp only [before] at hb ⊢
        obtain ⟨r', x', p', e, hr'⟩ := ih _ p r _ fuel hp hjh hn' hcc.2.2 hb hf
        refine ⟨r', x', p', ?_, hr'⟩
        have hc : ((rd ns p).right == x) = false := by simp [hxr]
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact e
      | R l j =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjsz, hr, hl, hp⟩ := hp
        have hn' : (before c ++ p :: after c).Nodup := by
          simp only [before, after] at hn
          refine hn.sublist ?_
          simp
        simp only [CountedCtx] at hcc
        have hcl := count_root hl hcc.2.1 h0
        simp only [before, wl_append, wl_cons, wl_nil, ← wsum_eq_wl] at hb ⊢
        have e1 : (r + (rd ns (rd ns p).left).count + (rd ns p).weight).toNat =
            r.toNat + wsum ns l + (rd ns p).weight.toNat := by
          rw [add_toNat, add_toNat, hcl]
          · rw [hcl]; omega
          · rw [add_toNat, hcl]
            · omega
            · rw [hcl]; omega
        obtain ⟨r', x', p', e, hr'⟩ := ih _ p _ _ fuel hp hjh hn' hcc.2.2 (by rw [e1]; omega) hf
        refine ⟨r', x', p', ?_, by rw [hr', e1]; omega⟩
        have hc : ((rd ns p).right == x) = true := by simp [hr]
        simp only [hc, ↓reduceIte]
        exact e

/-- `tree_rank` returns the total weight of the hooks before `i` in order,
for arbitrary weights. Fuel: more than the height. -/
theorem tree_rank_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hc : Counted ns t) (h0 : (rd ns h).count = 0)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest)
    (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ r, tree_rank ns h i fuel = some (r, ns) ∧ r.toNat = wl ns pre := by
  obtain ⟨c, l, r, e, hpre, _, hs, hp⟩ := ht.at he
  have hht := height_plug c (.node l i r)
  rw [← e] at hht
  simp only [T.height] at hht
  have hn := ht.nodup
  rw [e] at hn
  have hroot := count_root ht.shape hc h0
  have hlt := UInt32.toNat_lt (rd ns (rd ns h).left).count
  rw [e] at hc
  obtain ⟨hcs, hcc⟩ := (counted_plug c _).mp hc
  simp only [Shape] at hs
  obtain ⟨_, hih, _, _, hl, _⟩ := hs
  have hb := count_root hl hcs.2.1 h0
  have htot : wsum ns t = wl ns pre + (rd ns i).weight.toNat + wl ns rest := by
    rw [wsum_eq_wl, he, wl_append, wl_cons]; omega
  have hpre' : wl ns pre = wl ns (before c) + wsum ns l := by
    rw [hpre, wl_append, wsum_eq_wl]
  obtain ⟨r', x', p', e2, hr'⟩ := rank_climb ns h h0 c _ i (rd ns (rd ns i).left).count _ fuel
    hp hih (ctx_nodup hn) hcc (by omega) (by omega)
  refine ⟨r', ?_, by rw [hr', hb, hpre']; omega⟩
  simp only [tree_rank, getD_rd, e2]
  rfl

/-- The model's rank of an index is the total weight before it. -/
theorem rankList_weights (ns : Array TreeNode) (t : T) {pre rest : List UInt32} {i : UInt32}
    (he : t.inorder = pre ++ i :: rest) :
    CTree.rankList (weights ns t) pre.length = wl ns pre := by
  simp [CTree.rankList, weights, he, wl]

/-! ## Rotations: the hook array -/

/-- One store: hook `i` becomes `f` of its old value. -/
def upd (ns : Array TreeNode) (i : UInt32) (f : TreeNode → TreeNode) : Array TreeNode :=
  ns.setIfInBounds i.toNat (f (rd ns i))

theorem rd_upd (ns : Array TreeNode) (i j : UInt32) (f : TreeNode → TreeNode)
    (hi : i.toNat < ns.size) : rd (upd ns i f) j = if j = i then f (rd ns i) else rd ns j :=
  rd_set ns i j _ hi

theorem size_upd (ns : Array TreeNode) (i : UInt32) (f : TreeNode → TreeNode) :
    (upd ns i f).size = ns.size := by
  simp [upd]

/-- The hook array after `tree_rotate_left` at `x`, store by store. -/
def rotL (ns : Array TreeNode) (x : UInt32) : Array TreeNode :=
  let y := (rd ns x).right
  let inner := (rd ns y).left
  let p := (rd ns x).parent
  let n1 := upd ns x (fun n => { n with right := inner })
  let n2 := upd n1 inner (fun n => { n with parent := x })
  let n3 := upd n2 y (fun n => { n with parent := p })
  let n4 := upd n3 p (fun n => if n.left == x then { n with left := y } else { n with right := y })
  let n5 := upd n4 y (fun n => { n with left := x })
  let n6 := upd n5 x (fun n => { n with parent := y })
  let n7 := upd n6 y (fun n => { n with count := (rd n6 x).count })
  upd n7 x (fun n => { n with count := n.weight + (rd n7 n.left).count + (rd n7 inner).count })

theorem tree_rotate_left_eq (ns : Array TreeNode) (x : UInt32) (fuel : Nat) :
    tree_rotate_left ns x fuel = some ((), rotL ns x) := by
  unfold tree_rotate_left rotL upd
  simp only [getD_rd]
  split <;> rename_i hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Hook `j` after a left rotation at `x`, whose right child is `y`, whose
parent is `p`, and where `inner` is the left child of `y`: every field of
every hook the rotation changes. -/
def rotLAt (ns : Array TreeNode) (x y inner p j : UInt32) : TreeNode :=
  if j = x then
    { rd ns x with
      right := inner, parent := y,
      count := (rd ns x).weight + (rd ns (rd ns x).left).count + (rd ns inner).count }
  else if j = y then { rd ns y with parent := p, left := x, count := (rd ns x).count }
  else
    { rd ns j with
      parent := if j = inner then x else (rd ns j).parent,
      left := if j = p ∧ (rd ns p).left = x then y else (rd ns j).left,
      right := if j = p ∧ ¬ (rd ns p).left = x then y else (rd ns j).right }

theorem rotL_at {ns : Array TreeNode} {x y inner p : UInt32}
    (ey : (rd ns x).right = y) (ei : (rd ns y).left = inner) (ep : (rd ns x).parent = p)
    (hx : x.toNat < ns.size) (hy : y.toNat < ns.size) (hi : inner.toNat < ns.size)
    (hp : p.toNat < ns.size) (hxy : x ≠ y) (hix : inner ≠ x) (hiy : inner ≠ y)
    (hpx : p ≠ x) (hpy : p ≠ y) (hax : (rd ns x).left ≠ x) (hay : (rd ns x).left ≠ y)
    (j : UInt32) : rd (rotL ns x) j = rotLAt ns x y inner p j := by
  have hyx := Ne.symm hxy
  have hxi := Ne.symm hix
  have hyi := Ne.symm hiy
  have hxp := Ne.symm hpx
  have hyp := Ne.symm hpy
  unfold rotL rotLAt
  simp only [ey, ei, ep]
  by_cases hpi : p = inner
  · subst hpi
    by_cases hpl : (rd ns p).left = x
    all_goals
      by_cases hjx : j = x
      · subst hjx
        by_cases hap : (rd ns j).left = p <;> simp [rd_upd, size_upd, *]
      · by_cases hjy : j = y
        · subst hjy; simp [rd_upd, size_upd, *]
        · by_cases hjp : j = p
          · subst hjp; simp [rd_upd, size_upd, *]
          · simp [rd_upd, size_upd, *]
  · have hip : inner ≠ p := fun e => hpi e.symm
    by_cases hpl : (rd ns p).left = x
    all_goals
      by_cases hjx : j = x
      · subst hjx
        by_cases hai : (rd ns j).left = inner <;> by_cases hap : (rd ns j).left = p <;>
          simp [rd_upd, size_upd, *]
      · by_cases hjy : j = y
        · subst hjy; simp [rd_upd, size_upd, *]
        · by_cases hji : j = inner
          · subst hji; simp [rd_upd, size_upd, *]
          · by_cases hjp : j = p
            · subst hjp; simp [rd_upd, size_upd, *]
            · simp [rd_upd, size_upd, *]

theorem size_rotL (ns : Array TreeNode) (x : UInt32) : (rotL ns x).size = ns.size := by
  simp [rotL, size_upd]

theorem rotLAt_other (ns : Array TreeNode) {x y inner p j : UInt32}
    (h1 : j ≠ x) (h2 : j ≠ y) (h3 : j ≠ inner) (h4 : j ≠ p) : rotLAt ns x y inner p j = rd ns j := by
  simp [rotLAt, h1, h2, h3, h4]

theorem rotLAt_key (ns : Array TreeNode) (x y inner p j : UInt32) :
    (rotLAt ns x y inner p j).key = (rd ns j).key := by
  by_cases h1 : j = x
  · subst h1; simp [rotLAt]
  · by_cases h2 : j = y
    · subst h2; simp [rotLAt, h1]
    · simp [rotLAt, h1, h2]

theorem rotLAt_weight (ns : Array TreeNode) (x y inner p j : UInt32) :
    (rotLAt ns x y inner p j).weight = (rd ns j).weight := by
  by_cases h1 : j = x
  · subst h1; simp [rotLAt]
  · by_cases h2 : j = y
    · subst h2; simp [rotLAt, h1]
    · simp [rotLAt, h1, h2]

theorem rotLAt_meta (ns : Array TreeNode) (x y inner p j : UInt32) :
    (rotLAt ns x y inner p j).meta_ = (rd ns j).meta_ := by
  by_cases h1 : j = x
  · subst h1; simp [rotLAt]
  · by_cases h2 : j = y
    · subst h2; simp [rotLAt, h1]
    · simp [rotLAt, h1, h2]

theorem rotLAt_count (ns : Array TreeNode) {x y inner p j : UInt32} (h1 : j ≠ x) (h2 : j ≠ y) :
    (rotLAt ns x y inner p j).count = (rd ns j).count := by
  simp [rotLAt, h1, h2]

/-! ## Frames: what stores elsewhere leave alone -/

theorem shape_congr {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size) :
    ∀ {s : T} {q r : UInt32}, (∀ j ∈ s.inorder, rd ns' j = rd ns j) →
      Shape ns h s q r → Shape ns' h s q r := by
  intro s
  induction s with
  | nil => intro q r _ hs; exact hs
  | node l i rr ihl ihr =>
    intro q r hsame hs
    simp only [Shape] at hs ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
    rw [hsame i (by simp [T.inorder])]
    exact ⟨h1, h2, by omega, h4, ihl (fun j hj => hsame j (by simp [T.inorder, hj])) h5,
      ihr (fun j hj => hsame j (by simp [T.inorder, hj])) h6⟩

/-- A subtree whose root gets a new parent link and is otherwise untouched. -/
theorem shape_reparent {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size)
    {s : T} {q q' r : UInt32} (hn : s.inorder.Nodup)
    (hsame : ∀ j ∈ s.inorder, j ≠ r → rd ns' j = rd ns j)
    (hroot : r ≠ h → (rd ns' r).left = (rd ns r).left ∧ (rd ns' r).right = (rd ns r).right ∧
      (rd ns' r).parent = q')
    (hs : Shape ns h s q r) : Shape ns' h s q' r := by
  cases s with
  | nil => exact hs
  | node l i rr =>
    simp only [Shape] at hs ⊢
    obtain ⟨rfl, h2, h3, _, h5, h6⟩ := hs
    obtain ⟨e1, e2, e3⟩ := hroot h2
    simp only [T.inorder] at hn
    rw [e1, e2]
    exact ⟨rfl, h2, by omega, e3,
      shape_congr hsz (fun j hj => hsame j (by simp [T.inorder, hj]) (by grind)) h5,
      shape_congr hsz (fun j hj => hsame j (by simp [T.inorder, hj]) (by grind)) h6⟩

theorem path_congr {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size) :
    ∀ {c : List Frame} {p x p0 x0 : UInt32}, (∀ j ∈ before c ++ after c, rd ns' j = rd ns j) →
      Path ns h c p x p0 x0 → Path ns' h c p x p0 x0 := by
  intro c
  induction c with
  | nil => intro p x p0 x0 _ hp; exact hp
  | cons f c ih =>
    intro p x p0 x0 hsame hp
    cases f with
    | L j r =>
      simp only [Path] at hp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
      rw [hsame j (by simp [before, after])]
      exact ⟨h1, h2, by omega, h4,
        shape_congr hsz (fun k hk => hsame k (by simp [before, after, hk])) h5,
        ih (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [before, after, hk])) h6⟩
    | R l j =>
      simp only [Path] at hp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
      rw [hsame j (by simp [before, after])]
      exact ⟨h1, h2, by omega, h4,
        shape_congr hsz (fun k hk => hsame k (by simp [before, after, hk])) h5,
        ih (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [before, after, hk])) h6⟩

/-- The hole of a context is the root exactly when its parent is the
header; otherwise its parent is a hook of the context. -/
theorem path_parent {ns : Array TreeNode} {h : UInt32} {c : List Frame} {p x x0 : UInt32}
    (hp : Path ns h c p x h x0) :
    (c = [] ∧ p = h ∧ x = x0) ∨
      (c ≠ [] ∧ p ≠ h ∧ p.toNat < ns.size ∧ p ∈ before c ++ after c) := by
  cases c with
  | nil =>
    simp only [Path] at hp
    exact Or.inl ⟨rfl, hp.1, hp.2⟩
  | cons f c =>
    right
    cases f with
    | L j r =>
      simp only [Path] at hp
      obtain ⟨rfl, h2, h3, _⟩ := hp
      exact ⟨by simp, h2, h3, by simp [before, after]⟩
    | R l j =>
      simp only [Path] at hp
      obtain ⟨rfl, h2, h3, _⟩ := hp
      exact ⟨by simp, h2, h3, by simp [before, after]⟩

/-- The child link of the hole's parent now names `y`; nothing else of the
parent's links changed. -/
def Relinked (ns ns' : Array TreeNode) (y : UInt32) : List Frame → Prop
  | [] => True
  | .L j _ :: _ => (rd ns' j).left = y ∧ (rd ns' j).right = (rd ns j).right ∧
      (rd ns' j).parent = (rd ns j).parent
  | .R _ j :: _ => (rd ns' j).right = y ∧ (rd ns' j).left = (rd ns j).left ∧
      (rd ns' j).parent = (rd ns j).parent

/-- The root index after the hole of a context is given the root `y`. -/
def newRoot (c : List Frame) (y x0 : UInt32) : UInt32 :=
  match c with
  | [] => y
  | _ :: _ => x0

/-- A context whose hole gets a new root index. -/
theorem path_relink {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size)
    {c : List Frame} {p x y p0 x0 : UInt32} (hn : (before c ++ after c).Nodup)
    (hsame : ∀ j ∈ before c ++ after c, j ≠ p → rd ns' j = rd ns j)
    (hrel : Relinked ns ns' y c) (hp : Path ns h c p x p0 x0) :
    Path ns' h c p y p0 (newRoot c y x0) := by
  cases c with
  | nil =>
    simp only [Path, newRoot] at hp ⊢
    exact ⟨hp.1, trivial⟩
  | cons f c =>
    cases f with
    | L j r =>
      simp only [Path, newRoot] at hp ⊢
      simp only [Relinked] at hrel
      obtain ⟨rfl, h2, h3, _, h5, h6⟩ := hp
      obtain ⟨e1, e2, e3⟩ := hrel
      simp only [before, after] at hn hsame
      rw [e2, e3]
      exact ⟨rfl, h2, by omega, e1,
        shape_congr hsz (fun k hk => hsame k (by simp [hk]) (by grind)) h5,
        path_congr hsz (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [hk]) (by grind)) h6⟩
    | R l j =>
      simp only [Path, newRoot] at hp ⊢
      simp only [Relinked] at hrel
      obtain ⟨rfl, h2, h3, _, h5, h6⟩ := hp
      obtain ⟨e1, e2, e3⟩ := hrel
      simp only [before, after] at hn hsame
      rw [e2, e3]
      exact ⟨rfl, h2, by omega, e1,
        shape_congr hsz (fun k hk => hsame k (by simp [hk]) (by grind)) h5,
        path_congr hsz (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [hk]) (by grind)) h6⟩

theorem wsum_congr {ns ns' : Array TreeNode} (hw : ∀ j, (rd ns' j).weight = (rd ns j).weight)
    (s : T) : wsum ns' s = wsum ns s := by
  induction s with
  | nil => rfl
  | node l i r ihl ihr => simp only [wsum, ihl, ihr, hw]

theorem counted_congr {ns ns' : Array TreeNode} (hw : ∀ j, (rd ns' j).weight = (rd ns j).weight) :
    ∀ {s : T}, (∀ j ∈ s.inorder, (rd ns' j).count = (rd ns j).count) →
      Counted ns s → Counted ns' s := by
  intro s
  induction s with
  | nil => intro _ hc; exact hc
  | node l i r ihl ihr =>
    intro hcount hc
    simp only [Counted] at hc ⊢
    rw [wsum_congr hw, hcount i (by simp [T.inorder])]
    exact ⟨hc.1, ihl (fun j hj => hcount j (by simp [T.inorder, hj])) hc.2.1,
      ihr (fun j hj => hcount j (by simp [T.inorder, hj])) hc.2.2⟩

theorem countedCtx_congr {ns ns' : Array TreeNode}
    (hw : ∀ j, (rd ns' j).weight = (rd ns j).weight) :
    ∀ {c : List Frame} {n : Nat}, (∀ j ∈ before c ++ after c, (rd ns' j).count = (rd ns j).count) →
      CountedCtx ns c n → CountedCtx ns' c n := by
  intro c
  induction c with
  | nil => intro n _ hc; exact hc
  | cons f c ih =>
    intro n hcount hc
    cases f with
    | L j r =>
      simp only [CountedCtx] at hc ⊢
      rw [hcount j (by simp [before, after]), hw j, wsum_congr hw r]
      exact ⟨hc.1, counted_congr hw (fun k hk => hcount k (by simp [before, after, hk])) hc.2.1,
        ih (fun k hk => hcount k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [before, after, hk])) hc.2.2⟩
    | R l j =>
      simp only [CountedCtx] at hc ⊢
      rw [hcount j (by simp [before, after]), hw j, wsum_congr hw l]
      exact ⟨hc.1, counted_congr hw (fun k hk => hcount k (by simp [before, after, hk])) hc.2.1,
        ih (fun k hk => hcount k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [before, after, hk])) hc.2.2⟩

/-- What a rotation, a recoloring or a fix-up leaves alone in every hook:
the size of the array, every key and weight, and in the header the cached
leftmost element and the zero count. -/
structure Kept (ns ns' : Array TreeNode) (h : UInt32) : Prop where
  size : ns'.size = ns.size
  key : ∀ j, (rd ns' j).key = (rd ns j).key
  weight : ∀ j, (rd ns' j).weight = (rd ns j).weight
  first : (rd ns' h).right = (rd ns h).right
  hcount : (rd ns' h).count = (rd ns h).count

theorem Kept.refl (ns : Array TreeNode) (h : UInt32) : Kept ns ns h :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Array TreeNode} {h : UInt32} (h1 : Kept a b h) (h2 : Kept b c h) :
    Kept a c h :=
  ⟨h2.size.trans h1.size, fun j => (h2.key j).trans (h1.key j),
    fun j => (h2.weight j).trans (h1.weight j), h2.first.trans h1.first,
    h2.hcount.trans h1.hcount⟩

theorem Kept.sorted {ns ns' : Array TreeNode} {h : UInt32} (hk : Kept ns ns' h) {t t' : T}
    (he : t'.inorder = t.inorder) (hs : Sorted ns t) : Sorted ns' t' := by
  unfold Sorted at *
  rw [he]
  simpa [hk.key] using hs

theorem Kept.firstCached {ns ns' : Array TreeNode} {h : UInt32} (hk : Kept ns ns' h) {t t' : T}
    (he : t'.inorder = t.inorder) (hf : FirstCached ns h t) : FirstCached ns' h t' := by
  unfold FirstCached at *
  rw [hk.first, he]
  exact hf

/-! ## Rotations: the tree -/

theorem shape_node {ns : Array TreeNode} {h : UInt32} {l r : T} {i p x : UInt32} :
    Shape ns h (.node l i r) p x ↔ x = i ∧ i ≠ h ∧ i.toNat < ns.size ∧ (rd ns i).parent = p ∧
      Shape ns h l i (rd ns i).left ∧ Shape ns h r i (rd ns i).right := by
  simp only [Shape]

theorem ne_of_root {h r j : UInt32} {L : List UInt32} (hr : r = h ∨ r ∈ L) (hjh : j ≠ h)
    (hjL : j ∉ L) : j ≠ r := by
  rcases hr with e | e
  · rw [e]; exact hjh
  · intro e2; exact hjL (e2 ▸ e)

/-- Every hook of a context is an element in range. -/
theorem path_mem {ns : Array TreeNode} {h : UInt32} : ∀ {c : List Frame} {p x p0 x0 : UInt32},
    Path ns h c p x p0 x0 → ∀ j ∈ before c ++ after c, j ≠ h ∧ j.toNat < ns.size := by
  intro c
  induction c with
  | nil => intro p x p0 x0 _ j hj; simp [before, after] at hj
  | cons f c ih =>
    intro p x p0 x0 hp k hk
    cases f with
    | L j r =>
      simp only [Path] at hp
      obtain ⟨_, h2, h3, _, h5, h6⟩ := hp
      simp only [before, after, List.mem_append, List.mem_cons] at hk
      rcases hk with hk | (rfl | hk) | hk
      · exact ih h6 k (by simp [hk])
      · exact ⟨h2, h3⟩
      · exact shape_mem h5 k hk
      · exact ih h6 k (by simp [hk])
    | R l j =>
      simp only [Path] at hp
      obtain ⟨_, h2, h3, _, h5, h6⟩ := hp
      simp only [before, after, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with (hk | hk | rfl) | hk
      · exact ih h6 k (by simp [hk])
      · exact shape_mem h5 k hk
      · exact ⟨h2, h3⟩
      · exact ih h6 k (by simp [hk])

/-- The distinctness a rotation uses, read off the in-order sequence. -/
theorem rot_distinct {A a b g B : List UInt32} {x y : UInt32}
    (hn : (A ++ ((a ++ x :: (b ++ y :: g)) ++ B)).Nodup) :
    x ≠ y ∧ x ∉ a ∧ x ∉ b ∧ x ∉ g ∧ x ∉ A ++ B ∧ y ∉ a ∧ y ∉ b ∧ y ∉ g ∧ y ∉ A ++ B ∧
      (∀ j ∈ a, j ∉ b ∧ j ∉ A ++ B) ∧ (∀ j ∈ g, j ∉ b ∧ j ∉ A ++ B) ∧ (∀ j ∈ b, j ∉ A ++ B) ∧
      a.Nodup ∧ b.Nodup ∧ g.Nodup ∧ (A ++ B).Nodup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mem_ne {L : List UInt32} {j x : UInt32} (hj : j ∈ L) (hx : x ∉ L) : j ≠ x :=
  fun e => hx (e ▸ hj)

/-- A left rotation at `x`, anywhere in a well-formed tree: the result is
well-formed with `x` and its right child `y` exchanged, every hook is as
`rotLAt` says, and the count invariant is kept. -/
theorem rotL_tree {ns : Array TreeNode} {h : UInt32} {c : List Frame} {a b g : T} {x y : UInt32}
    (ht : Tree ns h (plug c (.node a x (.node b y g)))) :
    Tree (rotL ns x) h (plug c (.node (.node a x b) y g)) ∧
    (∀ j, rd (rotL ns x) j = rotLAt ns x y (rd ns y).left (rd ns x).parent j) ∧
    Kept ns (rotL ns x) h ∧
    (Counted ns (plug c (.node a x (.node b y g))) → (rd ns h).count = 0 →
      Counted (rotL ns x) (plug c (.node (.node a x b) y g))) := by
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨hxy, Dxa, Dxb, Dxg, Dxc, Dya, Dyb, Dyg, Dyc, Da, Dg, Db, _, hnb, _, hnc⟩ := rot_distinct hn
  clear hn
  obtain ⟨p, xx, hs, hp⟩ := (shape_plug c _ _ _).mp ht.shape
  simp only [Shape] at hs
  obtain ⟨rfl, hxh, hxsz, ep, ha, hyy, hyh, hysz, _, hb, hg⟩ := hs
  obtain ⟨inner, ei⟩ : ∃ inner, (rd ns y).left = inner := ⟨_, rfl⟩
  rw [ei] at hb
  rw [ep, ei]
  have hsz := size_rotL ns xx
  have hra := shape_root_mem ha
  have hrb := shape_root_mem hb
  have hma := shape_mem ha
  have hmb := shape_mem hb
  have hmg := shape_mem hg
  have hmc := path_mem hp
  have hpp := path_parent hp
  have hpin : p = h ∨ p ∈ before c ++ after c := by
    rcases hpp with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · exact Or.inl e
    · exact Or.inr e
  have hisz : inner.toNat < ns.size := by
    rcases hrb with e | e
    · rw [e]; exact ht.header
    · exact (hmb _ e).2
  have hpsz : p.toNat < ns.size := by
    rcases hpp with ⟨_, e, _⟩ | ⟨_, _, e, _⟩
    · rw [e]; exact ht.header
    · exact e
  have hix : inner ≠ xx := (ne_of_root hrb hxh Dxb).symm
  have hiy : inner ≠ y := (ne_of_root hrb hyh Dyb).symm
  have hpx : p ≠ xx := (ne_of_root hpin hxh Dxc).symm
  have hpy : p ≠ y := (ne_of_root hpin hyh Dyc).symm
  have hax : (rd ns xx).left ≠ xx := (ne_of_root hra hxh Dxa).symm
  have hay : (rd ns xx).left ≠ y := (ne_of_root hra hyh Dya).symm
  have hpt := rotL_at hyy ei ep hxsz hysz hisz hpsz hxy hix hiy hpx hpy hax hay
  have hother : ∀ j, j ≠ xx → j ≠ y → j ≠ inner → j ≠ p → rd (rotL ns xx) j = rd ns j :=
    fun j h1 h2 h3 h4 => by rw [hpt, rotLAt_other ns h1 h2 h3 h4]
  have hw : ∀ j, (rd (rotL ns xx) j).weight = (rd ns j).weight :=
    fun j => by rw [hpt, rotLAt_weight]
  have hx' : rd (rotL ns xx) xx = { rd ns xx with
      right := inner, parent := y,
      count := (rd ns xx).weight + (rd ns (rd ns xx).left).count + (rd ns inner).count } := by
    rw [hpt]; simp [rotLAt]
  have hy' : rd (rotL ns xx) y = { rd ns y with
      parent := p, left := xx, count := (rd ns xx).count } := by
    rw [hpt]; simp [rotLAt, hxy.symm]
  have hsa : ∀ j ∈ a.inorder, rd (rotL ns xx) j = rd ns j := fun j hj =>
    hother j (mem_ne hj Dxa) (mem_ne hj Dya)
      (ne_of_root hrb (hma j hj).1 (Da j hj).1) (ne_of_root hpin (hma j hj).1 (Da j hj).2)
  have hsg : ∀ j ∈ g.inorder, rd (rotL ns xx) j = rd ns j := fun j hj =>
    hother j (mem_ne hj Dxg) (mem_ne hj Dyg)
      (ne_of_root hrb (hmg j hj).1 (Dg j hj).1) (ne_of_root hpin (hmg j hj).1 (Dg j hj).2)
  have hsb : ∀ j ∈ b.inorder, j ≠ inner → rd (rotL ns xx) j = rd ns j := fun j hj hji =>
    hother j (mem_ne hj Dxb) (mem_ne hj Dyb) hji
      (ne_of_root hpin (hmb j hj).1 (Db j hj))
  have hsc : ∀ j ∈ before c ++ after c, j ≠ p → rd (rotL ns xx) j = rd ns j := fun j hj hjp =>
    hother j (mem_ne hj Dxc) (mem_ne hj Dyc)
      (ne_of_root hrb (hmc j hj).1 (fun hjb => Db j hjb hj)) hjp
  have hrootb : inner ≠ h → (rd (rotL ns xx) inner).left = (rd ns inner).left ∧
      (rd (rotL ns xx) inner).right = (rd ns inner).right ∧
      (rd (rotL ns xx) inner).parent = xx := by
    intro hih
    have hib : inner ∈ b.inorder := by
      rcases hrb with e | e
      · exact absurd e hih
      · exact e
    have hip : inner ≠ p := ne_of_root hpin hih (Db _ hib)
    rw [hpt]
    simp [rotLAt, hix, hiy, hip]
  have hsub : Shape (rotL ns xx) h (.node (.node a xx b) y g) p y := by
    refine shape_node.mpr ⟨rfl, hyh, by omega, by rw [hy'], ?_, ?_⟩
    · have e : (rd (rotL ns xx) y).left = xx := by rw [hy']
      rw [e]
      refine shape_node.mpr ⟨rfl, hxh, by omega, by rw [hx'], ?_, ?_⟩
      · have e : (rd (rotL ns xx) xx).left = (rd ns xx).left := by rw [hx']
        rw [e]
        exact shape_congr hsz hsa ha
      · have e : (rd (rotL ns xx) xx).right = inner := by rw [hx']
        rw [e]
        exact shape_reparent hsz hnb hsb hrootb hb
    · have e : (rd (rotL ns xx) y).right = (rd ns y).right := by rw [hy']
      rw [e]
      exact shape_congr hsz hsg hg
  have hrel : Relinked ns (rotL ns xx) y c := by
    cases c with
    | nil => trivial
    | cons f c' =>
      have hph : p ≠ h := by
        rcases hpp with ⟨e, _, _⟩ | ⟨_, e, _, _⟩
        · exact absurd e (by simp)
        · exact e
      have hpc : p ∈ before (f :: c') ++ after (f :: c') := by
        rcases hpin with e | e
        · exact absurd e hph
        · exact e
      have hpi : p ≠ inner := ne_of_root hrb hph (fun hjb => Db p hjb hpc)
      cases f with
      | L j r =>
        simp only [Path] at hp
        obtain ⟨e, _, _, hl, _, _⟩ := hp
        subst e
        simp only [Relinked]
        rw [hpt]
        simp [rotLAt, hpx, hpy, hpi, hl]
      | R l j =>
        simp only [Path] at hp
        obtain ⟨e, _, _, _, hl, _⟩ := hp
        subst e
        have hlx : (rd ns p).left ≠ xx := by
          refine (ne_of_root (shape_root_mem hl) hxh ?_).symm
          intro e2
          exact Dxc (by simp [before, e2])
        simp only [Relinked]
        rw [hpt]
        simp [rotLAt, hpx, hpy, hpi, hlx]
  have hpath := path_relink hsz hnc hsc hrel hp
  have hroot' : (rd (rotL ns xx) h).left = newRoot c y (rd ns h).left := by
    rw [hpt]
    rcases hpp with ⟨e1, e2, e3⟩ | ⟨e1, e2, _, _⟩
    · simp [rotLAt, newRoot, hxh.symm, hyh.symm, e1, e2, ← e3]
    · cases c with
      | nil => exact absurd rfl e1
      | cons f c' => simp [rotLAt, newRoot, hxh.symm, hyh.symm, e2.symm]
  have htree : Tree (rotL ns xx) h (plug c (.node (.node a xx b) y g)) := by
    refine ⟨by rw [hsz]; exact ht.size, by rw [hsz]; exact ht.header, ?_, ?_⟩
    · rw [shape_plug]
      exact ⟨p, y, hsub, by rw [hroot']; exact hpath⟩
    · have := ht.nodup
      rw [inorder_plug] at this ⊢
      simpa [T.inorder] using this
  have hfirst : (rd (rotL ns xx) h).right = (rd ns h).right := by
    rw [hpt]
    rcases hpp with ⟨_, e2, e3⟩ | ⟨_, e2, _, _⟩
    · simp [rotLAt, hxh.symm, hyh.symm, e2, ← e3]
    · simp [rotLAt, hxh.symm, hyh.symm, e2.symm]
  have hkept : Kept ns (rotL ns xx) h :=
    ⟨hsz, fun j => by rw [hpt, rotLAt_key], hw, hfirst,
      by rw [hpt, rotLAt_count ns hxh.symm hyh.symm]⟩
  refine ⟨htree, hpt, hkept, ?_⟩
  intro hc h0
  obtain ⟨hcs, hcc⟩ := (counted_plug c _).mp hc
  simp only [Counted, wsum] at hcs
  obtain ⟨hcx, hca, hcy, hcb, hcg⟩ := hcs
  have hca' := count_root ha hca h0
  have hcb' := count_root hb hcb h0
  have hlt := UInt32.toNat_lt (rd ns xx).count
  have hcy' : (rd (rotL ns xx) y).count = (rd ns xx).count := by rw [hy']
  have hcx' : (rd (rotL ns xx) xx).count =
      (rd ns xx).weight + (rd ns (rd ns xx).left).count + (rd ns inner).count := by rw [hx']
  have e1 : ((rd ns xx).weight + (rd ns (rd ns xx).left).count).toNat =
      (rd ns xx).weight.toNat + wsum ns a := by
    rw [add_toNat (by omega), hca']
  have e2 : ((rd ns xx).weight + (rd ns (rd ns xx).left).count + (rd ns inner).count).toNat =
      (rd ns xx).weight.toNat + wsum ns a + wsum ns b := by
    rw [add_toNat (by omega), e1, hcb']
  refine (counted_plug c _).mpr ⟨?_, ?_⟩
  · simp only [Counted, wsum, wsum_congr hw, hw]
    refine ⟨?_, ⟨?_, counted_congr hw (fun j hj => by rw [hsa j hj]) hca,
      counted_congr hw (fun j hj => ?_) hcb⟩, counted_congr hw (fun j hj => by rw [hsg j hj]) hcg⟩
    · rw [hcy']; omega
    · rw [hcx', e2]; omega
    · rw [hpt, rotLAt_count ns (mem_ne hj Dxb) (mem_ne hj Dyb)]
  · have e3 : wsum (rotL ns xx) (.node (.node a xx b) y g) = wsum ns (.node a xx (.node b y g)) := by
      simp only [wsum, wsum_congr hw, hw]; omega
    rw [e3]
    exact countedCtx_congr hw (fun j hj => by
      rw [hpt, rotLAt_count ns (mem_ne hj Dxc) (mem_ne hj Dyc)]) hcc

/-- **`tree_rotate_left` at a hook `x` of a well-formed tree whose right
child is an element** returns a well-formed tree with the same in-order
sequence; it changes exactly the fields `rotLAt` names (the links of `x`,
of its right child, of its parent and of the inner grandchild, and the
counts of `x` and its right child), no key, weight or color, and it keeps
the count invariant. No fuel is used. -/
theorem tree_rotate_left_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {x : UInt32} (hx : x ∈ t.inorder) (hr : (rd ns x).right ≠ h) (fuel : Nat) :
    ∃ ns' t', tree_rotate_left ns x fuel = some ((), ns') ∧ Tree ns' h t' ∧
      t'.inorder = t.inorder ∧ Kept ns ns' h ∧
      (∀ j, (rd ns' j).meta_ = (rd ns j).meta_) ∧
      (∀ j, rd ns' j =
        rotLAt ns x (rd ns x).right (rd ns (rd ns x).right).left (rd ns x).parent j) ∧
      (Counted ns t → (rd ns h).count = 0 → Counted ns' t') := by
  obtain ⟨c, a, r, e⟩ := exists_plug t x hx
  subst e
  obtain ⟨p, xx, hs, _⟩ := (shape_plug c _ _ _).mp ht.shape
  simp only [Shape] at hs
  obtain ⟨_, _, _, _, _, hrs⟩ := hs
  cases r with
  | nil => exact absurd hrs hr
  | node b y g =>
    simp only [Shape] at hrs
    obtain ⟨hy, _⟩ := hrs
    obtain ⟨h1, h2, h3, h4⟩ := rotL_tree ht
    rw [hy]
    refine ⟨rotL ns x, _, tree_rotate_left_eq ns x fuel, h1, ?_, h3, ?_, h2, h4⟩
    · simp [inorder_plug, T.inorder]
    · intro j
      rw [h2, rotLAt_meta]

/-! ### Right rotation -/

/-- The hook array after `tree_rotate_right` at `x`, store by store. -/
def rotR (ns : Array TreeNode) (x : UInt32) : Array TreeNode :=
  let y := (rd ns x).left
  let inner := (rd ns y).right
  let p := (rd ns x).parent
  let n1 := upd ns x (fun n => { n with left := inner })
  let n2 := upd n1 inner (fun n => { n with parent := x })
  let n3 := upd n2 y (fun n => { n with parent := p })
  let n4 := upd n3 p (fun n => if n.left == x then { n with left := y } else { n with right := y })
  let n5 := upd n4 y (fun n => { n with right := x })
  let n6 := upd n5 x (fun n => { n with parent := y })
  let n7 := upd n6 y (fun n => { n with count := (rd n6 x).count })
  upd n7 x (fun n => { n with count := n.weight + (rd n7 inner).count + (rd n7 n.right).count })

theorem tree_rotate_right_eq (ns : Array TreeNode) (x : UInt32) (fuel : Nat) :
    tree_rotate_right ns x fuel = some ((), rotR ns x) := by
  unfold tree_rotate_right rotR upd
  simp only [getD_rd]
  split <;> rename_i hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Hook `j` after a right rotation at `x`, whose left child is `y`, whose
parent is `p`, and where `inner` is the right child of `y`. -/
def rotRAt (ns : Array TreeNode) (x y inner p j : UInt32) : TreeNode :=
  if j = x then
    { rd ns x with
      left := inner, parent := y,
      count := (rd ns x).weight + (rd ns inner).count + (rd ns (rd ns x).right).count }
  else if j = y then { rd ns y with parent := p, right := x, count := (rd ns x).count }
  else
    { rd ns j with
      parent := if j = inner then x else (rd ns j).parent,
      left := if j = p ∧ (rd ns p).left = x then y else (rd ns j).left,
      right := if j = p ∧ ¬ (rd ns p).left = x then y else (rd ns j).right }

theorem rotR_at {ns : Array TreeNode} {x y inner p : UInt32}
    (ey : (rd ns x).left = y) (ei : (rd ns y).right = inner) (ep : (rd ns x).parent = p)
    (hx : x.toNat < ns.size) (hy : y.toNat < ns.size) (hi : inner.toNat < ns.size)
    (hp : p.toNat < ns.size) (hxy : x ≠ y) (hix : inner ≠ x) (hiy : inner ≠ y)
    (hpx : p ≠ x) (hpy : p ≠ y) (hax : (rd ns x).right ≠ x) (hay : (rd ns x).right ≠ y)
    (j : UInt32) : rd (rotR ns x) j = rotRAt ns x y inner p j := by
  have hyx := Ne.symm hxy
  have hxi := Ne.symm hix
  have hyi := Ne.symm hiy
  have hxp := Ne.symm hpx
  have hyp := Ne.symm hpy
  unfold rotR rotRAt
  simp only [ey, ei, ep]
  by_cases hpi : p = inner
  · subst hpi
    by_cases hpl : (rd ns p).left = x
    all_goals
      by_cases hjx : j = x
      · subst hjx
        by_cases hap : (rd ns j).right = p <;> simp [rd_upd, size_upd, *]
      · by_cases hjy : j = y
        · subst hjy; simp [rd_upd, size_upd, *]
        · by_cases hjp : j = p
          · subst hjp; simp [rd_upd, size_upd, *]
          · simp [rd_upd, size_upd, *]
  · have hip : inner ≠ p := fun e => hpi e.symm
    by_cases hpl : (rd ns p).left = x
    all_goals
      by_cases hjx : j = x
      · subst hjx
        by_cases hai : (rd ns j).right = inner <;> by_cases hap : (rd ns j).right = p <;>
          simp [rd_upd, size_upd, *]
      · by_cases hjy : j = y
        · subst hjy; simp [rd_upd, size_upd, *]
        · by_cases hji : j = inner
          · subst hji; simp [rd_upd, size_upd, *]
          · by_cases hjp : j = p
            · subst hjp; simp [rd_upd, size_upd, *]
            · simp [rd_upd, size_upd, *]

theorem size_rotR (ns : Array TreeNode) (x : UInt32) : (rotR ns x).size = ns.size := by
  simp [rotR, size_upd]

theorem rotRAt_other (ns : Array TreeNode) {x y inner p j : UInt32}
    (h1 : j ≠ x) (h2 : j ≠ y) (h3 : j ≠ inner) (h4 : j ≠ p) : rotRAt ns x y inner p j = rd ns j := by
  simp [rotRAt, h1, h2, h3, h4]

theorem rotRAt_key (ns : Array TreeNode) (x y inner p j : UInt32) :
    (rotRAt ns x y inner p j).key = (rd ns j).key := by
  by_cases h1 : j = x
  · subst h1; simp [rotRAt]
  · by_cases h2 : j = y
    · subst h2; simp [rotRAt, h1]
    · simp [rotRAt, h1, h2]

theorem rotRAt_weight (ns : Array TreeNode) (x y inner p j : UInt32) :
    (rotRAt ns x y inner p j).weight = (rd ns j).weight := by
  by_cases h1 : j = x
  · subst h1; simp [rotRAt]
  · by_cases h2 : j = y
    · subst h2; simp [rotRAt, h1]
    · simp [rotRAt, h1, h2]

theorem rotRAt_meta (ns : Array TreeNode) (x y inner p j : UInt32) :
    (rotRAt ns x y inner p j).meta_ = (rd ns j).meta_ := by
  by_cases h1 : j = x
  · subst h1; simp [rotRAt]
  · by_cases h2 : j = y
    · subst h2; simp [rotRAt, h1]
    · simp [rotRAt, h1, h2]

theorem rotRAt_count (ns : Array TreeNode) {x y inner p j : UInt32} (h1 : j ≠ x) (h2 : j ≠ y) :
    (rotRAt ns x y inner p j).count = (rd ns j).count := by
  simp [rotRAt, h1, h2]

/-- A right rotation at `x`, anywhere in a well-formed tree: the mirror
image of `rotL_tree`. -/
theorem rotR_tree {ns : Array TreeNode} {h : UInt32} {c : List Frame} {a b g : T} {x y : UInt32}
    (ht : Tree ns h (plug c (.node (.node a y b) x g))) :
    Tree (rotR ns x) h (plug c (.node a y (.node b x g))) ∧
    (∀ j, rd (rotR ns x) j = rotRAt ns x y (rd ns y).right (rd ns x).parent j) ∧
    Kept ns (rotR ns x) h ∧
    (Counted ns (plug c (.node (.node a y b) x g)) → (rd ns h).count = 0 →
      Counted (rotR ns x) (plug c (.node a y (.node b x g)))) := by
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  have hre : (a.inorder ++ y :: b.inorder) ++ x :: g.inorder =
      a.inorder ++ y :: (b.inorder ++ x :: g.inorder) := by simp
  rw [hre] at hn
  obtain ⟨hyx, Dya, Dyb, Dyg, Dyc, Dxa, Dxb, Dxg, Dxc, Da, Dg, Db, _, hnb, _, hnc⟩ :=
    rot_distinct hn
  have hxy : x ≠ y := hyx.symm
  clear hn hre
  obtain ⟨p, xx, hs, hp⟩ := (shape_plug c _ _ _).mp ht.shape
  simp only [Shape] at hs
  obtain ⟨rfl, hxh, hxsz, ep, ⟨hyy, hyh, hysz, _, ha, hb⟩, hg⟩ := hs
  obtain ⟨inner, ei⟩ : ∃ inner, (rd ns y).right = inner := ⟨_, rfl⟩
  rw [ei] at hb
  rw [ep, ei]
  have hsz := size_rotR ns xx
  have hrg := shape_root_mem hg
  have hrb := shape_root_mem hb
  have hma := shape_mem ha
  have hmb := shape_mem hb
  have hmg := shape_mem hg
  have hmc := path_mem hp
  have hpp := path_parent hp
  have hpin : p = h ∨ p ∈ before c ++ after c := by
    rcases hpp with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · exact Or.inl e
    · exact Or.inr e
  have hisz : inner.toNat < ns.size := by
    rcases hrb with e | e
    · rw [e]; exact ht.header
    · exact (hmb _ e).2
  have hpsz : p.toNat < ns.size := by
    rcases hpp with ⟨_, e, _⟩ | ⟨_, _, e, _⟩
    · rw [e]; exact ht.header
    · exact e
  have hix : inner ≠ xx := (ne_of_root hrb hxh Dxb).symm
  have hiy : inner ≠ y := (ne_of_root hrb hyh Dyb).symm
  have hpx : p ≠ xx := (ne_of_root hpin hxh Dxc).symm
  have hpy : p ≠ y := (ne_of_root hpin hyh Dyc).symm
  have hax : (rd ns xx).right ≠ xx := (ne_of_root hrg hxh Dxg).symm
  have hay : (rd ns xx).right ≠ y := (ne_of_root hrg hyh Dyg).symm
  have hpt := rotR_at hyy ei ep hxsz hysz hisz hpsz hxy hix hiy hpx hpy hax hay
  have hother : ∀ j, j ≠ xx → j ≠ y → j ≠ inner → j ≠ p → rd (rotR ns xx) j = rd ns j :=
    fun j h1 h2 h3 h4 => by rw [hpt, rotRAt_other ns h1 h2 h3 h4]
  have hw : ∀ j, (rd (rotR ns xx) j).weight = (rd ns j).weight :=
    fun j => by rw [hpt, rotRAt_weight]
  have hx' : rd (rotR ns xx) xx = { rd ns xx with
      left := inner, parent := y,
      count := (rd ns xx).weight + (rd ns inner).count + (rd ns (rd ns xx).right).count } := by
    rw [hpt]; simp [rotRAt]
  have hy' : rd (rotR ns xx) y = { rd ns y with
      parent := p, right := xx, count := (rd ns xx).count } := by
    rw [hpt]; simp [rotRAt, hxy.symm]
  have hsa : ∀ j ∈ a.inorder, rd (rotR ns xx) j = rd ns j := fun j hj =>
    hother j (mem_ne hj Dxa) (mem_ne hj Dya)
      (ne_of_root hrb (hma j hj).1 (Da j hj).1) (ne_of_root hpin (hma j hj).1 (Da j hj).2)
  have hsg : ∀ j ∈ g.inorder, rd (rotR ns xx) j = rd ns j := fun j hj =>
    hother j (mem_ne hj Dxg) (mem_ne hj Dyg)
      (ne_of_root hrb (hmg j hj).1 (Dg j hj).1) (ne_of_root hpin (hmg j hj).1 (Dg j hj).2)
  have hsb : ∀ j ∈ b.inorder, j ≠ inner → rd (rotR ns xx) j = rd ns j := fun j hj hji =>
    hother j (mem_ne hj Dxb) (mem_ne hj Dyb) hji
      (ne_of_root hpin (hmb j hj).1 (Db j hj))
  have hsc : ∀ j ∈ before c ++ after c, j ≠ p → rd (rotR ns xx) j = rd ns j := fun j hj hjp =>
    hother j (mem_ne hj Dxc) (mem_ne hj Dyc)
      (ne_of_root hrb (hmc j hj).1 (fun hjb => Db j hjb hj)) hjp
  have hrootb : inner ≠ h → (rd (rotR ns xx) inner).left = (rd ns inner).left ∧
      (rd (rotR ns xx) inner).right = (rd ns inner).right ∧
      (rd (rotR ns xx) inner).parent = xx := by
    intro hih
    have hib : inner ∈ b.inorder := by
      rcases hrb with e | e
      · exact absurd e hih
      · exact e
    have hip : inner ≠ p := ne_of_root hpin hih (Db _ hib)
    rw [hpt]
    simp [rotRAt, hix, hiy, hip]
  have hsub : Shape (rotR ns xx) h (.node a y (.node b xx g)) p y := by
    refine shape_node.mpr ⟨rfl, hyh, by omega, by rw [hy'], ?_, ?_⟩
    · have e : (rd (rotR ns xx) y).left = (rd ns y).left := by rw [hy']
      rw [e]
      exact shape_congr hsz hsa ha
    · have e : (rd (rotR ns xx) y).right = xx := by rw [hy']
      rw [e]
      refine shape_node.mpr ⟨rfl, hxh, by omega, by rw [hx'], ?_, ?_⟩
      · have e : (rd (rotR ns xx) xx).left = inner := by rw [hx']
        rw [e]
        exact shape_reparent hsz hnb hsb hrootb hb
      · have e : (rd (rotR ns xx) xx).right = (rd ns xx).right := by rw [hx']
        rw [e]
        exact shape_congr hsz hsg hg
  have hrel : Relinked ns (rotR ns xx) y c := by
    cases c with
    | nil => trivial
    | cons f c' =>
      have hph : p ≠ h := by
        rcases hpp with ⟨e, _, _⟩ | ⟨_, e, _, _⟩
        · exact absurd e (by simp)
        · exact e
      have hpc : p ∈ before (f :: c') ++ after (f :: c') := by
        rcases hpin with e | e
        · exact absurd e hph
        · exact e
      have hpi : p ≠ inner := ne_of_root hrb hph (fun hjb => Db p hjb hpc)
      cases f with
      | L j r =>
        simp only [Path] at hp
        obtain ⟨e, _, _, hl, _, _⟩ := hp
        subst e
        simp only [Relinked]
        rw [hpt]
        simp [rotRAt, hpx, hpy, hpi, hl]
      | R l j =>
        simp only [Path] at hp
        obtain ⟨e, _, _, _, hl, _⟩ := hp
        subst e
        have hlx : (rd ns p).left ≠ xx := by
          refine (ne_of_root (shape_root_mem hl) hxh ?_).symm
          intro e2
          exact Dxc (by simp [before, e2])
        simp only [Relinked]
        rw [hpt]
        simp [rotRAt, hpx, hpy, hpi, hlx]
  have hpath := path_relink hsz hnc hsc hrel hp
  have hroot' : (rd (rotR ns xx) h).left = newRoot c y (rd ns h).left := by
    rw [hpt]
    rcases hpp with ⟨e1, e2, e3⟩ | ⟨e1, e2, _, _⟩
    · simp [rotRAt, newRoot, hxh.symm, hyh.symm, e1, e2, ← e3]
    · cases c with
      | nil => exact absurd rfl e1
      | cons f c' => simp [rotRAt, newRoot, hxh.symm, hyh.symm, e2.symm]
  have htree : Tree (rotR ns xx) h (plug c (.node a y (.node b xx g))) := by
    refine ⟨by rw [hsz]; exact ht.size, by rw [hsz]; exact ht.header, ?_, ?_⟩
    · rw [shape_plug]
      exact ⟨p, y, hsub, by rw [hroot']; exact hpath⟩
    · have := ht.nodup
      rw [inorder_plug] at this ⊢
      simpa [T.inorder] using this
  have hfirst : (rd (rotR ns xx) h).right = (rd ns h).right := by
    rw [hpt]
    rcases hpp with ⟨_, e2, e3⟩ | ⟨_, e2, _, _⟩
    · simp [rotRAt, hxh.symm, hyh.symm, e2, ← e3]
    · simp [rotRAt, hxh.symm, hyh.symm, e2.symm]
  have hkept : Kept ns (rotR ns xx) h :=
    ⟨hsz, fun j => by rw [hpt, rotRAt_key], hw, hfirst,
      by rw [hpt, rotRAt_count ns hxh.symm hyh.symm]⟩
  refine ⟨htree, hpt, hkept, ?_⟩
  intro hc h0
  obtain ⟨hcs, hcc⟩ := (counted_plug c _).mp hc
  simp only [Counted, wsum] at hcs
  obtain ⟨hcx, ⟨hcy, hca, hcb⟩, hcg⟩ := hcs
  have hcg' := count_root hg hcg h0
  have hcb' := count_root hb hcb h0
  have hlt := UInt32.toNat_lt (rd ns xx).count
  have hcy' : (rd (rotR ns xx) y).count = (rd ns xx).count := by rw [hy']
  have hcx' : (rd (rotR ns xx) xx).count =
      (rd ns xx).weight + (rd ns inner).count + (rd ns (rd ns xx).right).count := by rw [hx']
  have e1 : ((rd ns xx).weight + (rd ns inner).count).toNat =
      (rd ns xx).weight.toNat + wsum ns b := by
    rw [add_toNat (by omega), hcb']
  have e2 : ((rd ns xx).weight + (rd ns inner).count + (rd ns (rd ns xx).right).count).toNat =
      (rd ns xx).weight.toNat + wsum ns b + wsum ns g := by
    rw [add_toNat (by omega), e1, hcg']
  refine (counted_plug c _).mpr ⟨?_, ?_⟩
  · simp only [Counted, wsum, wsum_congr hw, hw]
    refine ⟨?_, counted_congr hw (fun j hj => by rw [hsa j hj]) hca, ?_,
      counted_congr hw (fun j hj => ?_) hcb, counted_congr hw (fun j hj => by rw [hsg j hj]) hcg⟩
    · rw [hcy']; omega
    · rw [hcx', e2]; omega
    · rw [hpt, rotRAt_count ns (mem_ne hj Dxb) (mem_ne hj Dyb)]
  · have e3 : wsum (rotR ns xx) (.node a y (.node b xx g)) = wsum ns (.node (.node a y b) xx g) := by
      simp only [wsum, wsum_congr hw, hw]; omega
    rw [e3]
    exact countedCtx_congr hw (fun j hj => by
      rw [hpt, rotRAt_count ns (mem_ne hj Dxc) (mem_ne hj Dyc)]) hcc

/-- **`tree_rotate_right` at a hook `x` of a well-formed tree whose left
child is an element**: the mirror image of `tree_rotate_left_spec`. -/
theorem tree_rotate_right_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {x : UInt32} (hx : x ∈ t.inorder) (hl : (rd ns x).left ≠ h) (fuel : Nat) :
    ∃ ns' t', tree_rotate_right ns x fuel = some ((), ns') ∧ Tree ns' h t' ∧
      t'.inorder = t.inorder ∧ Kept ns ns' h ∧
      (∀ j, (rd ns' j).meta_ = (rd ns j).meta_) ∧
      (∀ j, rd ns' j =
        rotRAt ns x (rd ns x).left (rd ns (rd ns x).left).right (rd ns x).parent j) ∧
      (Counted ns t → (rd ns h).count = 0 → Counted ns' t') := by
  obtain ⟨c, l, g, e⟩ := exists_plug t x hx
  subst e
  obtain ⟨p, xx, hs, _⟩ := (shape_plug c _ _ _).mp ht.shape
  simp only [Shape] at hs
  obtain ⟨_, _, _, _, hls, _⟩ := hs
  cases l with
  | nil => exact absurd hls hl
  | node a y b =>
    simp only [Shape] at hls
    obtain ⟨hy, _⟩ := hls
    obtain ⟨h1, h2, h3, h4⟩ := rotR_tree ht
    rw [hy]
    refine ⟨rotR ns x, _, tree_rotate_right_eq ns x fuel, h1, ?_, h3, ?_, h2, h4⟩
    · simp [inorder_plug, T.inorder]
    · intro j
      rw [h2, rotRAt_meta]


/-! ## Linking a leaf: the hook array -/

/-- The hook array after `tree_attach`, store by store. -/
def attachA (ns : Array TreeNode) (h p : UInt32) (gl lm : Bool) (i m : UInt32) : Array TreeNode :=
  let n1 := upd ns i (fun n => { n with parent := p })
  let n2 := upd n1 i (fun n => { n with left := h })
  let n3 := upd n2 i (fun n => { n with right := h })
  let n4 := upd n3 i (fun n => { n with meta_ := m })
  let n5 := upd n4 i (fun n => { n with count := n.weight })
  let n6 := if gl then upd n5 p (fun n => { n with left := i })
    else upd n5 p (fun n => { n with right := i })
  let n7 := if lm then upd n6 h (fun n => { n with right := i }) else n6
  upd n7 h (fun n => { n with key := n.key + 1 })

theorem tree_attach_eq (ns : Array TreeNode) (h p : UInt32) (gl lm : Bool) (i m : UInt32)
    (fuel : Nat) : tree_attach ns h p gl lm i m fuel = some ((), attachA ns h p gl lm i m) := by
  unfold tree_attach attachA upd
  simp only [getD_rd]
  cases gl <;> cases lm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem size_attachA (ns : Array TreeNode) (h p : UInt32) (gl lm : Bool) (i m : UInt32) :
    (attachA ns h p gl lm i m).size = ns.size := by
  cases gl <;> cases lm <;> simp [attachA, size_upd]

/-- Hook `j` after `tree_attach` of the unlinked hook `i` below `p`. -/
def attachAt (ns : Array TreeNode) (h p : UInt32) (gl lm : Bool) (i m j : UInt32) : TreeNode :=
  if j = i then
    { rd ns i with parent := p, left := h, right := h, meta_ := m, count := (rd ns i).weight }
  else
    { rd ns j with
      left := if j = p ∧ gl = true then i else (rd ns j).left,
      right := if (j = p ∧ gl = false) ∨ (j = h ∧ lm = true) then i else (rd ns j).right,
      key := if j = h then (rd ns j).key + 1 else (rd ns j).key }

theorem attach_at {ns : Array TreeNode} {h p i : UInt32} (gl lm : Bool) (m : UInt32)
    (hi : i.toNat < ns.size) (hp : p.toNat < ns.size) (hh : h.toNat < ns.size)
    (hip : i ≠ p) (hih : i ≠ h) (j : UInt32) :
    rd (attachA ns h p gl lm i m) j = attachAt ns h p gl lm i m j := by
  have hpi := hip.symm
  have hhi := hih.symm
  unfold attachA attachAt
  by_cases hph : p = h
  · subst hph
    cases gl <;> cases lm
    all_goals
      by_cases hji : j = i
      · subst hji; simp [rd_upd, size_upd, *]
      · by_cases hjp : j = p
        · subst hjp; simp [rd_upd, size_upd, *]
        · simp [rd_upd, size_upd, *]
  · have hhp : ¬ h = p := fun e => hph e.symm
    cases gl <;> cases lm
    all_goals
      by_cases hji : j = i
      · subst hji; simp [rd_upd, size_upd, *]
      · by_cases hjp : j = p
        · subst hjp; simp [rd_upd, size_upd, *]
        · by_cases hjh : j = h
          · subst hjh; simp [rd_upd, size_upd, *]
          · simp [rd_upd, size_upd, *]

/-! ## `tree_count_path`: the walk to the root -/

/-- The index of the hook a frame stands for. -/
def Frame.idx : Frame → UInt32
  | .L j _ => j
  | .R _ j => j

/-- The hooks on the path from a hole up to the root, innermost first. -/
def spine (c : List Frame) : List UInt32 := c.map Frame.idx

/-- Add `d` (wrapping) to a hook's count. -/
def bump (d : UInt32) (n : TreeNode) : TreeNode := { n with count := n.count + d }

theorem path_cons {ns : Array TreeNode} {h : UInt32} {f : Frame} {c : List Frame}
    {p x p0 x0 : UInt32} (hp : Path ns h (f :: c) p x p0 x0) :
    p = f.idx ∧ p ≠ h ∧ p.toNat < ns.size ∧ Path ns h c (rd ns p).parent p p0 x0 := by
  cases f with
  | L j r =>
    simp only [Path] at hp
    obtain ⟨rfl, h2, h3, _, _, h6⟩ := hp
    exact ⟨rfl, h2, h3, h6⟩
  | R l j =>
    simp only [Path] at hp
    obtain ⟨rfl, h2, h3, _, _, h6⟩ := hp
    exact ⟨rfl, h2, h3, h6⟩

theorem spine_sub : ∀ (c : List Frame), ∀ k ∈ spine c, k ∈ before c ++ after c := by
  intro c
  induction c with
  | nil => intro k hk; simp [spine] at hk
  | cons f c ih =>
    intro k hk
    simp only [spine, List.map_cons, List.mem_cons] at hk
    rcases hk with rfl | hk
    · cases f <;> simp [Frame.idx, before, after]
    · have := ih k hk
      rw [List.mem_append] at this
      cases f <;> rcases this with e | e <;> simp [before, after, e]

/-- The hooks of the outer context are not the innermost frame's hook,
and are themselves distinct. -/
theorem ctx_cons_nodup {f : Frame} {c : List Frame}
    (hn : (before (f :: c) ++ after (f :: c)).Nodup) :
    f.idx ∉ before c ++ after c ∧ (before c ++ after c).Nodup := by
  cases f with
  | L j r =>
    simp only [before, after, Frame.idx] at hn ⊢
    constructor <;> grind
  | R l j =>
    simp only [before, after, Frame.idx] at hn ⊢
    constructor <;> grind

/-- `tree_count_path` from the parent of a hole adds `d` to the count of
every hook on the path to the root and changes nothing else. Fuel: more
than the depth of the hole. -/
theorem count_path_loop (h d : UInt32) : ∀ (c : List Frame) (ns : Array TreeNode)
    (p x x0 : UInt32) (fuel : Nat),
    Path ns h c p x h x0 → (before c ++ after c).Nodup → c.length < fuel →
    ∃ ns', tree_count_path.loop1 ns h d p fuel = some (ns', h) ∧ ns'.size = ns.size ∧
      ∀ k, rd ns' k = if k ∈ spine c then bump d (rd ns k) else rd ns k := by
  intro c
  induction c with
  | nil =>
    intro ns p x x0 fuel hp _ hf
    simp only [Path] at hp
    obtain ⟨rfl, _⟩ := hp
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      exact ⟨ns, by simp [tree_count_path.loop1], rfl, by simp [spine]⟩
  | cons f c ih =>
    intro ns p x x0 fuel hp hn hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hf
      obtain ⟨hpf, hph, hpsz, hp'⟩ := path_cons hp
      obtain ⟨hnp, hn'⟩ := ctx_cons_nodup hn
      rw [← hpf] at hnp
      have hsz1 : (upd ns p (bump d)).size = ns.size := size_upd _ _ _
      have hpar : (rd (upd ns p (bump d)) p).parent = (rd ns p).parent := by
        rw [rd_upd _ _ _ _ hpsz]; simp [bump]
      have hp1 : Path (upd ns p (bump d)) h c (rd ns p).parent p h x0 := by
        refine path_congr hsz1 (fun k hk => ?_) hp'
        rw [rd_upd _ _ _ _ hpsz, if_neg (mem_ne hk hnp)]
      obtain ⟨ns', e, hsz', hpt⟩ := ih (upd ns p (bump d)) _ p x0 fuel hp1 hn' hf
      refine ⟨ns', ?_, hsz'.trans hsz1, ?_⟩
      · unfold tree_count_path.loop1
        have hne : (p != h) = true := by simpa using hph
        simp only [hne, ↓reduceIte, getD_rd]
        have e1 : ns.setIfInBounds p.toNat
            { rd ns p with count := (rd ns p).count + d } = upd ns p (bump d) := rfl
        rw [e1, hpar]
        exact e
      · intro k
        rw [hpt k, rd_upd _ _ _ _ hpsz]
        have hps : p ∉ spine c := fun hm => hnp (spine_sub c p hm)
        by_cases hkp : k = p
        · subst hkp
          have hks : k ∈ spine (f :: c) := by simp [spine, ← hpf]
          rw [if_neg hps, if_pos hks, if_pos rfl]
        · have hiff : k ∈ spine (f :: c) ↔ k ∈ spine c := by simp [spine, ← hpf, hkp]
          rw [if_neg hkp]
          by_cases hks : k ∈ spine c
          · rw [if_pos hks, if_pos (hiff.mpr hks)]
          · rw [if_neg hks, if_neg (fun e => hks (hiff.mp e))]


/-! ## Frames for stores that keep the links -/

/-- Hook `j` has the same three links in both arrays. -/
def SameLinks (ns ns' : Array TreeNode) (j : UInt32) : Prop :=
  (rd ns' j).parent = (rd ns j).parent ∧ (rd ns' j).left = (rd ns j).left ∧
    (rd ns' j).right = (rd ns j).right

theorem shape_links {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size) :
    ∀ {s : T} {q r : UInt32}, (∀ j ∈ s.inorder, SameLinks ns ns' j) →
      Shape ns h s q r → Shape ns' h s q r := by
  intro s
  induction s with
  | nil => intro q r _ hs; exact hs
  | node l i rr ihl ihr =>
    intro q r hsame hs
    simp only [Shape] at hs ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
    obtain ⟨e1, e2, e3⟩ := hsame i (by simp [T.inorder])
    rw [e1, e2, e3]
    exact ⟨h1, h2, by omega, h4, ihl (fun j hj => hsame j (by simp [T.inorder, hj])) h5,
      ihr (fun j hj => hsame j (by simp [T.inorder, hj])) h6⟩

theorem path_links {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size) :
    ∀ {c : List Frame} {p x p0 x0 : UInt32}, (∀ j ∈ before c ++ after c, SameLinks ns ns' j) →
      Path ns h c p x p0 x0 → Path ns' h c p x p0 x0 := by
  intro c
  induction c with
  | nil => intro p x p0 x0 _ hp; exact hp
  | cons f c ih =>
    intro p x p0 x0 hsame hp
    cases f with
    | L j r =>
      simp only [Path] at hp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
      obtain ⟨e1, e2, e3⟩ := hsame j (by simp [before, after])
      rw [e1, e2, e3]
      exact ⟨h1, h2, by omega, h4,
        shape_links hsz (fun k hk => hsame k (by simp [before, after, hk])) h5,
        ih (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [before, after, hk])) h6⟩
    | R l j =>
      simp only [Path] at hp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
      obtain ⟨e1, e2, e3⟩ := hsame j (by simp [before, after])
      rw [e1, e2, e3]
      exact ⟨h1, h2, by omega, h4,
        shape_links hsz (fun k hk => hsame k (by simp [before, after, hk])) h5,
        ih (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [before, after, hk])) h6⟩

/-- `path_relink` for stores that keep the links of the other hooks. -/
theorem path_relink_links {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size)
    {c : List Frame} {p x y p0 x0 : UInt32} (hn : (before c ++ after c).Nodup)
    (hsame : ∀ j ∈ before c ++ after c, j ≠ p → SameLinks ns ns' j)
    (hrel : Relinked ns ns' y c) (hp : Path ns h c p x p0 x0) :
    Path ns' h c p y p0 (newRoot c y x0) := by
  cases c with
  | nil =>
    simp only [Path, newRoot] at hp ⊢
    exact ⟨hp.1, trivial⟩
  | cons f c =>
    cases f with
    | L j r =>
      simp only [Path, newRoot] at hp ⊢
      simp only [Relinked] at hrel
      obtain ⟨rfl, h2, h3, _, h5, h6⟩ := hp
      obtain ⟨e1, e2, e3⟩ := hrel
      simp only [before, after] at hn hsame
      rw [e2, e3]
      exact ⟨rfl, h2, by omega, e1,
        shape_links hsz (fun k hk => hsame k (by simp [hk]) (by grind)) h5,
        path_links hsz (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [hk]) (by grind)) h6⟩
    | R l j =>
      simp only [Path, newRoot] at hp ⊢
      simp only [Relinked] at hrel
      obtain ⟨rfl, h2, h3, _, h5, h6⟩ := hp
      obtain ⟨e1, e2, e3⟩ := hrel
      simp only [before, after] at hn hsame
      rw [e2, e3]
      exact ⟨rfl, h2, by omega, e1,
        shape_links hsz (fun k hk => hsame k (by simp [hk]) (by grind)) h5,
        path_links hsz (fun k hk => hsame k (by
          rw [List.mem_append] at hk
          rcases hk with hk | hk <;> simp [hk]) (by grind)) h6⟩

theorem wsum_congr_on {ns ns' : Array TreeNode} : ∀ {s : T},
    (∀ j ∈ s.inorder, (rd ns' j).weight = (rd ns j).weight) → wsum ns' s = wsum ns s := by
  intro s
  induction s with
  | nil => intro _; rfl
  | node l i r ihl ihr =>
    intro hw
    simp only [wsum]
    rw [ihl (fun j hj => hw j (by simp [T.inorder, hj])),
      ihr (fun j hj => hw j (by simp [T.inorder, hj])), hw i (by simp [T.inorder])]

theorem counted_congr_on {ns ns' : Array TreeNode} : ∀ {s : T},
    (∀ j ∈ s.inorder, (rd ns' j).weight = (rd ns j).weight) →
    (∀ j ∈ s.inorder, (rd ns' j).count = (rd ns j).count) →
      Counted ns s → Counted ns' s := by
  intro s
  induction s with
  | nil => intro _ _ hc; exact hc
  | node l i r ihl ihr =>
    intro hw hcount hc
    simp only [Counted] at hc ⊢
    rw [wsum_congr_on hw, hcount i (by simp [T.inorder])]
    exact ⟨hc.1,
      ihl (fun j hj => hw j (by simp [T.inorder, hj]))
        (fun j hj => hcount j (by simp [T.inorder, hj])) hc.2.1,
      ihr (fun j hj => hw j (by simp [T.inorder, hj]))
        (fun j hj => hcount j (by simp [T.inorder, hj])) hc.2.2⟩

/-! ## Counts along a path -/

/-- Adding `d` (wrapping) to a count that stands for `n` plus the rest
makes it stand for `n'` plus the rest, whenever that fits in 32 bits. -/
def Shift (d : UInt32) (n n' : Nat) : Prop :=
  ∀ (v : UInt32) (m : Nat), v.toNat = n + m → n' + m < 4294967296 → (v + d).toNat = n' + m

theorem Shift.add {d : UInt32} {n n' : Nat} (hs : Shift d n n') (k : Nat) :
    Shift d (n + k) (n' + k) := by
  intro v m hv hb
  have := hs v (k + m) (by omega) (by omega)
  omega

/-- Adding a weight shifts by that weight. -/
theorem shift_add (w : UInt32) (n : Nat) : Shift w n (n + w.toNat) := by
  intro v m hv hb
  rw [add_toNat (by omega)]
  omega

/-- Replacing a weight `old` by `w` shifts by their wrapping difference. -/
theorem shift_sub (w old : UInt32) (n : Nat) (hle : old.toNat ≤ n) :
    Shift (w - old) n (n - old.toNat + w.toNat) := by
  intro v m hv hb
  have h1 := UInt32.toNat_lt v
  have h2 := UInt32.toNat_lt w
  have h3 := UInt32.toNat_lt old
  rw [UInt32.toNat_add, UInt32.toNat_sub]
  omega

theorem ctx_mono {f : Frame} {c : List Frame} {k : UInt32} (hk : k ∈ before c ++ after c) :
    k ∈ before (f :: c) ++ after (f :: c) := by
  rw [List.mem_append] at hk
  cases f <;> rcases hk with e | e <;> simp [before, after, e]

/-- A hook of a sibling subtree is not on the path. -/
theorem sib_not_spine {f : Frame} {c : List Frame} {k : UInt32} (hkf : k ≠ f.idx)
    (hkc : k ∉ before c ++ after c) : k ∉ spine (f :: c) := by
  intro hm
  simp only [spine, List.map_cons, List.mem_cons] at hm
  rcases hm with e | hm
  · exact hkf e
  · exact hkc (spine_sub c k hm)

/-- The count invariant of a context when the hole's weight changes from
`n` to `n'`, every count on the path is shifted accordingly, and nothing
else of the context changes its count or weight. -/
theorem countedCtx_shift {ns ns' : Array TreeNode} {d : UInt32} :
    ∀ (c : List Frame) (n n' : Nat), (before c ++ after c).Nodup →
    (∀ j ∈ before c ++ after c, (rd ns' j).weight = (rd ns j).weight) →
    (∀ j ∈ spine c, (rd ns' j).count = (rd ns j).count + d) →
    (∀ j ∈ before c ++ after c, j ∉ spine c → (rd ns' j).count = (rd ns j).count) →
    Shift d n n' → n' + wl ns (before c) + wl ns (after c) < 4294967296 →
    CountedCtx ns c n → CountedCtx ns' c n' := by
  intro c
  induction c with
  | nil => intro n n' _ _ _ _ _ _ hc; exact hc
  | cons f c ih =>
    intro n n' hn hw hsp hsib hsh hb hc
    obtain ⟨hnf, hn'⟩ := ctx_cons_nodup hn
    have hwc : ∀ j ∈ before c ++ after c, (rd ns' j).weight = (rd ns j).weight :=
      fun j hj => hw j (ctx_mono hj)
    have hspc : ∀ j ∈ spine c, (rd ns' j).count = (rd ns j).count + d :=
      fun j hj => hsp j (by simp [spine] at hj ⊢; exact Or.inr hj)
    have hsibc : ∀ j ∈ before c ++ after c, j ∉ spine c → (rd ns' j).count = (rd ns j).count :=
      fun j hj hjs => hsib j (ctx_mono hj) (by
        intro hm
        simp only [spine, List.map_cons, List.mem_cons] at hm
        rcases hm with e | hm
        · exact hnf (e ▸ hj)
        · exact hjs hm)
    cases f with
    | L j r =>
      simp only [CountedCtx] at hc ⊢
      obtain ⟨hcj, hcr, hcc⟩ := hc
      have hjm : j ∈ before (Frame.L j r :: c) ++ after (Frame.L j r :: c) := by
        simp [before, after]
      have hrm : ∀ k ∈ r.inorder, k ∈ before (Frame.L j r :: c) ++ after (Frame.L j r :: c) :=
        fun k hk => by simp [before, after, hk]
      have hrs : ∀ k ∈ r.inorder, k ∉ spine (Frame.L j r :: c) := fun k hk =>
        sib_not_spine
          (by simp only [before, after, Frame.idx] at hn ⊢; grind)
          (by simp only [before, after] at hn; grind)
      have hwr : wsum ns' r = wsum ns r := wsum_congr_on (fun k hk => hw k (hrm k hk))
      simp only [before, after, wl_cons, wl_append, ← wsum_eq_wl] at hb
      rw [hw j hjm, hwr, hsp j (by simp [spine, Frame.idx])]
      refine ⟨?_,
        counted_congr_on (fun k hk => hw k (hrm k hk)) (fun k hk => hsib k (hrm k hk) (hrs k hk)) hcr,
        ih _ _ hn' hwc hspc hsibc ?_ (by omega) hcc⟩
      · have := hsh _ ((rd ns j).weight.toNat + wsum ns r) (by rw [hcj]; omega) (by omega)
        omega
      · have := hsh.add ((rd ns j).weight.toNat + wsum ns r)
        intro v m hv hb2
        have := this v m (by omega) (by omega)
        omega
    | R l j =>
      simp only [CountedCtx] at hc ⊢
      obtain ⟨hcj, hcl, hcc⟩ := hc
      have hjm : j ∈ before (Frame.R l j :: c) ++ after (Frame.R l j :: c) := by
        simp [before, after]
      have hlm : ∀ k ∈ l.inorder, k ∈ before (Frame.R l j :: c) ++ after (Frame.R l j :: c) :=
        fun k hk => by simp [before, after, hk]
      have hls : ∀ k ∈ l.inorder, k ∉ spine (Frame.R l j :: c) := fun k hk =>
        sib_not_spine
          (by simp only [before, after, Frame.idx] at hn ⊢; grind)
          (by simp only [before, after] at hn; grind)
      have hwl : wsum ns' l = wsum ns l := wsum_congr_on (fun k hk => hw k (hlm k hk))
      simp only [before, after, wl_cons, wl_append, wl_nil, ← wsum_eq_wl] at hb
      rw [hw j hjm, hwl, hsp j (by simp [spine, Frame.idx])]
      refine ⟨?_,
        counted_congr_on (fun k hk => hw k (hlm k hk)) (fun k hk => hsib k (hlm k hk) (hls k hk)) hcl,
        ih _ _ hn' hwc hspc hsibc ?_ (by omega) hcc⟩
      · have := hsh _ (wsum ns l + (rd ns j).weight.toNat) (by rw [hcj]; omega) (by omega)
        omega
      · have := hsh.add (wsum ns l + (rd ns j).weight.toNat)
        intro v m hv hb2
        have := this v m (by omega) (by omega)
        omega


/-! ## Linking a leaf: the tree -/

/-- `Hole h c p gl`: the hole of `c` is the child of `p` on the side `gl`
(`true` for left); the hole of the empty context is the root, which the
header names through its left link. -/
def Hole (h : UInt32) : List Frame → UInt32 → Bool → Prop
  | [], p, gl => p = h ∧ gl = true
  | .L j _ :: _, p, gl => p = j ∧ gl = true
  | .R _ j :: _, p, gl => p = j ∧ gl = false

/-- Hook `j` after `tree_attach` of `i`, with `d` added to the count of the
hooks in `S`. -/
def linkAtS (ns : Array TreeNode) (h : UInt32) (S : List UInt32) (d p : UInt32) (gl lm : Bool)
    (i m j : UInt32) : TreeNode :=
  if j ∈ S then bump d (attachAt ns h p gl lm i m j) else attachAt ns h p gl lm i m j

/-- Hook `j` after the unlinked hook `i` is linked at the hole of `c` and
its weight is added along the path to the root: `tree_attach` and the
count update, in either order. -/
def linkAt (ns : Array TreeNode) (h : UInt32) (c : List Frame) (p : UInt32) (gl lm : Bool)
    (i m j : UInt32) : TreeNode :=
  linkAtS ns h (spine c) (rd ns i).weight p gl lm i m j

/-- What linking hook `i` leaves alone: the size of the array, the key of
every element, every weight, the header's zero count, and the color of
every hook but `i`. The header's key, the cached size, is one more. -/
structure LinkKept (ns ns' : Array TreeNode) (h i : UInt32) : Prop where
  size : ns'.size = ns.size
  key : ∀ j, j ≠ h → (rd ns' j).key = (rd ns j).key
  weight : ∀ j, (rd ns' j).weight = (rd ns j).weight
  hcount : (rd ns' h).count = (rd ns h).count
  color : ∀ j, j ≠ i → (rd ns' j).meta_ = (rd ns j).meta_
  hkey : (rd ns' h).key = (rd ns h).key + 1

/-- Linking the unlinked hook `i` at a hole of a well-formed tree: the
result is well-formed with `i` as a leaf at that hole; the cached leftmost
element is kept, and so is the count invariant when the counts on the path
were raised by the weight of `i`. -/
theorem link_tree {ns ns' : Array TreeNode} {h : UInt32} {c : List Frame} {p i m d : UInt32}
    {gl lm : Bool} {S : List UInt32} (ht : Tree ns h (plug c .nil)) (hole : Hole h c p gl)
    (hlm : lm = true ↔ before c = [])
    (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ (plug c .nil).inorder)
    (hiS : i ∉ S) (hhS : h ∉ S)
    (hsz : ns'.size = ns.size) (hpt : ∀ j, rd ns' j = linkAtS ns h S d p gl lm i m j) :
    Tree ns' h (plug c (.node .nil i .nil)) ∧ LinkKept ns ns' h i ∧ (rd ns' i).meta_ = m ∧
    (∀ j, j ∉ S → j ≠ i → j ≠ p → j ≠ h → rd ns' j = rd ns j) ∧
    (FirstCached ns h (plug c .nil) → FirstCached ns' h (plug c (.node .nil i .nil))) ∧
    (S = spine c → d = (rd ns i).weight → Counted ns (plug c .nil) → (rd ns h).count = 0 →
      wsum ns (plug c .nil) + (rd ns i).weight.toNat < 4294967296 →
      Counted ns' (plug c (.node .nil i .nil))) := by
  have hin : (plug c .nil).inorder = before c ++ after c := by simp [inorder_plug, T.inorder]
  have hin' : (plug c (.node .nil i .nil)).inorder = before c ++ i :: after c := by
    simp [inorder_plug, T.inorder]
  have hn := ht.nodup
  rw [hin] at hn hit
  obtain ⟨p', x', hs, hp⟩ := (shape_plug c _ _ _).mp ht.shape
  simp only [Shape] at hs
  rw [hs] at hp
  have hmc := path_mem hp
  have hpe : p' = p := by
    cases c with
    | nil =>
      simp only [Path] at hp
      simp only [Hole] at hole
      rw [hp.1, hole.1]
    | cons f c' =>
      cases f with
      | L j r =>
        simp only [Path] at hp
        simp only [Hole] at hole
        rw [hp.1, hole.1]
      | R l j =>
        simp only [Path] at hp
        simp only [Hole] at hole
        rw [hp.1, hole.1]
  rw [hpe] at hp
  have hpp := path_parent hp
  have hpin : p = h ∨ p ∈ before c ++ after c := by
    rcases hpp with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · exact Or.inl e
    · exact Or.inr e
  have hip : i ≠ p := ne_of_root hpin hih hit
  have hi' : rd ns' i = { rd ns i with
      parent := p, left := h, right := h, meta_ := m, count := (rd ns i).weight } := by
    rw [hpt]; simp [linkAtS, hiS, attachAt]
  have hlinks : ∀ j, j ≠ i → j ≠ p → j ≠ h → SameLinks ns ns' j := by
    intro j h1 h2 h3
    rw [SameLinks, hpt]
    by_cases hs : j ∈ S <;> simp [linkAtS, hs, attachAt, bump, h1, h2, h3]
  have hsc : ∀ j ∈ before c ++ after c, j ≠ p → SameLinks ns ns' j :=
    fun j hj hjp => hlinks j (mem_ne hj hit) hjp (hmc j hj).1
  have hrel : Relinked ns ns' i c := by
    cases c with
    | nil => trivial
    | cons f c' =>
      have hph : p ≠ h := by
        rcases hpp with ⟨e, _, _⟩ | ⟨_, e, _, _⟩
        · exact absurd e (by simp)
        · exact e
      cases f with
      | L j r =>
        simp only [Hole] at hole
        obtain ⟨e1, e2⟩ := hole
        subst e1 e2
        simp only [Relinked]
        rw [hpt]
        by_cases hs : p ∈ S <;> simp [linkAtS, hs, attachAt, bump, hip.symm, hph]
      | R l j =>
        simp only [Hole] at hole
        obtain ⟨e1, e2⟩ := hole
        subst e1 e2
        simp only [Relinked]
        rw [hpt]
        by_cases hs : p ∈ S <;> simp [linkAtS, hs, attachAt, bump, hip.symm, hph]
  have hpath := path_relink_links hsz hn hsc hrel hp
  have hroot' : (rd ns' h).left = newRoot c i (rd ns h).left := by
    rw [hpt]
    cases c with
    | nil =>
      simp only [Hole] at hole
      simp [linkAtS, hhS, attachAt, newRoot, hih.symm, hole.1, hole.2]
    | cons f c' =>
      have hph : p ≠ h := by
        rcases hpp with ⟨e, _, _⟩ | ⟨_, e, _, _⟩
        · exact absurd e (by simp)
        · exact e
      simp [linkAtS, hhS, attachAt, newRoot, hih.symm, hph.symm]
  have htree : Tree ns' h (plug c (.node .nil i .nil)) := by
    refine ⟨by rw [hsz]; exact ht.size, by rw [hsz]; exact ht.header, ?_, ?_⟩
    · rw [shape_plug]
      refine ⟨p, i, shape_node.mpr ⟨rfl, hih, by omega, by rw [hi'], ?_, ?_⟩,
        by rw [hroot']; exact hpath⟩
      · have e : (rd ns' i).left = h := by rw [hi']
        rw [e]; simp only [Shape]
      · have e : (rd ns' i).right = h := by rw [hi']
        rw [e]; simp only [Shape]
    · rw [hin']
      grind
  have hw : ∀ j, (rd ns' j).weight = (rd ns j).weight := by
    intro j
    rw [hpt]
    by_cases hji : j = i
    · rw [hji]; simp [linkAtS, hiS, attachAt]
    · by_cases hs : j ∈ S <;> simp [linkAtS, hs, attachAt, bump, hji]
  have hkept : LinkKept ns ns' h i := by
    refine ⟨hsz, ?_, hw, ?_, ?_, ?_⟩
    · intro j hjh
      rw [hpt]
      by_cases hji : j = i
      · rw [hji]; simp [linkAtS, hiS, attachAt]
      · by_cases hs : j ∈ S <;> simp [linkAtS, hs, attachAt, bump, hji, hjh]
    · rw [hpt]
      simp [linkAtS, hhS, attachAt, hih.symm]
    · intro j hji
      rw [hpt]
      by_cases hs : j ∈ S <;> simp [linkAtS, hs, attachAt, bump, hji]
    · rw [hpt]
      simp [linkAtS, hhS, attachAt, hih.symm]
  refine ⟨htree, hkept, by rw [hi'], ?_, ?_, ?_⟩
  · intro j h1 h2 h3 h4
    rw [hpt]
    simp [linkAtS, h1, attachAt, h2, h3, h4]
  · intro hf
    unfold FirstCached at hf ⊢
    rw [hin] at hf
    rw [hin', hpt]
    have hattach : linkAtS ns h S d p gl lm i m h = attachAt ns h p gl lm i m h := by
      simp [linkAtS, hhS]
    rw [hattach]
    cases hl : lm with
    | true =>
      have hb := hlm.mp hl
      simp [attachAt, hih.symm, hb]
    | false =>
      have hb : before c ≠ [] := by
        intro e
        have := hlm.mpr e
        rw [hl] at this
        exact absurd this (by simp)
      have hph : p ≠ h := by
        rcases hpp with ⟨e, _, _⟩ | ⟨_, e, _, _⟩
        · rw [e] at hb
          exact absurd rfl hb
        · exact e
      obtain ⟨a, bs, e⟩ := List.exists_cons_of_ne_nil hb
      rw [e] at hf ⊢
      simp [attachAt, hih.symm, hph.symm, hf]
  · intro hS hd hc h0 hbound
    subst hS hd
    obtain ⟨_, hcc⟩ := (counted_plug c _).mp hc
    simp only [wsum] at hcc
    refine (counted_plug c _).mpr ⟨?_, ?_⟩
    · simp only [Counted, wsum, hw]
      rw [hi']
      simp
    · have hwi : wsum ns' (.node .nil i .nil) = 0 + (rd ns i).weight.toNat := by
        simp [wsum, hw]
      rw [hwi]
      refine countedCtx_shift c 0 _ hn (fun j _ => hw j) ?_ ?_ (shift_add _ 0) ?_ hcc
      · intro j hj
        have hji : j ≠ i := fun e => hiS (by rw [← e]; exact hj)
        rw [hpt]
        simp [linkAtS, hj, attachAt, bump, hji]
      · intro j hj hjs
        rw [hpt]
        simp [linkAtS, hjs, attachAt, mem_ne hj hit]
      · rw [wsum_eq_wl, hin, wl_append] at hbound
        omega

/-- **`tree_attach` followed by `tree_count_path`** — what every
positional link does — at a hole of a well-formed tree: the unlinked hook
`i` becomes a leaf at that hole, and every hook is as `linkAt` says.
Fuel: more than the depth of the hole. -/
theorem attach_hole_spec {ns : Array TreeNode} {h : UInt32} {c : List Frame} {p i : UInt32}
    {gl lm : Bool} (m : UInt32) (ht : Tree ns h (plug c .nil)) (hole : Hole h c p gl)
    (hlm : lm = true ↔ before c = [])
    (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ (plug c .nil).inorder)
    (fuel : Nat) (hfuel : c.length < fuel) :
    ∃ ns', tree_count_path (attachA ns h p gl lm i m) h (rd (attachA ns h p gl lm i m) i).parent
        (rd (attachA ns h p gl lm i m) i).weight fuel = some ((), ns') ∧
      ns'.size = ns.size ∧ ∀ j, rd ns' j = linkAt ns h c p gl lm i m j := by
  have hin : (plug c .nil).inorder = before c ++ after c := by simp [inorder_plug, T.inorder]
  have hn := ht.nodup
  rw [hin] at hn
  have hsz1 := size_attachA ns h p gl lm i m
  obtain ⟨p', x', hs, hp⟩ := (shape_plug c _ _ _).mp ht.shape
  have hpp := path_parent (by simp only [Shape] at hs; rw [hs] at hp; exact hp)
  have hpsz : p'.toNat < ns.size := by
    rcases hpp with ⟨_, e, _⟩ | ⟨_, _, e, _⟩
    · rw [e]; exact ht.header
    · exact e
  have hpe : p' = p := by
    cases c with
    | nil =>
      simp only [Path] at hp
      simp only [Hole] at hole
      rw [hp.1, hole.1]
    | cons f c' =>
      cases f with
      | L j r =>
        simp only [Path] at hp
        simp only [Hole] at hole
        rw [hp.1, hole.1]
      | R l j =>
        simp only [Path] at hp
        simp only [Hole] at hole
        rw [hp.1, hole.1]
  rw [hpe] at hpsz hpp
  have hpin : p = h ∨ p ∈ before c ++ after c := by
    rcases hpp with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · exact Or.inl e
    · exact Or.inr e
  have hip : i ≠ p := ne_of_root hpin hih (by rw [hin] at hit; exact hit)
  have hpt1 : ∀ j, rd (attachA ns h p gl lm i m) j = linkAtS ns h [] 0 p gl lm i m j := by
    intro j
    rw [attach_at gl lm m hi hpsz ht.header hip hih]
    simp [linkAtS]
  obtain ⟨ht1, _, _, _, _, _⟩ :=
    link_tree (d := 0) ht hole hlm hi hih hit (by simp) (by simp) hsz1 hpt1
  obtain ⟨p1, x1, hs1, hp1⟩ := (shape_plug c _ _ _).mp ht1.shape
  simp only [Shape] at hs1
  obtain ⟨hx1, _, _, hpar, _, _⟩ := hs1
  rw [← hpar] at hp1
  obtain ⟨ns', e, hsz', hpt⟩ := count_path_loop h (rd (attachA ns h p gl lm i m) i).weight c
    (attachA ns h p gl lm i m) _ x1 _ fuel hp1 hn hfuel
  refine ⟨ns', by simp [tree_count_path, e], hsz'.trans hsz1, ?_⟩
  intro j
  have hwi : (rd (attachA ns h p gl lm i m) i).weight = (rd ns i).weight := by
    rw [attach_at gl lm m hi hpsz ht.header hip hih]
    simp [attachAt]
  rw [hpt j, hwi, attach_at gl lm m hi hpsz ht.header hip hih]
  simp only [linkAt, linkAtS]


/-! ## Positional links: `tree_attach_after`, `tree_attach_before` -/

/-- Hook `i` was linked into the tree `t`, giving `t'`: it is the one new
element, between `pre` and `post` in order; `kept` and `other` are the
frame, the root is the old root or `i`, the height grows by at most one,
and the cached leftmost element and the count invariant carry over (the
latter when the new total weight fits in 32 bits); `leaf` says `i` is a
leaf at a position that was a missing child, and the rest of the shape is
unchanged. -/
structure Inserted (ns ns' : Array TreeNode) (h : UInt32) (t t' : T) (i m : UInt32)
    (pre post : List UInt32) : Prop where
  tree : Tree ns' h t'
  old : t.inorder = pre ++ post
  new : t'.inorder = pre ++ i :: post
  kept : LinkKept ns ns' h i
  color : (rd ns' i).meta_ = m
  other : ∀ j, j ∉ t.inorder → j ≠ i → j ≠ h → rd ns' j = rd ns j
  root : (rd ns' h).left = (rd ns h).left ∨ (rd ns' h).left = i
  height : t'.height ≤ t.height + 1
  first : FirstCached ns h t → FirstCached ns' h t'
  counted : Counted ns t → (rd ns h).count = 0 →
    wsum ns t + (rd ns i).weight.toNat < 4294967296 → Counted ns' t'
  leaf : ∃ c, t = plug c .nil ∧ t' = plug c (.node .nil i .nil)

theorem height_plug_le : ∀ (c : List Frame) (s s' : T), s'.height ≤ s.height + 1 →
    (plug c s').height ≤ (plug c s).height + 1 := by
  intro c
  induction c with
  | nil => intro s s' hs; exact hs
  | cons f c ih =>
    intro s s' hs
    cases f with
    | L j r => exact ih _ _ (by simp only [T.height]; omega)
    | R l j => exact ih _ _ (by simp only [T.height]; omega)

theorem hole_parent_mem {h : UInt32} {c : List Frame} {p : UInt32} {gl : Bool}
    (hole : Hole h c p gl) : p = h ∨ p ∈ before c ++ after c := by
  cases c with
  | nil => exact Or.inl hole.1
  | cons f c' =>
    right
    cases f with
    | L j r => simp only [Hole] at hole; simp [before, after, hole.1]
    | R l j => simp only [Hole] at hole; simp [before, after, hole.1]

/-- A hook array that is `linkAt` of a well-formed tree at a hole has the
hook inserted there. -/
theorem inserted_of_hole {ns ns' : Array TreeNode} {h : UInt32} {t : T} {c : List Frame}
    {p i m : UInt32} {gl lm : Bool} (ht : Tree ns h t) (e : plug c .nil = t)
    (hole : Hole h c p gl) (hlm : lm = true ↔ before c = [])
    (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (hsz : ns'.size = ns.size) (hpt : ∀ j, rd ns' j = linkAt ns h c p gl lm i m j) :
    Inserted ns ns' h t (plug c (.node .nil i .nil)) i m (before c) (after c) := by
  subst e
  have hin : (plug c .nil).inorder = before c ++ after c := by simp [inorder_plug, T.inorder]
  obtain ⟨hmc⟩ : Nonempty (∀ j ∈ before c ++ after c, j ≠ h ∧ j.toNat < ns.size) := by
    obtain ⟨p', x', hs, hp⟩ := (shape_plug c _ _ _).mp ht.shape
    exact ⟨path_mem hp⟩
  have his : i ∉ spine c := fun hm => hit (by rw [hin]; exact spine_sub c i hm)
  have hhs : h ∉ spine c := fun hm => (hmc h (spine_sub c h hm)).1 rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := link_tree ht hole hlm hi hih hit his hhs hsz hpt
  refine ⟨h1, hin, by simp [inorder_plug, T.inorder], h2, h3, ?_, ?_,
    height_plug_le c _ _ (by simp [T.height]), h5, h6 rfl rfl, ⟨c, rfl, rfl⟩⟩
  · intro j hj hji hjh
    rw [hin] at hj
    exact h4 j (fun hm => hj (spine_sub c j hm)) hji
      (ne_of_root (hole_parent_mem hole) hjh hj) hjh
  · rw [hpt]
    simp only [linkAt, linkAtS, if_neg hhs, attachAt, if_neg hih.symm]
    by_cases hc : h = p ∧ gl = true
    · right; simp [hc]
    · left; simp [hc]

theorem before_append : ∀ (c d : List Frame), before (c ++ d) = before d ++ before c := by
  intro c
  induction c with
  | nil => intro d; simp [before]
  | cons f c ih =>
    intro d
    cases f with
    | L j r => simp [before, ih]
    | R l j => simp [before, ih]

theorem after_append : ∀ (c d : List Frame), after (c ++ d) = after c ++ after d := by
  intro c
  induction c with
  | nil => intro d; simp [after]
  | cons f c ih =>
    intro d
    cases f with
    | L j r => simp [after, ih]
    | R l j => simp [after, ih]

/-- The context of the empty position before every hook of a tree. -/
def leftCtx : T → List Frame
  | .nil => []
  | .node l i r => leftCtx l ++ [.L i r]

/-- The context of the empty position after every hook of a tree. -/
def rightCtx : T → List Frame
  | .nil => []
  | .node l i r => rightCtx r ++ [.R l i]

theorem plug_leftCtx : ∀ (t : T), plug (leftCtx t) .nil = t := by
  intro t
  induction t with
  | nil => rfl
  | node l i r ihl _ => rw [leftCtx, plug_append, ihl]; rfl

theorem plug_rightCtx : ∀ (t : T), plug (rightCtx t) .nil = t := by
  intro t
  induction t with
  | nil => rfl
  | node l i r _ ihr => rw [rightCtx, plug_append, ihr]; rfl

theorem before_leftCtx : ∀ (t : T), before (leftCtx t) = [] := by
  intro t
  induction t with
  | nil => rfl
  | node l i r ihl _ => rw [leftCtx, before_append, ihl]; rfl

theorem after_rightCtx : ∀ (t : T), after (rightCtx t) = [] := by
  intro t
  induction t with
  | nil => rfl
  | node l i r _ ihr => rw [rightCtx, after_append, ihr]; rfl

theorem length_leftCtx : ∀ (t : T), (leftCtx t).length ≤ t.height := by
  intro t
  induction t with
  | nil => simp [leftCtx]
  | node l i r ihl _ => simp only [leftCtx, List.length_append, List.length_cons, List.length_nil, T.height]; omega

theorem length_rightCtx : ∀ (t : T), (rightCtx t).length ≤ t.height := by
  intro t
  induction t with
  | nil => simp [rightCtx]
  | node l i r _ ihr => simp only [rightCtx, List.length_append, List.length_cons, List.length_nil, T.height]; omega

theorem hole_append {h : UInt32} {c d : List Frame} {p : UInt32} {gl : Bool} (hc : c ≠ []) :
    Hole h (c ++ d) p gl ↔ Hole h c p gl := by
  cases c with
  | nil => exact absurd rfl hc
  | cons f c' => cases f <;> simp [Hole]

theorem hole_leftCtx (h : UInt32) : ∀ (t : T), Hole h (leftCtx t) (t.inorder.head?.getD h) true := by
  intro t
  induction t with
  | nil => simp [leftCtx, Hole, T.inorder]
  | node l i r ihl _ =>
    cases l with
    | nil => simp [leftCtx, Hole, T.inorder]
    | node ll li lr =>
      have hne : leftCtx (.node ll li lr) ≠ [] := by simp [leftCtx]
      rw [leftCtx, hole_append hne]
      have e : (T.node (.node ll li lr) i r).inorder.head?.getD h =
          (T.node ll li lr).inorder.head?.getD h := by
        simp only [T.inorder, List.append_assoc, List.cons_append, head?_append_cons]
      rw [e]
      exact ihl

theorem hole_rightCtx (h : UInt32) : ∀ (l : T) (i : UInt32) (r : T),
    Hole h (rightCtx (.node l i r)) ((T.node l i r).inorder.getLast?.getD h) false := by
  intro l i r
  induction r generalizing l i with
  | nil => simp [rightCtx, Hole, T.inorder]
  | node rl ri rr _ ihr =>
    have hne : rightCtx (.node rl ri rr) ≠ [] := by simp [rightCtx]
    rw [rightCtx, hole_append hne]
    have e : (T.node l i (.node rl ri rr)).inorder.getLast?.getD h =
        (T.node rl ri rr).inorder.getLast?.getD h := by
      simp only [T.inorder, getLast?_append_cons]
    rw [e]
    exact ihr rl ri

/-- **`tree_attach_after` with no finger** links the unlinked hook `i`
before every element. Fuel: more than the height. -/
theorem tree_attach_after_nil_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ ns' t', tree_attach_after ns h NIL i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m [] t.inorder := by
  have e := plug_leftCtx t
  have ht' : Tree ns h (plug (leftCtx t) .nil) := by rw [e]; exact ht
  have hit' : i ∉ (plug (leftCtx t) .nil).inorder := by rw [e]; exact hit
  have hole := hole_leftCtx h t
  have hlm : true = true ↔ before (leftCtx t) = [] := iff_of_true rfl (before_leftCtx t)
  have hlen := length_leftCtx t
  obtain ⟨ns', e1, hsz, hpt⟩ := attach_hole_spec m ht' hole hlm hi hih hit' fuel (by omega)
  have hins := inserted_of_hole ht e hole hlm hi hih hit hsz hpt
  have ha : after (leftCtx t) = t.inorder := by
    have := inorder_plug (leftCtx t) .nil
    rw [e, before_leftCtx] at this
    simpa [T.inorder] using this.symm
  rw [before_leftCtx, ha] at hins
  refine ⟨ns', _, ?_, hins⟩
  unfold FirstCached at hf
  simp only [tree_attach_after, getD_rd, beq_self_eq_true, ↓reduceIte, tree_attach_eq, hf]
  simp [e1]

/-- **`tree_attach_after`** links the unlinked hook `i` directly after the
element `finger`. Fuel: more than the height. -/
theorem tree_attach_after_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder) (m : UInt32)
    {finger : UInt32} {pre rest : List UInt32} (he : t.inorder = pre ++ finger :: rest)
    (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ ns' t', tree_attach_after ns h finger i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m (pre ++ [finger]) rest := by
  obtain ⟨c, l, r, e, hpre, hrest, hs, _⟩ := ht.at he
  have hht := height_plug c (.node l finger r)
  rw [← e] at hht
  have hfn : (finger == NIL) = false := by
    have : finger ≠ NIL := fun e2 => ht.nil_not_mem (by rw [he, ← e2]; simp)
    simpa using this
  simp only [Shape] at hs
  obtain ⟨_, _, _, _, _, hr⟩ := hs
  cases r with
  | nil =>
    simp only [Shape] at hr
    simp only [T.height] at hht
    have e' : plug (Frame.R l finger :: c) .nil = t := e.symm
    have ht' : Tree ns h (plug (Frame.R l finger :: c) .nil) := by rw [e']; exact ht
    have hit' : i ∉ (plug (Frame.R l finger :: c) .nil).inorder := by rw [e']; exact hit
    have hole : Hole h (Frame.R l finger :: c) finger false := ⟨rfl, rfl⟩
    have hlm : false = true ↔ before (Frame.R l finger :: c) = [] := by simp [before]
    obtain ⟨ns', e1, hsz, hpt⟩ := attach_hole_spec m ht' hole hlm hi hih hit' fuel
      (by simp only [List.length_cons]; omega)
    have hins := inserted_of_hole ht e' hole hlm hi hih hit hsz hpt
    have hb : before (Frame.R l finger :: c) = pre ++ [finger] := by simp [before, hpre]
    have ha : after (Frame.R l finger :: c) = rest := by simp [after, hrest, T.inorder]
    rw [hb, ha] at hins
    refine ⟨ns', _, ?_, hins⟩
    simp only [tree_attach_after, getD_rd, hfn, hr, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, tree_attach_eq]
    simp [e1]
  | node rl ri rr =>
    have hrne : ((rd ns finger).right == h) = false := by
      simp only [Shape] at hr
      rw [hr.1]
      simpa using hr.2.1
    have hafter := tree_after_spec ht he fuel hfuel
    have hlen := length_leftCtx (.node rl ri rr)
    simp only [T.height] at hht hlen
    have e' : plug (leftCtx (.node rl ri rr) ++ Frame.R l finger :: c) .nil = t := by
      rw [plug_append, plug_leftCtx]; exact e.symm
    have ht' : Tree ns h (plug (leftCtx (.node rl ri rr) ++ Frame.R l finger :: c) .nil) := by
      rw [e']; exact ht
    have hit' : i ∉ (plug (leftCtx (.node rl ri rr) ++ Frame.R l finger :: c) .nil).inorder := by
      rw [e']; exact hit
    have hne : leftCtx (.node rl ri rr) ≠ [] := by simp [leftCtx]
    have ehead : rest.head?.getD h = (T.node rl ri rr).inorder.head?.getD h := by
      rw [hrest]
      simp only [T.inorder, List.append_assoc, List.cons_append, head?_append_cons]
    have hole : Hole h (leftCtx (.node rl ri rr) ++ Frame.R l finger :: c)
        (rest.head?.getD h) true := by
      rw [hole_append hne, ehead]
      exact hole_leftCtx h _
    have hb : before (leftCtx (.node rl ri rr) ++ Frame.R l finger :: c) = pre ++ [finger] := by
      rw [before_append, before_leftCtx]; simp [before, hpre]
    have ha : after (leftCtx (.node rl ri rr) ++ Frame.R l finger :: c) = rest := by
      have := inorder_plug (leftCtx (.node rl ri rr)) .nil
      rw [plug_leftCtx, before_leftCtx] at this
      rw [after_append, hrest]
      simp only [T.inorder, List.nil_append] at this
      rw [← this]
      simp [after, T.inorder]
    have hlm : false = true ↔
        before (leftCtx (.node rl ri rr) ++ Frame.R l finger :: c) = [] := by
      rw [hb]; simp
    obtain ⟨ns', e1, hsz, hpt⟩ := attach_hole_spec m ht' hole hlm hi hih hit' fuel
      (by simp only [List.length_append, List.length_cons]; omega)
    have hins := inserted_of_hole ht e' hole hlm hi hih hit hsz hpt
    rw [hb, ha] at hins
    refine ⟨ns', _, ?_, hins⟩
    simp only [tree_attach_after, getD_rd, hfn, hrne, Bool.false_eq_true, ↓reduceIte, hafter,
      tree_attach_eq]
    simp [e1]


theorem before_rightCtx (t : T) : before (rightCtx t) = t.inorder := by
  have := inorder_plug (rightCtx t) .nil
  rw [plug_rightCtx, after_rightCtx] at this
  simpa [T.inorder] using this.symm

/-- **`tree_attach_before` with no position** links the unlinked hook `i`
after every element. Fuel: more than the height. -/
theorem tree_attach_before_nil_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ ns' t', tree_attach_before ns h NIL i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m t.inorder [] := by
  have hlast := tree_last_spec ht fuel hfuel
  cases t with
  | nil =>
    have hole : Hole h [] h true := ⟨rfl, rfl⟩
    have hlm : true = true ↔ before ([] : List Frame) = [] := iff_of_true rfl rfl
    obtain ⟨ns', e1, hsz, hpt⟩ := attach_hole_spec m (c := []) ht hole hlm hi hih hit fuel
      (by simp only [List.length_nil]; omega)
    have hins := inserted_of_hole (c := []) ht rfl hole hlm hi hih hit hsz hpt
    refine ⟨ns', _, ?_, hins⟩
    simp only [tree_attach_before, getD_rd, beq_self_eq_true, ↓reduceIte, hlast, T.inorder,
      List.getLast?_nil, Option.getD_none, tree_attach_eq]
    simp [e1]
  | node l j r =>
    have e := plug_rightCtx (.node l j r)
    have ht' : Tree ns h (plug (rightCtx (.node l j r)) .nil) := by rw [e]; exact ht
    have hit' : i ∉ (plug (rightCtx (.node l j r)) .nil).inorder := by rw [e]; exact hit
    have hole := hole_rightCtx h l j r
    have hb := before_rightCtx (.node l j r)
    have hlm : false = true ↔ before (rightCtx (.node l j r)) = [] := by
      rw [hb]; simp [T.inorder]
    have hlen := length_rightCtx (.node l j r)
    obtain ⟨ns', e1, hsz, hpt⟩ := attach_hole_spec m ht' hole hlm hi hih hit' fuel (by omega)
    have hins := inserted_of_hole ht e hole hlm hi hih hit hsz hpt
    rw [hb, after_rightCtx] at hins
    refine ⟨ns', _, ?_, hins⟩
    obtain ⟨a, ha⟩ : ∃ a, (T.node l j r).inorder.getLast? = some a := by
      cases hg : (T.node l j r).inorder.getLast? with
      | none => simp [T.inorder] at hg
      | some a => exact ⟨a, rfl⟩
    have han : (a == NIL) = false := by
      have : a ≠ NIL := fun e2 => ht.nil_not_mem (e2 ▸ List.mem_of_getLast? ha)
      simpa using this
    rw [ha] at hlast e1
    simp only [Option.getD_some] at hlast e1
    have han' : a ≠ NIL := by simpa using han
    simp only [tree_attach_before, getD_rd, beq_self_eq_true, ↓reduceIte, hlast, tree_attach_eq]
    simp [han', e1]

/-- **`tree_attach_before`** links the unlinked hook `i` directly before
the element `pos`. Fuel: more than the height. -/
theorem tree_attach_before_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (m : UInt32)
    {pos : UInt32} {pre rest : List UInt32} (he : t.inorder = pre ++ pos :: rest)
    (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ ns' t', tree_attach_before ns h pos i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m pre (pos :: rest) := by
  obtain ⟨c, l, r, e, hpre, hrest, hs, _⟩ := ht.at he
  have hht := height_plug c (.node l pos r)
  rw [← e] at hht
  have hpn : (pos == NIL) = false := by
    have : pos ≠ NIL := fun e2 => ht.nil_not_mem (by rw [he, ← e2]; simp)
    simpa using this
  simp only [Shape] at hs
  obtain ⟨_, _, _, _, hl, _⟩ := hs
  cases l with
  | nil =>
    simp only [Shape] at hl
    simp only [T.height] at hht
    have e' : plug (Frame.L pos r :: c) .nil = t := e.symm
    have ht' : Tree ns h (plug (Frame.L pos r :: c) .nil) := by rw [e']; exact ht
    have hit' : i ∉ (plug (Frame.L pos r :: c) .nil).inorder := by rw [e']; exact hit
    have hole : Hole h (Frame.L pos r :: c) pos true := ⟨rfl, rfl⟩
    have hb : before (Frame.L pos r :: c) = pre := by simp [before, hpre, T.inorder]
    have ha : after (Frame.L pos r :: c) = pos :: rest := by simp [after, hrest]
    have hlm : ((rd ns h).right == pos) = true ↔ before (Frame.L pos r :: c) = [] := by
      rw [hb]
      unfold FirstCached at hf
      rw [hf, he]
      cases pre with
      | nil => simp
      | cons a pre' =>
        have hn := ht.nodup
        rw [he] at hn
        have : a ≠ pos := by
          intro e2
          rw [e2] at hn
          simp at hn
        simp [this]
    obtain ⟨ns', e1, hsz, hpt⟩ := attach_hole_spec m ht' hole hlm hi hih hit' fuel
      (by simp only [List.length_cons]; omega)
    have hins := inserted_of_hole ht e' hole hlm hi hih hit hsz hpt
    rw [hb, ha] at hins
    refine ⟨ns', _, ?_, hins⟩
    simp only [tree_attach_before, getD_rd, hpn, hl, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, tree_attach_eq]
    simp [e1]
  | node ll li lr =>
    have hlne : ((rd ns pos).left == h) = false := by
      simp only [Shape] at hl
      rw [hl.1]
      simpa using hl.2.1
    have hbefore := tree_before_spec ht he fuel hfuel
    have hlen := length_rightCtx (.node ll li lr)
    simp only [T.height] at hht hlen
    have e' : plug (rightCtx (.node ll li lr) ++ Frame.L pos r :: c) .nil = t := by
      rw [plug_append, plug_rightCtx]; exact e.symm
    have ht' : Tree ns h (plug (rightCtx (.node ll li lr) ++ Frame.L pos r :: c) .nil) := by
      rw [e']; exact ht
    have hit' : i ∉ (plug (rightCtx (.node ll li lr) ++ Frame.L pos r :: c) .nil).inorder := by
      rw [e']; exact hit
    have hne : rightCtx (.node ll li lr) ≠ [] := by simp [rightCtx]
    have elast : pre.getLast?.getD h = (T.node ll li lr).inorder.getLast?.getD h := by
      rw [hpre]
      simp only [T.inorder, ← List.append_assoc, getLast?_append_cons]
    have hole : Hole h (rightCtx (.node ll li lr) ++ Frame.L pos r :: c)
        (pre.getLast?.getD h) false := by
      rw [hole_append hne, elast]
      exact hole_rightCtx h _ _ _
    have hb : before (rightCtx (.node ll li lr) ++ Frame.L pos r :: c) = pre := by
      rw [before_append, before_rightCtx]; simp [before, hpre]
    have ha : after (rightCtx (.node ll li lr) ++ Frame.L pos r :: c) = pos :: rest := by
      rw [after_append, after_rightCtx]; simp [after, hrest]
    have hlm : false = true ↔
        before (rightCtx (.node ll li lr) ++ Frame.L pos r :: c) = [] := by
      rw [hb, hpre]; simp [T.inorder]
    obtain ⟨ns', e1, hsz, hpt⟩ := attach_hole_spec m ht' hole hlm hi hih hit' fuel
      (by simp only [List.length_append, List.length_cons]; omega)
    have hins := inserted_of_hole ht e' hole hlm hi hih hit hsz hpt
    rw [hb, ha] at hins
    refine ⟨ns', _, ?_, hins⟩
    simp only [tree_attach_before, getD_rd, hpn, hlne, Bool.false_eq_true, ↓reduceIte, hbefore,
      tree_attach_eq]
    simp [e1]


/-! ## `tree_set_weight` -/

/-- Stores that keep every link keep the tree. -/
theorem Tree.links {ns ns' : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hsz : ns'.size = ns.size) (hl : ∀ j, SameLinks ns ns' j) : Tree ns' h t := by
  refine ⟨by rw [hsz]; exact ht.size, by rw [hsz]; exact ht.header, ?_, ht.nodup⟩
  rw [(hl h).2.1]
  exact shape_links hsz (fun j _ => hl j) ht.shape

/-- **`tree_set_weight` on an element `i` of a well-formed tree** sets the
weight of `i` to `w`, changes no other weight, no key, color or link and
no hook outside the tree, and keeps the count invariant, provided the new
total weight fits in 32 bits. Fuel: more than the height. -/
theorem tree_set_weight_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hc : Counted ns t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest) (w : UInt32)
    (hb : wsum ns t - (rd ns i).weight.toNat + w.toNat < 4294967296)
    (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ ns', tree_set_weight ns h i w fuel = some ((), ns') ∧ Tree ns' h t ∧ Counted ns' t ∧
      ns'.size = ns.size ∧ (rd ns' i).weight = w ∧
      (∀ j, j ≠ i → (rd ns' j).weight = (rd ns j).weight) ∧
      (∀ j, SameLinks ns ns' j ∧ (rd ns' j).key = (rd ns j).key ∧
        (rd ns' j).meta_ = (rd ns j).meta_) ∧
      (∀ j, j ∉ t.inorder → rd ns' j = rd ns j) ∧
      weights ns' t = pre.map (fun j => (rd ns j).weight.toNat) ++
        w.toNat :: rest.map (fun j => (rd ns j).weight.toNat) := by
  obtain ⟨c, l, r, e, hpre, hrest, hs, hp⟩ := ht.at he
  have hht := height_plug c (.node l i r)
  rw [← e] at hht
  simp only [T.height] at hht
  have hn := ht.nodup
  rw [he] at hn
  have hn2 := ht.nodup
  rw [e, inorder_plug] at hn2
  simp only [T.inorder] at hn2
  have hih : i ≠ h := (shape_mem ht.shape i (by rw [he]; simp)).1
  have hisz : i.toNat < ns.size := (shape_mem ht.shape i (by rw [he]; simp)).2
  have hmc := path_mem hp
  have hic : i ∉ before c ++ after c := by grind
  have hpi : (rd ns i).parent ≠ i := by
    rcases path_parent hp with ⟨_, e2, _⟩ | ⟨_, _, _, e2⟩
    · rw [e2]; exact hih.symm
    · exact mem_ne e2 hic
  obtain ⟨n1, en1⟩ : ∃ n1, n1 = upd ns i (fun n => { n with weight := w }) := ⟨_, rfl⟩
  have hsz1 : n1.size = ns.size := by rw [en1]; exact size_upd _ _ _
  have hn1 : ∀ k, rd n1 k = if k = i then { rd ns i with weight := w } else rd ns k := by
    intro k; rw [en1, rd_upd _ _ _ _ hisz]
  have hl1 : ∀ j, SameLinks ns n1 j := by
    intro j
    rw [SameLinks, hn1]
    by_cases hji : j = i
    · rw [hji]; simp
    · simp [hji]
  have ht1 : Tree n1 h t := ht.links hsz1 hl1
  have ht1' : Tree n1 h (plug (Frame.L i r :: c) l) := by
    have : plug (Frame.L i r :: c) l = t := e.symm
    rw [this]; exact ht1
  obtain ⟨p1, x1, _, hp1⟩ := (shape_plug _ _ _ _).mp ht1'.shape
  have hp1i : p1 = i := by simp only [Path] at hp1; exact hp1.1
  rw [hp1i] at hp1
  have hnL : (before (Frame.L i r :: c) ++ after (Frame.L i r :: c)).Nodup := by
    simp only [before, after]
    grind
  obtain ⟨ns', e1, hsz', hpt⟩ := count_path_loop h (w - (rd ns i).weight) (Frame.L i r :: c) n1
    i x1 _ fuel hp1 hnL (by simp only [List.length_cons]; omega)
  have hsz : ns'.size = ns.size := hsz'.trans hsz1
  have hspine : ∀ k, k ∈ spine (Frame.L i r :: c) ↔ k = i ∨ k ∈ spine c := by
    intro k; simp [spine, Frame.idx]
  have his : i ∉ spine c := fun hm => hic (spine_sub c i hm)
  have hi' : rd ns' i = bump (w - (rd ns i).weight) { rd ns i with weight := w } := by
    rw [hpt, if_pos ((hspine i).mpr (Or.inl rfl)), hn1, if_pos rfl]
  have hsp' : ∀ k ∈ spine c, rd ns' k = bump (w - (rd ns i).weight) (rd ns k) := by
    intro k hk
    have hki : k ≠ i := fun e2 => his (by rw [← e2]; exact hk)
    rw [hpt, if_pos ((hspine k).mpr (Or.inr hk)), hn1, if_neg hki]
  have hoth : ∀ k, k ≠ i → k ∉ spine c → rd ns' k = rd ns k := by
    intro k hki hks
    have : k ∉ spine (Frame.L i r :: c) := fun hm => by
      rcases (hspine k).mp hm with e2 | e2
      · exact hki e2
      · exact hks e2
    rw [hpt, if_neg this, hn1, if_neg hki]
  have hall : ∀ j, SameLinks ns ns' j ∧ (rd ns' j).key = (rd ns j).key ∧
      (rd ns' j).meta_ = (rd ns j).meta_ := by
    intro j
    by_cases hji : j = i
    · rw [hji, SameLinks, hi']; simp [bump]
    · by_cases hjs : j ∈ spine c
      · rw [SameLinks, hsp' j hjs]; simp [bump]
      · rw [SameLinks, hoth j hji hjs]; simp
  have hwo : ∀ j, j ≠ i → (rd ns' j).weight = (rd ns j).weight := by
    intro j hji
    by_cases hjs : j ∈ spine c
    · rw [hsp' j hjs]; simp [bump]
    · rw [hoth j hji hjs]
  have hwi : (rd ns' i).weight = w := by rw [hi']; simp [bump]
  have ht' : Tree ns' h t := ht.links hsz (fun j => (hall j).1)
  have hcount : Counted ns' t := by
    rw [e] at hc ⊢
    obtain ⟨hcs, hcc⟩ := (counted_plug c _).mp hc
    simp only [Counted, wsum] at hcs
    obtain ⟨hci, hcl, hcr⟩ := hcs
    simp only [Shape] at hs
    obtain ⟨_, _, _, _, hsl, hsr⟩ := hs
    have hml : ∀ k ∈ l.inorder, k ≠ i ∧ k ∉ spine c := fun k hk =>
      ⟨by grind, fun hm => by have := spine_sub c k hm; grind⟩
    have hmr : ∀ k ∈ r.inorder, k ≠ i ∧ k ∉ spine c := fun k hk =>
      ⟨by grind, fun hm => by have := spine_sub c k hm; grind⟩
    have hwl : wsum ns' l = wsum ns l := wsum_congr_on (fun k hk => hwo k (hml k hk).1)
    have hwr : wsum ns' r = wsum ns r := wsum_congr_on (fun k hk => hwo k (hmr k hk).1)
    have htot : wsum ns t = wl ns (before c) + (wsum ns l + (rd ns i).weight.toNat + wsum ns r) +
        wl ns (after c) := by
      rw [e, wsum_eq_wl, inorder_plug]
      simp only [T.inorder, wl_append, wl_cons, ← wsum_eq_wl]
      omega
    have hshift := shift_sub w (rd ns i).weight
      (wsum ns l + (rd ns i).weight.toNat + wsum ns r) (by omega)
    have hnc : (before c ++ after c).Nodup := by grind
    refine (counted_plug c _).mpr ⟨?_, ?_⟩
    · simp only [Counted, wsum, hwl, hwr, hwi]
      refine ⟨?_, counted_congr_on (fun k hk => hwo k (hml k hk).1)
          (fun k hk => by rw [hoth k (hml k hk).1 (hml k hk).2]) hcl,
        counted_congr_on (fun k hk => hwo k (hmr k hk).1)
          (fun k hk => by rw [hoth k (hmr k hk).1 (hmr k hk).2]) hcr⟩
      have hci' : (rd ns' i).count = (rd ns i).count + (w - (rd ns i).weight) := by
        rw [hi']; simp [bump]
      rw [hci']
      have := hshift (rd ns i).count 0 (by rw [hci]; rfl) (by omega)
      omega
    · have hwn : wsum ns' (.node l i r) =
          wsum ns l + (rd ns i).weight.toNat + wsum ns r - (rd ns i).weight.toNat + w.toNat := by
        simp only [wsum, hwl, hwr, hwi]; omega
      rw [hwn]
      refine countedCtx_shift c _ _ hnc (fun j hj => hwo j (mem_ne hj hic)) ?_ ?_ hshift
        (by omega) hcc
      · intro j hj
        rw [hsp' j hj]; simp [bump]
      · intro j hj hjs
        rw [hoth j (mem_ne hj hic) hjs]
  refine ⟨ns', ?_, ht', hcount, hsz, hwi, hwo, hall, ?_, ?_⟩
  · have hpar : (rd n1 i).parent = (rd ns i).parent := (hl1 i).1
    have hne : ((rd ns i).parent == i) = false := by simpa using hpi
    have en1' : ns.setIfInBounds i.toNat { rd ns i with weight := w } = n1 := by rw [en1]; rfl
    simp only [tree_set_weight, getD_rd, en1', hpar, hne, Bool.false_eq_true, ↓reduceIte,
      tree_count_path, e1]
    rfl
  · intro j hj
    have hji : j ≠ i := fun e2 => hj (by rw [he, e2]; simp)
    have hjs : j ∉ spine c := fun hm => hj (by
      have := spine_sub c j hm
      rw [e, inorder_plug]
      rw [List.mem_append] at this ⊢
      rcases this with e2 | e2
      · exact Or.inl e2
      · exact Or.inr (by simp [e2]))
    exact hoth j hji hjs
  · rw [weights, he, List.map_append, List.map_cons, hwi]
    congr 1
    · exact List.map_congr_left (fun j hj => by rw [hwo j (by grind)])
    · congr 1
      exact List.map_congr_left (fun j hj => by rw [hwo j (by grind)])


/-! ## The key-ordered link: `tree_link_equal` -/

theorem spine_append (c d : List Frame) : spine (c ++ d) = spine c ++ spine d := by
  simp [spine]

/-- The descent of `tree_link_equal`: it stops at the empty position after
every hook whose key is not greater, having added the weight to the count
of every hook it passed. Fuel: more than the height. -/
theorem link_equal_loop (h : UInt32) (key : UInt64) (w : UInt32) :
    ∀ (s : T) (ns : Array TreeNode) (q x p : UInt32) (gl lm : Bool) (fuel : Nat),
    Shape ns h s q x → s.inorder.Nodup → Sorted ns s → s.height < fuel →
    ∃ ns1 p' gl' lm' c1,
      tree_link_equal.loop1 ns h key p x gl lm w fuel = some (ns1, p', h, gl', lm') ∧
      plug c1 .nil = s ∧ c1.length ≤ s.height ∧ ns1.size = ns.size ∧
      (∀ k, rd ns1 k = if k ∈ spine c1 then bump w (rd ns k) else rd ns k) ∧
      (∀ a ∈ before c1, (rd ns a).key ≤ key) ∧ (∀ b ∈ after c1, key < (rd ns b).key) ∧
      (c1 = [] → p' = p ∧ gl' = gl ∧ lm' = lm) ∧
      (c1 ≠ [] → Hole h c1 p' gl' ∧ (lm' = true ↔ (lm = true ∧ before c1 = []))) := by
  intro s
  induction s with
  | nil =>
    intro ns q x p gl lm fuel hs _ _ hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨ns, p, gl, lm, [], by simp [tree_link_equal.loop1], rfl, by simp, rfl,
        by simp [spine], by simp [before], by simp [after], fun _ => ⟨rfl, rfl, rfl⟩,
        fun hne => absurd rfl hne⟩
  | node l j r ihl ihr =>
    intro ns q x p gl lm fuel hs hn hso hf
    simp only [Shape] at hs
    obtain ⟨rfl, hjh, hjsz, _, hl, hr⟩ := hs
    obtain ⟨hsl, hsr, hle, hge⟩ := sorted_node hso
    simp only [T.height] at hf
    simp only [T.inorder] at hn
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : (x != h) = true := by simpa using hjh
      have hsz1 : (upd ns x (bump w)).size = ns.size := size_upd _ _ _
      have hn1 : ∀ k, rd (upd ns x (bump w)) k = if k = x then bump w (rd ns x) else rd ns k :=
        fun k => rd_upd _ _ _ _ hjsz
      have hl1 : ∀ k, SameLinks ns (upd ns x (bump w)) k := by
        intro k
        rw [SameLinks, hn1]
        by_cases hk : k = x
        · rw [hk]; simp [bump]
        · simp [hk]
      have hk1 : ∀ k, (rd (upd ns x (bump w)) k).key = (rd ns k).key := by
        intro k
        rw [hn1]
        by_cases hk : k = x
        · rw [hk]; simp [bump]
        · simp [hk]
      have e1 : ns.setIfInBounds x.toNat
          { rd ns x with count := (rd ns x).count + w } = upd ns x (bump w) := rfl
      have hxl : (rd (upd ns x (bump w)) x).left = (rd ns x).left := (hl1 x).2.1
      have hxr : (rd (upd ns x (bump w)) x).right = (rd ns x).right := (hl1 x).2.2
      unfold tree_link_equal.loop1
      simp only [hne, ↓reduceIte, getD_rd, e1, hk1, hxl, hxr]
      by_cases hlt : key < (rd ns x).key
      · have hsl1 : Sorted (upd ns x (bump w)) l := by
          unfold Sorted at hsl ⊢
          simpa [hk1] using hsl
        obtain ⟨ns1, p', gl', lm', c2, e, hpl, hlen, hsz, hpt, hbk, hak, hnil, hcons⟩ :=
          ihl (upd ns x (bump w)) x (rd ns x).left x true lm fuel
            (shape_links hsz1 (fun k _ => hl1 k) hl) (by grind) hsl1 (by omega)
        have hin2 : l.inorder = before c2 ++ after c2 := by
          rw [← hpl]; simp [inorder_plug, T.inorder]
        have hxs : x ∉ spine c2 := fun hm => by
          have := spine_sub c2 x hm
          rw [← hin2] at this
          grind
        refine ⟨ns1, p', gl', lm', c2 ++ [Frame.L x r], by simpa [hlt] using e, ?_, ?_,
          hsz.trans hsz1, ?_, ?_, ?_, fun hc => absurd hc (by simp), fun _ => ?_⟩
        · rw [plug_append, hpl]; rfl
        · simp only [List.length_append, List.length_cons, List.length_nil, T.height]; omega
        · intro k
          rw [hpt, hn1, spine_append]
          by_cases hk : k = x
          · rw [hk]
            rw [if_neg hxs, if_pos rfl, if_pos (by simp [spine, Frame.idx])]
          · simp [hk, spine, Frame.idx]
        · intro a ha
          rw [before_append] at ha
          simp only [before, List.nil_append] at ha
          have := hbk a ha
          rwa [hk1] at this
        · intro b hb
          rw [after_append] at hb
          simp only [after, List.mem_append, List.mem_cons, List.append_nil] at hb
          rcases hb with hb | rfl | hb
          · have := hak b hb
            rwa [hk1] at this
          · exact hlt
          · have h1 := hge b hb
            rw [UInt64.lt_iff_toNat_lt] at hlt ⊢
            rw [UInt64.le_iff_toNat_le] at h1
            omega
        · cases c2 with
          | nil =>
            obtain ⟨rfl, rfl, rfl⟩ := hnil rfl
            exact ⟨⟨rfl, rfl⟩, by simp [before]⟩
          | cons f c2' =>
            obtain ⟨hh, hlm⟩ := hcons (by simp)
            refine ⟨(hole_append (by simp)).mpr hh, ?_⟩
            rw [hlm, before_append]
            simp [before]
      · have hsr1 : Sorted (upd ns x (bump w)) r := by
          unfold Sorted at hsr ⊢
          simpa [hk1] using hsr
        obtain ⟨ns1, p', gl', lm', c2, e, hpl, hlen, hsz, hpt, hbk, hak, hnil, hcons⟩ :=
          ihr (upd ns x (bump w)) x (rd ns x).right x false false fuel
            (shape_links hsz1 (fun k _ => hl1 k) hr) (by grind) hsr1 (by omega)
        have hin2 : r.inorder = before c2 ++ after c2 := by
          rw [← hpl]; simp [inorder_plug, T.inorder]
        have hxs : x ∉ spine c2 := fun hm => by
          have := spine_sub c2 x hm
          rw [← hin2] at this
          grind
        refine ⟨ns1, p', gl', lm', c2 ++ [Frame.R l x], by simpa [hlt] using e, ?_, ?_,
          hsz.trans hsz1, ?_, ?_, ?_, fun hc => absurd hc (by simp), fun _ => ?_⟩
        · rw [plug_append, hpl]; rfl
        · simp only [List.length_append, List.length_cons, List.length_nil, T.height]; omega
        · intro k
          rw [hpt, hn1, spine_append]
          by_cases hk : k = x
          · rw [hk]
            rw [if_neg hxs, if_pos rfl, if_pos (by simp [spine, Frame.idx])]
          · simp [hk, spine, Frame.idx]
        · intro a ha
          rw [before_append] at ha
          simp only [before, List.mem_append, List.mem_cons, List.nil_append, List.mem_nil_iff,
            or_false] at ha
          rcases ha with (ha | rfl) | ha
          · have h1 := hle a ha
            rw [UInt64.lt_iff_toNat_lt] at hlt
            rw [UInt64.le_iff_toNat_le] at h1 ⊢
            omega
          · rw [UInt64.lt_iff_toNat_lt] at hlt
            rw [UInt64.le_iff_toNat_le]
            omega
          · have := hbk a ha
            rwa [hk1] at this
        · intro b hb
          rw [after_append] at hb
          simp only [after, List.append_nil] at hb
          have := hak b hb
          rwa [hk1] at this
        · cases c2 with
          | nil =>
            obtain ⟨rfl, rfl, rfl⟩ := hnil rfl
            exact ⟨⟨rfl, rfl⟩, by simp [before]⟩
          | cons f c2' =>
            obtain ⟨hh, hlm⟩ := hcons (by simp)
            refine ⟨(hole_append (by simp)).mpr hh, ?_⟩
            rw [hlm, before_append]
            simp [before]

theorem pairwise_key_congr {ns ns' : Array TreeNode} : ∀ {l : List UInt32},
    (∀ j ∈ l, (rd ns' j).key = (rd ns j).key) →
    l.Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key) →
    l.Pairwise (fun a b => (rd ns' a).key ≤ (rd ns' b).key) := by
  intro l
  induction l with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons a l ih =>
    intro hk hp
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun b hb => ?_, ih (fun j hj => hk j (by simp [hj])) hp.2⟩
    rw [hk a (by simp), hk b (by simp [hb])]
    exact hp.1 b hb

/-- **`tree_link_equal`** — the link step of `rb_insert_equal`, before the
fix-up — on a search tree links the unlinked hook `i` after every element
whose key is not greater than its own and before every element whose key
is greater, and the result is a search tree. Fuel: more than the height. -/
theorem tree_link_equal_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ ns' t' pre post, tree_link_equal ns h i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m pre post ∧
      (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t' := by
  obtain ⟨ns1, p', gl', lm', c1, e, hpl, _, hsz1, hpt1, hbk, hak, hnil, hcons⟩ :=
    link_equal_loop h (rd ns i).key (rd ns i).weight t ns h (rd ns h).left h true true fuel
      ht.shape ht.nodup hso hfuel
  have hole : Hole h c1 p' gl' := by
    cases c1 with
    | nil =>
      obtain ⟨rfl, rfl, _⟩ := hnil rfl
      exact ⟨rfl, rfl⟩
    | cons f c => exact (hcons (by simp)).1
  have hlm : lm' = true ↔ before c1 = [] := by
    cases c1 with
    | nil =>
      obtain ⟨_, _, rfl⟩ := hnil rfl
      exact iff_of_true rfl rfl
    | cons f c =>
      rw [(hcons (by simp)).2]
      simp
  have hin : t.inorder = before c1 ++ after c1 := by
    rw [← hpl]; simp [inorder_plug, T.inorder]
  have hmc : ∀ j ∈ before c1 ++ after c1, j ≠ h ∧ j.toNat < ns.size :=
    fun j hj => shape_mem ht.shape j (by rw [hin]; exact hj)
  have hpin := hole_parent_mem hole
  have hp'sz : p'.toNat < ns.size := by
    rcases hpin with e2 | e2
    · rw [e2]; exact ht.header
    · exact (hmc _ e2).2
  have hip : i ≠ p' := ne_of_root hpin hih (by rw [← hin]; exact hit)
  have his : i ∉ spine c1 := fun hm => hit (by rw [hin]; exact spine_sub c1 i hm)
  have hsz : (attachA ns1 h p' gl' lm' i m).size = ns.size :=
    (size_attachA ns1 h p' gl' lm' i m).trans hsz1
  have hpt : ∀ j, rd (attachA ns1 h p' gl' lm' i m) j = linkAt ns h c1 p' gl' lm' i m j := by
    intro j
    rw [attach_at gl' lm' m (by rw [hsz1]; exact hi) (by rw [hsz1]; exact hp'sz)
      (by rw [hsz1]; exact ht.header) hip hih]
    simp only [linkAt, linkAtS, attachAt, hpt1]
    by_cases hji : j = i
    · rw [hji]; simp [his]
    · by_cases hjs : j ∈ spine c1 <;> simp [hji, hjs, bump]
  have hins := inserted_of_hole ht hpl hole hlm hi hih hit hsz hpt
  refine ⟨_, _, before c1, after c1, ?_, hins, hbk, hak, ?_⟩
  · simp only [tree_link_equal, getD_rd, e, tree_attach_eq]
    rfl
  · unfold Sorted at hso ⊢
    rw [hins.new]
    rw [hin] at hso
    refine pairwise_key_congr (ns := ns) (fun j hj => hins.kept.key j ?_) ?_
    · simp only [List.mem_append, List.mem_cons] at hj
      rcases hj with hj | rfl | hj
      · exact (hmc j (by simp [hj])).1
      · exact hih
      · exact (hmc j (by simp [hj])).1
    · rw [List.pairwise_append] at hso ⊢
      refine ⟨hso.1, ?_, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun b hb => UInt64.le_of_lt (hak b hb), hso.2.1⟩
      · intro a ha b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hbk a ha
        · exact hso.2.2 a ha b hb


/-! ## The insert fix-up: everything but the coloring invariant

The coloring invariant is in `IntrusiveTreeColoring.lean`. -/

/-- One recoloring store. -/
def paint (ns : Array TreeNode) (i m : UInt32) : Array TreeNode :=
  upd ns i (fun n => { n with meta_ := m })

theorem set_paint (ns : Array TreeNode) (i m : UInt32) :
    ns.setIfInBounds i.toNat { rd ns i with meta_ := m } = paint ns i m := rfl

theorem rd_paint (ns : Array TreeNode) (i j m : UInt32) (hi : i.toNat < ns.size) :
    rd (paint ns i m) j = if j = i then { rd ns i with meta_ := m } else rd ns j :=
  rd_upd ns i j _ hi

theorem size_paint (ns : Array TreeNode) (i m : UInt32) : (paint ns i m).size = ns.size :=
  size_upd _ _ _

/-- Two hook arrays that differ in colors only. -/
structure Recolored (ns ns' : Array TreeNode) : Prop where
  size : ns'.size = ns.size
  links : ∀ j, SameLinks ns ns' j
  key : ∀ j, (rd ns' j).key = (rd ns j).key
  weight : ∀ j, (rd ns' j).weight = (rd ns j).weight
  count : ∀ j, (rd ns' j).count = (rd ns j).count

theorem Recolored.paint {ns : Array TreeNode} {i : UInt32} (hi : i.toNat < ns.size) (m : UInt32) :
    Recolored ns (paint ns i m) := by
  refine ⟨size_paint ns i m, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  all_goals
    try rw [SameLinks]
    rw [rd_paint ns i j m hi]
    by_cases hj : j = i
    · rw [hj]; simp
    · simp [hj]

theorem Recolored.trans {a b c : Array TreeNode} (h1 : Recolored a b) (h2 : Recolored b c) :
    Recolored a c :=
  ⟨h2.size.trans h1.size,
    fun j => ⟨(h2.links j).1.trans (h1.links j).1, (h2.links j).2.1.trans (h1.links j).2.1,
      (h2.links j).2.2.trans (h1.links j).2.2⟩,
    fun j => (h2.key j).trans (h1.key j), fun j => (h2.weight j).trans (h1.weight j),
    fun j => (h2.count j).trans (h1.count j)⟩

theorem Recolored.tree {ns ns' : Array TreeNode} (hr : Recolored ns ns') {h : UInt32} {t : T}
    (ht : Tree ns h t) : Tree ns' h t :=
  ht.links hr.size hr.links

theorem Recolored.counted {ns ns' : Array TreeNode} (hr : Recolored ns ns') {t : T}
    (hc : Counted ns t) : Counted ns' t :=
  counted_congr hr.weight (fun j _ => hr.count j) hc

theorem Recolored.kept {ns ns' : Array TreeNode} (hr : Recolored ns ns') (h : UInt32) :
    Kept ns ns' h :=
  ⟨hr.size, hr.key, hr.weight, (hr.links h).2.2, hr.count h⟩

theorem fixup_stop (ns : Array TreeNode) (x : UInt32) (fuel : Nat) :
    rb_insert_fixup.loop1 ns x false (fuel + 1) = some (ns, x, false) := by
  unfold rb_insert_fixup.loop1
  rfl

theorem plug_cons2 (f1 f2 : Frame) (c : List Frame) (s : T) :
    plug (f1 :: f2 :: c) s = plug (f2 :: c) (plug [f1] s) := by
  cases f1 <;> rfl

/-- The hook above a hole is not in the left subtree of its own right-side
parent frame. -/
theorem uncle_ne {f1 : Frame} {gl : T} {g : UInt32} {c2 : List Frame}
    (hn : (before (f1 :: Frame.R gl g :: c2) ++ after (f1 :: Frame.R gl g :: c2)).Nodup) :
    f1.idx ∉ gl.inorder := by
  cases f1 with
  | L j r => simp only [before, after, Frame.idx] at hn ⊢; grind
  | R l j => simp only [before, after, Frame.idx] at hn ⊢; grind

/-- The last step of a fix-up on the left side: recolor `q` black and `g`
red, then rotate right at `g`. -/
theorem fix_finish_R {n1 : Array TreeNode} {h : UInt32} {t1 : T} (ht1 : Tree n1 h t1)
    {q g : UInt32} (hq : q.toNat < n1.size) (hg : g ∈ t1.inorder) (hgl : (rd n1 g).left ≠ h)
    (hm0 : (rd n1 h).meta_ = 0) (fuel : Nat) :
    ∃ n4 t2, tree_rotate_right (paint (paint n1 q 0) g 1) g fuel = some ((), n4) ∧
      Tree n4 h t2 ∧ t2.inorder = t1.inorder ∧ Kept n1 n4 h ∧ (rd n4 h).meta_ = 0 ∧
      (Counted n1 t1 → (rd n1 h).count = 0 → Counted n4 t2) := by
  have hgm := shape_mem ht1.shape g hg
  have hr1 : Recolored n1 (paint n1 q 0) := Recolored.paint hq 0
  have hr2 : Recolored (paint n1 q 0) (paint (paint n1 q 0) g 1) :=
    Recolored.paint (by rw [size_paint]; exact hgm.2) 1
  have hr := hr1.trans hr2
  have ht3 := hr.tree ht1
  have hgl3 : (rd (paint (paint n1 q 0) g 1) g).left ≠ h := by rw [(hr.links g).2.1]; exact hgl
  obtain ⟨n4, t2, e, ht4, hin, hk, hmeta, _, hcnt⟩ := tree_rotate_right_spec ht3 hg hgl3 fuel
  refine ⟨n4, t2, e, ht4, hin, (hr.kept h).trans hk, ?_, ?_⟩
  · rw [hmeta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgm.2), if_neg hgm.1.symm,
      rd_paint _ _ _ _ hq]
    by_cases hhq : h = q
    · rw [if_pos hhq]
    · rw [if_neg hhq]; exact hm0
  · intro hc h0
    exact hcnt (hr.counted hc) (by rw [hr.count]; exact h0)

/-- The last step of a fix-up on the right side: recolor `q` black and `g`
red, then rotate left at `g`. -/
theorem fix_finish_L {n1 : Array TreeNode} {h : UInt32} {t1 : T} (ht1 : Tree n1 h t1)
    {q g : UInt32} (hq : q.toNat < n1.size) (hg : g ∈ t1.inorder) (hgr : (rd n1 g).right ≠ h)
    (hm0 : (rd n1 h).meta_ = 0) (fuel : Nat) :
    ∃ n4 t2, tree_rotate_left (paint (paint n1 q 0) g 1) g fuel = some ((), n4) ∧
      Tree n4 h t2 ∧ t2.inorder = t1.inorder ∧ Kept n1 n4 h ∧ (rd n4 h).meta_ = 0 ∧
      (Counted n1 t1 → (rd n1 h).count = 0 → Counted n4 t2) := by
  have hgm := shape_mem ht1.shape g hg
  have hr1 : Recolored n1 (paint n1 q 0) := Recolored.paint hq 0
  have hr2 : Recolored (paint n1 q 0) (paint (paint n1 q 0) g 1) :=
    Recolored.paint (by rw [size_paint]; exact hgm.2) 1
  have hr := hr1.trans hr2
  have ht3 := hr.tree ht1
  have hgr3 : (rd (paint (paint n1 q 0) g 1) g).right ≠ h := by rw [(hr.links g).2.2]; exact hgr
  obtain ⟨n4, t2, e, ht4, hin, hk, hmeta, _, hcnt⟩ := tree_rotate_left_spec ht3 hg hgr3 fuel
  refine ⟨n4, t2, e, ht4, hin, (hr.kept h).trans hk, ?_, ?_⟩
  · rw [hmeta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgm.2), if_neg hgm.1.symm,
      rd_paint _ _ _ _ hq]
    by_cases hhq : h = q
    · rw [if_pos hhq]
    · rw [if_neg hhq]; exact hm0
  · intro hc h0
    exact hcnt (hr.counted hc) (by rw [hr.count]; exact h0)


theorem mid_not_mem {a b : List UInt32} {x : UInt32} (hn : (a ++ x :: b).Nodup) :
    x ∉ a ++ b ∧ (a ++ b).Nodup := by
  constructor <;> grind

/-- The root of a nonempty well-formed tree has the header as parent. -/
theorem Tree.root_parent {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {x : UInt32} (hx : x ∈ t.inorder) : (rd ns (rd ns h).left).parent = h := by
  have hs := ht.shape
  cases t with
  | nil => simp [T.inorder] at hx
  | node l i r =>
    simp only [Shape] at hs
    rw [hs.1]
    exact hs.2.2.2.1

/-- The loop of `rb_insert_fixup`, started at a hook `x` of a well-formed
tree whose header is black and whose root is black unless it is `x`:
it ends, the tree is well-formed with the same in-order sequence, keys,
weights, cached leftmost element and a black header, and the count
invariant is kept. Fuel: more than the depth of `x` plus one. -/
theorem fixup_loop (h : UInt32) : ∀ (fuel : Nat) (ns : Array TreeNode) (t : T) (c : List Frame)
    (l r : T) (x : UInt32),
    Tree ns h t → t = plug c (.node l x r) → (rd ns h).meta_ = 0 →
    ((rd ns (rd ns h).left).meta_ = 0 ∨ (rd ns h).left = x) → c.length + 1 < fuel →
    ∃ ns' x' t', rb_insert_fixup.loop1 ns x true fuel = some (ns', x', false) ∧
      Tree ns' h t' ∧ t'.inorder = t.inorder ∧ Kept ns ns' h ∧ (rd ns' h).meta_ = 0 ∧
      (Counted ns t → (rd ns h).count = 0 → Counted ns' t') := by
  intro fuel
  induction fuel with
  | zero => intro ns t c l r x _ _ _ _ hf; omega
  | succ fuel ih =>
    intro ns t c l r x ht e hm0 hroot hf
    have hsh := ht.shape
    rw [e] at hsh
    obtain ⟨p, xx, hs, hp⟩ := (shape_plug c _ _ _).mp hsh
    simp only [Shape] at hs
    obtain ⟨hxx, hxh, hxsz, hxp, _, _⟩ := hs
    rw [hxx] at hp
    obtain ⟨hxc, hnc⟩ := mid_not_mem (ctx_nodup (by rw [← e]; exact ht.nodup))
    have hxt : x ∈ t.inorder := by rw [e, inorder_plug]; simp [T.inorder]
    have hcin : ∀ j ∈ before c ++ after c, j ∈ t.inorder := by
      intro j hj
      rw [e, inorder_plug]
      rw [List.mem_append] at hj ⊢
      rcases hj with e2 | e2
      · exact Or.inl e2
      · exact Or.inr (by simp [e2])
    unfold rb_insert_fixup.loop1
    simp only [↓reduceIte, getD_rd, hxp, set_paint]
    by_cases hpm : (rd ns p).meta_ = 0
    · cases fuel with
      | zero => omega
      | succ fuel =>
        refine ⟨ns, x, t, ?_, ht, rfl, Kept.refl ns h, hm0, fun hc _ => hc⟩
        simp [hpm, fixup_stop]
    · have hph : p ≠ h := fun e2 => hpm (by rw [e2]; exact hm0)
      have hroot0 : (rd ns (rd ns h).left).meta_ = 0 := by
        rcases hroot with hr | hr
        · exact hr
        · exfalso
          have := ht.root_parent hxt
          rw [hr, hxp] at this
          exact hph this
      cases c with
      | nil => simp only [Path] at hp; exact absurd hp.1 hph
      | cons f1 c1 =>
        obtain ⟨hpf, _, hpsz, hp1⟩ := path_cons hp
        obtain ⟨hpc1, _⟩ := ctx_cons_nodup hnc
        cases c1 with
        | nil =>
          simp only [Path] at hp1
          exfalso
          rw [← hp1.2] at hroot0
          exact hpm hroot0
        | cons f2 c2 =>
          obtain ⟨hgf, hgh, hgsz, _⟩ := path_cons hp1
          obtain ⟨g, hg⟩ : ∃ g, (rd ns p).parent = g := ⟨_, rfl⟩
          rw [hg] at hp1 hgf hgh hgsz
          simp only [hg]
          have hgc1 : g ∈ before (f2 :: c2) ++ after (f2 :: c2) :=
            spine_sub (f2 :: c2) g (by simp [spine, hgf])
          have hgp : g ≠ p := fun e2 => hpc1 (by rw [← hpf, ← e2]; exact hgc1)
          have hgx : g ≠ x := mem_ne (ctx_mono hgc1) hxc
          have hpt : p ∈ t.inorder := hcin p (spine_sub _ p (by simp [spine, hpf]))
          have hgt : g ∈ t.inorder := hcin g (ctx_mono hgc1)
          have hlen : c2.length + 1 < fuel := by
            simp only [List.length_cons] at hf; omega
          -- The recoloring step: the uncle `u` is red.
          have hrec : ∀ u, u.toNat < ns.size →
              ∃ ns' x' t', rb_insert_fixup.loop1 (paint (paint (paint ns p 0) u 0) g 1) g true fuel
                  = some (ns', x', false) ∧
                Tree ns' h t' ∧ t'.inorder = t.inorder ∧ Kept ns ns' h ∧ (rd ns' h).meta_ = 0 ∧
                (Counted ns t → (rd ns h).count = 0 → Counted ns' t') := by
            intro u hu
            have hr1 : Recolored ns (paint ns p 0) := Recolored.paint hpsz 0
            have hr2 : Recolored (paint ns p 0) (paint (paint ns p 0) u 0) :=
              Recolored.paint (by rw [size_paint]; exact hu) 0
            have hr3 : Recolored (paint (paint ns p 0) u 0) (paint (paint (paint ns p 0) u 0) g 1) :=
              Recolored.paint (by rw [size_paint, size_paint]; exact hgsz) 1
            have hr := (hr1.trans hr2).trans hr3
            have hmeta : ∀ j, j ≠ g → (rd ns j).meta_ = 0 →
                (rd (paint (paint (paint ns p 0) u 0) g 1) j).meta_ = 0 := by
              intro j hjg hj0
              rw [rd_paint _ _ _ _ (by rw [size_paint, size_paint]; exact hgsz), if_neg hjg,
                rd_paint _ _ _ _ (by rw [size_paint]; exact hu)]
              by_cases hju : j = u
              · rw [if_pos hju]
              · rw [if_neg hju, rd_paint _ _ _ _ hpsz]
                by_cases hjp : j = p
                · rw [if_pos hjp]
                · rw [if_neg hjp]; exact hj0
            obtain ⟨l', r', et⟩ : ∃ l' r', t = plug c2 (.node l' g r') := by
              rw [e, plug_cons2]
              cases f2 with
              | L j rr => simp only [Frame.idx] at hgf; exact ⟨_, rr, by rw [hgf]; rfl⟩
              | R ll j => simp only [Frame.idx] at hgf; exact ⟨ll, _, by rw [hgf]; rfl⟩
            have hroot3 : (rd (paint (paint (paint ns p 0) u 0) g 1)
                  (rd (paint (paint (paint ns p 0) u 0) g 1) h).left).meta_ = 0 ∨
                (rd (paint (paint (paint ns p 0) u 0) g 1) h).left = g := by
              rw [(hr.links h).2.1]
              by_cases hrg : (rd ns h).left = g
              · exact Or.inr hrg
              · exact Or.inl (hmeta _ hrg hroot0)
            obtain ⟨ns', x', t', e', ht', hin', hk', hm', hc'⟩ :=
              ih _ t c2 l' r' g (hr.tree ht) et (hmeta h hgh.symm hm0) hroot3 hlen
            exact ⟨ns', x', t', e', ht', hin', (hr.kept h).trans hk', hm',
              fun hc h0 => hc' (hr.counted hc) (by rw [hr.count]; exact h0)⟩
          cases f2 with
          | L gg gr =>
            simp only [Frame.idx] at hgf
            subst hgf
            simp only [Path] at hp1
            obtain ⟨_, _, _, hgl, hgr, _⟩ := hp1
            have hu : (rd ns g).right.toNat < ns.size := by
              rcases shape_root_mem hgr with e2 | e2
              · rw [e2]; exact ht.header
              · exact (shape_mem hgr _ e2).2
            by_cases hum : (rd ns (rd ns g).right).meta_ = 1
            · obtain ⟨ns', x', t', e', rest⟩ := hrec _ hu
              refine ⟨ns', x', t', ?_, rest⟩
              simpa [hpm, hgl, hum] using e'
            · cases f1 with
              | L pp pr =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, _, hpr, _⟩ := hp
                have hxr : x ≠ (rd ns p).right :=
                  ne_of_root (shape_root_mem hpr) hxh (fun e2 => hxc (by simp [before, after, e2]))
                obtain ⟨n4, t2, e4, ht4, hin4, hk4, hm4, hc4⟩ :=
                  fix_finish_R ht hpsz hgt (by rw [hgl]; exact hph) hm0 fuel
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨n4, x, t2, ?_, ht4, hin4, hk4, hm4, hc4⟩
                  simp [hpm, hgl, hum, hxr, e4, fixup_stop]
              | R pl pp =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, hpr, _, _⟩ := hp
                obtain ⟨n1, t1, e1, ht1, hin1, hk1, hmeta1, hpt1, hc1⟩ :=
                  tree_rotate_left_spec ht hpt (by rw [hpr]; exact hxh) fuel
                have hgl1 : (rd n1 g).left = x := by
                  rw [hpt1, hpr, hg]
                  simp [rotLAt, hgp, hgx, hgl]
                obtain ⟨n4, t2, e4, ht4, hin4, hk4, hm4, hc4⟩ :=
                  fix_finish_R ht1 (by rw [hk1.size]; exact hxsz) (by rw [hin1]; exact hgt)
                    (by rw [hgl1]; exact hxh) (by rw [hmeta1]; exact hm0) fuel
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨n4, x, t2, ?_, ht4, hin4.trans hin1, hk1.trans hk4, hm4,
                    fun hc h0 => hc4 (hc1 hc h0) (by rw [hk1.hcount]; exact h0)⟩
                  simp [hpm, hgl, hum, hpr, e1, e4, fixup_stop]
          | R gl gg =>
            simp only [Frame.idx] at hgf
            subst hgf
            simp only [Path] at hp1
            obtain ⟨_, _, _, hgr, hgls, _⟩ := hp1
            have hu : (rd ns g).left.toNat < ns.size := by
              rcases shape_root_mem hgls with e2 | e2
              · rw [e2]; exact ht.header
              · exact (shape_mem hgls _ e2).2
            have hpgl : p ≠ (rd ns g).left :=
              ne_of_root (shape_root_mem hgls) hph (by rw [hpf]; exact uncle_ne hnc)
            by_cases hum : (rd ns (rd ns g).left).meta_ = 1
            · obtain ⟨ns', x', t', e', rest⟩ := hrec _ hu
              refine ⟨ns', x', t', ?_, rest⟩
              simpa [hpm, hpgl, hum] using e'
            · cases f1 with
              | R pl pp =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, _, hpl, _⟩ := hp
                have hxl : x ≠ (rd ns p).left :=
                  ne_of_root (shape_root_mem hpl) hxh (fun e2 => hxc (by simp [before, after, e2]))
                obtain ⟨n4, t2, e4, ht4, hin4, hk4, hm4, hc4⟩ :=
                  fix_finish_L ht hpsz hgt (by rw [hgr]; exact hph) hm0 fuel
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨n4, x, t2, ?_, ht4, hin4, hk4, hm4, hc4⟩
                  simp [hpm, hpgl, hum, hxl, e4, fixup_stop]
              | L pp pr =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, hpl, _, _⟩ := hp
                obtain ⟨n1, t1, e1, ht1, hin1, hk1, hmeta1, hpt1, hc1⟩ :=
                  tree_rotate_right_spec ht hpt (by rw [hpl]; exact hxh) fuel
                have hgr1 : (rd n1 g).right = x := by
                  rw [hpt1, hpl, hg]
                  simp [rotRAt, hgp, hgx, hpgl.symm]
                obtain ⟨n4, t2, e4, ht4, hin4, hk4, hm4, hc4⟩ :=
                  fix_finish_L ht1 (by rw [hk1.size]; exact hxsz) (by rw [hin1]; exact hgt)
                    (by rw [hgr1]; exact hxh) (by rw [hmeta1]; exact hm0) fuel
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨n4, x, t2, ?_, ht4, hin4.trans hin1, hk1.trans hk4, hm4,
                    fun hc h0 => hc4 (hc1 hc h0) (by rw [hk1.hcount]; exact h0)⟩
                  simp [hpm, hpgl, hum, hpl, e1, e4, fixup_stop]


/-- **`rb_insert_fixup`** at a hook `i` of a well-formed tree whose header
is black and whose root is black unless it is `i`: it ends, and the tree
is well-formed with the same in-order sequence, keys, weights and cached
leftmost element, a black header and a black root; the count invariant is
kept. The red-black coloring invariant of the result is not part of
this statement; it is `rb_insert_fixup_colored` in
`IntrusiveTreeColoring.lean`. Fuel: more than the height. -/
theorem rb_insert_fixup_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {i : UInt32} (hi : i ∈ t.inorder) (hm0 : (rd ns h).meta_ = 0)
    (hroot : (rd ns (rd ns h).left).meta_ = 0 ∨ (rd ns h).left = i)
    (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ ns' t', rb_insert_fixup ns h i fuel = some ((), ns') ∧ Tree ns' h t' ∧
      t'.inorder = t.inorder ∧ Kept ns ns' h ∧ (rd ns' h).meta_ = 0 ∧
      (rd ns' (rd ns' h).left).meta_ = 0 ∧
      (Counted ns t → (rd ns h).count = 0 → Counted ns' t') := by
  obtain ⟨c, l, r, e⟩ := exists_plug t i hi
  have hht := height_plug c (.node l i r)
  rw [← e] at hht
  simp only [T.height] at hht
  obtain ⟨n1, x1, t1, e1, ht1, hin1, hk1, hm1, hc1⟩ :=
    fixup_loop h fuel ns t c l r i ht e hm0 hroot (by omega)
  have hrsz : (rd n1 h).left.toNat < n1.size := by
    rcases shape_root_mem ht1.shape with e2 | e2
    · rw [e2]; exact ht1.header
    · exact (shape_mem ht1.shape _ e2).2
  have hr : Recolored n1 (paint n1 (rd n1 h).left 0) := Recolored.paint hrsz 0
  refine ⟨paint n1 (rd n1 h).left 0, t1, ?_, hr.tree ht1, hin1, hk1.trans (hr.kept h), ?_, ?_,
    fun hc h0 => hr.counted (hc1 hc h0)⟩
  · simp only [rb_insert_fixup, e1, getD_rd, set_paint]
    rfl
  · rw [rd_paint _ _ _ _ hrsz]
    by_cases hh : h = (rd n1 h).left
    · rw [if_pos hh]
    · rw [if_neg hh]; exact hm1
  · rw [(hr.links h).2.1, rd_paint _ _ _ _ hrsz, if_pos rfl]

/-- An insertion, after the fix-up: hook `i` is the one new element of the
tree, between `pre` and `post` in order; the keys of the elements, every
weight, the header's zero count and cached leftmost element and the count
invariant carry over, the header and the root are black, and the header's
key, the cached size, is one more. -/
structure Fixed (ns ns' : Array TreeNode) (h : UInt32) (t t' : T) (i : UInt32)
    (pre post : List UInt32) : Prop where
  tree : Tree ns' h t'
  old : t.inorder = pre ++ post
  new : t'.inorder = pre ++ i :: post
  size : ns'.size = ns.size
  key : ∀ j, j ≠ h → (rd ns' j).key = (rd ns j).key
  weight : ∀ j, (rd ns' j).weight = (rd ns j).weight
  hcount : (rd ns' h).count = (rd ns h).count
  first : FirstCached ns h t → FirstCached ns' h t'
  counted : Counted ns t → (rd ns h).count = 0 →
    wsum ns t + (rd ns i).weight.toNat < 4294967296 → Counted ns' t'
  header_black : (rd ns' h).meta_ = 0
  root_black : (rd ns' (rd ns' h).left).meta_ = 0
  hkey : (rd ns' h).key = (rd ns h).key + 1

/-- The fix-up after any link step. Fuel: more than the height plus one. -/
theorem fixup_after_insert {ns n1 : Array TreeNode} {h : UInt32} {t t1 : T} {i m : UInt32}
    {pre post : List UInt32} (hins : Inserted ns n1 h t t1 i m pre post) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (ht : Tree ns h t)
    (hm0 : (rd ns h).meta_ = 0) (hroot : (rd ns (rd ns h).left).meta_ = 0)
    (fuel : Nat) (hfuel : t.height + 1 < fuel) :
    ∃ ns' t', rb_insert_fixup n1 h i fuel = some ((), ns') ∧ Fixed ns ns' h t t' i pre post ∧
      Kept n1 ns' h ∧ t'.inorder = t1.inorder := by
  have hi1 : i ∈ t1.inorder := by rw [hins.new]; simp
  have hm1 : (rd n1 h).meta_ = 0 := by rw [hins.kept.color h hih.symm]; exact hm0
  have hroot1 : (rd n1 (rd n1 h).left).meta_ = 0 ∨ (rd n1 h).left = i := by
    rcases hins.root with e | e
    · left
      rw [e]
      have hne : (rd ns h).left ≠ i := by
        rcases shape_root_mem ht.shape with e2 | e2
        · rw [e2]; exact hih.symm
        · exact mem_ne e2 hit
      rw [hins.kept.color _ hne]
      exact hroot
    · exact Or.inr e
  have hh := hins.height
  obtain ⟨ns', t', e, ht', hin', hk, hmh, hmr, hc⟩ :=
    rb_insert_fixup_spec hins.tree hi1 hm1 hroot1 fuel (by omega)
  refine ⟨ns', t', e, ⟨ht', hins.old, by rw [hin', hins.new], hk.size.trans hins.kept.size,
    fun j hj => (hk.key j).trans (hins.kept.key j hj),
    fun j => (hk.weight j).trans (hins.kept.weight j), hk.hcount.trans hins.kept.hcount,
    fun hf => hk.firstCached hin' (hins.first hf),
    fun hcn h0 hb => hc (hins.counted hcn h0 hb) (by rw [hins.kept.hcount]; exact h0),
    hmh, hmr, (hk.key h).trans hins.kept.hkey⟩, hk, hin'⟩

/-- **`rb_link_after` with no finger** inserts the unlinked hook `i`
before every element. Fuel: more than the height plus one. -/
theorem rb_link_after_nil_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (hm0 : (rd ns h).meta_ = 0)
    (hroot : (rd ns (rd ns h).left).meta_ = 0) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (fuel : Nat) (hfuel : t.height + 1 < fuel) :
    ∃ ns' t', rb_link_after ns h NIL i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i [] t.inorder := by
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_after_nil_spec ht hf hi hih hit 1 fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _⟩ := fixup_after_insert hins hih hit ht hm0 hroot fuel hfuel
  exact ⟨ns', t', by simp [rb_link_after, e1, e2], hfx⟩

/-- **`rb_link_after`** inserts the unlinked hook `i` directly after the
element `finger`. Fuel: more than the height plus one. -/
theorem rb_link_after_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hm0 : (rd ns h).meta_ = 0) (hroot : (rd ns (rd ns h).left).meta_ = 0)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    {finger : UInt32} {pre rest : List UInt32} (he : t.inorder = pre ++ finger :: rest)
    (fuel : Nat) (hfuel : t.height + 1 < fuel) :
    ∃ ns' t', rb_link_after ns h finger i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i (pre ++ [finger]) rest := by
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_after_spec ht hi hih hit 1 he fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _⟩ := fixup_after_insert hins hih hit ht hm0 hroot fuel hfuel
  exact ⟨ns', t', by simp [rb_link_after, e1, e2], hfx⟩

/-- **`rb_link_before` with no position** inserts the unlinked hook `i`
after every element. Fuel: more than the height plus one. -/
theorem rb_link_before_nil_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hm0 : (rd ns h).meta_ = 0) (hroot : (rd ns (rd ns h).left).meta_ = 0)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (fuel : Nat) (hfuel : t.height + 1 < fuel) :
    ∃ ns' t', rb_link_before ns h NIL i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i t.inorder [] := by
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_before_nil_spec ht hi hih hit 1 fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _⟩ := fixup_after_insert hins hih hit ht hm0 hroot fuel hfuel
  exact ⟨ns', t', by simp [rb_link_before, e1, e2], hfx⟩

/-- **`rb_link_before`** inserts the unlinked hook `i` directly before the
element `pos`. Fuel: more than the height plus one. -/
theorem rb_link_before_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (hm0 : (rd ns h).meta_ = 0)
    (hroot : (rd ns (rd ns h).left).meta_ = 0)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    {pos : UInt32} {pre rest : List UInt32} (he : t.inorder = pre ++ pos :: rest)
    (fuel : Nat) (hfuel : t.height + 1 < fuel) :
    ∃ ns' t', rb_link_before ns h pos i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i pre (pos :: rest) := by
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_before_spec ht hf hi hih hit 1 he fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _⟩ := fixup_after_insert hins hih hit ht hm0 hroot fuel hfuel
  exact ⟨ns', t', by simp [rb_link_before, e1, e2], hfx⟩

/-- **`rb_insert_equal`** on a search tree inserts the unlinked hook `i`
after every element whose key is not greater than its own and before every
element whose key is greater, and the result is a search tree. Fuel: more
than the height plus one. -/
theorem rb_insert_equal_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hm0 : (rd ns h).meta_ = 0)
    (hroot : (rd ns (rd ns h).left).meta_ = 0)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (fuel : Nat) (hfuel : t.height + 1 < fuel) :
    ∃ ns' t' pre post, rb_insert_equal ns h i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i pre post ∧
      (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t' := by
  obtain ⟨n1, t1, pre, post, e1, hins, hpre, hpost, hso1⟩ :=
    tree_link_equal_spec ht hso hi hih hit 1 fuel (by omega)
  obtain ⟨ns', t', e2, hfx, hk, hin⟩ := fixup_after_insert hins hih hit ht hm0 hroot fuel hfuel
  exact ⟨ns', t', pre, post, by simp [rb_insert_equal, e1, e2], hfx, hpre, hpost,
    hk.sorted hin hso1⟩

end Oak.Stdlib.Intrusive.TreeRefinement
