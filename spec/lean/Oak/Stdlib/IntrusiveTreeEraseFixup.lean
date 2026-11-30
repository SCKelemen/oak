import Oak.Stdlib.IntrusiveTreeErase

/-!
# Oak.Stdlib.IntrusiveTreeEraseFixup — erase restores the coloring

Universal statements about the extracted `rb_erase_fixup` and `rb_erase`
(`stdlib/intrusive_tree.oak`), over the abstraction of
`IntrusiveTreeRefinement.lean` and the coloring invariant of
`IntrusiveTreeColoring.lean`.

## The state the fix-up starts in

Removing a black hook leaves one position of the tree one black hook
short. The position is the hole of a context `C` that now holds a subtree
`S`: `S` is colored with black height `n`, while `C` is colored for a
black-rooted hole of black height `n + 1` (`CtxColored ns C (n + 1)
false`). The code's `x` is the root index of `S` (the header when `S` is
empty) and `xp` the hook above the hole, carried in a local.

## What is proved

1. `rb_erase_fixup_spec`: for every hook array in that state, under a
   black header and, unless `S` is the whole tree, a black root,
   `rb_erase_fixup` returns (fuel above the depth of the position plus
   one) a well-formed tree with the same in-order sequence that is
   `RedBlack`; `Trans` states what is kept: the size of the array, every
   key and weight, the header's cached leftmost element and count, the
   count invariant, and every hook outside the tree other than the header.
2. `tree_unlink_ready`: `tree_unlink` of an element of a `RedBlack` tree
   leaves that state when it reports a black position, and a `RedBlack`
   tree when it reports a red one (`Ready`); the depth of the position is
   below the old height.
3. `rb_erase_spec`: for every hook array spelling a well-formed tree that
   is `RedBlack`, with an exact cached leftmost element and a zero header
   count, and every element `z` of it, `rb_erase` returns (fuel above the
   height) a result that is `Removed` (`IntrusiveTreeErase.lean`: the
   in-order sequence is the old one without `z`; keys of elements, weights
   and hooks outside the tree kept; `z` unlinked; the cached leftmost
   element exact; search order and count invariant kept) and `RedBlack`.
   `rb_erase_balanced` restates it with the search order and the count
   invariant in the hypothesis and in the conclusion and with fuel above
   `2 * log2 (n + 1)` for `n` elements.

## How

- `loop_succ`: one iteration is the loop test, the side of `x` under its
  parent, then two verbatim pieces of the extraction per side: `normL` /
  `normR` (a red sibling is rotated above the parent) and `caseL` /
  `caseR` (the three cases of a black sibling).
- `Short`: the loop invariant at the position. Either `S` is black-rooted
  and colored with black height `n`, or it is red-rooted with two colored
  subtrees of black height `n` (the loop then stops and the final store
  paints the root black, `exit_red`).
- `BS`: the state with a black sibling. `move_spec` (both nephews black:
  the sibling is painted red and the position moves up; one proof for
  both sides, over the frame), `nearL` / `nearR` (the far nephew black:
  a rotation at the sibling makes it red), `farL` / `farR` (the far
  nephew red: recolor, rotate at the parent, the tree is `RedBlack`).
  `normL_red` / `normR_red`: a red sibling is a normalizing step, after
  which the same position has a black sibling under a red parent and a
  context one frame longer.
- `Iter`, `caseL_spec`, `caseR_spec`, `sideL_spec`, `sideR_spec`: one
  iteration either finishes or moves the position up.
- `loop_spec`: induction on the fuel. After a normalizing step the context
  is one frame longer, but the position that the loop moves to is then
  red, so the next test stops; the fuel bound is needed only for a
  black-rooted `S`.

- `ready_one` (a hook with a missing child: its other subtree, of black
  height 0, takes its place; a red hook with a missing child has no
  child) and `ready_two` (two children: the successor `y` takes the place
  and the color of `z`, so the context of `y`'s old position is the old
  one with the frame of `z` renamed to `y`, `ctx_rename`).

Every rotation is taken with its explicit result shape from `rotL_tree` /
`rotR_tree`, which also give the order, the counts and the frame.

## What is not proved

The zero header count is a hypothesis of `rb_erase_spec` (the rotations
read the header's count for a missing child); `tree_init` establishes it
and every operation keeps it. The count equations modulo `2 ^ 32` that
`tree_validate` checks are proved to be kept only through the count
invariant, that is, for total weights below `2 ^ 32`. `rb_try_erase` and
the bulk operations are not covered.
-/

namespace Oak.Stdlib.Intrusive.TreeEraseFixup

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring
open Oak.Stdlib.Intrusive.TreeErase

/-! ## One iteration of `rb_erase_fixup` in pieces -/

/-- The part of an iteration after the sibling `w` is known to be black,
when `x` is a left child: verbatim from the extraction. -/
def caseL (nodes : Array TreeNode) (x xp : UInt32) (going : Bool) (w : UInt32) (fuel : Nat) :
    Option (Array TreeNode × UInt32 × UInt32 × Bool) := do
  let (nodes, x, xp, going, _) ← (if (((nodes.getD (nodes.getD w.toNat (default : TreeNode)).left.toNat (default : TreeNode)).meta_ == (0 : UInt32)) && ((nodes.getD (nodes.getD w.toNat (default : TreeNode)).right.toNat (default : TreeNode)).meta_ == (0 : UInt32))) then (do
      let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (1 : UInt32) }
      let x := xp
      let xp := (nodes.getD x.toNat (default : TreeNode)).parent
      pure (nodes, x, xp, going, w))
    else (do
      let (nodes, w) ← (if ((nodes.getD (nodes.getD w.toNat (default : TreeNode)).right.toNat (default : TreeNode)).meta_ == (0 : UInt32)) then (do
          let nodes := nodes.setIfInBounds (nodes.getD w.toNat (default : TreeNode)).left.toNat { (nodes.getD (nodes.getD w.toNat (default : TreeNode)).left.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
          let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (1 : UInt32) }
          let (_, nodes) ← tree_rotate_right nodes w fuel
          let w := (nodes.getD xp.toNat (default : TreeNode)).right
          pure (nodes, w))
        else (do
          pure (nodes, w)))
      let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (nodes.getD xp.toNat (default : TreeNode)).meta_ }
      let nodes := nodes.setIfInBounds xp.toNat { (nodes.getD xp.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
      let nodes := nodes.setIfInBounds (nodes.getD w.toNat (default : TreeNode)).right.toNat { (nodes.getD (nodes.getD w.toNat (default : TreeNode)).right.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
      let (_, nodes) ← tree_rotate_left nodes xp fuel
      let going := false
      pure (nodes, x, xp, going, w)))
  pure (nodes, x, xp, going)

/-- The mirror image of `caseL`, when `x` is a right child. -/
def caseR (nodes : Array TreeNode) (x xp : UInt32) (going : Bool) (w : UInt32) (fuel : Nat) :
    Option (Array TreeNode × UInt32 × UInt32 × Bool) := do
  let (nodes, x, xp, going, _) ← (if (((nodes.getD (nodes.getD w.toNat (default : TreeNode)).left.toNat (default : TreeNode)).meta_ == (0 : UInt32)) && ((nodes.getD (nodes.getD w.toNat (default : TreeNode)).right.toNat (default : TreeNode)).meta_ == (0 : UInt32))) then (do
      let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (1 : UInt32) }
      let x := xp
      let xp := (nodes.getD x.toNat (default : TreeNode)).parent
      pure (nodes, x, xp, going, w))
    else (do
      let (nodes, w) ← (if ((nodes.getD (nodes.getD w.toNat (default : TreeNode)).left.toNat (default : TreeNode)).meta_ == (0 : UInt32)) then (do
          let nodes := nodes.setIfInBounds (nodes.getD w.toNat (default : TreeNode)).right.toNat { (nodes.getD (nodes.getD w.toNat (default : TreeNode)).right.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
          let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (1 : UInt32) }
          let (_, nodes) ← tree_rotate_left nodes w fuel
          let w := (nodes.getD xp.toNat (default : TreeNode)).left
          pure (nodes, w))
        else (do
          pure (nodes, w)))
      let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (nodes.getD xp.toNat (default : TreeNode)).meta_ }
      let nodes := nodes.setIfInBounds xp.toNat { (nodes.getD xp.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
      let nodes := nodes.setIfInBounds (nodes.getD w.toNat (default : TreeNode)).left.toNat { (nodes.getD (nodes.getD w.toNat (default : TreeNode)).left.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
      let (_, nodes) ← tree_rotate_right nodes xp fuel
      let going := false
      pure (nodes, x, xp, going, w)))
  pure (nodes, x, xp, going)

/-- The first part of an iteration when `x` is a left child: a red sibling
is rotated above the parent, so that the sibling of `x` is black. -/
def normL (nodes : Array TreeNode) (xp w : UInt32) (fuel : Nat) :
    Option (Array TreeNode × UInt32) :=
  (if ((nodes.getD w.toNat (default : TreeNode)).meta_ == (1 : UInt32)) then (do
      let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
      let nodes := nodes.setIfInBounds xp.toNat { (nodes.getD xp.toNat (default : TreeNode)) with meta_ := (1 : UInt32) }
      let (_, nodes) ← tree_rotate_left nodes xp fuel
      let w := (nodes.getD xp.toNat (default : TreeNode)).right
      pure (nodes, w))
    else (do
      pure (nodes, w)))

/-- The mirror image of `normL`. -/
def normR (nodes : Array TreeNode) (xp w : UInt32) (fuel : Nat) :
    Option (Array TreeNode × UInt32) :=
  (if ((nodes.getD w.toNat (default : TreeNode)).meta_ == (1 : UInt32)) then (do
      let nodes := nodes.setIfInBounds w.toNat { (nodes.getD w.toNat (default : TreeNode)) with meta_ := (0 : UInt32) }
      let nodes := nodes.setIfInBounds xp.toNat { (nodes.getD xp.toNat (default : TreeNode)) with meta_ := (1 : UInt32) }
      let (_, nodes) ← tree_rotate_right nodes xp fuel
      let w := (nodes.getD xp.toNat (default : TreeNode)).left
      pure (nodes, w))
    else (do
      pure (nodes, w)))

/-- One step of the loop of `rb_erase_fixup` is its test, then the side of
`x` under its parent, then `normL`/`normR` and `caseL`/`caseR`. -/
theorem loop_succ (nodes : Array TreeNode) (h x xp : UInt32) (going : Bool) (fuel : Nat) :
    rb_erase_fixup.loop1 nodes h x xp going (fuel + 1) =
      (if ((going && (x != (rd nodes h).left)) && ((rd nodes x).meta_ == (0 : UInt32))) then do
        let (nodes, x, xp, going) ← (if (x == (rd nodes xp).left) then (do
            let (nodes, w) ← normL nodes xp (rd nodes xp).right fuel
            caseL nodes x xp going w fuel)
          else (do
            let (nodes, w) ← normR nodes xp (rd nodes xp).left fuel
            caseR nodes x xp going w fuel))
        rb_erase_fixup.loop1 nodes h x xp going fuel
      else pure (nodes, x, xp, going)) := rfl

/-! ## Root indices -/

/-- The index the links use for the root of a subtree: the header for a
missing one. -/
def rootIdx (h : UInt32) : T → UInt32
  | .nil => h
  | .node _ i _ => i

/-- The index above the hole of a context: the header for the empty one. -/
def topIdx (h : UInt32) : List Frame → UInt32
  | [] => h
  | f :: _ => f.idx

theorem shape_rootIdx {ns : Array TreeNode} {h : UInt32} {s : T} {p x : UInt32}
    (hs : Shape ns h s p x) : x = rootIdx h s := by
  cases s with
  | nil => exact hs
  | node l i r =>
    simp only [Shape] at hs
    exact hs.1

theorem black_rootIdx {ns : Array TreeNode} {h : UInt32} (hm0 : (rd ns h).meta_ = 0) :
    ∀ (s : T), Black ns s ↔ (rd ns (rootIdx h s)).meta_ = 0
  | .nil => by simp [Black, rootIdx, hm0]
  | .node _ _ _ => Iff.rfl

theorem rootIdx_mem (h : UInt32) (s : T) : rootIdx h s = h ∨ rootIdx h s ∈ s.inorder := by
  cases s with
  | nil => exact Or.inl rfl
  | node l i r => right; simp [rootIdx, T.inorder]

theorem topIdx_mem (h : UInt32) (c : List Frame) :
    topIdx h c = h ∨ topIdx h c ∈ before c ++ after c := by
  cases c with
  | nil => exact Or.inl rfl
  | cons f c => exact Or.inr (idx_sub f c)

theorem path_top {ns : Array TreeNode} {h : UInt32} {c : List Frame} {p x x0 : UInt32}
    (hp : Path ns h c p x h x0) : p = topIdx h c := by
  cases c with
  | nil => exact hp.1
  | cons f c => exact (path_cons hp).1

/-- The links of a hook of a well-formed tree, by its position. -/
theorem node_at {ns : Array TreeNode} {h : UInt32} {c : List Frame} {l r : T} {i : UInt32}
    (ht : Tree ns h (plug c (.node l i r))) :
    i ≠ h ∧ i.toNat < ns.size ∧ (rd ns i).left = rootIdx h l ∧ (rd ns i).right = rootIdx h r ∧
      (rd ns i).parent = topIdx h c := by
  obtain ⟨p, x, hs, hp⟩ := (shape_plug c _ _ _).mp ht.shape
  simp only [Shape] at hs
  obtain ⟨hx, h1, h2, h3, h4, h5⟩ := hs
  rw [← h3] at hp
  exact ⟨h1, h2, shape_rootIdx h4, shape_rootIdx h5, path_top hp⟩

theorem mem_plug_ctx {c : List Frame} {s : T} {j : UInt32} (hj : j ∈ before c ++ after c) :
    j ∈ (plug c s).inorder := by
  rw [inorder_plug]
  rw [List.mem_append] at hj ⊢
  rcases hj with e | e
  · exact Or.inl e
  · exact Or.inr (by simp [e])

theorem mem_plug_sub {c : List Frame} {s : T} {j : UInt32} (hj : j ∈ s.inorder) :
    j ∈ (plug c s).inorder := by
  rw [inorder_plug]
  simp [hj]

theorem tree_mem {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t) {j : UInt32}
    (hj : j = h ∨ j ∈ t.inorder) : j.toNat < ns.size := by
  rcases hj with e | e
  · rw [e]; exact ht.header
  · exact (shape_mem ht.shape j e).2

/-! ## Recoloring stores -/

theorem one_beq_zero : ((1 : UInt32) == 0) = false := by decide

theorem zero_beq_one : ((0 : UInt32) == 1) = false := by decide

theorem paint_oob {ns : Array TreeNode} {i : UInt32} (hi : ¬ i.toNat < ns.size) (m : UInt32) :
    paint ns i m = ns := by
  simp [paint, upd, Array.setIfInBounds, hi]

theorem meta_paint {ns : Array TreeNode} {i : UInt32} (hi : i.toNat < ns.size) (m j : UInt32) :
    (rd (paint ns i m) j).meta_ = if j = i then m else (rd ns j).meta_ := by
  rw [rd_paint _ _ _ _ hi]
  split <;> rfl

theorem paint_links (ns : Array TreeNode) (i m j : UInt32) :
    (rd (paint ns i m) j).left = (rd ns j).left ∧ (rd (paint ns i m) j).right = (rd ns j).right ∧
      (rd (paint ns i m) j).parent = (rd ns j).parent := by
  by_cases hi : i.toNat < ns.size
  · rw [rd_paint _ _ _ _ hi]
    split
    · rename_i e
      rw [e]
      exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · rw [paint_oob hi]
    exact ⟨rfl, rfl, rfl⟩

theorem paint_left (ns : Array TreeNode) (i m j : UInt32) :
    (rd (paint ns i m) j).left = (rd ns j).left := (paint_links ns i m j).1

theorem paint_right (ns : Array TreeNode) (i m j : UInt32) :
    (rd (paint ns i m) j).right = (rd ns j).right := (paint_links ns i m j).2.1

theorem paint_parent (ns : Array TreeNode) (i m j : UInt32) :
    (rd (paint ns i m) j).parent = (rd ns j).parent := (paint_links ns i m j).2.2

/-! ## What a step of the fix-up keeps -/

/-- A step from the tree `t` in `ns` to the tree `t'` in `ns'`: `t'` is
well-formed with the same in-order sequence; the size, keys, weights and
the header's cached leftmost element and count are kept; the count
invariant is kept; hooks outside the tree other than the header are
untouched. -/
structure Trans (ns ns' : Array TreeNode) (h : UInt32) (t t' : T) : Prop where
  tree : Tree ns' h t'
  inorder : t'.inorder = t.inorder
  kept : Kept ns ns' h
  counted : TreeRefinement.Counted ns t → (rd ns h).count = 0 → TreeRefinement.Counted ns' t'
  other : ∀ j, j ≠ h → j ∉ t.inorder → rd ns' j = rd ns j

theorem Trans.trans {a b c : Array TreeNode} {h : UInt32} {t1 t2 t3 : T} (h1 : Trans a b h t1 t2)
    (h2 : Trans b c h t2 t3) : Trans a c h t1 t3 :=
  ⟨h2.tree, h2.inorder.trans h1.inorder, h1.kept.trans h2.kept,
    fun hc h0 => h2.counted (h1.counted hc h0) (by rw [h1.kept.hcount]; exact h0),
    fun j hj hn => (h2.other j hj (by rw [h1.inorder]; exact hn)).trans (h1.other j hj hn)⟩

theorem Trans.paint {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t) {i : UInt32}
    (hi : i = h ∨ i ∈ t.inorder) (m : UInt32) : Trans ns (paint ns i m) h t t := by
  have hsz := tree_mem ht hi
  have hr := Recolored.paint hsz m
  refine ⟨hr.tree ht, rfl, hr.kept h, fun hc _ => hr.counted hc, fun j hj hn => ?_⟩
  rw [rd_paint _ _ _ _ hsz, if_neg]
  intro e
  rcases hi with e2 | e2
  · exact hj (e.trans e2)
  · exact hn (by rw [e]; exact e2)

theorem Trans.rotL {ns : Array TreeNode} {h : UInt32} {c : List Frame} {a b g : T} {x y : UInt32}
    (ht : Tree ns h (plug c (.node a x (.node b y g)))) :
    Trans ns (rotL ns x) h (plug c (.node a x (.node b y g))) (plug c (.node (.node a x b) y g)) ∧
      ∀ j, (rd (rotL ns x) j).meta_ = (rd ns j).meta_ := by
  obtain ⟨h1, h2, h3, h4⟩ := rotL_tree ht
  obtain ⟨_, _, _, _, hxp⟩ := node_at ht
  obtain ⟨_, _, hyl, _, _⟩ := node_at (c := .R a x :: c) (l := b) (i := y) (r := g) ht
  refine ⟨⟨h1, by simp [inorder_plug, T.inorder], h3, h4, fun j hj hn => ?_⟩,
    fun j => by rw [h2, rotLAt_meta]⟩
  rw [h2]
  refine rotLAt_other ns ?_ ?_ ?_ ?_
  · exact fun e => hn (by rw [e]; exact mem_plug_sub (by simp [T.inorder]))
  · exact fun e => hn (by rw [e]; exact mem_plug_sub (by simp [T.inorder]))
  · rw [hyl]
    rcases rootIdx_mem h b with e | e
    · rw [e]; exact hj
    · exact fun e2 => hn (by rw [e2]; exact mem_plug_sub (by simp [T.inorder, e]))
  · rw [hxp]
    rcases topIdx_mem h c with e | e
    · rw [e]; exact hj
    · exact fun e2 => hn (by rw [e2]; exact mem_plug_ctx e)

theorem Trans.rotR {ns : Array TreeNode} {h : UInt32} {c : List Frame} {a b g : T} {x y : UInt32}
    (ht : Tree ns h (plug c (.node (.node a y b) x g))) :
    Trans ns (rotR ns x) h (plug c (.node (.node a y b) x g)) (plug c (.node a y (.node b x g))) ∧
      ∀ j, (rd (rotR ns x) j).meta_ = (rd ns j).meta_ := by
  obtain ⟨h1, h2, h3, h4⟩ := rotR_tree ht
  obtain ⟨_, _, _, _, hxp⟩ := node_at ht
  obtain ⟨_, _, _, hyr, _⟩ := node_at (c := .L x g :: c) (l := a) (i := y) (r := b) ht
  refine ⟨⟨h1, by simp [inorder_plug, T.inorder], h3, h4, fun j hj hn => ?_⟩,
    fun j => by rw [h2, rotRAt_meta]⟩
  rw [h2]
  refine rotRAt_other ns ?_ ?_ ?_ ?_
  · exact fun e => hn (by rw [e]; exact mem_plug_sub (by simp [T.inorder]))
  · exact fun e => hn (by rw [e]; exact mem_plug_sub (by simp [T.inorder]))
  · rw [hyr]
    rcases rootIdx_mem h b with e | e
    · rw [e]; exact hj
    · exact fun e2 => hn (by rw [e2]; exact mem_plug_sub (by simp [T.inorder, e]))
  · rw [hxp]
    rcases topIdx_mem h c with e | e
    · rw [e]; exact hj
    · exact fun e2 => hn (by rw [e2]; exact mem_plug_ctx e)

/-! ## Colors -/

theorem ctx_weaken {ns : Array TreeNode} {c : List Frame} {n : Nat}
    (hc : CtxColored ns c n true) : CtxColored ns c n false := by
  cases c with
  | nil => trivial
  | cons f c =>
    obtain ⟨h1, h2, h3, h4⟩ := ctx_black_parent hc
    exact ctx_cons.mpr ⟨h1, h2, Or.inl ⟨h3, h4⟩⟩

/-- The root of a tree stays black when the colors of the context are kept
and, if the context is empty, the new subtree is black-rooted whenever the
old one was. -/
theorem black_plug_root {ns ns' : Array TreeNode} : ∀ (c : List Frame) (s s' : T),
    (∀ j ∈ before c ++ after c, (rd ns' j).meta_ = (rd ns j).meta_) → Black ns (plug c s) →
    (c = [] → Black ns s → Black ns' s') → Black ns' (plug c s') := by
  intro c
  induction c with
  | nil => intro s s' _ hb hs; exact hs rfl hb
  | cons f c ih =>
    intro s s' hm hb _
    rw [plug_cons] at hb ⊢
    exact ih (plug [f] s) (plug [f] s') (fun j hj => hm j (ctx_mono hj)) hb
      (fun _ hb2 => (black_frame f s').mpr (by
        rw [hm _ (idx_sub f c)]; exact (black_frame f s).mp hb2))

theorem redBlack_congr {ns ns' : Array TreeNode} {h : UInt32} {t : T}
    (hm : ∀ j, (rd ns' j).meta_ = (rd ns j).meta_) (hrb : RedBlack ns h t) : RedBlack ns' h t :=
  ⟨by rw [hm]; exact hrb.header, (black_congr (fun j _ => hm j)).mpr hrb.root,
    colored_congr (fun j _ => hm j) hrb.colored⟩

/-- Painting a black hook black changes no color. -/
theorem redBlack_paint_black {ns : Array TreeNode} {h : UInt32} {t : T} {x : UInt32}
    (hrb : RedBlack ns h t) (hx : (rd ns x).meta_ = 0) : RedBlack (paint ns x 0) h t := by
  refine redBlack_congr (fun j => ?_) hrb
  by_cases hi : x.toNat < ns.size
  · rw [meta_paint hi]
    split
    · rename_i e
      rw [e, hx]
    · rfl
  · rw [paint_oob hi]

/-- The subtree at the position that is one black hook short: black-rooted
and colored with black height `n`, or red-rooted with two colored subtrees
of black height `n` (painting its root black then repairs the tree). -/
def Short (ns : Array TreeNode) (s : T) (n : Nat) : Prop :=
  (Black ns s ∧ Colored ns s ∧ bh ns s = n) ∨
    (∃ l i r, s = .node l i r ∧ (rd ns i).meta_ = 1 ∧ Colored ns l ∧ Colored ns r ∧
      bh ns l = n ∧ bh ns r = n)

theorem red_distinct {BC AC L R : List UInt32} {i : UInt32}
    (hn : (BC ++ ((L ++ i :: R) ++ AC)).Nodup) :
    ∀ j, j ∈ L ∨ j ∈ R ∨ j ∈ BC ++ AC → j ≠ i := by
  grind

/-- A red hook at the short position: painting it black gives the
red-black coloring. -/
theorem exit_red {ns : Array TreeNode} {h : UInt32} {C : List Frame} {l r : T} {i : UInt32}
    {n : Nat} (ht : Tree ns h (plug C (.node l i r))) (hm0 : (rd ns h).meta_ = 0)
    (hl : Colored ns l) (hr : Colored ns r) (hln : bh ns l = n) (hrn : bh ns r = n)
    (hctx : CtxColored ns C (n + 1) false) (hroot : C ≠ [] → Black ns (plug C (.node l i r))) :
    RedBlack (paint ns i 0) h (plug C (.node l i r)) := by
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  have hd := red_distinct hn
  obtain ⟨hih, hisz, _⟩ := node_at ht
  have hon : (rd (paint ns i 0) i).meta_ = 0 := by rw [meta_paint hisz, if_pos rfl]
  have hoff : ∀ j, j ≠ i → (rd (paint ns i 0) j).meta_ = (rd ns j).meta_ :=
    fun j hj => by rw [meta_paint hisz, if_neg hj]
  generalize paint ns i 0 = n2 at hon hoff ⊢
  have hl' : ∀ j ∈ l.inorder, (rd n2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inl hj))
  have hr' : ∀ j ∈ r.inorder, (rd n2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inl hj)))
  have hC' : ∀ j ∈ before C ++ after C, (rd n2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr hj)))
  have hX : Colored n2 (.node l i r) :=
    colored_node.mpr ⟨Or.inl hon, by rw [bh_congr hl', bh_congr hr', hln, hrn],
      colored_congr hl' hl, colored_congr hr' hr⟩
  have hXn : bh n2 (.node l i r) = n + 1 := by rw [bh_node, hon, if_pos rfl, bh_congr hl', hln]
  refine ⟨by rw [hoff h hih.symm]; exact hm0, ?_,
    colored_plug C _ (n + 1) false hX hXn (fun _ => black_node.mpr hon) (ctx_congr hC' hctx)⟩
  by_cases hC : C = []
  · subst hC
    exact black_node.mpr hon
  · exact black_plug_root C _ _ hC' (hroot hC) (fun e => absurd e hC)

/-! ## The black sibling -/

/-- The state in which the sibling of the short position is black: the
frame `f` above the short subtree `S` carries the sibling `node a w b`
with `w` black, and everything has the black height the short position
lacks one of. -/
structure BS (ns : Array TreeNode) (h : UInt32) (C1 : List Frame) (f : Frame) (S a : T)
    (w : UInt32) (b : T) (n : Nat) : Prop where
  tree : Tree ns h (plug (f :: C1) S)
  hsib : sib f = .node a w b
  hdr : (rd ns h).meta_ = 0
  sB : Black ns S
  sC : Colored ns S
  sn : bh ns S = n
  w0 : (rd ns w).meta_ = 0
  aC : Colored ns a
  an : bh ns a = n
  bC : Colored ns b
  bn : bh ns b = n
  ctx : ((rd ns f.idx).meta_ = 0 ∧ CtxColored ns C1 (n + 2) false) ∨
    ((rd ns f.idx).meta_ = 1 ∧ CtxColored ns C1 (n + 1) true)
  root : Black ns (plug (f :: C1) S)

theorem move_distinct {f : Frame} {C1 : List Frame} {X A B : List UInt32} {w : UInt32}
    (hs : (sib f).inorder = A ++ w :: B)
    (hn : (before (f :: C1) ++ (X ++ after (f :: C1))).Nodup) :
    w ≠ f.idx ∧ ∀ j, j ∈ X ∨ j ∈ A ∨ j ∈ B ∨ j ∈ before C1 ++ after C1 → j ≠ w := by
  obtain ⟨_, _, a2, a3, a4⟩ := frame_split hn
  rw [hs] at a2 a3 a4
  have a5 := a4 w (by simp)
  generalize f.idx = p at a2
  constructor
  · grind
  · grind

/-- Both nephews black: the sibling is painted red and the short position
moves up to the parent. -/
theorem move_spec {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {f : Frame} {S a b : T}
    {w : UInt32} {n : Nat} (hb : BS ns h C1 f S a w b n) (hab : Black ns a) (hbb : Black ns b) :
    Trans ns (paint ns w 1) h (plug (f :: C1) S) (plug (f :: C1) S) ∧
      (rd (paint ns w 1) h).meta_ = 0 ∧
      (rd (paint ns w 1) f.idx).meta_ = (rd ns f.idx).meta_ ∧
      ∃ n', Short (paint ns w 1) (plug [f] S) n' ∧ CtxColored (paint ns w 1) C1 (n' + 1) false ∧
        (C1 ≠ [] → Black (paint ns w 1) (plug C1 (plug [f] S))) := by
  have hn := hb.tree.nodup
  rw [inorder_plug] at hn
  obtain ⟨hwf, hd⟩ := move_distinct (A := a.inorder) (B := b.inorder) (by rw [hb.hsib]; rfl) hn
  have hwt : w ∈ (plug (f :: C1) S).inorder := by
    rw [inorder_plug, frame_mem]
    right; left
    rw [hb.hsib]
    simp [T.inorder]
  have hws := shape_mem hb.tree.shape w hwt
  have hw1 : (rd (paint ns w 1) w).meta_ = 1 := by rw [meta_paint hws.2, if_pos rfl]
  have hoff : ∀ j, j ≠ w → (rd (paint ns w 1) j).meta_ = (rd ns j).meta_ :=
    fun j hj => by rw [meta_paint hws.2, if_neg hj]
  have htr := Trans.paint hb.tree (Or.inr hwt) 1
  generalize paint ns w 1 = n1 at hw1 hoff htr ⊢
  have hS' : ∀ j ∈ S.inorder, (rd n1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inl hj))
  have ha' : ∀ j ∈ a.inorder, (rd n1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inl hj)))
  have hb' : ∀ j ∈ b.inorder, (rd n1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inl hj))))
  have hC' : ∀ j ∈ before C1 ++ after C1, (rd n1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inr hj))))
  have hW : Colored n1 (sib f) ∧ bh n1 (sib f) = n := by
    rw [hb.hsib]
    exact ⟨colored_node.mpr ⟨Or.inr ⟨hw1, (black_congr ha').mpr hab, (black_congr hb').mpr hbb⟩,
      by rw [bh_congr ha', bh_congr hb', hb.an, hb.bn], colored_congr ha' hb.aC,
      colored_congr hb' hb.bC⟩, by rw [bh_node, hw1, if_neg one_ne_zero, Nat.add_zero, bh_congr ha', hb.an]⟩
  have hSn : bh n1 S = n := by rw [bh_congr hS', hb.sn]
  have hSc : Colored n1 S := colored_congr hS' hb.sC
  have he : bh n1 S = bh n1 (sib f) := by rw [hSn, hW.2]
  have hfi : (rd n1 f.idx).meta_ = (rd ns f.idx).meta_ := hoff _ hwf.symm
  have hroot : C1 ≠ [] → Black n1 (plug C1 (plug [f] S)) := fun hne =>
    black_plug_root C1 (plug [f] S) (plug [f] S) hC' (by rw [← plug_cons]; exact hb.root)
      (fun e => absurd e hne)
  refine ⟨htr, by rw [hoff h hws.1.symm]; exact hb.hdr, hfi, ?_⟩
  rcases hb.ctx with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact ⟨n + 1, Or.inl ⟨(black_frame f S).mpr (by rw [hfi]; exact k1),
      (colored_frame n1 f S).mpr ⟨Or.inl (by rw [hfi]; exact k1), he, hSc, hW.1⟩,
      by rw [bh_frame f S he, hSn, hfi, if_pos k1]⟩, ctx_congr hC' k2, hroot⟩
  · refine ⟨n, Or.inr ?_, ctx_weaken (ctx_congr hC' k2), hroot⟩
    rw [← hfi] at k1
    cases f with
    | L j r => exact ⟨S, j, r, rfl, k1, hSc, hW.1, hSn, hW.2⟩
    | R l j => exact ⟨l, j, S, rfl, k1, hW.1, hSc, hW.2, hSn⟩

/-! ## One iteration: what it returns -/

/-- The result of one iteration at the short position with root index `x`
and parent `xp`: either the tree has the red-black coloring and the loop
stops, or the short position is the root of a subtree `S'` in a context
`C'`, at which the loop goes on. -/
def Iter (ns : Array TreeNode) (h : UInt32) (t : T) (x xp : UInt32) (fuel : Nat)
    (res : Option (Array TreeNode × UInt32 × UInt32 × Bool)) : Prop :=
  (∃ ns2 t2, res = some (ns2, x, xp, false) ∧ Trans ns ns2 h t t2 ∧ RedBlack ns2 h t2 ∧
      (rd ns2 x).meta_ = 0) ∨
    (∃ ns2 C' S' n', res = some (ns2, rootIdx h S', (rd ns2 (rootIdx h S')).parent, true) ∧
      Trans ns ns2 h t (plug C' S') ∧ (rd ns2 h).meta_ = 0 ∧ Short ns2 S' n' ∧
      CtxColored ns2 C' (n' + 1) false ∧ (C' ≠ [] → Black ns2 (plug C' S')) ∧
      (rd ns2 (rootIdx h S')).parent = topIdx h C' ∧ (Black ns2 S' → C'.length + 1 < fuel))

theorem Iter.pre {ns ns1 : Array TreeNode} {h : UInt32} {t t1 : T} {x xp : UInt32} {fuel : Nat}
    {res : Option (Array TreeNode × UInt32 × UInt32 × Bool)} (htr : Trans ns ns1 h t t1)
    (hi : Iter ns1 h t1 x xp fuel res) : Iter ns h t x xp fuel res := by
  rcases hi with ⟨ns2, t2, e, h1, h2⟩ | ⟨ns2, C', S', n', e, h1, h2⟩
  · exact Or.inl ⟨ns2, t2, e, htr.trans h1, h2⟩
  · exact Or.inr ⟨ns2, C', S', n', e, htr.trans h1, h2⟩

/-! ## The left side -/

theorem far_distinct_L {BC AC S A B1 B2 : List UInt32} {xp w wb : UInt32}
    (hn : (BC ++ ((S ++ xp :: (A ++ w :: (B1 ++ wb :: B2))) ++ AC)).Nodup) :
    xp ≠ w ∧ xp ≠ wb ∧ w ≠ wb ∧
      ∀ j, j ∈ S ∨ j ∈ A ∨ j ∈ B1 ∨ j ∈ B2 ∨ j ∈ BC ++ AC → j ≠ xp ∧ j ≠ w ∧ j ≠ wb := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem near_distinct_L {BC AC S A1 A2 B : List UInt32} {xp wa w : UInt32}
    (hn : (BC ++ ((S ++ xp :: ((A1 ++ wa :: A2) ++ w :: B)) ++ AC)).Nodup) :
    xp ≠ wa ∧ xp ≠ w ∧ wa ≠ w ∧
      ∀ j, j ∈ S ∨ j ∈ A1 ∨ j ∈ A2 ∨ j ∈ B ∨ j ∈ BC ++ AC → j ≠ xp ∧ j ≠ wa ∧ j ≠ w := by
  have e : (A1 ++ wa :: A2) ++ w :: B = A1 ++ wa :: (A2 ++ w :: B) := by simp
  rw [e] at hn
  exact far_distinct_L hn

/-- The far nephew is red: recolor, rotate left at the parent, done. -/
theorem farL {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a b1 b2 : T}
    {xp w wb : UInt32} {n : Nat}
    (hb : BS ns h C1 (.L xp (.node a w (.node b1 wb b2))) S a w (.node b1 wb b2) n)
    (hwb : (rd ns wb).meta_ = 1) (ns2 : Array TreeNode)
    (e : ns2 = rotL (paint (paint (paint ns w (rd ns xp).meta_) xp 0) wb 0) xp) :
    Trans ns ns2 h (plug C1 (.node S xp (.node a w (.node b1 wb b2))))
        (plug C1 (.node (.node S xp a) w (.node b1 wb b2))) ∧
      RedBlack ns2 h (plug C1 (.node (.node S xp a) w (.node b1 wb b2))) ∧
      (rd ns2 (rootIdx h S)).meta_ = 0 := by
  have ht : Tree ns h (plug C1 (.node S xp (.node a w (.node b1 wb b2)))) := hb.tree
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨d1, d2, d3, hd⟩ := far_distinct_L hn
  have hxps := shape_mem ht.shape xp (mem_plug_sub (by simp [T.inorder]))
  have hws := shape_mem ht.shape w (mem_plug_sub (by simp [T.inorder]))
  have hwbs := shape_mem ht.shape wb (mem_plug_sub (by simp [T.inorder]))
  have T1 := Trans.paint (i := w) ht (Or.inr (mem_plug_sub (by simp [T.inorder]))) (rd ns xp).meta_
  have T2 := Trans.paint (i := xp) T1.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  have T3 := Trans.paint (i := wb) T2.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  obtain ⟨T4, hm4⟩ := Trans.rotL T3.tree
  have htr := ((T1.trans T2).trans T3).trans T4
  have hm : ∀ j, (rd ns2 j).meta_ = if j = wb then 0 else if j = xp then 0 else
      if j = w then (rd ns xp).meta_ else (rd ns j).meta_ := by
    intro j
    rw [e, hm4, meta_paint (by rw [size_paint, size_paint]; exact hwbs.2),
      meta_paint (by rw [size_paint]; exact hxps.2), meta_paint hws.2]
  rw [← e] at htr
  have hwb2 : (rd ns2 wb).meta_ = 0 := by rw [hm, if_pos rfl]
  have hxp2 : (rd ns2 xp).meta_ = 0 := by rw [hm, if_neg d2, if_pos rfl]
  have hw2 : (rd ns2 w).meta_ = (rd ns xp).meta_ := by
    rw [hm, if_neg d3, if_neg d1.symm, if_pos rfl]
  have hoff : ∀ j, j ≠ xp → j ≠ w → j ≠ wb → (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j h1 h2 h3 => by rw [hm, if_neg h3, if_neg h1, if_neg h2]
  have hp : ∀ j, j ∈ S.inorder ∨ j ∈ a.inorder ∨ j ∈ b1.inorder ∨ j ∈ b2.inorder ∨
      j ∈ before C1 ++ after C1 → (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j hj).1 (hd j hj).2.1 (hd j hj).2.2
  have hS' : ∀ j ∈ S.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ := fun j hj => hp j (Or.inl hj)
  have ha' : ∀ j ∈ a.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inl hj))
  have hb1' : ∀ j ∈ b1.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inl hj)))
  have hb2' : ∀ j ∈ b2.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inl hj))))
  have hC' : ∀ j ∈ before C1 ++ after C1, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inr hj))))
  have hh2 : (rd ns2 h).meta_ = 0 := by
    rw [hoff h hxps.1.symm hws.1.symm hwbs.1.symm]; exact hb.hdr
  obtain ⟨_, _, k3, k4, k5, k6⟩ := red_node hwb hb.bC hb.bn
  have hL : Colored ns2 (.node S xp a) :=
    colored_node.mpr ⟨Or.inl hxp2, by rw [bh_congr hS', bh_congr ha', hb.sn, hb.an],
      colored_congr hS' hb.sC, colored_congr ha' hb.aC⟩
  have hLn : bh ns2 (.node S xp a) = n + 1 := by
    rw [bh_node, hxp2, if_pos rfl, bh_congr hS', hb.sn]
  have hR : Colored ns2 (.node b1 wb b2) :=
    colored_node.mpr ⟨Or.inl hwb2, by rw [bh_congr hb1', bh_congr hb2', k3, k4],
      colored_congr hb1' k5, colored_congr hb2' k6⟩
  have hRn : bh ns2 (.node b1 wb b2) = n + 1 := by
    rw [bh_node, hwb2, if_pos rfl, bh_congr hb1', k3]
  have hx0 : (rd ns2 (rootIdx h S)).meta_ = 0 := by
    have h0 := (black_rootIdx hb.hdr S).mp hb.sB
    rcases rootIdx_mem h S with e2 | e2
    · rw [e2]; exact hh2
    · rw [hp _ (Or.inl e2)]; exact h0
  refine ⟨htr, ⟨hh2, ?_, ?_⟩, hx0⟩
  · exact black_plug_root C1 (.node S xp (.node a w (.node b1 wb b2))) _ hC' hb.root
      (fun _ hbk => black_node.mpr (by rw [hw2]; exact black_node.mp hbk))
  · rcases hb.ctx with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have k1' : (rd ns xp).meta_ = 0 := k1
      rw [k1'] at hw2
      exact colored_plug C1 _ (n + 2) false
        (colored_node.mpr ⟨Or.inl hw2, by rw [hLn, hRn], hL, hR⟩)
        (by rw [bh_node, hw2, if_pos rfl, hLn]) (fun _ => black_node.mpr hw2) (ctx_congr hC' k2)
    · have k1' : (rd ns xp).meta_ = 1 := k1
      rw [k1'] at hw2
      exact colored_plug C1 _ (n + 1) true
        (colored_node.mpr ⟨Or.inr ⟨hw2, black_node.mpr hxp2, black_node.mpr hwb2⟩,
          by rw [hLn, hRn], hL, hR⟩)
        (by rw [bh_node, hw2, if_neg one_ne_zero, Nat.add_zero, hLn]) (fun e => by cases e)
        (ctx_congr hC' k2)

/-- The far nephew is black and the near one red: recolor and rotate right
at the sibling, which makes the far nephew red. -/
theorem nearL {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a1 a2 b : T}
    {xp wa w : UInt32} {n : Nat}
    (hb : BS ns h C1 (.L xp (.node (.node a1 wa a2) w b)) S (.node a1 wa a2) w b n)
    (hwa : (rd ns wa).meta_ = 1) (hbb : Black ns b) (ns1 : Array TreeNode)
    (e : ns1 = rotR (paint (paint ns wa 0) w 1) w) :
    Trans ns ns1 h (plug C1 (.node S xp (.node (.node a1 wa a2) w b)))
        (plug C1 (.node S xp (.node a1 wa (.node a2 w b)))) ∧
      BS ns1 h C1 (.L xp (.node a1 wa (.node a2 w b))) S a1 wa (.node a2 w b) n ∧
      (rd ns1 w).meta_ = 1 := by
  have ht : Tree ns h (plug C1 (.node S xp (.node (.node a1 wa a2) w b))) := hb.tree
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨d1, d2, d3, hd⟩ := near_distinct_L hn
  have hws := shape_mem ht.shape w (mem_plug_sub (by simp [T.inorder]))
  have hwas := shape_mem ht.shape wa (mem_plug_sub (by simp [T.inorder]))
  have T1 := Trans.paint (i := wa) ht (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  have T2 := Trans.paint (i := w) T1.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 1
  obtain ⟨T3, hm3⟩ := Trans.rotR (c := .R S xp :: C1) (a := a1) (y := wa) (b := a2) (x := w)
    (g := b) T2.tree
  have htr : Trans ns ns1 h (plug C1 (.node S xp (.node (.node a1 wa a2) w b)))
      (plug C1 (.node S xp (.node a1 wa (.node a2 w b)))) := by
    rw [e]; exact (T1.trans T2).trans T3
  have hm : ∀ j, (rd ns1 j).meta_ = if j = w then 1 else if j = wa then 0 else (rd ns j).meta_ := by
    intro j
    rw [e, hm3, meta_paint (by rw [size_paint]; exact hws.2), meta_paint hwas.2]
  have hw1 : (rd ns1 w).meta_ = 1 := by rw [hm, if_pos rfl]
  have hwa1 : (rd ns1 wa).meta_ = 0 := by rw [hm, if_neg d3, if_pos rfl]
  have hoff : ∀ j, j ≠ wa → j ≠ w → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j h1 h2 => by rw [hm, if_neg h2, if_neg h1]
  have hp : ∀ j, j ∈ S.inorder ∨ j ∈ a1.inorder ∨ j ∈ a2.inorder ∨ j ∈ b.inorder ∨
      j ∈ before C1 ++ after C1 → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j hj).2.1 (hd j hj).2.2
  have hS' : ∀ j ∈ S.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ := fun j hj => hp j (Or.inl hj)
  have ha1' : ∀ j ∈ a1.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inl hj))
  have ha2' : ∀ j ∈ a2.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inl hj)))
  have hb' : ∀ j ∈ b.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inl hj))))
  have hC' : ∀ j ∈ before C1 ++ after C1, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inr hj))))
  have hxp1 : (rd ns1 xp).meta_ = (rd ns xp).meta_ := hoff xp d1 d2
  obtain ⟨_, k2, k3, k4, k5, k6⟩ := red_node hwa hb.aC hb.an
  refine ⟨htr, ⟨htr.tree, rfl, ?_, (black_congr hS').mpr hb.sB, colored_congr hS' hb.sC,
    by rw [bh_congr hS', hb.sn], hwa1, colored_congr ha1' k5, by rw [bh_congr ha1', k3],
    ?_, ?_, ?_, ?_⟩, hw1⟩
  · rw [hoff h hwas.1.symm hws.1.symm]; exact hb.hdr
  · exact colored_node.mpr ⟨Or.inr ⟨hw1, (black_congr ha2').mpr k2, (black_congr hb').mpr hbb⟩,
      by rw [bh_congr ha2', bh_congr hb', k4, hb.bn], colored_congr ha2' k6,
      colored_congr hb' hb.bC⟩
  · rw [bh_node, hw1, if_neg one_ne_zero, Nat.add_zero, bh_congr ha2', k4]
  · show ((rd ns1 xp).meta_ = 0 ∧ _) ∨ ((rd ns1 xp).meta_ = 1 ∧ _)
    rw [hxp1]
    exact hb.ctx.imp (fun k => ⟨k.1, ctx_congr hC' k.2⟩) (fun k => ⟨k.1, ctx_congr hC' k.2⟩)
  · exact black_plug_root C1 (.node S xp (.node (.node a1 wa a2) w b)) _ hC' hb.root
      (fun _ hbk => black_node.mpr (by rw [hxp1]; exact black_node.mp hbk))

/-- The sibling is red: recolor and rotate left at the parent. The short
position keeps its subtree; its context gains a frame and its sibling is
now black, under a red parent. -/
theorem normL_red {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a1 a2 b : T}
    {xp wa w : UInt32} {n : Nat}
    (ht : Tree ns h (plug C1 (.node S xp (.node (.node a1 wa a2) w b))))
    (hm0 : (rd ns h).meta_ = 0) (hSB : Black ns S) (hSC : Colored ns S) (hSn : bh ns S = n)
    (hwa : (rd ns wa).meta_ = 0) (haC : Colored ns (.node a1 wa a2))
    (han : bh ns (.node a1 wa a2) = n + 1) (hbC : Colored ns b) (hbn : bh ns b = n + 1)
    (hctx : CtxColored ns C1 (n + 2) false)
    (hroot : Black ns (plug C1 (.node S xp (.node (.node a1 wa a2) w b))))
    (ns1 : Array TreeNode) (e : ns1 = rotL (paint (paint ns w 0) xp 1) xp) :
    Trans ns ns1 h (plug C1 (.node S xp (.node (.node a1 wa a2) w b)))
        (plug (.L xp (.node a1 wa a2) :: .L w b :: C1) S) ∧
      BS ns1 h (.L w b :: C1) (.L xp (.node a1 wa a2)) S a1 wa a2 n ∧
      (rd ns1 xp).meta_ = 1 := by
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨d1, d2, d3, hd⟩ := near_distinct_L hn
  have hxps := shape_mem ht.shape xp (mem_plug_sub (by simp [T.inorder]))
  have hws := shape_mem ht.shape w (mem_plug_sub (by simp [T.inorder]))
  have T1 := Trans.paint (i := w) ht (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  have T2 := Trans.paint (i := xp) T1.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 1
  obtain ⟨T3, hm3⟩ := Trans.rotL (c := C1) (a := S) (x := xp) (b := .node a1 wa a2) (y := w)
    (g := b) T2.tree
  have htr : Trans ns ns1 h (plug C1 (.node S xp (.node (.node a1 wa a2) w b)))
      (plug C1 (.node (.node S xp (.node a1 wa a2)) w b)) := by
    rw [e]; exact (T1.trans T2).trans T3
  have hm : ∀ j, (rd ns1 j).meta_ = if j = xp then 1 else if j = w then 0 else (rd ns j).meta_ := by
    intro j
    rw [e, hm3, meta_paint (by rw [size_paint]; exact hxps.2), meta_paint hws.2]
  have hxp1 : (rd ns1 xp).meta_ = 1 := by rw [hm, if_pos rfl]
  have hw1 : (rd ns1 w).meta_ = 0 := by rw [hm, if_neg d2.symm, if_pos rfl]
  have hoff : ∀ j, j ≠ xp → j ≠ w → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j h1 h2 => by rw [hm, if_neg h1, if_neg h2]
  have hp : ∀ j, j ∈ S.inorder ∨ j ∈ a1.inorder ∨ j ∈ a2.inorder ∨ j ∈ b.inorder ∨
      j ∈ before C1 ++ after C1 → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j hj).1 (hd j hj).2.2
  have hS' : ∀ j ∈ S.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ := fun j hj => hp j (Or.inl hj)
  have ha1' : ∀ j ∈ a1.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inl hj))
  have ha2' : ∀ j ∈ a2.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inl hj)))
  have hb' : ∀ j ∈ b.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inl hj))))
  have hC' : ∀ j ∈ before C1 ++ after C1, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inr hj))))
  obtain ⟨_, q2, q3, q4⟩ := colored_node.mp haC
  rw [bh_node, hwa, if_pos rfl] at han
  have ha1n : bh ns a1 = n := by omega
  refine ⟨htr, ⟨htr.tree, rfl, ?_, (black_congr hS').mpr hSB, colored_congr hS' hSC,
    by rw [bh_congr hS', hSn], by rw [hoff wa d1.symm d3]; exact hwa, colored_congr ha1' q3,
    by rw [bh_congr ha1', ha1n], colored_congr ha2' q4, by rw [bh_congr ha2', ← q2, ha1n],
    ?_, ?_⟩, hxp1⟩
  · rw [hoff h hxps.1.symm hws.1.symm]; exact hm0
  · have hbn1 : bh ns1 b = n + 1 := by rw [bh_congr hb']; exact hbn
    exact Or.inr ⟨hxp1, ctx_cons.mpr ⟨colored_congr hb' hbC, hbn1,
      Or.inl ⟨hw1, ctx_congr hC' hctx⟩⟩⟩
  · exact black_plug_root C1 (.node S xp (.node (.node a1 wa a2) w b))
      (.node (.node S xp (.node a1 wa a2)) w b) hC' hroot (fun _ _ => black_node.mpr hw1)

/-- **The black-sibling part of an iteration on the left side.** -/
theorem caseL_spec {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a b : T}
    {xp w : UInt32} {n : Nat} (hb : BS ns h C1 (.L xp (.node a w b)) S a w b n) (fuel : Nat)
    (hf : (rd ns xp).meta_ = 0 → C1.length + 1 < fuel) :
    Iter ns h (plug C1 (.node S xp (.node a w b))) (rootIdx h S) xp fuel
      (caseL ns (rootIdx h S) xp true w fuel) := by
  have ht : Tree ns h (plug C1 (.node S xp (.node a w b))) := hb.tree
  obtain ⟨_, _, hwl, hwr, _⟩ := node_at (c := .R S xp :: C1) (l := a) (i := w) (r := b) ht
  have ha0 := black_rootIdx hb.hdr a
  have hb0 := black_rootIdx hb.hdr b
  by_cases hbb : Black ns b
  · by_cases hab : Black ns a
    · obtain ⟨htr, hh, hfi, n', hsh, hcx, hrt⟩ := move_spec hb hab hbb
      have hxpp := (node_at (c := C1) (l := S) (i := xp) (r := .node a w b) htr.tree).2.2.2.2
      refine Or.inr ⟨paint ns w 1, C1, .node S xp (.node a w b), n', ?_, htr, hh, hsh, hcx, hrt,
        hxpp, fun hk => hf (hfi.symm.trans hk)⟩
      unfold caseL
      simp only [getD_rd, set_paint]
      simp only [hwl, hwr, ha0.mp hab, hb0.mp hbb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rfl
    · cases a with
      | nil => exact absurd trivial hab
      | node a1 wa a2 =>
        have hwa : (rd ns wa).meta_ = 1 := by
          rcases (colored_node.mp hb.aC).1 with k | k
          · exact absurd (black_node.mpr k) hab
          · exact k.1
        obtain ⟨htr1, hb1, hw1⟩ := nearL hb hwa hbb _ rfl
        obtain ⟨htr2, hrb2, hx2⟩ := farL hb1 hw1 _ rfl
        have hxr1 : (rd (rotR (paint (paint ns wa 0) w 1) w) xp).right = wa :=
          (node_at (c := C1) (l := S) (i := xp) (r := .node a1 wa (.node a2 w b))
            htr1.tree).2.2.2.1
        have hwar1 : (rd (rotR (paint (paint ns wa 0) w 1) w) wa).right = w :=
          (node_at (c := .R S xp :: C1) (l := a1) (i := wa) (r := .node a2 w b)
            htr1.tree).2.2.2.1
        have hwl' : (rd ns w).left = wa := hwl
        refine Or.inl ⟨_, _, ?_, htr1.trans htr2, hrb2, hx2⟩
        unfold caseL
        simp only [getD_rd, set_paint]
        simp only [hwl', hwr, hb0.mp hbb, hwa, one_beq_zero, Bool.false_and, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte, tree_rotate_right_eq, tree_rotate_left_eq, bind,
          Option.bind, pure, hxr1, paint_right, hwar1]
  · cases b with
    | nil => exact absurd trivial hbb
    | node b1 wb b2 =>
      have hwb : (rd ns wb).meta_ = 1 := by
        rcases (colored_node.mp hb.bC).1 with k | k
        · exact absurd (black_node.mpr k) hbb
        · exact k.1
      obtain ⟨htr2, hrb2, hx2⟩ := farL hb hwb _ rfl
      have hwr' : (rd ns w).right = wb := hwr
      refine Or.inl ⟨_, _, ?_, htr2, hrb2, hx2⟩
      unfold caseL
      simp only [getD_rd, set_paint]
      simp only [hwr', hwb, one_beq_zero, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        tree_rotate_left_eq, bind, Option.bind, pure, paint_right]

/-- **One iteration on the left side.** -/
theorem sideL_spec {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S W : T} {xp : UInt32}
    {n : Nat} (ht : Tree ns h (plug C1 (.node S xp W))) (hm0 : (rd ns h).meta_ = 0)
    (hSB : Black ns S) (hSC : Colored ns S) (hSn : bh ns S = n)
    (hctx : CtxColored ns (.L xp W :: C1) (n + 1) false)
    (hroot : Black ns (plug C1 (.node S xp W))) (fuel : Nat) (hf : C1.length + 1 < fuel) :
    Iter ns h (plug C1 (.node S xp W)) (rootIdx h S) xp fuel
      (do
        let (nodes, w) ← normL ns xp (rd ns xp).right fuel
        caseL nodes (rootIdx h S) xp true w fuel) := by
  obtain ⟨hWC, hWn, hdis⟩ := ctx_cons.mp hctx
  have hWC' : Colored ns W := hWC
  have hWn' : bh ns W = n + 1 := hWn
  cases W with
  | nil => simp [bh] at hWn'
  | node a w b =>
    have hxr : (rd ns xp).right = w := (node_at ht).2.2.2.1
    rw [hxr]
    obtain ⟨q1, q2, q3, q4⟩ := colored_node.mp hWC'
    by_cases hw : (rd ns w).meta_ = 1
    · obtain ⟨r1, _, r3, r4, r5, r6⟩ := red_node hw hWC' hWn'
      have hc2 : CtxColored ns C1 (n + 2) false := by
        rcases hdis with k | ⟨_, _, k, _⟩
        · exact k.2
        · have k' : (rd ns w).meta_ = 0 := k
          rw [k'] at hw
          exact absurd hw.symm one_ne_zero
      cases a with
      | nil => simp [bh] at r3
      | node a1 wa a2 =>
        have hwa : (rd ns wa).meta_ = 0 := r1
        obtain ⟨htr1, hb1, hxp1⟩ := normL_red ht hm0 hSB hSC hSn hwa r5 r3 r6 r4 hc2 hroot _ rfl
        have hxr1 : (rd (rotL (paint (paint ns w 0) xp 1) xp) xp).right = wa :=
          (node_at (c := .L w b :: C1) (l := S) (i := xp) (r := .node a1 wa a2)
            htr1.tree).2.2.2.1
        have hnorm : normL ns xp w fuel = some (rotL (paint (paint ns w 0) xp 1) xp, wa) := by
          unfold normL
          simp only [getD_rd, set_paint, hw, tree_rotate_left_eq, bind, Option.bind, pure, hxr1]
          rfl
        simp only [hnorm, bind, Option.bind]
        exact Iter.pre htr1 (caseL_spec hb1 fuel (fun k => by
          rw [hxp1] at k; exact absurd k one_ne_zero))
    · have hw0 : (rd ns w).meta_ = 0 := by
        rcases q1 with k | k
        · exact k
        · exact absurd k.1 hw
      have hnorm : normL ns xp w fuel = some (ns, w) := by
        unfold normL
        simp only [getD_rd, hw0, zero_beq_one, Bool.false_eq_true, ↓reduceIte]
        rfl
      simp only [hnorm, bind, Option.bind]
      have han : bh ns a = n := by
        rw [bh_node, hw0, if_pos rfl] at hWn'
        omega
      refine caseL_spec ⟨ht, rfl, hm0, hSB, hSC, hSn, hw0, q3, han, q4,
        by rw [← q2]; exact han, ?_, hroot⟩ fuel (fun _ => hf)
      rcases hdis with k | ⟨k1, _, _, k2⟩
      · exact Or.inl k
      · exact Or.inr ⟨k1, k2⟩

/-! ## The right side: the mirror image -/

theorem far_distinct_R {BC AC S A1 A2 B : List UInt32} {xp wa w : UInt32}
    (hn : (BC ++ ((((A1 ++ wa :: A2) ++ w :: B) ++ xp :: S) ++ AC)).Nodup) :
    wa ≠ w ∧ wa ≠ xp ∧ w ≠ xp ∧
      ∀ j, j ∈ A1 ∨ j ∈ A2 ∨ j ∈ B ∨ j ∈ S ∨ j ∈ BC ++ AC → j ≠ wa ∧ j ≠ w ∧ j ≠ xp := by
  have e : ((A1 ++ wa :: A2) ++ w :: B) ++ xp :: S = A1 ++ wa :: (A2 ++ w :: (B ++ xp :: S)) := by
    simp
  rw [e] at hn
  exact far_distinct_L hn

theorem near_distinct_R {BC AC S A B1 B2 : List UInt32} {xp w wb : UInt32}
    (hn : (BC ++ (((A ++ w :: (B1 ++ wb :: B2)) ++ xp :: S) ++ AC)).Nodup) :
    w ≠ wb ∧ w ≠ xp ∧ wb ≠ xp ∧
      ∀ j, j ∈ A ∨ j ∈ B1 ∨ j ∈ B2 ∨ j ∈ S ∨ j ∈ BC ++ AC → j ≠ w ∧ j ≠ wb ∧ j ≠ xp := by
  have e : (A ++ w :: (B1 ++ wb :: B2)) ++ xp :: S = A ++ w :: (B1 ++ wb :: (B2 ++ xp :: S)) := by
    simp
  rw [e] at hn
  exact far_distinct_L hn

/-- The far nephew is red: recolor, rotate right at the parent, done. -/
theorem farR {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a1 a2 b : T}
    {xp wa w : UInt32} {n : Nat}
    (hb : BS ns h C1 (.R (.node (.node a1 wa a2) w b) xp) S (.node a1 wa a2) w b n)
    (hwa : (rd ns wa).meta_ = 1) (ns2 : Array TreeNode)
    (e : ns2 = rotR (paint (paint (paint ns w (rd ns xp).meta_) xp 0) wa 0) xp) :
    Trans ns ns2 h (plug C1 (.node (.node (.node a1 wa a2) w b) xp S))
        (plug C1 (.node (.node a1 wa a2) w (.node b xp S))) ∧
      RedBlack ns2 h (plug C1 (.node (.node a1 wa a2) w (.node b xp S))) ∧
      (rd ns2 (rootIdx h S)).meta_ = 0 := by
  have ht : Tree ns h (plug C1 (.node (.node (.node a1 wa a2) w b) xp S)) := hb.tree
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨d1, d2, d3, hd⟩ := far_distinct_R hn
  have hxps := shape_mem ht.shape xp (mem_plug_sub (by simp [T.inorder]))
  have hws := shape_mem ht.shape w (mem_plug_sub (by simp [T.inorder]))
  have hwas := shape_mem ht.shape wa (mem_plug_sub (by simp [T.inorder]))
  have T1 := Trans.paint (i := w) ht (Or.inr (mem_plug_sub (by simp [T.inorder]))) (rd ns xp).meta_
  have T2 := Trans.paint (i := xp) T1.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  have T3 := Trans.paint (i := wa) T2.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  obtain ⟨T4, hm4⟩ := Trans.rotR T3.tree
  have htr := ((T1.trans T2).trans T3).trans T4
  have hm : ∀ j, (rd ns2 j).meta_ = if j = wa then 0 else if j = xp then 0 else
      if j = w then (rd ns xp).meta_ else (rd ns j).meta_ := by
    intro j
    rw [e, hm4, meta_paint (by rw [size_paint, size_paint]; exact hwas.2),
      meta_paint (by rw [size_paint]; exact hxps.2), meta_paint hws.2]
  rw [← e] at htr
  have hwa2 : (rd ns2 wa).meta_ = 0 := by rw [hm, if_pos rfl]
  have hxp2 : (rd ns2 xp).meta_ = 0 := by rw [hm, if_neg d2.symm, if_pos rfl]
  have hw2 : (rd ns2 w).meta_ = (rd ns xp).meta_ := by
    rw [hm, if_neg d1.symm, if_neg d3, if_pos rfl]
  have hoff : ∀ j, j ≠ wa → j ≠ w → j ≠ xp → (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j h1 h2 h3 => by rw [hm, if_neg h1, if_neg h3, if_neg h2]
  have hp : ∀ j, j ∈ a1.inorder ∨ j ∈ a2.inorder ∨ j ∈ b.inorder ∨ j ∈ S.inorder ∨
      j ∈ before C1 ++ after C1 → (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j hj).1 (hd j hj).2.1 (hd j hj).2.2
  have ha1' : ∀ j ∈ a1.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inl hj)
  have ha2' : ∀ j ∈ a2.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inl hj))
  have hb' : ∀ j ∈ b.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inl hj)))
  have hS' : ∀ j ∈ S.inorder, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inl hj))))
  have hC' : ∀ j ∈ before C1 ++ after C1, (rd ns2 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inr hj))))
  have hh2 : (rd ns2 h).meta_ = 0 := by
    rw [hoff h hwas.1.symm hws.1.symm hxps.1.symm]; exact hb.hdr
  obtain ⟨_, _, k3, k4, k5, k6⟩ := red_node hwa hb.aC hb.an
  have hL : Colored ns2 (.node a1 wa a2) :=
    colored_node.mpr ⟨Or.inl hwa2, by rw [bh_congr ha1', bh_congr ha2', k3, k4],
      colored_congr ha1' k5, colored_congr ha2' k6⟩
  have hLn : bh ns2 (.node a1 wa a2) = n + 1 := by
    rw [bh_node, hwa2, if_pos rfl, bh_congr ha1', k3]
  have hR : Colored ns2 (.node b xp S) :=
    colored_node.mpr ⟨Or.inl hxp2, by rw [bh_congr hb', bh_congr hS', hb.bn, hb.sn],
      colored_congr hb' hb.bC, colored_congr hS' hb.sC⟩
  have hRn : bh ns2 (.node b xp S) = n + 1 := by
    rw [bh_node, hxp2, if_pos rfl, bh_congr hb', hb.bn]
  have hx0 : (rd ns2 (rootIdx h S)).meta_ = 0 := by
    have h0 := (black_rootIdx hb.hdr S).mp hb.sB
    rcases rootIdx_mem h S with e2 | e2
    · rw [e2]; exact hh2
    · rw [hS' _ e2]; exact h0
  refine ⟨htr, ⟨hh2, ?_, ?_⟩, hx0⟩
  · exact black_plug_root C1 (.node (.node (.node a1 wa a2) w b) xp S) _ hC' hb.root
      (fun _ hbk => black_node.mpr (by rw [hw2]; exact black_node.mp hbk))
  · rcases hb.ctx with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have k1' : (rd ns xp).meta_ = 0 := k1
      rw [k1'] at hw2
      exact colored_plug C1 _ (n + 2) false
        (colored_node.mpr ⟨Or.inl hw2, by rw [hLn, hRn], hL, hR⟩)
        (by rw [bh_node, hw2, if_pos rfl, hLn]) (fun _ => black_node.mpr hw2) (ctx_congr hC' k2)
    · have k1' : (rd ns xp).meta_ = 1 := k1
      rw [k1'] at hw2
      exact colored_plug C1 _ (n + 1) true
        (colored_node.mpr ⟨Or.inr ⟨hw2, black_node.mpr hwa2, black_node.mpr hxp2⟩,
          by rw [hLn, hRn], hL, hR⟩)
        (by rw [bh_node, hw2, if_neg one_ne_zero, Nat.add_zero, hLn]) (fun e => by cases e)
        (ctx_congr hC' k2)

/-- The far nephew is black and the near one red: recolor and rotate left
at the sibling, which makes the far nephew red. -/
theorem nearR {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a b1 b2 : T}
    {xp w wb : UInt32} {n : Nat}
    (hb : BS ns h C1 (.R (.node a w (.node b1 wb b2)) xp) S a w (.node b1 wb b2) n)
    (hwb : (rd ns wb).meta_ = 1) (hab : Black ns a) (ns1 : Array TreeNode)
    (e : ns1 = rotL (paint (paint ns wb 0) w 1) w) :
    Trans ns ns1 h (plug C1 (.node (.node a w (.node b1 wb b2)) xp S))
        (plug C1 (.node (.node (.node a w b1) wb b2) xp S)) ∧
      BS ns1 h C1 (.R (.node (.node a w b1) wb b2) xp) S (.node a w b1) wb b2 n ∧
      (rd ns1 w).meta_ = 1 := by
  have ht : Tree ns h (plug C1 (.node (.node a w (.node b1 wb b2)) xp S)) := hb.tree
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨d1, d2, d3, hd⟩ := near_distinct_R hn
  have hws := shape_mem ht.shape w (mem_plug_sub (by simp [T.inorder]))
  have hwbs := shape_mem ht.shape wb (mem_plug_sub (by simp [T.inorder]))
  have T1 := Trans.paint (i := wb) ht (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  have T2 := Trans.paint (i := w) T1.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 1
  obtain ⟨T3, hm3⟩ := Trans.rotL (c := .L xp S :: C1) (a := a) (x := w) (b := b1) (y := wb)
    (g := b2) T2.tree
  have htr : Trans ns ns1 h (plug C1 (.node (.node a w (.node b1 wb b2)) xp S))
      (plug C1 (.node (.node (.node a w b1) wb b2) xp S)) := by
    rw [e]; exact (T1.trans T2).trans T3
  have hm : ∀ j, (rd ns1 j).meta_ = if j = w then 1 else if j = wb then 0 else (rd ns j).meta_ := by
    intro j
    rw [e, hm3, meta_paint (by rw [size_paint]; exact hws.2), meta_paint hwbs.2]
  have hw1 : (rd ns1 w).meta_ = 1 := by rw [hm, if_pos rfl]
  have hwb1 : (rd ns1 wb).meta_ = 0 := by rw [hm, if_neg d1.symm, if_pos rfl]
  have hoff : ∀ j, j ≠ wb → j ≠ w → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j h1 h2 => by rw [hm, if_neg h2, if_neg h1]
  have hp : ∀ j, j ∈ a.inorder ∨ j ∈ b1.inorder ∨ j ∈ b2.inorder ∨ j ∈ S.inorder ∨
      j ∈ before C1 ++ after C1 → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j hj).2.1 (hd j hj).1
  have ha' : ∀ j ∈ a.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ := fun j hj => hp j (Or.inl hj)
  have hb1' : ∀ j ∈ b1.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inl hj))
  have hb2' : ∀ j ∈ b2.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inl hj)))
  have hS' : ∀ j ∈ S.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inl hj))))
  have hC' : ∀ j ∈ before C1 ++ after C1, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inr hj))))
  have hxp1 : (rd ns1 xp).meta_ = (rd ns xp).meta_ := hoff xp d3.symm d2.symm
  obtain ⟨k1, _, k3, k4, k5, k6⟩ := red_node hwb hb.bC hb.bn
  refine ⟨htr, ⟨htr.tree, rfl, ?_, (black_congr hS').mpr hb.sB, colored_congr hS' hb.sC,
    by rw [bh_congr hS', hb.sn], hwb1, ?_, ?_, colored_congr hb2' k6, by rw [bh_congr hb2', k4],
    ?_, ?_⟩, hw1⟩
  · rw [hoff h hwbs.1.symm hws.1.symm]; exact hb.hdr
  · exact colored_node.mpr ⟨Or.inr ⟨hw1, (black_congr ha').mpr hab, (black_congr hb1').mpr k1⟩,
      by rw [bh_congr ha', bh_congr hb1', hb.an, k3], colored_congr ha' hb.aC,
      colored_congr hb1' k5⟩
  · rw [bh_node, hw1, if_neg one_ne_zero, Nat.add_zero, bh_congr ha', hb.an]
  · show ((rd ns1 xp).meta_ = 0 ∧ _) ∨ ((rd ns1 xp).meta_ = 1 ∧ _)
    rw [hxp1]
    exact hb.ctx.imp (fun k => ⟨k.1, ctx_congr hC' k.2⟩) (fun k => ⟨k.1, ctx_congr hC' k.2⟩)
  · exact black_plug_root C1 (.node (.node a w (.node b1 wb b2)) xp S) _ hC' hb.root
      (fun _ hbk => black_node.mpr (by rw [hxp1]; exact black_node.mp hbk))

/-- The sibling is red: recolor and rotate right at the parent. -/
theorem normR_red {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a b1 b2 : T}
    {xp w wb : UInt32} {n : Nat}
    (ht : Tree ns h (plug C1 (.node (.node a w (.node b1 wb b2)) xp S)))
    (hm0 : (rd ns h).meta_ = 0) (hSB : Black ns S) (hSC : Colored ns S) (hSn : bh ns S = n)
    (hwb : (rd ns wb).meta_ = 0) (hbC : Colored ns (.node b1 wb b2))
    (hbn : bh ns (.node b1 wb b2) = n + 1) (haC : Colored ns a) (han : bh ns a = n + 1)
    (hctx : CtxColored ns C1 (n + 2) false)
    (hroot : Black ns (plug C1 (.node (.node a w (.node b1 wb b2)) xp S)))
    (ns1 : Array TreeNode) (e : ns1 = rotR (paint (paint ns w 0) xp 1) xp) :
    Trans ns ns1 h (plug C1 (.node (.node a w (.node b1 wb b2)) xp S))
        (plug (.R (.node b1 wb b2) xp :: .R a w :: C1) S) ∧
      BS ns1 h (.R a w :: C1) (.R (.node b1 wb b2) xp) S b1 wb b2 n ∧
      (rd ns1 xp).meta_ = 1 := by
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨d1, d2, d3, hd⟩ := near_distinct_R hn
  have hxps := shape_mem ht.shape xp (mem_plug_sub (by simp [T.inorder]))
  have hws := shape_mem ht.shape w (mem_plug_sub (by simp [T.inorder]))
  have T1 := Trans.paint (i := w) ht (Or.inr (mem_plug_sub (by simp [T.inorder]))) 0
  have T2 := Trans.paint (i := xp) T1.tree (Or.inr (mem_plug_sub (by simp [T.inorder]))) 1
  obtain ⟨T3, hm3⟩ := Trans.rotR (c := C1) (a := a) (y := w) (b := .node b1 wb b2) (x := xp)
    (g := S) T2.tree
  have htr : Trans ns ns1 h (plug C1 (.node (.node a w (.node b1 wb b2)) xp S))
      (plug C1 (.node a w (.node (.node b1 wb b2) xp S))) := by
    rw [e]; exact (T1.trans T2).trans T3
  have hm : ∀ j, (rd ns1 j).meta_ = if j = xp then 1 else if j = w then 0 else (rd ns j).meta_ := by
    intro j
    rw [e, hm3, meta_paint (by rw [size_paint]; exact hxps.2), meta_paint hws.2]
  have hxp1 : (rd ns1 xp).meta_ = 1 := by rw [hm, if_pos rfl]
  have hw1 : (rd ns1 w).meta_ = 0 := by rw [hm, if_neg d2, if_pos rfl]
  have hoff : ∀ j, j ≠ xp → j ≠ w → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j h1 h2 => by rw [hm, if_neg h1, if_neg h2]
  have hp : ∀ j, j ∈ a.inorder ∨ j ∈ b1.inorder ∨ j ∈ b2.inorder ∨ j ∈ S.inorder ∨
      j ∈ before C1 ++ after C1 → (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j hj).2.2 (hd j hj).1
  have ha' : ∀ j ∈ a.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ := fun j hj => hp j (Or.inl hj)
  have hb1' : ∀ j ∈ b1.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inl hj))
  have hb2' : ∀ j ∈ b2.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inl hj)))
  have hS' : ∀ j ∈ S.inorder, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inl hj))))
  have hC' : ∀ j ∈ before C1 ++ after C1, (rd ns1 j).meta_ = (rd ns j).meta_ :=
    fun j hj => hp j (Or.inr (Or.inr (Or.inr (Or.inr hj))))
  obtain ⟨_, q2, q3, q4⟩ := colored_node.mp hbC
  rw [bh_node, hwb, if_pos rfl] at hbn
  have hb1n : bh ns b1 = n := by omega
  refine ⟨htr, ⟨htr.tree, rfl, ?_, (black_congr hS').mpr hSB, colored_congr hS' hSC,
    by rw [bh_congr hS', hSn], by rw [hoff wb d3 d1.symm]; exact hwb, colored_congr hb1' q3,
    by rw [bh_congr hb1', hb1n], colored_congr hb2' q4, by rw [bh_congr hb2', ← q2, hb1n],
    ?_, ?_⟩, hxp1⟩
  · rw [hoff h hxps.1.symm hws.1.symm]; exact hm0
  · have han1 : bh ns1 a = n + 1 := by rw [bh_congr ha']; exact han
    exact Or.inr ⟨hxp1, ctx_cons.mpr ⟨colored_congr ha' haC, han1,
      Or.inl ⟨hw1, ctx_congr hC' hctx⟩⟩⟩
  · exact black_plug_root C1 (.node (.node a w (.node b1 wb b2)) xp S)
      (.node a w (.node (.node b1 wb b2) xp S)) hC' hroot (fun _ _ => black_node.mpr hw1)

/-- **The black-sibling part of an iteration on the right side.** -/
theorem caseR_spec {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S a b : T}
    {xp w : UInt32} {n : Nat} (hb : BS ns h C1 (.R (.node a w b) xp) S a w b n) (fuel : Nat)
    (hf : (rd ns xp).meta_ = 0 → C1.length + 1 < fuel) :
    Iter ns h (plug C1 (.node (.node a w b) xp S)) (rootIdx h S) xp fuel
      (caseR ns (rootIdx h S) xp true w fuel) := by
  have ht : Tree ns h (plug C1 (.node (.node a w b) xp S)) := hb.tree
  obtain ⟨_, _, hwl, hwr, _⟩ := node_at (c := .L xp S :: C1) (l := a) (i := w) (r := b) ht
  have ha0 := black_rootIdx hb.hdr a
  have hb0 := black_rootIdx hb.hdr b
  by_cases hab : Black ns a
  · by_cases hbb : Black ns b
    · obtain ⟨htr, hh, hfi, n', hsh, hcx, hrt⟩ := move_spec hb hab hbb
      have hxpp := (node_at (c := C1) (l := .node a w b) (i := xp) (r := S) htr.tree).2.2.2.2
      refine Or.inr ⟨paint ns w 1, C1, .node (.node a w b) xp S, n', ?_, htr, hh, hsh, hcx, hrt,
        hxpp, fun hk => hf (hfi.symm.trans hk)⟩
      unfold caseR
      simp only [getD_rd, set_paint]
      simp only [hwl, hwr, ha0.mp hab, hb0.mp hbb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rfl
    · cases b with
      | nil => exact absurd trivial hbb
      | node b1 wb b2 =>
        have hwb : (rd ns wb).meta_ = 1 := by
          rcases (colored_node.mp hb.bC).1 with k | k
          · exact absurd (black_node.mpr k) hbb
          · exact k.1
        obtain ⟨htr1, hb1, hw1⟩ := nearR hb hwb hab _ rfl
        obtain ⟨htr2, hrb2, hx2⟩ := farR hb1 hw1 _ rfl
        have hxl1 : (rd (rotL (paint (paint ns wb 0) w 1) w) xp).left = wb :=
          (node_at (c := C1) (l := .node (.node a w b1) wb b2) (i := xp) (r := S)
            htr1.tree).2.2.1
        have hwbl1 : (rd (rotL (paint (paint ns wb 0) w 1) w) wb).left = w :=
          (node_at (c := .L xp S :: C1) (l := .node a w b1) (i := wb) (r := b2)
            htr1.tree).2.2.1
        have hwr' : (rd ns w).right = wb := hwr
        refine Or.inl ⟨_, _, ?_, htr1.trans htr2, hrb2, hx2⟩
        unfold caseR
        simp only [getD_rd, set_paint]
        simp only [hwl, hwr', ha0.mp hab, hwb, one_beq_zero, Bool.and_false, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte, tree_rotate_right_eq, tree_rotate_left_eq, bind,
          Option.bind, pure, hxl1, paint_left, hwbl1]
  · cases a with
    | nil => exact absurd trivial hab
    | node a1 wa a2 =>
      have hwa : (rd ns wa).meta_ = 1 := by
        rcases (colored_node.mp hb.aC).1 with k | k
        · exact absurd (black_node.mpr k) hab
        · exact k.1
      obtain ⟨htr2, hrb2, hx2⟩ := farR hb hwa _ rfl
      have hwl' : (rd ns w).left = wa := hwl
      refine Or.inl ⟨_, _, ?_, htr2, hrb2, hx2⟩
      unfold caseR
      simp only [getD_rd, set_paint]
      simp only [hwl', hwa, one_beq_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        tree_rotate_right_eq, bind, Option.bind, pure, paint_left]

/-- **One iteration on the right side.** -/
theorem sideR_spec {ns : Array TreeNode} {h : UInt32} {C1 : List Frame} {S W : T} {xp : UInt32}
    {n : Nat} (ht : Tree ns h (plug C1 (.node W xp S))) (hm0 : (rd ns h).meta_ = 0)
    (hSB : Black ns S) (hSC : Colored ns S) (hSn : bh ns S = n)
    (hctx : CtxColored ns (.R W xp :: C1) (n + 1) false)
    (hroot : Black ns (plug C1 (.node W xp S))) (fuel : Nat) (hf : C1.length + 1 < fuel) :
    Iter ns h (plug C1 (.node W xp S)) (rootIdx h S) xp fuel
      (do
        let (nodes, w) ← normR ns xp (rd ns xp).left fuel
        caseR nodes (rootIdx h S) xp true w fuel) := by
  obtain ⟨hWC, hWn, hdis⟩ := ctx_cons.mp hctx
  have hWC' : Colored ns W := hWC
  have hWn' : bh ns W = n + 1 := hWn
  cases W with
  | nil => simp [bh] at hWn'
  | node a w b =>
    have hxl : (rd ns xp).left = w := (node_at ht).2.2.1
    rw [hxl]
    obtain ⟨q1, q2, q3, q4⟩ := colored_node.mp hWC'
    by_cases hw : (rd ns w).meta_ = 1
    · obtain ⟨_, r2, r3, r4, r5, r6⟩ := red_node hw hWC' hWn'
      have hc2 : CtxColored ns C1 (n + 2) false := by
        rcases hdis with k | ⟨_, _, k, _⟩
        · exact k.2
        · have k' : (rd ns w).meta_ = 0 := k
          rw [k'] at hw
          exact absurd hw.symm one_ne_zero
      cases b with
      | nil => simp [bh] at r4
      | node b1 wb b2 =>
        have hwb : (rd ns wb).meta_ = 0 := r2
        obtain ⟨htr1, hb1, hxp1⟩ := normR_red ht hm0 hSB hSC hSn hwb r6 r4 r5 r3 hc2 hroot _ rfl
        have hxl1 : (rd (rotR (paint (paint ns w 0) xp 1) xp) xp).left = wb :=
          (node_at (c := .R a w :: C1) (l := .node b1 wb b2) (i := xp) (r := S)
            htr1.tree).2.2.1
        have hnorm : normR ns xp w fuel = some (rotR (paint (paint ns w 0) xp 1) xp, wb) := by
          unfold normR
          simp only [getD_rd, set_paint, hw, tree_rotate_right_eq, bind, Option.bind, pure, hxl1]
          rfl
        simp only [hnorm, bind, Option.bind]
        exact Iter.pre htr1 (caseR_spec hb1 fuel (fun k => by
          rw [hxp1] at k; exact absurd k one_ne_zero))
    · have hw0 : (rd ns w).meta_ = 0 := by
        rcases q1 with k | k
        · exact k
        · exact absurd k.1 hw
      have hnorm : normR ns xp w fuel = some (ns, w) := by
        unfold normR
        simp only [getD_rd, hw0, zero_beq_one, Bool.false_eq_true, ↓reduceIte]
        rfl
      simp only [hnorm, bind, Option.bind]
      have han : bh ns a = n := by
        rw [bh_node, hw0, if_pos rfl] at hWn'
        omega
      refine caseR_spec ⟨ht, rfl, hm0, hSB, hSC, hSn, hw0, q3, han, q4,
        by rw [← q2]; exact han, ?_, hroot⟩ fuel (fun _ => hf)
      rcases hdis with k | ⟨k1, _, _, k2⟩
      · exact Or.inl k
      · exact Or.inr ⟨k1, k2⟩

/-! ## The loop -/

theorem loop_stop (ns : Array TreeNode) (h x xp : UInt32) (fuel : Nat) :
    rb_erase_fixup.loop1 ns h x xp false (fuel + 1) = some (ns, x, xp, false) := by
  rw [loop_succ]
  rfl

/-- Below a frame, the root index of a subtree is not the root of the
tree. -/
theorem root_ne {ns : Array TreeNode} {h : UInt32} {f : Frame} {C1 : List Frame} {S : T}
    (ht : Tree ns h (plug (f :: C1) S)) : rootIdx h S ≠ (rd ns h).left := by
  intro e
  cases S with
  | nil =>
    have hs := ht.shape
    have hne : (plug (f :: C1) .nil).inorder ≠ [] := by
      rw [inorder_plug]
      cases f <;> simp [before, after]
    generalize plug (f :: C1) .nil = t at hs hne
    cases t with
    | nil => exact hne rfl
    | node l i r =>
      simp only [Shape] at hs
      exact hs.2.1 (hs.1.symm.trans e.symm)
  | node l i r =>
    have hp := (node_at ht).2.2.2.2
    have hr := ht.root_parent (x := i) (mem_plug_sub (by simp [T.inorder]))
    rw [← e] at hr
    exact (shape_mem ht.shape f.idx (mem_plug_ctx (idx_sub f C1))).1 (hp.symm.trans hr)

/-- **The loop of `rb_erase_fixup`.** Started at the short position — the
root of the subtree `S` in the context `C`, `S` being `Short` by one black
hook against what `C` expects — under a black header and, unless `S` is
the whole tree, a black root: the loop ends, the tree it leaves has the
same in-order sequence and everything `Trans` keeps, and painting the hook
the loop stopped at black gives the red-black coloring. Fuel: more than
the depth of the position plus one. -/
theorem loop_spec (h : UInt32) : ∀ (fuel : Nat) (ns : Array TreeNode) (C : List Frame) (S : T)
    (xp : UInt32) (n : Nat),
    Tree ns h (plug C S) → (rd ns h).meta_ = 0 → Short ns S n → CtxColored ns C (n + 1) false →
    (C ≠ [] → Black ns (plug C S)) → (C ≠ [] → xp = topIdx h C) → 0 < fuel →
    (Black ns S → C.length + 1 < fuel) →
    ∃ ns' x' xp' g t',
      rb_erase_fixup.loop1 ns h (rootIdx h S) xp true fuel = some (ns', x', xp', g) ∧
      Trans ns ns' h (plug C S) t' ∧ RedBlack (paint ns' x' 0) h t' ∧
      (x' = h ∨ x' ∈ t'.inorder) := by
  intro fuel
  induction fuel with
  | zero => intro ns C S xp n _ _ _ _ _ _ hf _; omega
  | succ fuel ih =>
    intro ns C S xp n ht hm0 hsh hctx hroot hxp _ hf
    have hrefl : Trans ns ns h (plug C S) (plug C S) :=
      ⟨ht, rfl, Kept.refl ns h, fun hc _ => hc, fun _ _ _ => rfl⟩
    rw [loop_succ]
    by_cases hSB : Black ns S
    · have hx0 := (black_rootIdx hm0 S).mp hSB
      obtain ⟨hSC, hSn⟩ : Colored ns S ∧ bh ns S = n := by
        rcases hsh with ⟨_, k2, k3⟩ | ⟨l, i, r, e, k, _⟩
        · exact ⟨k2, k3⟩
        · subst e
          have hi0 : (rd ns i).meta_ = 0 := hSB
          rw [hi0] at k
          exact absurd k.symm one_ne_zero
      cases C with
      | nil =>
        have hxr : rootIdx h S = (rd ns h).left := (shape_rootIdx ht.shape).symm
        refine ⟨ns, rootIdx h S, xp, true, S, ?_, hrefl,
          redBlack_paint_black ⟨hm0, hSB, hSC⟩ hx0, rootIdx_mem h S⟩
        rw [if_neg (by simp [hxr])]
        rfl
      | cons f C1 =>
        have hne := root_ne ht
        have hxpf : xp = f.idx := hxp (by simp)
        have hrt := hroot (by simp)
        have hf1 : C1.length + 1 < fuel := by
          have := hf hSB
          simp only [List.length_cons] at this
          omega
        have hiter : Iter ns h (plug (f :: C1) S) (rootIdx h S) xp fuel
            (if (rootIdx h S == (rd ns xp).left) then (do
              let (nodes, w) ← normL ns xp (rd ns xp).right fuel
              caseL nodes (rootIdx h S) xp true w fuel)
            else (do
              let (nodes, w) ← normR ns xp (rd ns xp).left fuel
              caseR nodes (rootIdx h S) xp true w fuel)) := by
          cases f with
          | L j W =>
            have hxpf' : xp = j := hxpf
            rw [hxpf']
            have ht' : Tree ns h (plug C1 (.node S j W)) := ht
            rw [if_pos (by rw [(node_at ht').2.2.1]; exact beq_self_eq_true _)]
            exact sideL_spec ht' hm0 hSB hSC hSn hctx hrt fuel hf1
          | R W j =>
            have hxpf' : xp = j := hxpf
            rw [hxpf']
            have ht' : Tree ns h (plug C1 (.node W j S)) := ht
            have hWn : bh ns W = n + 1 := (ctx_cons.mp hctx).2.1
            cases W with
            | nil => simp [bh] at hWn
            | node a w b =>
              have hl : (rd ns j).left = w := (node_at ht').2.2.1
              have hn := ht.nodup
              rw [inorder_plug] at hn
              obtain ⟨_, _, _, _, a4⟩ := frame_split hn
              have hwS : w ∉ S.inorder := fun hw =>
                a4 w (by simp [sib, T.inorder]) (by simp [hw])
              have hwh : w ≠ h :=
                (shape_mem ht'.shape w (mem_plug_sub (by simp [T.inorder]))).1
              have hneq : rootIdx h S ≠ w := by
                rcases rootIdx_mem h S with e | e
                · rw [e]; exact hwh.symm
                · exact fun e2 => hwS (by rw [← e2]; exact e)
              rw [if_neg (by rw [hl, beq_iff_eq]; exact hneq)]
              exact sideR_spec ht' hm0 hSB hSC hSn hctx hrt fuel hf1
        rw [if_pos (by simp [hne, hx0])]
        rcases hiter with ⟨ns2, t2, e, htr, hrb, hx2⟩ |
          ⟨ns2, C', S', n', e, htr, hh2, hsh2, hcx2, hrt2, hpar2, hfl2⟩
        · cases fuel with
          | zero => omega
          | succ fuel =>
            refine ⟨ns2, rootIdx h S, xp, false, t2, ?_, htr, redBlack_paint_black hrb hx2, ?_⟩
            · rw [e]
              exact loop_stop ns2 h _ _ fuel
            · rcases rootIdx_mem h S with e2 | e2
              · exact Or.inl e2
              · right
                rw [htr.inorder]
                exact mem_plug_sub e2
        · obtain ⟨ns', x', xp', g, t', e', htr', hrb', hx'⟩ :=
            ih ns2 C' S' _ n' htr.tree hh2 hsh2 hcx2 hrt2 (fun _ => hpar2) (by omega) hfl2
          refine ⟨ns', x', xp', g, t', ?_, htr.trans htr', hrb', hx'⟩
          rw [e]
          exact e'
    · rcases hsh with ⟨k, _⟩ | ⟨l, i, r, e, hi, hl, hr, hln, hrn⟩
      · exact absurd k hSB
      · subst e
        refine ⟨ns, i, xp, true, _, ?_, hrefl, exit_red ht hm0 hl hr hln hrn hctx hroot,
          Or.inr (mem_plug_sub (by simp [T.inorder]))⟩
        show (if ((true && (i != (rd ns h).left)) && ((rd ns i).meta_ == (0 : UInt32))) = true
          then _ else _) = _
        rw [if_neg (by simp [hi])]
        rfl

/-- **`rb_erase_fixup` restores the red-black coloring.** After a black
hook was removed from a red-black tree, the position it was removed from
is the hole of a context `C` now holding the subtree `S` (root index `x`,
the header when `S` is empty; parent `xp`): `S` is colored with black
height `n`, and `C` is colored for a black-rooted hole of black height
`n + 1`, one more than `S` has. Under a black header and, unless `S` is
the whole tree, a black root, `rb_erase_fixup` returns a well-formed tree
with the same in-order sequence and the red-black coloring; the size of
the array, every key and weight, the header's cached leftmost element and
count are kept, the count invariant is kept, and hooks outside the tree
other than the header are untouched. Fuel: more than the depth of the
position plus one. -/
theorem rb_erase_fixup_spec {ns : Array TreeNode} {h : UInt32} {C : List Frame} {S : T}
    {x xp : UInt32} {n : Nat} (ht : Tree ns h (plug C S)) (hS : Shape ns h S xp x)
    (hP : Path ns h C xp x h (rd ns h).left) (hm0 : (rd ns h).meta_ = 0) (hSC : Colored ns S)
    (hSn : bh ns S = n) (hctx : CtxColored ns C (n + 1) false)
    (hroot : C ≠ [] → Black ns (plug C S)) (fuel : Nat) (hfuel : C.length + 1 < fuel) :
    ∃ ns' t', rb_erase_fixup ns h x xp fuel = some ((), ns') ∧
      Trans ns ns' h (plug C S) t' ∧ RedBlack ns' h t' := by
  have hx : x = rootIdx h S := shape_rootIdx hS
  have hsh : Short ns S n := by
    by_cases hSB : Black ns S
    · exact Or.inl ⟨hSB, hSC, hSn⟩
    · cases S with
      | nil => exact absurd trivial hSB
      | node l i r =>
        obtain ⟨k1, k2, k3, k4⟩ := colored_node.mp hSC
        rcases k1 with k1 | k1
        · exact absurd (black_node.mpr k1) hSB
        · rw [bh_node, k1.1, if_neg one_ne_zero, Nat.add_zero] at hSn
          exact Or.inr ⟨l, i, r, rfl, k1.1, k3, k4, hSn, by rw [← k2]; exact hSn⟩
  obtain ⟨ns1, x1, xp1, g, t1, e, htr, hrb, hx1⟩ :=
    loop_spec h fuel ns C S xp n ht hm0 hsh hctx hroot (fun _ => path_top hP) (by omega)
      (fun _ => hfuel)
  refine ⟨paint ns1 x1 0, t1, ?_, htr.trans (Trans.paint htr.tree hx1 0), hrb⟩
  rw [hx]
  simp only [rb_erase_fixup, e, getD_rd, set_paint]
  rfl

/-! ## The state `tree_unlink` leaves -/

/-- The coloring of a context survives renaming the hook of one right
frame, when the new hook has the color of the old one and no other color
of the context changes. -/
theorem ctx_rename {ns ns' : Array TreeNode} {c : List Frame} {ZL : T} {z y : UInt32}
    (hy : (rd ns' y).meta_ = (rd ns z).meta_)
    (hZL : ∀ j ∈ ZL.inorder, (rd ns' j).meta_ = (rd ns j).meta_)
    (hc : ∀ j ∈ before c ++ after c, (rd ns' j).meta_ = (rd ns j).meta_) :
    ∀ (cy : List Frame) (k : Nat) (red : Bool),
      (∀ j ∈ before cy ++ after cy, (rd ns' j).meta_ = (rd ns j).meta_) →
      CtxColored ns (cy ++ .R ZL z :: c) k red → CtxColored ns' (cy ++ .R ZL y :: c) k red := by
  intro cy
  induction cy with
  | nil =>
    intro k red _ hk
    simp only [List.nil_append] at hk ⊢
    obtain ⟨h1, h2, h3⟩ := ctx_cons.mp hk
    refine ctx_cons.mpr ⟨colored_congr hZL h1, (bh_congr hZL).trans h2, ?_⟩
    show ((rd ns' y).meta_ = 0 ∧ _) ∨ ((rd ns' y).meta_ = 1 ∧ _ ∧ Black ns' ZL ∧ _)
    rw [hy]
    rcases h3 with ⟨a, b⟩ | ⟨a, b, d, e⟩
    · exact Or.inl ⟨a, ctx_congr hc b⟩
    · exact Or.inr ⟨a, b, (black_congr hZL).mpr d, ctx_congr hc e⟩
  | cons f cy ih =>
    intro k red hm hk
    simp only [List.cons_append] at hk ⊢
    obtain ⟨h1, h2, h3⟩ := ctx_cons.mp hk
    have hs : ∀ j ∈ (sib f).inorder, (rd ns' j).meta_ = (rd ns j).meta_ :=
      fun j hj => hm j (sib_sub hj)
    have hm' : ∀ j ∈ before cy ++ after cy, (rd ns' j).meta_ = (rd ns j).meta_ :=
      fun j hj => hm j (ctx_mono hj)
    refine ctx_cons.mpr ⟨colored_congr hs h1, (bh_congr hs).trans h2, ?_⟩
    rw [hm _ (idx_sub f cy)]
    rcases h3 with ⟨a, b⟩ | ⟨a, b, d, e⟩
    · exact Or.inl ⟨a, ih _ _ hm' b⟩
    · exact Or.inr ⟨a, b, (black_congr hs).mpr d, ih _ _ hm' e⟩

theorem mem_ctx_append {cy c : List Frame} {l : T} {z j : UInt32}
    (hj : j ∈ before cy ++ after cy ∨ j ∈ l.inorder ∨ j ∈ before c ++ after c) :
    j ∈ before (cy ++ .R l z :: c) ++ after (cy ++ .R l z :: c) := by
  rw [before_append, after_append]
  simp only [before, after, List.mem_append] at hj ⊢
  rcases hj with (a | a) | a | (a | a) <;> simp [a]

/-- What the fix-up needs after `tree_unlink` reported the color `m` of
the removed position: for black, the position is one black hook short in
an otherwise colored tree; for red, the tree has the red-black coloring
already. -/
def Ready (ns : Array TreeNode) (h : UInt32) (C : List Frame) (S : T) (m : UInt32) : Prop :=
  (m = 0 ∧ Colored ns S ∧ CtxColored ns C (bh ns S + 1) false ∧
      (C ≠ [] → Black ns (plug C S))) ∨
    (m = 1 ∧ RedBlack ns h (plug C S))

theorem Ready.congr {ns ns' : Array TreeNode} {h : UInt32} {C : List Frame} {S : T} {m : UInt32}
    (hm : ∀ j, (rd ns' j).meta_ = (rd ns j).meta_) (hr : Ready ns h C S m) :
    Ready ns' h C S m := by
  rcases hr with ⟨a, b, c, d⟩ | ⟨a, b⟩
  · refine Or.inl ⟨a, colored_congr (fun j _ => hm j) b, ?_,
      fun hne => (black_congr (fun j _ => hm j)).mpr (d hne)⟩
    rw [bh_congr (fun j _ => hm j)]
    exact ctx_congr (fun j _ => hm j) c
  · exact Or.inr ⟨a, redBlack_congr hm b⟩

/-- Removing a hook with a missing child from a red-black tree: its other
subtree takes its place. -/
theorem ready_one {ns : Array TreeNode} {h : UInt32} {c : List Frame} {ZL ZR : T} {z : UInt32}
    (hrb : RedBlack ns h (plug c (.node ZL z ZR))) (hcase : ZL = .nil ∨ ZR = .nil) :
    Ready ns h c (pick ZL ZR) (rd ns z).meta_ := by
  obtain ⟨hX, hcb, hcr⟩ := colored_of_plug c (.node ZL z ZR) hrb.colored
  obtain ⟨k1, k2, k3, k4⟩ := colored_node.mp hX
  have hS : Colored ns (pick ZL ZR) ∧ bh ns (pick ZL ZR) = 0 ∧ bh ns ZL = 0 := by
    rcases hcase with e | e
    · subst e
      exact ⟨k4, k2.symm, rfl⟩
    · subst e
      cases ZL with
      | nil => exact ⟨trivial, rfl, rfl⟩
      | node a b d => exact ⟨k3, k2, k2⟩
  rcases k1 with k1 | ⟨k1, kl, kr⟩
  · have hXn : bh ns (.node ZL z ZR) = bh ns (pick ZL ZR) + 1 := by
      rw [bh_node, k1, if_pos rfl, hS.2.2, hS.2.1]
    have hctx := hcb (black_node.mpr k1)
    rw [hXn] at hctx
    exact Or.inl ⟨k1, hS.1, hctx, fun hne =>
      black_plug_root c _ _ (fun _ _ => rfl) hrb.root (fun e => absurd e hne)⟩
  · have hXn : bh ns (.node ZL z ZR) = 0 := by
      rw [bh_node, k1, if_neg one_ne_zero, hS.2.2]
    have hnb : ¬ Black ns (.node ZL z ZR) := fun hb => by
      rw [black_node.mp hb] at k1
      exact one_ne_zero k1.symm
    have hctx := hcr hnb
    rw [hXn] at hctx
    have hSnil : pick ZL ZR = .nil := by
      rcases hcase with e | e
      · subst e
        cases ZR with
        | nil => rfl
        | node a b d =>
          have h0 : bh ns (.node a b d) = 0 := k2.symm
          rw [bh_node, if_pos (black_node.mp kr)] at h0
          omega
      · subst e
        cases ZL with
        | nil => rfl
        | node a b d =>
          have h0 : bh ns (.node a b d) = 0 := k2
          rw [bh_node, if_pos (black_node.mp kl)] at h0
          omega
    rw [hSnil]
    have hcne : c ≠ [] := fun e => by
      subst e
      exact hnb hrb.root
    exact Or.inr ⟨k1, hrb.header,
      black_plug_root c _ _ (fun _ _ => rfl) hrb.root (fun e => absurd e hcne),
      colored_plug c .nil 0 true trivial rfl (fun e => by cases e) hctx⟩

/-- Removing a hook with two children from a red-black tree: its in-order
successor `y` takes its place and its color, and the removed position is
the old one of `y`. -/
theorem ready_two {ns ns' : Array TreeNode} {h : UInt32} {c cy : List Frame} {ZL YR : T}
    {z y : UInt32} (hrb : RedBlack ns h (plug c (.node ZL z (plug cy (.node .nil y YR)))))
    (hnd : (plug c (.node ZL z (plug cy (.node .nil y YR)))).inorder.Nodup)
    (hoff : ∀ j, j ≠ y → (rd ns' j).meta_ = (rd ns j).meta_)
    (hy : (rd ns' y).meta_ = (rd ns z).meta_) (hh : (rd ns' h).meta_ = 0) :
    Ready ns' h (cy ++ .R ZL y :: c) YR (rd ns y).meta_ := by
  have e1 : plug c (.node ZL z (plug cy (.node .nil y YR))) =
      plug (cy ++ .R ZL z :: c) (.node .nil y YR) := by
    rw [plug_append]; rfl
  have hcol := hrb.colored
  rw [e1] at hcol hnd
  obtain ⟨hX, hcb, hcr⟩ := colored_of_plug _ _ hcol
  obtain ⟨k1, k2, _, k4⟩ := colored_node.mp hX
  rw [inorder_plug] at hnd
  simp only [T.inorder] at hnd
  have hd := red_distinct hnd
  have hYR' : ∀ j ∈ YR.inorder, (rd ns' j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inl hj)))
  have hcy' : ∀ j ∈ before cy ++ after cy, (rd ns' j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (mem_ctx_append (Or.inl hj)))))
  have hZL' : ∀ j ∈ ZL.inorder, (rd ns' j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (mem_ctx_append (Or.inr (Or.inl hj))))))
  have hc' : ∀ j ∈ before c ++ after c, (rd ns' j).meta_ = (rd ns j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (mem_ctx_append (Or.inr (Or.inr hj))))))
  have hYn : bh ns YR = 0 := k2.symm
  have hroot : Black ns' (plug (cy ++ .R ZL y :: c) YR) := by
    rw [plug_append]
    exact black_plug_root c (.node ZL z (plug cy (.node .nil y YR))) (.node ZL y (plug cy YR))
      hc' hrb.root (fun _ hb => black_node.mpr (by rw [hy]; exact black_node.mp hb))
  rcases k1 with k1 | ⟨k1, _, kr⟩
  · have hXn : bh ns (.node .nil y YR) = bh ns' YR + 1 := by
      rw [bh_node, k1, if_pos rfl, bh_congr hYR', hYn]
      rfl
    have hctx := hcb (black_node.mpr k1)
    rw [hXn] at hctx
    exact Or.inl ⟨k1, colored_congr hYR' k4, ctx_rename hy hZL' hc' cy _ _ hcy' hctx,
      fun _ => hroot⟩
  · have hXn : bh ns (.node .nil y YR) = 0 := by
      rw [bh_node, k1, if_neg one_ne_zero]
      rfl
    have hnb : ¬ Black ns (.node .nil y YR) := fun hb => by
      rw [black_node.mp hb] at k1
      exact one_ne_zero k1.symm
    have hctx := hcr hnb
    rw [hXn] at hctx
    have hYnil : YR = .nil := by
      cases YR with
      | nil => rfl
      | node a b d =>
        rw [bh_node, if_pos (black_node.mp kr)] at hYn
        omega
    subst hYnil
    exact Or.inr ⟨k1, hh, hroot, colored_plug _ .nil 0 true trivial rfl (fun e => by cases e)
      (ctx_rename hy hZL' hc' cy _ _ hcy' hctx)⟩

/-- **`tree_unlink` on a red-black tree leaves the state the fix-up
starts in.** With everything `tree_unlink_spec` states: when the reported
color is black, the removed position is one black hook short in an
otherwise colored tree; when it is red, the tree has the red-black
coloring. The depth of the position is below the old height. -/
theorem tree_unlink_ready {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hfc : FirstCached ns h t) (hrb : RedBlack ns h t) {pre rest : List UInt32} {z : UInt32}
    (he : t.inorder = pre ++ z :: rest) (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ res ns' C S, tree_unlink ns h z fuel = some (res, ns') ∧
      Removed ns ns' h t (plug C S) z pre rest ∧ Shape ns' h S res.parent res.child ∧
      Path ns' h C res.parent res.child h (rd ns' h).left ∧ Ready ns' h C S res.meta_ ∧
      C.length + 1 ≤ t.height := by
  by_cases hone : (rd ns z).left = h ∨ (rd ns z).right = h
  · obtain ⟨res, ns', c, S, h1, h2, h3, h4, h5, h6, ZL, ZR, e, hcase, eS⟩ :=
      tree_unlink_one_child_spec ht hfc he hone fuel hfuel
    refine ⟨res, ns', c, S, h1, h2, h5, h6, ?_, ?_⟩
    · rw [h3, eS]
      exact (ready_one (by rw [← e]; exact hrb) hcase).congr h4
    · have hh := height_plug c (.node ZL z ZR)
      rw [← e] at hh
      simp only [T.height] at hh
      omega
  · obtain ⟨res, ns', C, S, y, h1, h2, _, h3, h4, h5, h6, h7, c, cy, ZL, e, eC⟩ :=
      tree_unlink_two_children_spec ht hfc he (fun e => hone (Or.inl e))
        (fun e => hone (Or.inr e)) fuel hfuel
    refine ⟨res, ns', C, S, h1, h2, h6, h7, ?_, ?_⟩
    · rw [h3, eC]
      exact ready_two (by rw [← e]; exact hrb) (by rw [← e]; exact ht.nodup) h4 h5
        (by rw [h2.hmeta]; exact hrb.header)
    · have hh := height_plug c (.node ZL z (plug cy (.node .nil y S)))
      rw [← e] at hh
      have hh2 := height_plug cy (.node .nil y S)
      simp only [T.height] at hh hh2
      rw [eC]
      simp only [List.length_append, List.length_cons]
      omega

/-! ## `rb_erase` -/

/-- **`rb_erase` removes exactly one element and restores the red-black
coloring.** For every hook array spelling a well-formed tree `t` with the
red-black coloring, an exact cached leftmost element and a zero header
count, and every element `z` of it, `rb_erase` returns a result that is
`Removed` — a well-formed tree whose in-order sequence is the old one
without `z`, keys of elements, weights and hooks outside the tree kept,
`z` unlinked, the cached leftmost element exact, the search order and the
count invariant kept — and that is `RedBlack` again. Fuel: more than the
height. -/
theorem rb_erase_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hfc : FirstCached ns h t) (hrb : RedBlack ns h t) (h0 : (rd ns h).count = 0)
    {pre rest : List UInt32} {z : UInt32} (he : t.inorder = pre ++ z :: rest) (fuel : Nat)
    (hfuel : t.height < fuel) :
    ∃ ns' t', rb_erase ns h z fuel = some ((), ns') ∧ Removed ns ns' h t t' z pre rest ∧
      RedBlack ns' h t' := by
  obtain ⟨res, n1, C, S, e1, hrm, hS, hP, hready, hlen⟩ :=
    tree_unlink_ready ht hfc hrb he fuel hfuel
  rcases hready with ⟨hm, hSC, hctx, hroot⟩ | ⟨hm, hrb1⟩
  · obtain ⟨ns', t', e2, htr, hrb'⟩ := rb_erase_fixup_spec hrm.tree hS hP
      (by rw [hrm.hmeta]; exact hrb.header) hSC rfl hctx hroot fuel (by omega)
    have hnd := ht.nodup
    rw [he] at hnd
    have hzn : z ∉ (plug C S).inorder := by
      rw [hrm.new]
      exact (mid_not_mem hnd).1
    have hzh : z ≠ h := (shape_mem ht.shape z (by rw [he]; simp)).1
    refine ⟨ns', t', by simp [rb_erase, e1, hm, e2], ?_, hrb'⟩
    exact {
      tree := htr.tree
      old := hrm.old
      new := htr.inorder.trans hrm.new
      size := htr.kept.size.trans hrm.size
      key := fun j hj => (htr.kept.key j).trans (hrm.key j hj)
      weight := fun j => (htr.kept.weight j).trans (hrm.weight j)
      hkey := (htr.kept.key h).trans hrm.hkey
      hcount := htr.kept.hcount.trans hrm.hcount
      hmeta := hrb'.header.trans hrb.header.symm
      other := fun j hjt hjh => (htr.other j hjh (fun hin => hjt (by
        rw [hrm.new, List.mem_append] at hin
        rw [hrm.old]
        rcases hin with a | a <;> simp [a]))).trans (hrm.other j hjt hjh)
      unlinked := by rw [htr.other z hzh hzn]; exact hrm.unlinked
      first := htr.kept.firstCached htr.inorder hrm.first
      sorted := fun hs => htr.kept.sorted htr.inorder (hrm.sorted hs)
      counted := fun hc => htr.counted (hrm.counted hc) (by rw [hrm.hcount]; exact h0) }
  · exact ⟨n1, plug C S, by simp [rb_erase, e1, hm], hrm, hrb1⟩

/-- **`rb_erase`**, with fuel in the number of elements: on a tree with
the red-black coloring, the search order and the count invariant, erasing
the element `z` removes exactly `z` from the in-order sequence and returns
a tree with the red-black coloring, the search order and the count
invariant. Fuel: more than `2 * log2 (n + 1)` for `n` elements. -/
theorem rb_erase_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hfc : FirstCached ns h t) (hrb : RedBlack ns h t) (hso : Sorted ns t)
    (hc : TreeRefinement.Counted ns t) (h0 : (rd ns h).count = 0) {pre rest : List UInt32}
    {z : UInt32} (he : t.inorder = pre ++ z :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ ns' t', rb_erase ns h z fuel = some ((), ns') ∧ Removed ns ns' h t t' z pre rest ∧
      RedBlack ns' h t' ∧ Sorted ns' t' ∧ TreeRefinement.Counted ns' t' := by
  obtain ⟨ns', t', e, hrm, hrb'⟩ :=
    rb_erase_spec ht hfc hrb h0 he fuel (hrb.fuel (k := 0) hfuel)
  exact ⟨ns', t', e, hrm, hrb', hrm.sorted hso, hrm.counted hc⟩

end Oak.Stdlib.Intrusive.TreeEraseFixup
