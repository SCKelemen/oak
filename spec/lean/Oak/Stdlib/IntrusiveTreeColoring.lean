import Oak.Stdlib.IntrusiveTreeRefinement

/-!
# Oak.Stdlib.IntrusiveTreeColoring — the insert fix-up restores the coloring

`IntrusiveTreeRefinement.lean` proves that the extracted red-black insert
keeps the shape well-formed, the order and the counts. This file proves,
for every hook array, that it also keeps the red-black coloring invariant,
and transfers the height bound of the hand model (`rb_height_bound` in
`IntrusiveTreeLaws.lean`) to the extracted insert.

## The invariant

Colors are read from the hook array: `meta_ = 0` is black, `meta_ = 1` is
red. `Colored ns t` says every hook of `t` is black, or is red with two
black children (a missing child counts as black), and the two subtrees of
every hook have the same black height `bh`. `RedBlack ns h t` adds a black
header and a black root; it is the coloring part of what `rb_validate`
checks. `CtxColored ns c n red` is the same invariant for a context whose
hole has black height `n`: with `red = false` the hole must be filled by a
black-rooted subtree, with `red = true` any root color is accepted.

## What is proved

1. `fixup_loop_colored`: the loop of `rb_insert_fixup`, started at a red
   hook whose subtree is colored and whose context is colored up to the
   color of the hook's parent, ends in a colored tree. The result tree of
   every case is the explicit shape given by `rotL_tree`/`rotR_tree`.
2. `rb_insert_fixup_colored` and `fixup_after_insert_colored`: after the
   link of a red leaf into a `RedBlack` tree, `rb_insert_fixup` returns a
   `RedBlack` tree, together with everything `Fixed` states.
3. `RedBlack.height_le`: a `RedBlack` tree has height at most
   `2 * log2 (n + 1)` for `n` elements, by `rb_height_bound` through
   `toModel`. `redBlack_init`: `tree_init` gives the empty `RedBlack` tree.
4. The insert theorems restated with the coloring in the hypothesis and
   in the conclusion and with fuel in the number of elements
   (`rb_link_after_balanced`, `rb_link_before_balanced` and their `_nil`
   forms, `rb_insert_equal_balanced`), and the query, link and weight
   theorems of `IntrusiveTreeRefinement.lean` restated with fuel in the
   number of elements (`*_balanced`).
-/

namespace Oak.Stdlib.Intrusive.TreeColoring

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.IntrusiveTree (CTree)

/-! ## The coloring invariant -/

/-- The root is black; a missing child is black. -/
def Black (ns : Array TreeNode) : T → Prop
  | .nil => True
  | .node _ i _ => (rd ns i).meta_ = 0

/-- The number of black hooks on the leftmost path. -/
def bh (ns : Array TreeNode) : T → Nat
  | .nil => 0
  | .node l i _ => bh ns l + (if (rd ns i).meta_ = 0 then 1 else 0)

/-- The coloring invariant below the root: every hook is black, or red
with two black children, and its two subtrees have the same black height.
The root itself may be red. -/
def Colored (ns : Array TreeNode) : T → Prop
  | .nil => True
  | .node l i r =>
    ((rd ns i).meta_ = 0 ∨ ((rd ns i).meta_ = 1 ∧ Black ns l ∧ Black ns r)) ∧
      bh ns l = bh ns r ∧ Colored ns l ∧ Colored ns r

/-- The red-black coloring invariant: a black header, a black root, no red
hook with a red child, and the same number of black hooks on every path
from the root to a missing child. -/
structure RedBlack (ns : Array TreeNode) (h : UInt32) (t : T) : Prop where
  header : (rd ns h).meta_ = 0
  root : Black ns t
  colored : Colored ns t

theorem colored_node {ns : Array TreeNode} {l r : T} {i : UInt32} :
    Colored ns (.node l i r) ↔
      ((rd ns i).meta_ = 0 ∨ ((rd ns i).meta_ = 1 ∧ Black ns l ∧ Black ns r)) ∧
        bh ns l = bh ns r ∧ Colored ns l ∧ Colored ns r := Iff.rfl

theorem bh_node (ns : Array TreeNode) (l r : T) (i : UInt32) :
    bh ns (.node l i r) = bh ns l + (if (rd ns i).meta_ = 0 then 1 else 0) := rfl

theorem black_node {ns : Array TreeNode} {l r : T} {i : UInt32} :
    Black ns (.node l i r) ↔ (rd ns i).meta_ = 0 := Iff.rfl

theorem one_ne_zero : ¬ (1 : UInt32) = 0 := by decide

/-! ## Colors elsewhere do not matter -/

theorem black_congr {ns ns' : Array TreeNode} : ∀ {s : T},
    (∀ j ∈ s.inorder, (rd ns' j).meta_ = (rd ns j).meta_) → (Black ns' s ↔ Black ns s)
  | .nil, _ => Iff.rfl
  | .node _ i _, hm => by
    rw [black_node, black_node, hm i (by simp [T.inorder])]

theorem bh_congr {ns ns' : Array TreeNode} : ∀ {s : T},
    (∀ j ∈ s.inorder, (rd ns' j).meta_ = (rd ns j).meta_) → bh ns' s = bh ns s := by
  intro s
  induction s with
  | nil => intro _; rfl
  | node l i r ihl _ =>
    intro hm
    rw [bh_node, bh_node, ihl (fun j hj => hm j (by simp [T.inorder, hj])),
      hm i (by simp [T.inorder])]

theorem colored_congr {ns ns' : Array TreeNode} : ∀ {s : T},
    (∀ j ∈ s.inorder, (rd ns' j).meta_ = (rd ns j).meta_) → Colored ns s → Colored ns' s := by
  intro s
  induction s with
  | nil => intro _ _; trivial
  | node l i r ihl ihr =>
    intro hm hc
    have hl : ∀ j ∈ l.inorder, (rd ns' j).meta_ = (rd ns j).meta_ :=
      fun j hj => hm j (by simp [T.inorder, hj])
    have hr : ∀ j ∈ r.inorder, (rd ns' j).meta_ = (rd ns j).meta_ :=
      fun j hj => hm j (by simp [T.inorder, hj])
    rw [colored_node] at hc ⊢
    rw [hm i (by simp [T.inorder]), black_congr hl, black_congr hr, bh_congr hl, bh_congr hr]
    exact ⟨hc.1, hc.2.1, ihl hl hc.2.2.1, ihr hr hc.2.2.2⟩

/-! ## Contexts -/

/-- The subtree a frame carries beside its hole. -/
def sib : Frame → T
  | .L _ r => r
  | .R l _ => l

/-- The coloring invariant of a context whose hole has black height `n`.
With `red = false` the hole must be filled by a black-rooted subtree; with
`red = true` it may be filled by a red-rooted one, so the hook above the
hole is black. -/
def CtxColored (ns : Array TreeNode) : List Frame → Nat → Bool → Prop
  | [], _, _ => True
  | f :: c, n, red => Colored ns (sib f) ∧ bh ns (sib f) = n ∧
      (((rd ns f.idx).meta_ = 0 ∧ CtxColored ns c (n + 1) false) ∨
        ((rd ns f.idx).meta_ = 1 ∧ red = false ∧ Black ns (sib f) ∧ CtxColored ns c n true))

theorem ctx_cons {ns : Array TreeNode} {f : Frame} {c : List Frame} {n : Nat} {red : Bool} :
    CtxColored ns (f :: c) n red ↔ Colored ns (sib f) ∧ bh ns (sib f) = n ∧
      (((rd ns f.idx).meta_ = 0 ∧ CtxColored ns c (n + 1) false) ∨
        ((rd ns f.idx).meta_ = 1 ∧ red = false ∧ Black ns (sib f) ∧ CtxColored ns c n true)) :=
  Iff.rfl

/-- Under a hook that is not black, a context that accepts a black hole
has a red hook above the hole, a black sibling, and the rest accepts a red
root. -/
theorem ctx_red_parent {ns : Array TreeNode} {f : Frame} {c : List Frame} {n : Nat}
    (hc : CtxColored ns (f :: c) n false) (hm : ¬ (rd ns f.idx).meta_ = 0) :
    Colored ns (sib f) ∧ bh ns (sib f) = n ∧ Black ns (sib f) ∧ (rd ns f.idx).meta_ = 1 ∧
      CtxColored ns c n true := by
  obtain ⟨h1, h2, h3⟩ := ctx_cons.mp hc
  rcases h3 with ⟨k, _⟩ | ⟨k1, _, k2, k3⟩
  · exact absurd k hm
  · exact ⟨h1, h2, k2, k1, k3⟩

/-- A context that accepts a red root has a black hook above the hole. -/
theorem ctx_black_parent {ns : Array TreeNode} {f : Frame} {c : List Frame} {n : Nat}
    (hc : CtxColored ns (f :: c) n true) :
    Colored ns (sib f) ∧ bh ns (sib f) = n ∧ (rd ns f.idx).meta_ = 0 ∧
      CtxColored ns c (n + 1) false := by
  obtain ⟨h1, h2, h3⟩ := ctx_cons.mp hc
  rcases h3 with ⟨k1, k2⟩ | ⟨_, k, _⟩
  · exact ⟨h1, h2, k1, k2⟩
  · cases k

theorem ctx_top_black {ns : Array TreeNode} {f : Frame} {c : List Frame} {n : Nat}
    (hc : CtxColored ns (f :: c) n false) (hm : (rd ns f.idx).meta_ = 0) :
    CtxColored ns (f :: c) n true := by
  obtain ⟨h1, h2, h3⟩ := ctx_cons.mp hc
  rcases h3 with ⟨_, k⟩ | ⟨k, _⟩
  · exact ctx_cons.mpr ⟨h1, h2, Or.inl ⟨hm, k⟩⟩
  · rw [hm] at k
    exact absurd k.symm one_ne_zero

theorem sib_sub {f : Frame} {c : List Frame} {j : UInt32} (hj : j ∈ (sib f).inorder) :
    j ∈ before (f :: c) ++ after (f :: c) := by
  cases f <;> simp only [sib] at hj <;> simp [before, after, hj]

theorem idx_sub (f : Frame) (c : List Frame) : f.idx ∈ before (f :: c) ++ after (f :: c) :=
  spine_sub (f :: c) _ (by simp [spine])

theorem ctx_congr {ns ns' : Array TreeNode} : ∀ {c : List Frame} {n : Nat} {red : Bool},
    (∀ j ∈ before c ++ after c, (rd ns' j).meta_ = (rd ns j).meta_) →
    CtxColored ns c n red → CtxColored ns' c n red := by
  intro c
  induction c with
  | nil => intro _ _ _ _; trivial
  | cons f c ih =>
    intro n red hm hc
    have hs : ∀ j ∈ (sib f).inorder, (rd ns' j).meta_ = (rd ns j).meta_ :=
      fun j hj => hm j (sib_sub hj)
    have hc' : ∀ j ∈ before c ++ after c, (rd ns' j).meta_ = (rd ns j).meta_ :=
      fun j hj => hm j (ctx_mono hj)
    rw [ctx_cons] at hc ⊢
    rw [hm _ (idx_sub f c), black_congr hs, bh_congr hs]
    refine ⟨colored_congr hs hc.1, hc.2.1, ?_⟩
    rcases hc.2.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, ih hc' h2⟩
    · exact Or.inr ⟨h1, h2, h3, ih hc' h4⟩

theorem plug_cons (f : Frame) (c : List Frame) (s : T) : plug (f :: c) s = plug c (plug [f] s) := by
  cases f <;> rfl

theorem colored_frame (ns : Array TreeNode) (f : Frame) (s : T) :
    Colored ns (plug [f] s) ↔
      ((rd ns f.idx).meta_ = 0 ∨ ((rd ns f.idx).meta_ = 1 ∧ Black ns s ∧ Black ns (sib f))) ∧
        bh ns s = bh ns (sib f) ∧ Colored ns s ∧ Colored ns (sib f) := by
  cases f with
  | L j r => exact Iff.rfl
  | R l j =>
    show Colored ns (.node l j s) ↔ _
    rw [colored_node]
    simp only [Frame.idx, sib]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1.imp id (fun k => ⟨k.1, k.2.2, k.2.1⟩), h2.symm, h4, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1.imp id (fun k => ⟨k.1, k.2.2, k.2.1⟩), h2.symm, h4, h3⟩

theorem bh_frame {ns : Array TreeNode} (f : Frame) (s : T) (he : bh ns s = bh ns (sib f)) :
    bh ns (plug [f] s) = bh ns s + (if (rd ns f.idx).meta_ = 0 then 1 else 0) := by
  cases f with
  | L j r => rfl
  | R l j =>
    show bh ns (.node l j s) = _
    rw [bh_node, he]
    rfl

theorem black_frame {ns : Array TreeNode} (f : Frame) (s : T) :
    Black ns (plug [f] s) ↔ (rd ns f.idx).meta_ = 0 := by
  cases f <;> exact Iff.rfl

/-- A colored subtree in a context that accepts it is a colored tree. -/
theorem colored_plug {ns : Array TreeNode} : ∀ (c : List Frame) (s : T) (n : Nat) (red : Bool),
    Colored ns s → bh ns s = n → (red = false → Black ns s) → CtxColored ns c n red →
    Colored ns (plug c s) := by
  intro c
  induction c with
  | nil => intro s n red hs _ _ _; exact hs
  | cons f c ih =>
    intro s n red hs hn hb hc
    rw [plug_cons]
    obtain ⟨h1, h2, h3⟩ := ctx_cons.mp hc
    have he : bh ns s = bh ns (sib f) := by rw [hn, h2]
    rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5, h6, h7⟩
    · exact ih _ (n + 1) false ((colored_frame ns f s).mpr ⟨Or.inl h4, he, hs, h1⟩)
        (by rw [bh_frame f s he, hn, if_pos h4]) (fun _ => (black_frame f s).mpr h4) h5
    · exact ih _ n true ((colored_frame ns f s).mpr ⟨Or.inr ⟨h4, hb h5, h6⟩, he, hs, h1⟩)
        (by rw [bh_frame f s he, hn, if_neg (by rw [h4]; exact one_ne_zero)]; rfl)
        (fun e => by cases e) h7

/-- A colored tree, taken apart at a subtree: the subtree is colored and
the context accepts its root color. -/
theorem colored_of_plug {ns : Array TreeNode} : ∀ (c : List Frame) (s : T),
    Colored ns (plug c s) → Colored ns s ∧ (Black ns s → CtxColored ns c (bh ns s) false) ∧
      (¬ Black ns s → CtxColored ns c (bh ns s) true) := by
  intro c
  induction c with
  | nil => intro s hc; exact ⟨hc, fun _ => trivial, fun _ => trivial⟩
  | cons f c ih =>
    intro s hc
    rw [plug_cons] at hc
    obtain ⟨h1, h2, h3⟩ := ih _ hc
    obtain ⟨k1, k2, k3, k4⟩ := (colored_frame ns f s).mp h1
    have hb := bh_frame (ns := ns) f s k2
    have hblack : (rd ns f.idx).meta_ = 0 → CtxColored ns c (bh ns s + 1) false := by
      intro hm
      have := h2 ((black_frame f s).mpr hm)
      rw [hb, if_pos hm] at this
      exact this
    refine ⟨k3, fun hbs => ?_, fun hbs => ?_⟩
    · refine ctx_cons.mpr ⟨k4, k2.symm, ?_⟩
      rcases k1 with k1 | ⟨k1, _, k5⟩
      · exact Or.inl ⟨k1, hblack k1⟩
      · have hm : ¬ (rd ns f.idx).meta_ = 0 := by rw [k1]; exact one_ne_zero
        have := h3 (fun hbl => hm ((black_frame f s).mp hbl))
        rw [hb, if_neg hm] at this
        exact Or.inr ⟨k1, rfl, k5, this⟩
    · refine ctx_cons.mpr ⟨k4, k2.symm, Or.inl ?_⟩
      rcases k1 with k1 | ⟨_, k5, _⟩
      · exact ⟨k1, hblack k1⟩
      · exact absurd k5 hbs

/-! ## The shape is determined by the links -/

theorem shape_unique {ns : Array TreeNode} {h : UInt32} : ∀ {t t' : T} {p p' x : UInt32},
    Shape ns h t p x → Shape ns h t' p' x → t = t' := by
  intro t
  induction t with
  | nil =>
    intro t' p p' x hs hs'
    cases t' with
    | nil => rfl
    | node l i r =>
      simp only [Shape] at hs hs'
      exact absurd (hs'.1.symm.trans hs) hs'.2.1
  | node l i r ihl ihr =>
    intro t' p p' x hs hs'
    cases t' with
    | nil =>
      simp only [Shape] at hs hs'
      exact absurd (hs.1.symm.trans hs') hs.2.1
    | node l' i' r' =>
      simp only [Shape] at hs hs'
      obtain ⟨e1, _, _, _, a, b⟩ := hs
      obtain ⟨e2, _, _, _, a', b'⟩ := hs'
      have e : i = i' := e1.symm.trans e2
      subst e
      rw [ihl a a', ihr b b']

/-- A hook array spells at most one tree. -/
theorem tree_unique {ns : Array TreeNode} {h : UInt32} {t t' : T} (ht : Tree ns h t)
    (ht' : Tree ns h t') : t = t' :=
  shape_unique ht.shape ht'.shape

/-! ## The height bound of the hand model -/

/-- The colored tree of the hand model that a hook array spells. -/
def toModel (ns : Array TreeNode) : T → IntrusiveTree.Tree
  | .nil => .nil
  | .node l i r =>
    .node (if (rd ns i).meta_ = 0 then .black else .red) (toModel ns l) i.toNat (toModel ns r)

theorem toModel_height (ns : Array TreeNode) (t : T) : (toModel ns t).height = t.height := by
  induction t with
  | nil => rfl
  | node l i r ihl ihr => simp [toModel, IntrusiveTree.Tree.height, T.height, ihl, ihr]

theorem toModel_size (ns : Array TreeNode) (t : T) : (toModel ns t).size = t.inorder.length := by
  induction t with
  | nil => rfl
  | node l i r ihl ihr =>
    simp only [toModel, IntrusiveTree.Tree.size, T.inorder, ihl, ihr, List.length_append,
      List.length_cons]
    omega

/-- A colored hook array spells a red-black tree of the hand model. -/
theorem toModel_rb {ns : Array TreeNode} : ∀ (t : T), Colored ns t →
    ∃ c, IntrusiveTree.RB (toModel ns t) c (bh ns t) ∧ (Black ns t → c = .black) := by
  intro t
  induction t with
  | nil => intro _; exact ⟨.black, .nil, fun _ => rfl⟩
  | node l i r ihl ihr =>
    intro hc
    obtain ⟨h1, h2, h3, h4⟩ := colored_node.mp hc
    obtain ⟨cl, rl, bl⟩ := ihl h3
    obtain ⟨cr, rr, br⟩ := ihr h4
    rw [← h2] at rr
    rcases h1 with h1 | ⟨h1, h5, h6⟩
    · refine ⟨.black, ?_, fun _ => rfl⟩
      simp only [toModel, bh, if_pos h1]
      exact .black rl rr
    · have h0 : ¬ (rd ns i).meta_ = 0 := by rw [h1]; exact one_ne_zero
      refine ⟨.red, ?_, fun hb => absurd (black_node.mp hb) h0⟩
      simp only [toModel, bh, if_neg h0, Nat.add_zero]
      rw [bl h5] at rl
      rw [br h6] at rr
      exact .red rl rr

/-- **The height bound.** A tree with the red-black coloring has height at
most `2 * log2 (n + 1)` for `n` elements. -/
theorem RedBlack.height_le {ns : Array TreeNode} {h : UInt32} {t : T} (hrb : RedBlack ns h t) :
    t.height ≤ 2 * Nat.log2 (t.inorder.length + 1) := by
  obtain ⟨c, hm, hcb⟩ := toModel_rb t hrb.colored
  rw [hcb hrb.root] at hm
  have := IntrusiveTree.rb_height_bound hm
  rwa [toModel_height, toModel_size] at this

/-! ## Distinctness, read off the in-order sequence -/

theorem frame_split {f : Frame} {c : List Frame} {X : List UInt32}
    (hn : (before (f :: c) ++ (X ++ after (f :: c))).Nodup) :
    (before c ++ (X ++ after c)).Nodup ∧ f.idx ∉ before c ++ (X ++ after c) ∧
      f.idx ∉ (sib f).inorder ∧ (sib f).inorder.Nodup ∧
      (∀ j ∈ (sib f).inorder, j ∉ before c ++ (X ++ after c)) := by
  cases f with
  | L j r =>
    simp only [before, after, Frame.idx, sib] at hn ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
  | R l j =>
    simp only [before, after, Frame.idx, sib] at hn ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem frame_mem {f : Frame} {c : List Frame} {X : List UInt32} (j : UInt32) :
    j ∈ before (f :: c) ++ (X ++ after (f :: c)) ↔
      (j = f.idx ∨ j ∈ (sib f).inorder ∨ j ∈ before c ++ (X ++ after c)) := by
  cases f with
  | L k r => simp only [before, after, Frame.idx, sib]; grind
  | R l k => simp only [before, after, Frame.idx, sib]; grind

theorem recolor_aux {p u g : UInt32} {X S W Z U ul ur BA : List UInt32}
    (hpW : p ∉ W) (hpS : p ∉ S) (hSW : ∀ j ∈ S, j ∉ W) (hgZ : g ∉ Z) (hgU : g ∉ U)
    (hUn : U.Nodup) (hU : U = ul ++ u :: ur) (hUZ : ∀ j ∈ U, j ∉ Z)
    (hW : ∀ j, j ∈ W ↔ (j = g ∨ j ∈ U ∨ j ∈ Z)) (hZ : ∀ j, j ∈ Z ↔ (j ∈ X ∨ j ∈ BA)) :
    p ≠ u ∧ p ≠ g ∧ u ≠ g ∧
      (∀ j, j ∈ X ∨ j ∈ S ∨ j ∈ ul ∨ j ∈ ur ∨ j ∈ BA → j ≠ p ∧ j ≠ u ∧ j ≠ g) := by
  subst hU
  grind

theorem recolor_distinct {f1 f2 : Frame} {c2 : List Frame} {X : List UInt32} {ul ur : T}
    {u : UInt32} (hu : sib f2 = .node ul u ur)
    (hn : (before (f1 :: f2 :: c2) ++ (X ++ after (f1 :: f2 :: c2))).Nodup) :
    f1.idx ≠ u ∧ f1.idx ≠ f2.idx ∧ u ≠ f2.idx ∧
      (∀ j, j ∈ X ∨ j ∈ (sib f1).inorder ∨ j ∈ ul.inorder ∨ j ∈ ur.inorder ∨
          j ∈ before c2 ++ after c2 → j ≠ f1.idx ∧ j ≠ u ∧ j ≠ f2.idx) := by
  obtain ⟨n1, a1, a2, _, a4⟩ := frame_split hn
  obtain ⟨_, b1, b2, b3, b4⟩ := frame_split n1
  rw [hu] at b2 b3 b4
  exact recolor_aux a1 a2 a4 b1 b2 b3 rfl b4 (fun j => by rw [frame_mem, hu])
    (fun j => by simp only [List.mem_append]; grind)
theorem finish_distinct_R {A B U bc ac : List UInt32} {q g : UInt32}
    (hn : (bc ++ (((A ++ q :: B) ++ g :: U) ++ ac)).Nodup) :
    q ≠ g ∧ (∀ j, j ∈ A ∨ j ∈ B ∨ j ∈ U ∨ j ∈ bc ++ ac → j ≠ q ∧ j ≠ g) := by
  grind

theorem finish_distinct_L {A B U bc ac : List UInt32} {q g : UInt32}
    (hn : (bc ++ ((U ++ g :: (B ++ q :: A)) ++ ac)).Nodup) :
    q ≠ g ∧ (∀ j, j ∈ A ∨ j ∈ B ∨ j ∈ U ∨ j ∈ bc ++ ac → j ≠ q ∧ j ≠ g) := by
  grind


/-! ## The fix-up -/

theorem red_root {ns : Array TreeNode} {h : UInt32} {U : T} {p0 u : UInt32}
    (hs : Shape ns h U p0 u) (hm0 : (rd ns h).meta_ = 0) (hu : (rd ns u).meta_ = 1) :
    ∃ ul ur, U = .node ul u ur := by
  cases U with
  | nil =>
    simp only [Shape] at hs
    rw [hs, hm0] at hu
    exact absurd hu.symm one_ne_zero
  | node a i b =>
    simp only [Shape] at hs
    exact ⟨a, b, by rw [hs.1]⟩

theorem black_of_not_red {ns : Array TreeNode} {h : UInt32} {U : T} {p0 u : UInt32}
    (hs : Shape ns h U p0 u) (hc : Colored ns U) (hu : ¬ (rd ns u).meta_ = 1) : Black ns U := by
  cases U with
  | nil => trivial
  | node a i b =>
    simp only [Shape] at hs
    rw [hs.1] at hu
    rcases (colored_node.mp hc).1 with k | k
    · exact k
    · exact absurd k.1 hu

/-- A red root with a colored subtree: its children are black, colored and
of the black height of the subtree. -/
theorem red_node {ns : Array TreeNode} {l r : T} {x : UInt32} {n : Nat}
    (hx : (rd ns x).meta_ = 1) (hc : Colored ns (.node l x r)) (hn : bh ns (.node l x r) = n) :
    Black ns l ∧ Black ns r ∧ bh ns l = n ∧ bh ns r = n ∧ Colored ns l ∧ Colored ns r := by
  obtain ⟨k1, k2, k3, k4⟩ := colored_node.mp hc
  rw [bh_node, hx, if_neg one_ne_zero, Nat.add_zero] at hn
  rcases k1 with k1 | ⟨_, k5, k6⟩
  · rw [hx] at k1
    exact absurd k1 one_ne_zero
  · exact ⟨k5, k6, hn, by rw [← k2]; exact hn, k3, k4⟩

/-- The last step of a fix-up on the left side, with the shapes: recolor
`q` black and `g` red, then rotate right at `g`. -/
theorem finish_R {n1 : Array TreeNode} {h : UInt32} {c2 : List Frame} {A B U : T} {q g : UInt32}
    {n : Nat} (ht : Tree n1 h (plug c2 (.node (.node A q B) g U))) (hm0 : (rd n1 h).meta_ = 0)
    (hA : Colored n1 A) (hAn : bh n1 A = n)
    (hB : Colored n1 B) (hBb : Black n1 B) (hBn : bh n1 B = n)
    (hU : Colored n1 U) (hUb : Black n1 U) (hUn : bh n1 U = n)
    (hc : CtxColored n1 c2 (n + 1) false) :
    Tree (rotR (paint (paint n1 q 0) g 1) g) h (plug c2 (.node A q (.node B g U))) ∧
      (rd (rotR (paint (paint n1 q 0) g 1) g) h).meta_ = 0 ∧
      Colored (rotR (paint (paint n1 q 0) g 1) g) (plug c2 (.node A q (.node B g U))) := by
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨hqg, hd⟩ := finish_distinct_R hn
  have hqs := shape_mem ht.shape q (by simp [inorder_plug, T.inorder])
  have hgs := shape_mem ht.shape g (by simp [inorder_plug, T.inorder])
  have hr1 : Recolored n1 (paint n1 q 0) := Recolored.paint hqs.2 0
  have hr2 : Recolored (paint n1 q 0) (paint (paint n1 q 0) g 1) :=
    Recolored.paint (by rw [size_paint]; exact hgs.2) 1
  obtain ⟨ht4, hpt, _, _⟩ := rotR_tree ((hr1.trans hr2).tree ht)
  have hg1 : (rd (rotR (paint (paint n1 q 0) g 1) g) g).meta_ = 1 := by
    rw [hpt, rotRAt_meta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgs.2), if_pos rfl]
  have hq0 : (rd (rotR (paint (paint n1 q 0) g 1) g) q).meta_ = 0 := by
    rw [hpt, rotRAt_meta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgs.2), if_neg hqg,
      rd_paint _ _ _ _ hqs.2, if_pos rfl]
  have hoff : ∀ j, j ≠ q → j ≠ g →
      (rd (rotR (paint (paint n1 q 0) g 1) g) j).meta_ = (rd n1 j).meta_ := by
    intro j h1 h2
    rw [hpt, rotRAt_meta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgs.2), if_neg h2,
      rd_paint _ _ _ _ hqs.2, if_neg h1]
  generalize rotR (paint (paint n1 q 0) g 1) g = n4 at ht4 hg1 hq0 hoff ⊢
  have hA' : ∀ j ∈ A.inorder, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inl hj)).1 (hd j (Or.inl hj)).2
  have hB' : ∀ j ∈ B.inorder, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inl hj))).1 (hd j (Or.inr (Or.inl hj))).2
  have hU' : ∀ j ∈ U.inorder, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inl hj)))).1 (hd j (Or.inr (Or.inr (Or.inl hj)))).2
  have hC' : ∀ j ∈ before c2 ++ after c2, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inr hj)))).1 (hd j (Or.inr (Or.inr (Or.inr hj)))).2
  refine ⟨ht4, ?_, ?_⟩
  · rw [hoff h hqs.1.symm hgs.1.symm]; exact hm0
  · refine colored_plug c2 _ (n + 1) false ?_ ?_ (fun _ => black_node.mpr hq0) (ctx_congr hC' hc)
    · refine colored_node.mpr ⟨Or.inl hq0, ?_, colored_congr hA' hA, colored_node.mpr
        ⟨Or.inr ⟨hg1, (black_congr hB').mpr hBb, (black_congr hU').mpr hUb⟩, ?_,
          colored_congr hB' hB, colored_congr hU' hU⟩⟩
      · rw [bh_node, hg1, if_neg one_ne_zero, Nat.add_zero, bh_congr hA', bh_congr hB', hAn, hBn]
      · rw [bh_congr hB', bh_congr hU', hBn, hUn]
    · rw [bh_node, hq0, if_pos rfl, bh_congr hA', hAn]

/-- The last step of a fix-up on the right side, with the shapes: recolor
`q` black and `g` red, then rotate left at `g`. -/
theorem finish_L {n1 : Array TreeNode} {h : UInt32} {c2 : List Frame} {A B U : T} {q g : UInt32}
    {n : Nat} (ht : Tree n1 h (plug c2 (.node U g (.node B q A)))) (hm0 : (rd n1 h).meta_ = 0)
    (hA : Colored n1 A) (hAn : bh n1 A = n)
    (hB : Colored n1 B) (hBb : Black n1 B) (hBn : bh n1 B = n)
    (hU : Colored n1 U) (hUb : Black n1 U) (hUn : bh n1 U = n)
    (hc : CtxColored n1 c2 (n + 1) false) :
    Tree (rotL (paint (paint n1 q 0) g 1) g) h (plug c2 (.node (.node U g B) q A)) ∧
      (rd (rotL (paint (paint n1 q 0) g 1) g) h).meta_ = 0 ∧
      Colored (rotL (paint (paint n1 q 0) g 1) g) (plug c2 (.node (.node U g B) q A)) := by
  have hn := ht.nodup
  rw [inorder_plug] at hn
  simp only [T.inorder] at hn
  obtain ⟨hqg, hd⟩ := finish_distinct_L hn
  have hqs := shape_mem ht.shape q (by simp [inorder_plug, T.inorder])
  have hgs := shape_mem ht.shape g (by simp [inorder_plug, T.inorder])
  have hr1 : Recolored n1 (paint n1 q 0) := Recolored.paint hqs.2 0
  have hr2 : Recolored (paint n1 q 0) (paint (paint n1 q 0) g 1) :=
    Recolored.paint (by rw [size_paint]; exact hgs.2) 1
  obtain ⟨ht4, hpt, _, _⟩ := rotL_tree ((hr1.trans hr2).tree ht)
  have hg1 : (rd (rotL (paint (paint n1 q 0) g 1) g) g).meta_ = 1 := by
    rw [hpt, rotLAt_meta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgs.2), if_pos rfl]
  have hq0 : (rd (rotL (paint (paint n1 q 0) g 1) g) q).meta_ = 0 := by
    rw [hpt, rotLAt_meta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgs.2), if_neg hqg,
      rd_paint _ _ _ _ hqs.2, if_pos rfl]
  have hoff : ∀ j, j ≠ q → j ≠ g →
      (rd (rotL (paint (paint n1 q 0) g 1) g) j).meta_ = (rd n1 j).meta_ := by
    intro j h1 h2
    rw [hpt, rotLAt_meta, rd_paint _ _ _ _ (by rw [size_paint]; exact hgs.2), if_neg h2,
      rd_paint _ _ _ _ hqs.2, if_neg h1]
  generalize rotL (paint (paint n1 q 0) g 1) g = n4 at ht4 hg1 hq0 hoff ⊢
  have hA' : ∀ j ∈ A.inorder, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inl hj)).1 (hd j (Or.inl hj)).2
  have hB' : ∀ j ∈ B.inorder, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inl hj))).1 (hd j (Or.inr (Or.inl hj))).2
  have hU' : ∀ j ∈ U.inorder, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inl hj)))).1 (hd j (Or.inr (Or.inr (Or.inl hj)))).2
  have hC' : ∀ j ∈ before c2 ++ after c2, (rd n4 j).meta_ = (rd n1 j).meta_ :=
    fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inr hj)))).1 (hd j (Or.inr (Or.inr (Or.inr hj)))).2
  have hUB : bh n4 (.node U g B) = n := by
    rw [bh_node, hg1, if_neg one_ne_zero, Nat.add_zero, bh_congr hU', hUn]
  refine ⟨ht4, ?_, ?_⟩
  · rw [hoff h hqs.1.symm hgs.1.symm]; exact hm0
  · refine colored_plug c2 _ (n + 1) false ?_ ?_ (fun _ => black_node.mpr hq0) (ctx_congr hC' hc)
    · refine colored_node.mpr ⟨Or.inl hq0, ?_, colored_node.mpr
        ⟨Or.inr ⟨hg1, (black_congr hU').mpr hUb, (black_congr hB').mpr hBb⟩, ?_,
          colored_congr hU' hU, colored_congr hB' hB⟩, colored_congr hA' hA⟩
      · rw [hUB, bh_congr hA', hAn]
      · rw [bh_congr hB', bh_congr hU', hBn, hUn]
    · rw [bh_node, hq0, if_pos rfl, hUB]

/-- **The loop of `rb_insert_fixup` restores the coloring.** Started at a
red hook `x` whose subtree is colored with black height `n`, in a context
that is colored for a black-rooted hole of that height (so the one
possible violation is a red parent of `x`), under a black header and a
root that is black unless it is `x`: the loop ends in a well-formed,
colored tree with a black header. Fuel: more than the depth of `x` plus
one. -/
theorem fixup_loop_colored (h : UInt32) : ∀ (fuel : Nat) (ns : Array TreeNode) (c : List Frame)
    (l r : T) (x : UInt32) (n : Nat),
    Tree ns h (plug c (.node l x r)) → (rd ns h).meta_ = 0 →
    ((rd ns (rd ns h).left).meta_ = 0 ∨ (rd ns h).left = x) →
    (rd ns x).meta_ = 1 → Colored ns (.node l x r) → bh ns (.node l x r) = n →
    CtxColored ns c n false → c.length + 1 < fuel →
    ∃ ns' x' t', rb_insert_fixup.loop1 ns x true fuel = some (ns', x', false) ∧
      Tree ns' h t' ∧ (rd ns' h).meta_ = 0 ∧ Colored ns' t' := by
  intro fuel
  induction fuel with
  | zero => intro ns c l r x n _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro ns c l r x n ht hm0 hroot hx1 hX hXn hctx hf
    obtain ⟨p, xx, hs, hp⟩ := (shape_plug c _ _ _).mp ht.shape
    simp only [Shape] at hs
    obtain ⟨hxx, hxh, hxsz, hxp, _, _⟩ := hs
    rw [hxx] at hp
    have hnd := ht.nodup
    rw [inorder_plug] at hnd
    obtain ⟨hxc, hnc⟩ := mid_not_mem (ctx_nodup ht.nodup)
    have hxt : x ∈ (plug c (.node l x r)).inorder := by rw [inorder_plug]; simp [T.inorder]
    have hcin : ∀ j ∈ before c ++ after c, j ∈ (plug c (.node l x r)).inorder := by
      intro j hj
      rw [inorder_plug]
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
        refine ⟨ns, x, _, ?_, ht, hm0, ?_⟩
        · simp [hpm, fixup_stop]
        · refine colored_plug c _ n true hX hXn (fun e => by cases e) ?_
          cases c with
          | nil => trivial
          | cons f1 c1 =>
            obtain ⟨hpf, _⟩ := path_cons hp
            exact ctx_top_black hctx (by rw [← hpf]; exact hpm)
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
          have hlen : c2.length + 1 < fuel := by
            simp only [List.length_cons] at hf; omega
          -- The colors of the two frames above `x`: `p` is red with a
          -- black sibling subtree, `g` is black.
          obtain ⟨hs1, hs1n, hs1b, hp1m, hctx1⟩ := ctx_red_parent hctx (by rw [← hpf]; exact hpm)
          rw [← hpf] at hp1m
          obtain ⟨hU, hUn, hg0, hc2⟩ := ctx_black_parent hctx1
          obtain ⟨hlb, hrb, hln, hrn, hlc, hrc⟩ := red_node hx1 hX hXn
          -- The recoloring step: the uncle `u` is red.
          have hrec : ∀ u ul ur, sib f2 = .node ul u ur → (rd ns u).meta_ = 1 → u.toNat < ns.size →
              ∃ ns' x' t', rb_insert_fixup.loop1 (paint (paint (paint ns p 0) u 0) g 1) g true fuel
                  = some (ns', x', false) ∧
                Tree ns' h t' ∧ (rd ns' h).meta_ = 0 ∧ Colored ns' t' := by
            intro u ul ur hsu hu1 hu
            obtain ⟨d1, d2, d3, hd⟩ := recolor_distinct hsu hnd
            rw [← hpf] at d1 d2 hd
            rw [← hgf] at d2 d3 hd
            have hr1 : Recolored ns (paint ns p 0) := Recolored.paint hpsz 0
            have hr2 : Recolored (paint ns p 0) (paint (paint ns p 0) u 0) :=
              Recolored.paint (by rw [size_paint]; exact hu) 0
            have hr3 : Recolored (paint (paint ns p 0) u 0) (paint (paint (paint ns p 0) u 0) g 1) :=
              Recolored.paint (by rw [size_paint, size_paint]; exact hgsz) 1
            have hr := (hr1.trans hr2).trans hr3
            have hm3 : ∀ j, (rd (paint (paint (paint ns p 0) u 0) g 1) j).meta_ =
                if j = g then 1 else if j = u then 0 else if j = p then 0 else (rd ns j).meta_ := by
              intro j
              rw [rd_paint _ _ _ _ (by rw [size_paint, size_paint]; exact hgsz)]
              by_cases hjg : j = g
              · rw [if_pos hjg, if_pos hjg]
              · rw [if_neg hjg, if_neg hjg, rd_paint _ _ _ _ (by rw [size_paint]; exact hu)]
                by_cases hju : j = u
                · rw [if_pos hju, if_pos hju]
                · rw [if_neg hju, if_neg hju, rd_paint _ _ _ _ hpsz]
                  by_cases hjp : j = p
                  · rw [if_pos hjp, if_pos hjp]
                  · rw [if_neg hjp, if_neg hjp]
            generalize paint (paint (paint ns p 0) u 0) g 1 = n3 at hr hm3 ⊢
            have hoff : ∀ j, j ≠ p → j ≠ u → j ≠ g → (rd n3 j).meta_ = (rd ns j).meta_ := by
              intro j h1 h2 h3
              rw [hm3, if_neg h3, if_neg h2, if_neg h1]
            have hg3 : (rd n3 g).meta_ = 1 := by rw [hm3, if_pos rfl]
            have hu3 : (rd n3 u).meta_ = 0 := by rw [hm3, if_neg d3, if_pos rfl]
            have hp3 : (rd n3 p).meta_ = 0 := by rw [hm3, if_neg d2, if_neg d1, if_pos rfl]
            have hX' : ∀ j ∈ (T.node l x r).inorder, (rd n3 j).meta_ = (rd ns j).meta_ :=
              fun j hj => hoff j (hd j (Or.inl hj)).1 (hd j (Or.inl hj)).2.1 (hd j (Or.inl hj)).2.2
            have hS' : ∀ j ∈ (sib f1).inorder, (rd n3 j).meta_ = (rd ns j).meta_ :=
              fun j hj => hoff j (hd j (Or.inr (Or.inl hj))).1 (hd j (Or.inr (Or.inl hj))).2.1
                (hd j (Or.inr (Or.inl hj))).2.2
            have hul' : ∀ j ∈ ul.inorder, (rd n3 j).meta_ = (rd ns j).meta_ :=
              fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inl hj)))).1
                (hd j (Or.inr (Or.inr (Or.inl hj)))).2.1 (hd j (Or.inr (Or.inr (Or.inl hj)))).2.2
            have hur' : ∀ j ∈ ur.inorder, (rd n3 j).meta_ = (rd ns j).meta_ :=
              fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inr (Or.inl hj))))).1
                (hd j (Or.inr (Or.inr (Or.inr (Or.inl hj))))).2.1
                (hd j (Or.inr (Or.inr (Or.inr (Or.inl hj))))).2.2
            have hC' : ∀ j ∈ before c2 ++ after c2, (rd n3 j).meta_ = (rd ns j).meta_ :=
              fun j hj => hoff j (hd j (Or.inr (Or.inr (Or.inr (Or.inr hj))))).1
                (hd j (Or.inr (Or.inr (Or.inr (Or.inr hj))))).2.1
                (hd j (Or.inr (Or.inr (Or.inr (Or.inr hj))))).2.2
            -- The subtree at `p`, now black.
            have hpe : bh n3 (.node l x r) = bh n3 (sib f1) := by
              rw [bh_congr hX', bh_congr hS', hXn, hs1n]
            have hP : Colored n3 (plug [f1] (.node l x r)) :=
              (colored_frame n3 f1 _).mpr ⟨Or.inl (by rw [← hpf]; exact hp3), hpe,
                colored_congr hX' hX, colored_congr hS' hs1⟩
            have hPn : bh n3 (plug [f1] (.node l x r)) = n + 1 := by
              rw [bh_frame f1 _ hpe, bh_congr hX', hXn, ← hpf, if_pos hp3]
            have hPb : Black n3 (plug [f1] (.node l x r)) :=
              (black_frame f1 _).mpr (by rw [← hpf]; exact hp3)
            -- The subtree at the uncle, now black.
            have hU3 : Colored n3 (sib f2) ∧ bh n3 (sib f2) = n + 1 ∧ Black n3 (sib f2) := by
              rw [hsu] at hU hUn ⊢
              obtain ⟨_, _, hun, _, k3, k4⟩ := red_node hu1 hU hUn
              obtain ⟨_, k2, _, _⟩ := colored_node.mp hU
              refine ⟨colored_node.mpr ⟨Or.inl hu3, by rw [bh_congr hul', bh_congr hur', k2],
                colored_congr hul' k3, colored_congr hur' k4⟩, ?_, black_node.mpr hu3⟩
              rw [bh_node, hu3, if_pos rfl, bh_congr hul', hun]
            have hge : bh n3 (plug [f1] (.node l x r)) = bh n3 (sib f2) := by rw [hPn, hU3.2.1]
            have hG : Colored n3 (plug [f2] (plug [f1] (.node l x r))) :=
              (colored_frame n3 f2 _).mpr ⟨Or.inr ⟨by rw [← hgf]; exact hg3, hPb, hU3.2.2⟩, hge,
                hP, hU3.1⟩
            have hGn : bh n3 (plug [f2] (plug [f1] (.node l x r))) = n + 1 := by
              rw [bh_frame f2 _ hge, hPn, ← hgf, hg3, if_neg one_ne_zero]
            obtain ⟨l', r', et⟩ : ∃ l' r', plug [f2] (plug [f1] (.node l x r)) = .node l' g r' := by
              cases f2 with
              | L j rr => simp only [Frame.idx] at hgf; exact ⟨_, rr, by rw [hgf]; rfl⟩
              | R ll j => simp only [Frame.idx] at hgf; exact ⟨ll, _, by rw [hgf]; rfl⟩
            rw [et] at hG hGn
            have ht3 : Tree n3 h (plug c2 (.node l' g r')) := by
              rw [← et, ← plug_cons, ← plug_cons]
              exact hr.tree ht
            have hh3 : (rd n3 h).meta_ = 0 := by
              rw [hoff h hph.symm (fun e2 => by rw [← e2, hm0] at hu1; exact one_ne_zero hu1.symm)
                hgh.symm]
              exact hm0
            have hroot3 : (rd n3 (rd n3 h).left).meta_ = 0 ∨ (rd n3 h).left = g := by
              rw [(hr.links h).2.1]
              by_cases hrg : (rd ns h).left = g
              · exact Or.inr hrg
              · left
                rw [hm3, if_neg hrg]
                split
                · rfl
                · split
                  · rfl
                  · exact hroot0
            exact ih n3 c2 l' r' g (n + 1) ht3 hh3 hroot3 hg3 hG hGn (ctx_congr hC' hc2) hlen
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
            · obtain ⟨ul, ur, eU⟩ := red_root hgr hm0 hum
              obtain ⟨ns', x', t', e', rest⟩ := hrec _ ul ur eU hum hu
              refine ⟨ns', x', t', ?_, rest⟩
              simpa [hpm, hgl, hum] using e'
            · have hUb : Black ns gr := black_of_not_red hgr hU hum
              cases f1 with
              | L pp pr =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, _, hpr, _⟩ := hp
                have hxr : x ≠ (rd ns p).right :=
                  ne_of_root (shape_root_mem hpr) hxh (fun e2 => hxc (by simp [before, after, e2]))
                obtain ⟨ht4, hm4, hc4⟩ := finish_R (c2 := c2) (A := .node l x r) (B := pr) (U := gr)
                  (q := p) (g := g) (n := n) ht hm0 hX hXn hs1 hs1b hs1n hU hUb hUn hc2
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨_, x, _, ?_, ht4, hm4, hc4⟩
                  simp [hpm, hgl, hum, hxr, tree_rotate_right_eq, fixup_stop]
              | R pl pp =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, hpr, _, _⟩ := hp
                obtain ⟨ht1, hpt1, _, _⟩ := rotL_tree (c := .L g gr :: c2) (a := pl) (x := p)
                  (b := l) (y := x) (g := r) ht
                have hmt : ∀ j, (rd (rotL ns p) j).meta_ = (rd ns j).meta_ :=
                  fun j => by rw [hpt1, rotLAt_meta]
                have hA : Colored ns (.node pl p l) :=
                  colored_node.mpr ⟨Or.inr ⟨hp1m, hs1b, hlb⟩, hs1n.trans hln.symm, hs1, hlc⟩
                have hAn : bh ns (.node pl p l) = n := by
                  rw [bh_node, hp1m, if_neg one_ne_zero]; exact hs1n
                obtain ⟨ht4, hm4, hc4⟩ := finish_R (c2 := c2) (A := .node pl p l) (B := r) (U := gr)
                  (q := x) (g := g) (n := n) ht1 (by rw [hmt]; exact hm0)
                  (colored_congr (fun j _ => hmt j) hA) (by rw [bh_congr (fun j _ => hmt j)]; exact hAn)
                  (colored_congr (fun j _ => hmt j) hrc) ((black_congr (fun j _ => hmt j)).mpr hrb)
                  (by rw [bh_congr (fun j _ => hmt j)]; exact hrn)
                  (colored_congr (fun j _ => hmt j) hU) ((black_congr (fun j _ => hmt j)).mpr hUb)
                  (by rw [bh_congr (fun j _ => hmt j)]; exact hUn)
                  (ctx_congr (fun j _ => hmt j) hc2)
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨_, x, _, ?_, ht4, hm4, hc4⟩
                  simp [hpm, hgl, hum, hpr, tree_rotate_left_eq, tree_rotate_right_eq, fixup_stop]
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
            · obtain ⟨ul, ur, eU⟩ := red_root hgls hm0 hum
              obtain ⟨ns', x', t', e', rest⟩ := hrec _ ul ur eU hum hu
              refine ⟨ns', x', t', ?_, rest⟩
              simpa [hpm, hpgl, hum] using e'
            · have hUb : Black ns gl := black_of_not_red hgls hU hum
              cases f1 with
              | R pl pp =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, _, hpl, _⟩ := hp
                have hxl : x ≠ (rd ns p).left :=
                  ne_of_root (shape_root_mem hpl) hxh (fun e2 => hxc (by simp [before, after, e2]))
                obtain ⟨ht4, hm4, hc4⟩ := finish_L (c2 := c2) (A := .node l x r) (B := pl) (U := gl)
                  (q := p) (g := g) (n := n) ht hm0 hX hXn hs1 hs1b hs1n hU hUb hUn hc2
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨_, x, _, ?_, ht4, hm4, hc4⟩
                  simp [hpm, hpgl, hum, hxl, tree_rotate_left_eq, fixup_stop]
              | L pp pr =>
                simp only [Frame.idx] at hpf
                subst hpf
                simp only [Path] at hp
                obtain ⟨_, _, _, hpl, _, _⟩ := hp
                obtain ⟨ht1, hpt1, _, _⟩ := rotR_tree (c := .R gl g :: c2) (a := l) (y := x)
                  (b := r) (x := p) (g := pr) ht
                have hmt : ∀ j, (rd (rotR ns p) j).meta_ = (rd ns j).meta_ :=
                  fun j => by rw [hpt1, rotRAt_meta]
                have hA : Colored ns (.node r p pr) :=
                  colored_node.mpr ⟨Or.inr ⟨hp1m, hrb, hs1b⟩, hrn.trans hs1n.symm, hrc, hs1⟩
                have hAn : bh ns (.node r p pr) = n := by
                  rw [bh_node, hp1m, if_neg one_ne_zero]; exact hrn
                obtain ⟨ht4, hm4, hc4⟩ := finish_L (c2 := c2) (A := .node r p pr) (B := l) (U := gl)
                  (q := x) (g := g) (n := n) ht1 (by rw [hmt]; exact hm0)
                  (colored_congr (fun j _ => hmt j) hA) (by rw [bh_congr (fun j _ => hmt j)]; exact hAn)
                  (colored_congr (fun j _ => hmt j) hlc) ((black_congr (fun j _ => hmt j)).mpr hlb)
                  (by rw [bh_congr (fun j _ => hmt j)]; exact hln)
                  (colored_congr (fun j _ => hmt j) hU) ((black_congr (fun j _ => hmt j)).mpr hUb)
                  (by rw [bh_congr (fun j _ => hmt j)]; exact hUn)
                  (ctx_congr (fun j _ => hmt j) hc2)
                cases fuel with
                | zero => omega
                | succ fuel =>
                  refine ⟨_, x, _, ?_, ht4, hm4, hc4⟩
                  simp [hpm, hpgl, hum, hpl, tree_rotate_left_eq, tree_rotate_right_eq, fixup_stop]

/-- The root of a `RedBlack` tree is black, as the code reads it. -/
theorem RedBlack.root_black {ns : Array TreeNode} {h : UInt32} {t : T} (hrb : RedBlack ns h t)
    (ht : Tree ns h t) : (rd ns (rd ns h).left).meta_ = 0 := by
  have hs := ht.shape
  cases t with
  | nil =>
    simp only [Shape] at hs
    rw [hs]
    exact hrb.header
  | node l i r =>
    simp only [Shape] at hs
    rw [hs.1]
    exact hrb.root

/-- Painting the root of a colored tree black gives the red-black
coloring. -/
theorem redBlack_paint_root {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hm0 : (rd ns h).meta_ = 0) (hc : Colored ns t) :
    RedBlack (paint ns (rd ns h).left 0) h t := by
  have hrsz : (rd ns h).left.toNat < ns.size := by
    rcases shape_root_mem ht.shape with e2 | e2
    · rw [e2]; exact ht.header
    · exact (shape_mem ht.shape _ e2).2
  have hoff : ∀ j, j ≠ (rd ns h).left →
      (rd (paint ns (rd ns h).left 0) j).meta_ = (rd ns j).meta_ := by
    intro j hj
    rw [rd_paint _ _ _ _ hrsz, if_neg hj]
  have hon : (rd (paint ns (rd ns h).left 0) (rd ns h).left).meta_ = 0 := by
    rw [rd_paint _ _ _ _ hrsz, if_pos rfl]
  have hs := ht.shape
  have hn := ht.nodup
  generalize paint ns (rd ns h).left 0 = n2 at hoff hon ⊢
  cases t with
  | nil =>
    simp only [Shape] at hs
    rw [hs] at hon
    exact ⟨hon, trivial, trivial⟩
  | node l i r =>
    simp only [Shape] at hs
    obtain ⟨e, hih, _⟩ := hs
    rw [e] at hoff hon
    simp only [T.inorder] at hn
    have hi := (mid_not_mem hn).1
    have hl' : ∀ j ∈ l.inorder, (rd n2 j).meta_ = (rd ns j).meta_ :=
      fun j hj => hoff j (mem_ne (List.mem_append_left _ hj) hi)
    have hr' : ∀ j ∈ r.inorder, (rd n2 j).meta_ = (rd ns j).meta_ :=
      fun j hj => hoff j (mem_ne (List.mem_append_right _ hj) hi)
    obtain ⟨_, k2, k3, k4⟩ := colored_node.mp hc
    exact ⟨by rw [hoff h hih.symm]; exact hm0, black_node.mpr hon,
      colored_node.mpr ⟨Or.inl hon, by rw [bh_congr hl', bh_congr hr']; exact k2,
        colored_congr hl' k3, colored_congr hr' k4⟩⟩

/-- **`rb_insert_fixup` restores the red-black coloring.** At a red hook
`i` whose subtree is colored with black height `n`, in a context that is
colored for a black-rooted hole of that height, under a black header and
a root that is black unless it is `i`: the result is a well-formed tree
with the red-black coloring. Fuel: more than the depth of `i` plus one. -/
theorem rb_insert_fixup_colored {ns : Array TreeNode} {h : UInt32} {c : List Frame} {l r : T}
    {i : UInt32} {n : Nat} (ht : Tree ns h (plug c (.node l i r))) (hm0 : (rd ns h).meta_ = 0)
    (hroot : (rd ns (rd ns h).left).meta_ = 0 ∨ (rd ns h).left = i)
    (hi1 : (rd ns i).meta_ = 1) (hX : Colored ns (.node l i r)) (hXn : bh ns (.node l i r) = n)
    (hctx : CtxColored ns c n false) (fuel : Nat) (hfuel : c.length + 1 < fuel) :
    ∃ ns' t', rb_insert_fixup ns h i fuel = some ((), ns') ∧ Tree ns' h t' ∧
      RedBlack ns' h t' := by
  obtain ⟨n1, x1, t1, e1, ht1, hm1, hc1⟩ :=
    fixup_loop_colored h fuel ns c l r i n ht hm0 hroot hi1 hX hXn hctx hfuel
  have hrsz : (rd n1 h).left.toNat < n1.size := by
    rcases shape_root_mem ht1.shape with e2 | e2
    · rw [e2]; exact ht1.header
    · exact (shape_mem ht1.shape _ e2).2
  have hr : Recolored n1 (paint n1 (rd n1 h).left 0) := Recolored.paint hrsz 0
  refine ⟨paint n1 (rd n1 h).left 0, t1, ?_, hr.tree ht1, redBlack_paint_root ht1 hm1 hc1⟩
  simp only [rb_insert_fixup, e1, getD_rd, set_paint]
  rfl

/-- **The fix-up after any link step, with the coloring.** After the link
of a red leaf into a tree with the red-black coloring, `rb_insert_fixup`
gives a tree with the red-black coloring, and everything `Fixed` states.
Fuel: more than the height plus one. -/
theorem fixup_after_insert_colored {ns n1 : Array TreeNode} {h : UInt32} {t t1 : T} {i : UInt32}
    {pre post : List UInt32} (hins : Inserted ns n1 h t t1 i 1 pre post) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (ht : Tree ns h t) (hrb : RedBlack ns h t)
    (fuel : Nat) (hfuel : t.height + 1 < fuel) :
    ∃ ns' t', rb_insert_fixup n1 h i fuel = some ((), ns') ∧ Fixed ns ns' h t t' i pre post ∧
      Kept n1 ns' h ∧ t'.inorder = t1.inorder ∧ RedBlack ns' h t' := by
  have hroot := hrb.root_black ht
  obtain ⟨ns', t', e, hfx, hk, hin⟩ :=
    fixup_after_insert hins hih hit ht hrb.header hroot fuel hfuel
  obtain ⟨c, et, et1⟩ := hins.leaf
  have hin0 : t.inorder = before c ++ after c := by rw [et]; simp [inorder_plug, T.inorder]
  have hctx : CtxColored n1 c 0 false := by
    have := (colored_of_plug c .nil (by rw [← et]; exact hrb.colored)).2.1 trivial
    exact ctx_congr
      (fun j hj => hins.kept.color j (mem_ne (by rw [hin0]; exact hj) hit)) this
  have ht1 : Tree n1 h (plug c (.node .nil i .nil)) := by rw [← et1]; exact hins.tree
  have hm1 : (rd n1 h).meta_ = 0 := by rw [hins.kept.color h hih.symm]; exact hrb.header
  have hroot1 : (rd n1 (rd n1 h).left).meta_ = 0 ∨ (rd n1 h).left = i := by
    rcases hins.root with e3 | e3
    · left
      rw [e3]
      have hne : (rd ns h).left ≠ i := by
        rcases shape_root_mem ht.shape with e2 | e2
        · rw [e2]; exact hih.symm
        · exact mem_ne e2 hit
      rw [hins.kept.color _ hne]
      exact hroot
    · exact Or.inr e3
  have hlen : c.length + 1 < fuel := by
    have h1 := height_plug c (.node .nil i .nil)
    rw [← et1] at h1
    simp only [T.height] at h1
    have h2 := hins.height
    omega
  obtain ⟨ns2, t2, e2, ht2, hrb2⟩ := rb_insert_fixup_colored ht1 hm1 hroot1 hins.color
    (colored_node.mpr ⟨Or.inr ⟨hins.color, trivial, trivial⟩, rfl, trivial, trivial⟩)
    (by rw [bh_node, hins.color, if_neg one_ne_zero]; rfl) hctx fuel hlen
  rw [e] at e2
  have ens : ns' = ns2 := by
    injection e2 with e3
    injection e3
  subst ens
  have ett := tree_unique hfx.tree ht2
  subst ett
  exact ⟨ns', t', e, hfx, hk, hin, hrb2⟩

/-! ## The empty tree -/

/-- **`tree_init`** gives the empty tree: well-formed, with the red-black
coloring, an exact cached leftmost element and a zero header count. -/
theorem tree_init_spec {ns : Array TreeNode} {h : UInt32} (hsz : ns.size < 4294967296)
    (hh : h.toNat < ns.size) (fuel : Nat) :
    ∃ ns', tree_init ns h fuel = some ((), ns') ∧ Tree ns' h .nil ∧ RedBlack ns' h .nil ∧
      FirstCached ns' h .nil ∧ TreeRefinement.Counted ns' .nil ∧ (rd ns' h).count = 0 ∧ ns'.size = ns.size := by
  refine ⟨_, rfl, ⟨by simpa using hsz, by simpa using hh, ?_, List.nodup_nil⟩,
    ⟨?_, trivial, trivial⟩, ?_, trivial, ?_, by simp⟩
  · simp only [Shape]
    rw [rd_set _ _ _ _ hh, if_pos rfl]
  · rw [rd_set _ _ _ _ hh, if_pos rfl]
  · unfold FirstCached
    rw [rd_set _ _ _ _ hh, if_pos rfl]
    rfl
  · rw [rd_set _ _ _ _ hh, if_pos rfl]

/-! ## Fuel in the number of elements

With the red-black coloring the height is at most `2 * log2 (n + 1)`, so
every fuel bound of `IntrusiveTreeRefinement.lean` holds when the fuel
exceeds that. -/

theorem RedBlack.fuel {ns : Array TreeNode} {h : UInt32} {t : T} (hrb : RedBlack ns h t)
    {fuel k : Nat} (hf : 2 * Nat.log2 (t.inorder.length + 1) + k < fuel) :
    t.height + k < fuel := by
  have := hrb.height_le
  omega

/-- **`rb_link_after` with no finger**, with the coloring. -/
theorem rb_link_after_nil_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    ∃ ns' t', rb_link_after ns h NIL i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i [] t.inorder ∧ RedBlack ns' h t' := by
  have hfl := hrb.fuel hfuel
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_after_nil_spec ht hf hi hih hit 1 fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _, hrb'⟩ := fixup_after_insert_colored hins hih hit ht hrb fuel hfl
  exact ⟨ns', t', by simp [rb_link_after, e1, e2], hfx, hrb'⟩

/-- **`rb_link_after`**, with the coloring. -/
theorem rb_link_after_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) {finger : UInt32} {pre rest : List UInt32}
    (he : t.inorder = pre ++ finger :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    ∃ ns' t', rb_link_after ns h finger i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i (pre ++ [finger]) rest ∧ RedBlack ns' h t' := by
  have hfl := hrb.fuel hfuel
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_after_spec ht hi hih hit 1 he fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _, hrb'⟩ := fixup_after_insert_colored hins hih hit ht hrb fuel hfl
  exact ⟨ns', t', by simp [rb_link_after, e1, e2], hfx, hrb'⟩

/-- **`rb_link_before` with no position**, with the coloring. -/
theorem rb_link_before_nil_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    ∃ ns' t', rb_link_before ns h NIL i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i t.inorder [] ∧ RedBlack ns' h t' := by
  have hfl := hrb.fuel hfuel
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_before_nil_spec ht hi hih hit 1 fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _, hrb'⟩ := fixup_after_insert_colored hins hih hit ht hrb fuel hfl
  exact ⟨ns', t', by simp [rb_link_before, e1, e2], hfx, hrb'⟩

/-- **`rb_link_before`**, with the coloring. -/
theorem rb_link_before_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) {pos : UInt32} {pre rest : List UInt32}
    (he : t.inorder = pre ++ pos :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    ∃ ns' t', rb_link_before ns h pos i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i pre (pos :: rest) ∧ RedBlack ns' h t' := by
  have hfl := hrb.fuel hfuel
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_before_spec ht hf hi hih hit 1 he fuel (by omega)
  obtain ⟨ns', t', e2, hfx, _, _, hrb'⟩ := fixup_after_insert_colored hins hih hit ht hrb fuel hfl
  exact ⟨ns', t', by simp [rb_link_before, e1, e2], hfx, hrb'⟩

/-- **`rb_insert_equal`** on a search tree with the red-black coloring
inserts the unlinked hook `i` after every element whose key is not greater
than its own and before every element whose key is greater; the result is
a search tree with the red-black coloring. Fuel: more than
`2 * log2 (n + 1) + 1` for `n` elements. -/
theorem rb_insert_equal_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    ∃ ns' t' pre post, rb_insert_equal ns h i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i pre post ∧
      (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t' ∧ RedBlack ns' h t' := by
  have hfl := hrb.fuel hfuel
  obtain ⟨n1, t1, pre, post, e1, hins, hpre, hpost, hso1⟩ :=
    tree_link_equal_spec ht hso hi hih hit 1 fuel (by omega)
  obtain ⟨ns', t', e2, hfx, hk, hin, hrb'⟩ :=
    fixup_after_insert_colored hins hih hit ht hrb fuel hfl
  exact ⟨ns', t', pre, post, by simp [rb_insert_equal, e1, e2], hfx, hpre, hpost,
    hk.sorted hin hso1, hrb'⟩

/-! ### The queries, links and weight update, with fuel in the number of elements -/

theorem tree_last_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) (fuel : Nat) (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_last ns h fuel = some (t.inorder.getLast?.getD NIL, ns) :=
  tree_last_spec ht fuel (hrb.fuel (k := 0) hfuel)

theorem tree_after_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {pre rest : List UInt32} {i : UInt32}
    (he : t.inorder = pre ++ i :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_after ns h i fuel = some (rest.head?.getD h, ns) :=
  tree_after_spec ht he fuel (hrb.fuel (k := 0) hfuel)

theorem tree_next_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {pre rest : List UInt32} {i : UInt32}
    (he : t.inorder = pre ++ i :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_next ns h i fuel = some (rest.head?.getD NIL, ns) :=
  tree_next_spec ht he fuel (hrb.fuel (k := 0) hfuel)

theorem tree_before_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {pre rest : List UInt32} {i : UInt32}
    (he : t.inorder = pre ++ i :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_before ns h i fuel = some (pre.getLast?.getD h, ns) :=
  tree_before_spec ht he fuel (hrb.fuel (k := 0) hfuel)

theorem tree_prev_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {pre rest : List UInt32} {i : UInt32}
    (he : t.inorder = pre ++ i :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_prev ns h i fuel = some (pre.getLast?.getD NIL, ns) :=
  tree_prev_spec ht he fuel (hrb.fuel (k := 0) hfuel)

theorem tree_find_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hrb : RedBlack ns h t) (key : UInt64) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ res, tree_find ns h key fuel = some (res, ns) ∧
      ((res = NIL ∧ ∀ j ∈ t.inorder, (rd ns j).key ≠ key) ∨
        (res ∈ t.inorder ∧ (rd ns res).key = key)) :=
  tree_find_spec ht hso key fuel (hrb.fuel (k := 0) hfuel)

theorem tree_lower_bound_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hrb : RedBlack ns h t) (key : UInt64) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_lower_bound ns h key fuel =
      some ((t.inorder.find? (fun j => !decide ((rd ns j).key < key))).getD NIL, ns) :=
  tree_lower_bound_spec ht hso key fuel (hrb.fuel (k := 0) hfuel)

theorem tree_upper_bound_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hrb : RedBlack ns h t) (key : UInt64) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_upper_bound ns h key fuel =
      some ((t.inorder.find? (fun j => decide (key < (rd ns j).key))).getD NIL, ns) :=
  tree_upper_bound_spec ht hso key fuel (hrb.fuel (k := 0) hfuel)

theorem tree_select_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hc : TreeRefinement.Counted ns t) (h0 : (rd ns h).count = 0) (hrb : RedBlack ns h t) (k : UInt32)
    (fuel : Nat) (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    tree_select ns h k fuel =
      some ((match CTree.selectList (weights ns t) k.toNat with
        | some idx => t.inorder.getD idx NIL
        | none => NIL), ns) :=
  tree_select_spec ht hc h0 k fuel (hrb.fuel (k := 0) hfuel)

theorem tree_rank_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hc : TreeRefinement.Counted ns t) (h0 : (rd ns h).count = 0) (hrb : RedBlack ns h t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest)
    (fuel : Nat) (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ r, tree_rank ns h i fuel = some (r, ns) ∧ r.toNat = wl ns pre :=
  tree_rank_spec ht hc h0 he fuel (hrb.fuel (k := 0) hfuel)

theorem tree_attach_after_nil_balanced {ns : Array TreeNode} {h : UInt32} {t : T}
    (ht : Tree ns h t) (hf : FirstCached ns h t) (hrb : RedBlack ns h t) {i : UInt32}
    (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ ns' t', tree_attach_after ns h NIL i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m [] t.inorder :=
  tree_attach_after_nil_spec ht hf hi hih hit m fuel (hrb.fuel (k := 0) hfuel)

theorem tree_attach_after_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (m : UInt32) {finger : UInt32} {pre rest : List UInt32}
    (he : t.inorder = pre ++ finger :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ ns' t', tree_attach_after ns h finger i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m (pre ++ [finger]) rest :=
  tree_attach_after_spec ht hi hih hit m he fuel (hrb.fuel (k := 0) hfuel)

theorem tree_attach_before_nil_balanced {ns : Array TreeNode} {h : UInt32} {t : T}
    (ht : Tree ns h t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ ns' t', tree_attach_before ns h NIL i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m t.inorder [] :=
  tree_attach_before_nil_spec ht hi hih hit m fuel (hrb.fuel (k := 0) hfuel)

theorem tree_attach_before_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (m : UInt32) {pos : UInt32} {pre rest : List UInt32}
    (he : t.inorder = pre ++ pos :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ ns' t', tree_attach_before ns h pos i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m pre (pos :: rest) :=
  tree_attach_before_spec ht hf hi hih hit m he fuel (hrb.fuel (k := 0) hfuel)

theorem tree_link_equal_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ ns' t' pre post, tree_link_equal ns h i m fuel = some ((), ns') ∧
      Inserted ns ns' h t t' i m pre post ∧
      (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t' :=
  tree_link_equal_spec ht hso hi hih hit m fuel (hrb.fuel (k := 0) hfuel)

theorem tree_set_weight_balanced {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hc : TreeRefinement.Counted ns t) (hrb : RedBlack ns h t)
    {pre rest : List UInt32} {i : UInt32} (he : t.inorder = pre ++ i :: rest) (w : UInt32)
    (hb : wsum ns t - (rd ns i).weight.toNat + w.toNat < 4294967296)
    (fuel : Nat) (hfuel : 2 * Nat.log2 (t.inorder.length + 1) < fuel) :
    ∃ ns', tree_set_weight ns h i w fuel = some ((), ns') ∧ Tree ns' h t ∧ TreeRefinement.Counted ns' t ∧
      RedBlack ns' h t ∧
      ns'.size = ns.size ∧ (rd ns' i).weight = w ∧
      (∀ j, j ≠ i → (rd ns' j).weight = (rd ns j).weight) ∧
      (∀ j, SameLinks ns ns' j ∧ (rd ns' j).key = (rd ns j).key ∧
        (rd ns' j).meta_ = (rd ns j).meta_) ∧
      (∀ j, j ∉ t.inorder → rd ns' j = rd ns j) ∧
      weights ns' t = pre.map (fun j => (rd ns j).weight.toNat) ++
        w.toNat :: rest.map (fun j => (rd ns j).weight.toNat) := by
  obtain ⟨ns', e, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    tree_set_weight_spec ht hc he w hb fuel (hrb.fuel (k := 0) hfuel)
  have hm : ∀ j, (rd ns' j).meta_ = (rd ns j).meta_ := fun j => (h6 j).2.2
  exact ⟨ns', e, h1, h2, ⟨by rw [hm]; exact hrb.header, (black_congr (fun j _ => hm j)).mpr hrb.root,
    colored_congr (fun j _ => hm j) hrb.colored⟩, h3, h4, h5, h6, h7, h8⟩

end Oak.Stdlib.Intrusive.TreeColoring
