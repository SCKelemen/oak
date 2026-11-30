import Oak.Stdlib.IntrusiveTreeColoring

/-!
# Oak.Stdlib.IntrusiveTreeErase — `tree_unlink` removes exactly one element

Universal statements about the extracted `tree_unlink`
(`stdlib/intrusive_tree.oak`), over the abstraction of
`IntrusiveTreeRefinement.lean`. `tree_unlink` removes an element from the
shape without rebalancing; `rb_erase` is `tree_unlink` followed by
`rb_erase_fixup` when a black position was removed.

## What is proved

`tree_unlink_spec`: for every hook array spelling a well-formed tree `t`
with an exact cached leftmost element, and every element `z` of it,
`tree_unlink` returns (with fuel above the height) a result that is
`Removed` — a well-formed tree whose in-order sequence is the old one
without `z`; the size of the array, the key of every element and every
weight kept; the header's key one less, its count and its balance word
kept; hooks outside the tree untouched; `z` in the unlinked state with its
count reset to its weight; the cached leftmost element exact; the search
order kept; the count invariant kept. For the fix-up it states what the
returned record means: the removed position is the hole of a context `C`
that now holds a subtree `S`; `child` is the root index of `S` (the header
when `S` is empty) and `parent` the hook above the hole; `meta` is the old
color of a hook `y` (`z` itself, or its in-order successor when `z` has
two children), `y` is the only hook whose color can differ, and `y` now
has the old color of `z`.

The two cases are `tree_unlink_one_child_spec` (the left or the right link
of `z` is the header: `z`'s other subtree takes its place, no color
changes) and `tree_unlink_two_children_spec` (the leftmost hook `y` of the
right subtree is relinked into `z`'s place with `z`'s color; the removed
position is `y`'s old one, in the context `cy ++ .R ZL y :: c`).

## How

- `unlink_eq`: `tree_unlink` is three verbatim pieces of the extraction in
  sequence, `firstCode` (the cached leftmost element), `midCode` (the
  relink) and `tailCode` (the cached size, the counts on the path to the
  root, the unlinked state of `z`).
- `first_spec`: the first piece.
- `tail_spec`: the last piece, on any well-formed tree `plug c S` from
  which `z` is already gone; it does not depend on how the middle
  relinked the position.
- One child: `midA_core`, `midA_spec`.
- Two children: `min_split` (the right subtree is its leftmost hook in a
  context of left frames) and `desc_loop` (the descent finds it);
  `detach_spec` for a successor deeper than the right child — the four
  stores `four`, the path with its hole and its top relinked
  (`pathL_retop`), and `tree_unlink.loop2` lowering the counts up to a
  stop hook (`drop_loop`) — giving the state `Detached`; `six`, `rd_six`
  and `six_spec` for the six stores that put the successor in `z`'s
  place; `midB_finish`, `midB1`, `midB2`, `midB_spec`; and
  `unlink_two_assemble`.

## What is not proved here

`rb_erase_fixup` and `rb_erase` are proved in
`IntrusiveTreeEraseFixup.lean`: the position and the color the two case
theorems report are the state from which the fix-up restores the
red-black coloring. For that the case theorems also state the shape: the
old tree is `plug c (node ZL z ZR)` with `S = pick ZL ZR`, or
`plug c (node ZL z (plug cy (node nil y S)))` with
`C = cy ++ .R ZL y :: c`.
-/

namespace Oak.Stdlib.Intrusive.TreeErase

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring

/-! ## `tree_unlink` in three parts -/

/-- The first statement of `tree_unlink`: when the removed hook is the
cached leftmost element, the cache moves to its successor. -/
def firstCode (nodes : Array TreeNode) (h : UInt32) (z : UInt32) (fuel : Nat) :
    Option (Array TreeNode) :=
  (if ((nodes.getD h.toNat (default : TreeNode)).right == z) then (do
      let (r1, nodes) ← tree_after nodes h z fuel
      let nodes := nodes.setIfInBounds h.toNat { (nodes.getD h.toNat (default : TreeNode)) with right := r1 }
      pure nodes)
    else (do
      pure nodes))

/-- The middle of `tree_unlink`: the removed position is relinked. It
returns the hook array, `child`, `parent` and `meta`. -/
def midCode (nodes : Array TreeNode) (h : UInt32) (z : UInt32) (fuel : Nat) :
    Option (Array TreeNode × UInt32 × UInt32 × UInt32) :=
  let zl : UInt32 := (nodes.getD z.toNat (default : TreeNode)).left
  let zr : UInt32 := (nodes.getD z.toNat (default : TreeNode)).right
  let zp : UInt32 := (nodes.getD z.toNat (default : TreeNode)).parent
  let parent : UInt32 := zp
  let meta_ : UInt32 := (nodes.getD z.toNat (default : TreeNode)).meta_
  (if ((zl == h) || (zr == h)) then (do
      let child := (if (zl == h) then zr else zl)
      let nodes ← (if ((nodes.getD zp.toNat (default : TreeNode)).left == z) then (do
          let nodes := nodes.setIfInBounds zp.toNat { (nodes.getD zp.toNat (default : TreeNode)) with left := child }
          pure nodes)
        else (do
          let nodes := nodes.setIfInBounds zp.toNat { (nodes.getD zp.toNat (default : TreeNode)) with right := child }
          pure nodes))
      let nodes := nodes.setIfInBounds child.toNat { (nodes.getD child.toNat (default : TreeNode)) with parent := zp }
      pure (nodes, child, parent, meta_))
    else (do
      let y : UInt32 := zr
      let yl : UInt32 := (nodes.getD y.toNat (default : TreeNode)).left
      let (y, _) ← tree_unlink.loop1 nodes h y yl fuel
      let meta_ := (nodes.getD y.toNat (default : TreeNode)).meta_
      let child := (nodes.getD y.toNat (default : TreeNode)).right
      let yp : UInt32 := (nodes.getD y.toNat (default : TreeNode)).parent
      let (nodes, parent) ← (if (yp == z) then (do
          let parent := y
          pure (nodes, parent))
        else (do
          let parent := yp
          let nodes := nodes.setIfInBounds yp.toNat { (nodes.getD yp.toNat (default : TreeNode)) with left := child }
          let nodes := nodes.setIfInBounds child.toNat { (nodes.getD child.toNat (default : TreeNode)) with parent := yp }
          let nodes := nodes.setIfInBounds y.toNat { (nodes.getD y.toNat (default : TreeNode)) with right := zr }
          let nodes := nodes.setIfInBounds zr.toNat { (nodes.getD zr.toNat (default : TreeNode)) with parent := y }
          let yw : UInt32 := (nodes.getD y.toNat (default : TreeNode)).weight
          let b : UInt32 := yp
          let (nodes, _) ← tree_unlink.loop2 nodes y yw b fuel
          pure (nodes, parent)))
      let nodes ← (if ((nodes.getD zp.toNat (default : TreeNode)).left == z) then (do
          let nodes := nodes.setIfInBounds zp.toNat { (nodes.getD zp.toNat (default : TreeNode)) with left := y }
          pure nodes)
        else (do
          let nodes := nodes.setIfInBounds zp.toNat { (nodes.getD zp.toNat (default : TreeNode)) with right := y }
          pure nodes))
      let nodes := nodes.setIfInBounds y.toNat { (nodes.getD y.toNat (default : TreeNode)) with parent := zp }
      let nodes := nodes.setIfInBounds y.toNat { (nodes.getD y.toNat (default : TreeNode)) with left := zl }
      let nodes := nodes.setIfInBounds zl.toNat { (nodes.getD zl.toNat (default : TreeNode)) with parent := y }
      let nodes := nodes.setIfInBounds y.toNat { (nodes.getD y.toNat (default : TreeNode)) with meta_ := (nodes.getD z.toNat (default : TreeNode)).meta_ }
      let nodes := nodes.setIfInBounds y.toNat { (nodes.getD y.toNat (default : TreeNode)) with count := ((nodes.getD z.toNat (default : TreeNode)).count - (nodes.getD z.toNat (default : TreeNode)).weight) }
      pure (nodes, child, parent, meta_)))

/-- The last statements of `tree_unlink`: the cached size, the counts on
the path from the removed position to the root, and the unlinked state of
the removed hook. -/
def tailCode (nodes : Array TreeNode) (h z zp child parent meta_ : UInt32) (fuel : Nat) :
    Option (Unlinked × Array TreeNode) := do
  let nodes := nodes.setIfInBounds h.toNat { (nodes.getD h.toNat (default : TreeNode)) with key := ((nodes.getD h.toNat (default : TreeNode)).key - (1 : UInt64)) }
  let zw : UInt32 := (nodes.getD z.toNat (default : TreeNode)).weight
  let (_, nodes) ← tree_count_path nodes h zp ((0 : UInt32) - zw) fuel
  let nodes := nodes.setIfInBounds z.toNat { (nodes.getD z.toNat (default : TreeNode)) with count := zw }
  let nodes := nodes.setIfInBounds z.toNat { (nodes.getD z.toNat (default : TreeNode)) with parent := z }
  pure (({ child := child, parent := parent, meta_ := meta_ } : Unlinked), nodes)

/-- `tree_unlink` is its three parts in sequence. -/
theorem unlink_eq (ns : Array TreeNode) (h z : UInt32) (fuel : Nat) :
    tree_unlink ns h z fuel = (do
      let nodes ← firstCode ns h z fuel
      let (nodes', child, parent, meta_) ← midCode nodes h z fuel
      tailCode nodes' h z (nodes.getD z.toNat (default : TreeNode)).parent child parent meta_ fuel) := by
  rfl

/-! ## Lists -/

theorem sub_disjoint {a s b : List UInt32} (hn : (a ++ (s ++ b)).Nodup) :
    (a ++ b).Nodup ∧ s.Nodup ∧ ∀ j ∈ s, j ∉ a ++ b := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## The tail -/

/-- The tail of `tree_unlink`, run on a well-formed tree `plug c S` from
which `z` is already gone: the counts on the path from the hole of `c` to
the root drop by the weight of `z`, the header's key drops by one, `z`
takes the unlinked state, and nothing else changes. Fuel: more than the
depth of the hole. -/
theorem tail_spec {ns1 : Array TreeNode} {h z zp y : UInt32} {c : List Frame} {S : T}
    (hsz : ns1.size < 4294967296) (hh : h.toNat < ns1.size)
    (hs : Shape ns1 h S zp y) (hp : Path ns1 h c zp y h (rd ns1 h).left)
    (hnd : (plug c S).inorder.Nodup) (hz : z ∉ (plug c S).inorder) (hzh : z ≠ h)
    (hzsz : z.toNat < ns1.size) (child parent m : UInt32) (fuel : Nat) (hf : c.length < fuel) :
    ∃ ns', tailCode ns1 h z zp child parent m fuel = some (⟨child, parent, m⟩, ns') ∧
      ns'.size = ns1.size ∧
      (∀ j, j ≠ z → j ≠ h → rd ns' j =
        if j ∈ spine c then bump (0 - (rd ns1 z).weight) (rd ns1 j) else rd ns1 j) ∧
      rd ns' h = { rd ns1 h with key := (rd ns1 h).key - 1 } ∧
      rd ns' z = { rd ns1 z with count := (rd ns1 z).weight, parent := z } ∧
      Tree ns' h (plug c S) ∧
      (TreeRefinement.Counted ns1 S →
        CountedCtx ns1 c (wsum ns1 S + (rd ns1 z).weight.toNat) →
        wsum ns1 S + wl ns1 (before c) + wl ns1 (after c) < 4294967296 →
        TreeRefinement.Counted ns' (plug c S)) := by
  have hio := inorder_plug c S
  rw [hio] at hnd hz
  obtain ⟨hcn, _, hdis⟩ := sub_disjoint hnd
  have hhc : h ∉ before c ++ after c := fun hm => (path_mem hp h hm).1 rfl
  have hzc : z ∉ before c ++ after c := by
    intro hm
    apply hz
    rw [List.mem_append] at hm ⊢
    rcases hm with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_append_right _ e)
  have hzs : z ∉ spine c := fun hm => hzc (spine_sub c z hm)
  have hhs : h ∉ spine c := fun hm => hhc (spine_sub c h hm)
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = upd ns1 h (fun n => { n with key := n.key - 1 }) := ⟨_, rfl⟩
  have hsz2 : n2.size = ns1.size := by rw [hn2]; exact size_upd _ _ _
  have hrd2 : ∀ j, rd n2 j = if j = h then { rd ns1 h with key := (rd ns1 h).key - 1 } else rd ns1 j := by
    intro j
    rw [hn2]
    exact rd_upd _ _ _ _ hh
  have hp2 : Path n2 h c zp y h (rd ns1 h).left :=
    path_congr hsz2 (fun j hj => by rw [hrd2, if_neg (mem_ne hj hhc)]) hp
  obtain ⟨n3, hloop, hsz3, hrd3⟩ :=
    count_path_loop h (0 - (rd ns1 z).weight) c n2 zp y _ fuel hp2 hcn hf
  have hw2 : (rd n2 z).weight = (rd ns1 z).weight := by rw [hrd2, if_neg hzh]
  have hzsz3 : z.toNat < n3.size := by omega
  obtain ⟨n4, hn4⟩ : ∃ n4, n4 = upd (upd n3 z (fun n => { n with count := (rd ns1 z).weight })) z
      (fun n => { n with parent := z }) := ⟨_, rfl⟩
  have hsz4 : n4.size = ns1.size := by
    rw [hn4, size_upd, size_upd]
    omega
  have hrd4 : ∀ j, rd n4 j =
      if j = z then { rd n3 z with count := (rd ns1 z).weight, parent := z } else rd n3 j := by
    intro j
    rw [hn4, rd_upd _ _ _ _ (by rw [size_upd]; exact hzsz3)]
    by_cases hj : j = z
    · rw [hj, if_pos rfl, if_pos rfl, rd_upd _ _ _ _ hzsz3, if_pos rfl]
    · rw [if_neg hj, if_neg hj, rd_upd _ _ _ _ hzsz3, if_neg hj]
  have hother : ∀ j, j ≠ z → j ≠ h → rd n4 j =
      if j ∈ spine c then bump (0 - (rd ns1 z).weight) (rd ns1 j) else rd ns1 j := by
    intro j hjz hjh
    rw [hrd4, if_neg hjz, hrd3, hrd2, if_neg hjh]
  have hhd : rd n4 h = { rd ns1 h with key := (rd ns1 h).key - 1 } := by
    rw [hrd4, if_neg (fun e => hzh e.symm), hrd3, if_neg hhs, hrd2, if_pos rfl]
  have hzd : rd n4 z = { rd ns1 z with count := (rd ns1 z).weight, parent := z } := by
    rw [hrd4, if_pos rfl, hrd3, if_neg hzs, hrd2, if_neg hzh]
  have hsh1 : Shape ns1 h (plug c S) h (rd ns1 h).left := (shape_plug c S _ _).mpr ⟨zp, y, hs, hp⟩
  have hmem : ∀ j ∈ (plug c S).inorder, j ≠ z ∧ j ≠ h := by
    intro j hj
    refine ⟨fun e => hz (by rw [← hio, ← e]; exact hj), (shape_mem hsh1 j hj).1⟩
  have hw4 : ∀ j, (rd n4 j).weight = (rd ns1 j).weight := by
    intro j
    by_cases hjz : j = z
    · rw [hjz, hzd]
    by_cases hjh : j = h
    · rw [hjh, hhd]
    rw [hother j hjz hjh]
    split <;> rfl
  refine ⟨n4, ?_, hsz4, hother, hhd, hzd, ?_, ?_⟩
  · have key : tailCode ns1 h z zp child parent m fuel = (do
        let (_, nodes) ← tree_count_path n2 h zp (0 - (rd n2 z).weight) fuel
        pure (({ child := child, parent := parent, meta_ := m } : Unlinked),
          upd (upd nodes z (fun n => { n with count := (rd n2 z).weight })) z
            (fun n => { n with parent := z }))) := by
      rw [hn2]; rfl
    have hcp : tree_count_path n2 h zp (0 - (rd ns1 z).weight) fuel = some ((), n3) := by
      simp only [tree_count_path, hloop]
      rfl
    rw [key, hw2, hcp, hn4]
    rfl
  · refine ⟨by omega, by omega, ?_, by rw [hio]; exact hnd⟩
    have hleft : (rd n4 h).left = (rd ns1 h).left := by rw [hhd]
    rw [hleft]
    refine shape_links hsz4 (fun j hj => ?_) hsh1
    obtain ⟨hjz, hjh⟩ := hmem j hj
    rw [SameLinks, hother j hjz hjh]
    split <;> exact ⟨rfl, rfl, rfl⟩
  · intro hcs hcc hb
    rw [counted_plug]
    have hSmem : ∀ j ∈ S.inorder, j ≠ z ∧ j ≠ h ∧ j ∉ spine c := by
      intro j hj
      have := hmem j (by rw [hio]; simp [hj])
      exact ⟨this.1, this.2, fun hm => hdis j hj (spine_sub c j hm)⟩
    refine ⟨counted_congr hw4 (fun j hj => ?_) hcs, ?_⟩
    · obtain ⟨hjz, hjh, hjs⟩ := hSmem j hj
      rw [hother j hjz hjh, if_neg hjs]
    · rw [wsum_congr hw4]
      have hsh := shift_sub 0 (rd ns1 z).weight (wsum ns1 S + (rd ns1 z).weight.toNat) (by omega)
      have e : wsum ns1 S + (rd ns1 z).weight.toNat - (rd ns1 z).weight.toNat + (0 : UInt32).toNat =
          wsum ns1 S := by
        have : (0 : UInt32).toNat = 0 := rfl
        omega
      rw [e] at hsh
      refine countedCtx_shift c _ _ hcn (fun j _ => hw4 j) (fun j hj => ?_) (fun j hj hjs => ?_) hsh hb
        hcc
      · have hjc := spine_sub c j hj
        rw [hother j (mem_ne hjc hzc) (mem_ne hjc hhc), if_pos hj]
        rfl
      · rw [hother j (mem_ne hj hzc) (mem_ne hj hhc), if_neg hjs]

/-! ## The cached first element -/

/-- The first statement of `tree_unlink` leaves the header's cached
leftmost element exact for the sequence without `z`, and changes nothing
else. Fuel: more than the height. -/
theorem first_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hfc : FirstCached ns h t) {pre rest : List UInt32} {z : UInt32}
    (he : t.inorder = pre ++ z :: rest) (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ n0, firstCode ns h z fuel = some n0 ∧ n0.size = ns.size ∧
      (∀ j, j ≠ h → rd n0 j = rd ns j) ∧
      rd n0 h = { rd ns h with right := (pre ++ rest).head?.getD h } := by
  have hnd := ht.nodup
  rw [he] at hnd
  unfold FirstCached at hfc
  rw [he] at hfc
  by_cases hfz : (rd ns h).right = z
  · have hpre : pre = [] := by
      cases pre with
      | nil => rfl
      | cons a p =>
        exfalso
        simp only [List.cons_append, List.head?_cons, Option.getD_some] at hfc
        rw [hfz] at hfc
        rw [hfc] at hnd
        simp at hnd
    subst hpre
    refine ⟨upd ns h (fun n => { n with right := rest.head?.getD h }), ?_, size_upd _ _ _,
      fun j hj => by rw [rd_upd _ _ _ _ ht.header, if_neg hj],
      by rw [rd_upd _ _ _ _ ht.header, if_pos rfl]; rfl⟩
    have hb : ((ns.getD h.toNat (default : TreeNode)).right == z) = true := by
      rw [getD_rd]; simpa using hfz
    unfold firstCode
    rw [if_pos hb, tree_after_spec ht he fuel hfuel]
    rfl
  · have hhead : (pre ++ rest).head?.getD h = (rd ns h).right := by
      cases pre with
      | nil => exfalso; simp at hfc; exact hfz hfc
      | cons a p => simp at hfc ⊢; exact hfc.symm
    refine ⟨ns, ?_, rfl, fun _ _ => rfl, by rw [hhead]⟩
    have hb : ¬ ((ns.getD h.toNat (default : TreeNode)).right == z) = true := by
      rw [getD_rd]; simpa using hfz
    unfold firstCode
    rw [if_neg hb]
    rfl

/-! ## The middle, for a hook with a missing child -/

/-- The subtree that takes the place of a hook with a missing child: its
other child. -/
def pick (ZL ZR : T) : T :=
  match ZL with
  | .nil => ZR
  | _ => ZL

/-- The two stores that replace `z` by its only subtree `S` (root index
`y`, the header when `S` is empty): the child link of `z`'s parent, chosen
by `g`, and the parent link of `y`. -/
theorem midA_core {n0 : Array TreeNode} {h z zp y : UInt32} {c : List Frame} {S : T}
    {g : TreeNode → TreeNode} (hh : h.toNat < n0.size)
    (hp : Path n0 h c zp z h (rd n0 h).left) (hsy : Shape n0 h S z y)
    (hcn : (before c ++ after c).Nodup) (hSn : S.inorder.Nodup)
    (hdis : ∀ j ∈ S.inorder, j ∉ before c ++ after c)
    (hg : g = (fun n => { n with left := y }) ∨ g = (fun n => { n with right := y }))
    (hgl : (c = [] ∨ ∃ j r c', c = .L j r :: c') → g = (fun n => { n with left := y }))
    (hgr : (∃ l j c', c = .R l j :: c') → g = (fun n => { n with right := y })) :
    ∀ n1, n1 = upd (upd n0 zp g) y (fun n => { n with parent := zp }) →
      n1.size = n0.size ∧ Shape n1 h S zp y ∧ Path n1 h c zp y h (rd n1 h).left ∧
      (∀ j, (rd n1 j).key = (rd n0 j).key ∧ (rd n1 j).weight = (rd n0 j).weight ∧
        (rd n1 j).count = (rd n0 j).count ∧ (rd n1 j).meta_ = (rd n0 j).meta_) ∧
      (∀ j, j ≠ zp → j ≠ y → rd n1 j = rd n0 j) ∧ (rd n1 h).right = (rd n0 h).right := by
  intro n1 hn1
  have hzp := path_parent hp
  have hzpsz : zp.toNat < n0.size := by
    rcases hzp with ⟨_, e, _⟩ | ⟨_, _, e, _⟩
    · rw [e]; exact hh
    · exact e
  have hy := shape_root_mem hsy
  have hysz : y.toNat < n0.size := by
    rcases hy with e | e
    · rw [e]; exact hh
    · exact (shape_mem hsy y e).2
  have hsz1 : n1.size = n0.size := by rw [hn1, size_upd, size_upd]
  have hrdA : ∀ j, rd (upd n0 zp g) j = if j = zp then g (rd n0 zp) else rd n0 j :=
    fun j => rd_upd _ _ _ _ hzpsz
  have hrd1 : ∀ j, rd n1 j =
      if j = y then { rd (upd n0 zp g) y with parent := zp } else rd (upd n0 zp g) j := by
    intro j
    rw [hn1]
    exact rd_upd _ _ _ _ (by rw [size_upd]; exact hysz)
  have hgf : ∀ n, (g n).key = n.key ∧ (g n).weight = n.weight ∧ (g n).count = n.count ∧
      (g n).meta_ = n.meta_ := by
    intro n
    rcases hg with e | e <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hA : ∀ j, (rd (upd n0 zp g) j).key = (rd n0 j).key ∧
      (rd (upd n0 zp g) j).weight = (rd n0 j).weight ∧
      (rd (upd n0 zp g) j).count = (rd n0 j).count ∧
      (rd (upd n0 zp g) j).meta_ = (rd n0 j).meta_ := by
    intro j
    rw [hrdA]
    by_cases e : j = zp
    · rw [if_pos e, e]; exact hgf _
    · rw [if_neg e]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hfields : ∀ j, (rd n1 j).key = (rd n0 j).key ∧ (rd n1 j).weight = (rd n0 j).weight ∧
      (rd n1 j).count = (rd n0 j).count ∧ (rd n1 j).meta_ = (rd n0 j).meta_ := by
    intro j
    rw [hrd1]
    by_cases e : j = y
    · rw [if_pos e, e]; exact hA y
    · rw [if_neg e]; exact hA j
  have hother : ∀ j, j ≠ zp → j ≠ y → rd n1 j = rd n0 j := by
    intro j hjzp hjy
    rw [hrd1, if_neg hjy, hrdA, if_neg hjzp]
  have hSzp : ∀ j ∈ S.inorder, j ≠ zp := by
    intro j hj
    rcases hzp with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · rw [e]; exact (shape_mem hsy j hj).1
    · exact fun e2 => hdis j hj (e2 ▸ e)
  have hcy : ∀ j ∈ before c ++ after c, j ≠ y := by
    intro j hj
    rcases hy with e | e
    · rw [e]; exact (path_mem hp j hj).1
    · exact fun e2 => hdis y e (e2 ▸ hj)
  have hAr : (rd (upd n0 zp g) h).right = (rd n0 h).right := by
    rw [hrdA]
    by_cases e : h = zp
    · rw [if_pos e]
      rcases hzp with ⟨hc, _, _⟩ | ⟨_, hne, _⟩
      · rw [hgl (Or.inl hc), ← e]
      · exact absurd e.symm hne
    · rw [if_neg e]
  have hright : (rd n1 h).right = (rd n0 h).right := by
    rw [hrd1]
    by_cases e : h = y
    · rw [if_pos e, ← e]; exact hAr
    · rw [if_neg e]; exact hAr
  have hshape : Shape n1 h S zp y := by
    refine shape_reparent hsz1 hSn (fun j hj hjy => hother j (hSzp j hj) hjy) (fun hyh => ?_) hsy
    have hyS : y ∈ S.inorder := by
      rcases hy with e | e
      · exact absurd e hyh
      · exact e
    rw [hrd1, if_pos rfl, hrdA, if_neg (hSzp y hyS)]
    exact ⟨rfl, rfl, rfl⟩
  have hAl : (rd n1 h).left = (rd (upd n0 zp g) h).left := by
    rw [hrd1]
    by_cases e : h = y
    · rw [if_pos e, ← e]
    · rw [if_neg e]
  have hleft : (rd n1 h).left = newRoot c y (rd n0 h).left := by
    rw [hAl, hrdA]
    cases c with
    | nil =>
      obtain ⟨e, _⟩ := hp
      rw [if_pos e.symm, hgl (Or.inl rfl)]
      rfl
    | cons f c' =>
      rcases hzp with ⟨hc, _, _⟩ | ⟨_, hne, _⟩
      · exact absurd hc (by simp)
      · rw [if_neg (fun e => hne e.symm)]
        rfl
  have hrel : Relinked n0 n1 y c := by
    cases c with
    | nil => trivial
    | cons f c' =>
      have hzj := (path_cons hp).1
      have hne : zp ≠ y := hcy zp (by
        rcases hzp with ⟨hc, _, _⟩ | ⟨_, _, _, e⟩
        · exact absurd hc (by simp)
        · exact e)
      cases f with
      | L j r =>
        have hzj' : zp = j := hzj
        rw [← hzj']
        show (rd n1 zp).left = y ∧ (rd n1 zp).right = (rd n0 zp).right ∧
          (rd n1 zp).parent = (rd n0 zp).parent
        rw [hrd1, if_neg hne, hrdA, if_pos rfl, hgl (Or.inr ⟨_, _, _, rfl⟩)]
        exact ⟨rfl, rfl, rfl⟩
      | R l j =>
        have hzj' : zp = j := hzj
        rw [← hzj']
        show (rd n1 zp).right = y ∧ (rd n1 zp).left = (rd n0 zp).left ∧
          (rd n1 zp).parent = (rd n0 zp).parent
        rw [hrd1, if_neg hne, hrdA, if_pos rfl, hgr ⟨_, _, _, rfl⟩]
        exact ⟨rfl, rfl, rfl⟩
  refine ⟨hsz1, hshape, ?_, hfields, hother, hright⟩
  rw [hleft]
  refine path_relink_links hsz1 hcn (fun j hj hjzp => ?_) hrel hp
  rw [SameLinks, hother j hjzp (hcy j hj)]
  exact ⟨rfl, rfl, rfl⟩

/-- The middle of `tree_unlink` on a hook `z` with a missing child: `z`'s
other subtree takes its place. It changes links only. -/
theorem midA_spec {n0 : Array TreeNode} {h z zp : UInt32} {c : List Frame} {ZL ZR : T}
    (hh : h.toNat < n0.size) (hs : Shape n0 h (.node ZL z ZR) zp z)
    (hp : Path n0 h c zp z h (rd n0 h).left)
    (hnd : (plug c (.node ZL z ZR)).inorder.Nodup) (hcase : ZL = .nil ∨ ZR = .nil) (fuel : Nat) :
    ∃ n1 y, midCode n0 h z fuel = some (n1, y, zp, (rd n0 z).meta_) ∧ n1.size = n0.size ∧
      Shape n1 h (pick ZL ZR) zp y ∧ Path n1 h c zp y h (rd n1 h).left ∧
      (∀ j, (rd n1 j).key = (rd n0 j).key ∧ (rd n1 j).weight = (rd n0 j).weight ∧
        (rd n1 j).count = (rd n0 j).count ∧ (rd n1 j).meta_ = (rd n0 j).meta_) ∧
      (∀ j, j ≠ zp → j ≠ y → rd n1 j = rd n0 j) ∧ (rd n1 h).right = (rd n0 h).right ∧
      (y = h ∨ y ∈ (pick ZL ZR).inorder) := by
  obtain ⟨_, hzh, hzsz, hzp, hl, hr⟩ := hs
  rw [inorder_plug] at hnd
  obtain ⟨hcn, hsubn, hdis⟩ := sub_disjoint hnd
  have hzc : z ∉ before c ++ after c := hdis z (by simp [T.inorder])
  obtain ⟨y, hsy, hchild, hcond, hSsub, hSn⟩ : ∃ y, Shape n0 h (pick ZL ZR) z y ∧
      (if ((rd n0 z).left == h) = true then (rd n0 z).right else (rd n0 z).left) = y ∧
      (((rd n0 z).left == h) || ((rd n0 z).right == h)) = true ∧
      (∀ j ∈ (pick ZL ZR).inorder, j ∈ (T.node ZL z ZR).inorder) ∧
      (pick ZL ZR).inorder.Nodup := by
    cases ZL with
    | nil =>
      have e : (rd n0 z).left = h := hl
      exact ⟨(rd n0 z).right, hr, by simp [e], by simp [e],
        fun j hj => List.mem_append_right _ (List.mem_cons_of_mem _ hj),
        hsubn.sublist (by simp [T.inorder, pick])⟩
    | node a b d =>
      have hrn : ZR = .nil := by
        rcases hcase with e | e
        · exact absurd e (by simp)
        · exact e
      subst hrn
      have e : (rd n0 z).right = h := hr
      have e2 : (rd n0 z).left ≠ h := by
        obtain ⟨e3, e4, _⟩ := hl
        rw [e3]; exact e4
      exact ⟨(rd n0 z).left, hl, by simp [e2], by simp [e],
        fun j hj => List.mem_append_left _ hj,
        hsubn.sublist (by simp [T.inorder, pick])⟩
  have hdisS : ∀ j ∈ (pick ZL ZR).inorder, j ∉ before c ++ after c :=
    fun j hj => hdis j (hSsub j hj)
  have hevL : ((rd n0 zp).left == z) = true → midCode n0 h z fuel =
      some (upd (upd n0 zp (fun n => { n with left := y })) y (fun n => { n with parent := zp }),
        y, zp, (rd n0 z).meta_) := by
    intro hb
    unfold midCode
    simp only [getD_rd, hzp, hcond, hb, ↓reduceIte]
    rw [← hchild]
    rfl
  have hevR : ((rd n0 zp).left == z) = false → midCode n0 h z fuel =
      some (upd (upd n0 zp (fun n => { n with right := y })) y (fun n => { n with parent := zp }),
        y, zp, (rd n0 z).meta_) := by
    intro hb
    unfold midCode
    simp only [getD_rd, hzp, hcond, hb, Bool.false_eq_true, ↓reduceIte]
    rw [← hchild]
    rfl
  obtain ⟨g, hg, hgl, hgr, hev⟩ : ∃ g : TreeNode → TreeNode,
      (g = (fun n => { n with left := y }) ∨ g = (fun n => { n with right := y })) ∧
      ((c = [] ∨ ∃ j r c', c = .L j r :: c') → g = (fun n => { n with left := y })) ∧
      ((∃ l j c', c = .R l j :: c') → g = (fun n => { n with right := y })) ∧
      midCode n0 h z fuel =
        some (upd (upd n0 zp g) y (fun n => { n with parent := zp }), y, zp, (rd n0 z).meta_) := by
    cases c with
    | nil =>
      obtain ⟨e1, e2⟩ := hp
      refine ⟨_, Or.inl rfl, fun _ => rfl, ?_, hevL (by rw [e1, ← e2]; simp)⟩
      rintro ⟨_, _, _, e⟩
      cases e
    | cons f c' =>
      cases f with
      | L j r =>
        obtain ⟨e1, _, _, e2, _, _⟩ := hp
        refine ⟨_, Or.inl rfl, fun _ => rfl, ?_, hevL (by rw [e1, e2]; simp)⟩
        rintro ⟨_, _, _, e⟩
        cases e
      | R l j =>
        obtain ⟨e1, _, _, e2, hlj, _⟩ := hp
        have hne : (rd n0 j).left ≠ z := by
          rcases shape_root_mem hlj with e | e
          · rw [e]; exact fun e3 => hzh e3.symm
          · intro e3
            rw [e3] at e
            exact hzc (by simp [before, e])
        refine ⟨_, Or.inr rfl, ?_, fun _ => rfl, hevR (by rw [e1]; simpa using hne)⟩
        rintro (e | ⟨_, _, _, e⟩)
        · cases e
        · cases e
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := midA_core hh hp hsy hcn hSn hdisS hg hgl hgr _ rfl
  exact ⟨_, y, hev, h1, h2, h3, h4, h5, h6, shape_root_mem hsy⟩

/-! ## `tree_unlink` of a hook with a missing child -/

/-- What `tree_unlink` of the element `z` leaves: a well-formed tree whose
in-order sequence is the old one without `z`; the size of the array, the
key of every element and every weight kept; the header's key one less and
its count and balance word kept; hooks outside the tree untouched; `z` in
the unlinked state with its count reset to its weight; the cached
leftmost element exact; and the search order and the count invariant
kept. -/
structure Removed (ns ns' : Array TreeNode) (h : UInt32) (t t' : T) (z : UInt32)
    (pre rest : List UInt32) : Prop where
  tree : Tree ns' h t'
  old : t.inorder = pre ++ z :: rest
  new : t'.inorder = pre ++ rest
  size : ns'.size = ns.size
  key : ∀ j, j ≠ h → (rd ns' j).key = (rd ns j).key
  weight : ∀ j, (rd ns' j).weight = (rd ns j).weight
  hkey : (rd ns' h).key = (rd ns h).key - 1
  hcount : (rd ns' h).count = (rd ns h).count
  hmeta : (rd ns' h).meta_ = (rd ns h).meta_
  other : ∀ j, j ∉ t.inorder → j ≠ h → rd ns' j = rd ns j
  unlinked : (rd ns' z).parent = z ∧ (rd ns' z).count = (rd ns z).weight
  first : FirstCached ns' h t'
  sorted : Sorted ns t → Sorted ns' t'
  counted : TreeRefinement.Counted ns t → TreeRefinement.Counted ns' t'

theorem counted_lt {ns : Array TreeNode} {t : T} (hc : TreeRefinement.Counted ns t) :
    wsum ns t < 4294967296 := by
  cases t with
  | nil => simp [wsum]
  | node l i r =>
    rw [← hc.1]
    exact (rd ns i).count.toNat_lt

/-- `tree_unlink` of an element `z` with a missing child (its left or its
right link is the header): `z`'s other subtree `S` takes its place. The
result is `Removed`; no color changes; the returned `meta` is the color of
`z`, and the returned `child` and `parent` are the root index of `S` (the
header when `S` is empty) and the hook above it. Fuel: more than the
height. -/
theorem tree_unlink_one_child_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hfc : FirstCached ns h t) {pre rest : List UInt32} {z : UInt32}
    (he : t.inorder = pre ++ z :: rest) (hone : (rd ns z).left = h ∨ (rd ns z).right = h)
    (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ res ns' c S, tree_unlink ns h z fuel = some (res, ns') ∧
      Removed ns ns' h t (plug c S) z pre rest ∧ res.meta_ = (rd ns z).meta_ ∧
      (∀ j, (rd ns' j).meta_ = (rd ns j).meta_) ∧
      Shape ns' h S res.parent res.child ∧
      Path ns' h c res.parent res.child h (rd ns' h).left ∧
      ∃ ZL ZR, t = plug c (.node ZL z ZR) ∧ (ZL = .nil ∨ ZR = .nil) ∧ S = pick ZL ZR := by
  obtain ⟨c, ZL, ZR, e, hpre, hrest, hs, hp⟩ := ht.at he
  obtain ⟨zp, hzpe⟩ : ∃ zp, (rd ns z).parent = zp := ⟨_, rfl⟩
  rw [hzpe] at hs hp
  have hs' := hs
  obtain ⟨_, hzh, hzsz, _, hl, hr⟩ := hs'
  have hcase : ZL = .nil ∨ ZR = .nil := by
    rcases hone with e1 | e1
    · left
      cases ZL with
      | nil => rfl
      | node a b d =>
        obtain ⟨e3, e4, _⟩ := hl
        exact absurd (e3.symm.trans e1) e4
    · right
      cases ZR with
      | nil => rfl
      | node a b d =>
        obtain ⟨e3, e4, _⟩ := hr
        exact absurd (e3.symm.trans e1) e4
  have hnd := ht.nodup
  rw [e] at hnd
  have hndl := hnd
  rw [inorder_plug] at hndl
  obtain ⟨hcn, hsubn, hdis⟩ := sub_disjoint hndl
  have hzc : z ∉ before c ++ after c := hdis z (by simp [T.inorder])
  have hhsz := ht.header
  have hsz := ht.size
  have hmem : ∀ j ∈ t.inorder, j ≠ h := fun j hj => (shape_mem ht.shape j hj).1
  have hzt : z ∈ t.inorder := by rw [he]; simp
  have hctx : ∀ j ∈ before c ++ after c, j ∈ t.inorder := by
    intro j hj
    rw [e, inorder_plug]
    rw [List.mem_append] at hj ⊢
    rcases hj with e2 | e2
    · exact Or.inl e2
    · exact Or.inr (List.mem_append_right _ e2)
  have hSio : (pick ZL ZR).inorder = ZL.inorder ++ ZR.inorder := by
    rcases hcase with e1 | e1
    · subst e1; simp [pick, T.inorder]
    · subst e1; cases ZL <;> simp [pick, T.inorder]
  have hSt : ∀ j ∈ (pick ZL ZR).inorder, j ∈ t.inorder := by
    intro j hj
    rw [hSio] at hj
    rw [e, inorder_plug]
    simp only [T.inorder, List.mem_append, List.mem_cons] at hj ⊢
    rcases hj with e2 | e2
    · exact Or.inr (Or.inl (Or.inl e2))
    · exact Or.inr (Or.inl (Or.inr (Or.inr e2)))
  -- The cached first element.
  obtain ⟨n0, hfirst, hsz0, hrd0, hrd0h⟩ := first_spec ht hfc he fuel hfuel
  have hs0 : Shape n0 h (.node ZL z ZR) zp z :=
    shape_congr hsz0 (fun j hj => hrd0 j (hmem j (by rw [e, inorder_plug]; simp [hj]))) hs
  have hleft0 : (rd n0 h).left = (rd ns h).left := by rw [hrd0h]
  have hp0 : Path n0 h c zp z h (rd n0 h).left := by
    rw [hleft0]
    exact path_congr hsz0 (fun j hj => hrd0 j (path_mem hp j hj).1) hp
  have hz0 : rd n0 z = rd ns z := hrd0 z hzh
  -- The relink.
  obtain ⟨n1, y, hmid, hsz1, hs1, hp1, hf1, ho1, hr1, hy1⟩ :=
    midA_spec (by omega) hs0 hp0 hnd hcase fuel
  have hnew : (plug c (pick ZL ZR)).inorder = pre ++ rest := by
    rw [inorder_plug, hSio, hpre, hrest]; simp
  have hndt := ht.nodup
  rw [he] at hndt
  have hnd' : (plug c (pick ZL ZR)).inorder.Nodup := by
    rw [hnew]; exact hndt.sublist (by simp)
  have hzn : z ∉ (plug c (pick ZL ZR)).inorder := by
    rw [hnew]; grind
  have hlen : c.length < fuel := by
    have := height_plug c (.node ZL z ZR)
    rw [← e] at this
    simp only [T.height] at this
    omega
  -- The tail.
  obtain ⟨ns', htail, hsz', hot, hhd, hzd, htree, hcnt⟩ :=
    tail_spec (by omega) (by omega) hs1 hp1 hnd' hzn hzh (by omega) y zp (rd n0 z).meta_ fuel hlen
  have hfld : ∀ j, j ≠ h → (rd ns' j).key = (rd ns j).key ∧
      (rd ns' j).weight = (rd ns j).weight ∧ (rd ns' j).meta_ = (rd ns j).meta_ := by
    intro j hjh
    obtain ⟨k1, k2, _, k4⟩ := hf1 j
    rw [hrd0 j hjh] at k1 k2 k4
    by_cases hjz : j = z
    · rw [hjz, hzd]
      rw [hjz] at k1 k2 k4
      exact ⟨k1, k2, k4⟩
    · rw [hot j hjz hjh]
      split
      · exact ⟨k1, k2, k4⟩
      · exact ⟨k1, k2, k4⟩
  obtain ⟨g1, g2, g3, g4⟩ := hf1 h
  rw [hrd0h] at g1 g2 g3 g4
  have hw' : ∀ j, (rd ns' j).weight = (rd ns j).weight := by
    intro j
    by_cases hjh : j = h
    · rw [hjh, hhd]; exact g2
    · exact (hfld j hjh).2.1
  have hsp : ∀ j ∈ spine c, j ∈ t.inorder := fun j hj => hctx j (spine_sub c j hj)
  have hzpm : zp = h ∨ zp ∈ t.inorder := by
    rcases path_parent hp with ⟨_, e2, _⟩ | ⟨_, _, _, e2⟩
    · exact Or.inl e2
    · exact Or.inr (hctx zp e2)
  have hym : y = h ∨ y ∈ t.inorder := by
    rcases hy1 with e2 | e2
    · exact Or.inl e2
    · exact Or.inr (hSt y e2)
  rw [hz0] at htail
  refine ⟨⟨y, zp, (rd ns z).meta_⟩, ns', c, pick ZL ZR, ?_, ?_, rfl, ?_, ?_, ?_,
    ZL, ZR, e, hcase, rfl⟩
  · rw [unlink_eq, hfirst]
    simp only [bind, Option.bind, hmid, getD_rd, hz0, hzpe]
    exact htail
  · refine ⟨htree, he, hnew, hsz'.trans (hsz1.trans hsz0), fun j hjh => (hfld j hjh).1, hw', ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhd]; exact congrArg (· - 1) g1
    · rw [hhd]; exact g3
    · rw [hhd]; exact g4
    · intro j hjt hjh
      have hjz : j ≠ z := fun e2 => hjt (e2 ▸ hzt)
      have hjs : j ∉ spine c := fun hm => hjt (hsp j hm)
      have hjzp : j ≠ zp := ne_of_root hzpm hjh hjt
      have hjy : j ≠ y := ne_of_root hym hjh hjt
      rw [hot j hjz hjh, if_neg hjs, ho1 j hjzp hjy, hrd0 j hjh]
    · rw [hzd]
      exact ⟨rfl, (hf1 z).2.1.trans (by rw [hz0])⟩
    · unfold FirstCached
      rw [hnew, hhd]
      show (rd n1 h).right = _
      rw [hr1, hrd0h]
    · intro hso
      unfold Sorted at hso ⊢
      rw [hnew]
      rw [he] at hso
      exact pairwise_key_congr (fun j hj => (hfld j (hmem j (by
        rw [he]
        rw [List.mem_append] at hj ⊢
        rcases hj with e2 | e2
        · exact Or.inl e2
        · exact Or.inr (List.mem_cons_of_mem _ e2)))).1) (hso.sublist (by simp))
    · intro hc
      have hwt := counted_lt hc
      rw [e] at hc
      obtain ⟨hcn0, hcc⟩ := (counted_plug c _).mp hc
      have hw1 : ∀ j, (rd n1 j).weight = (rd ns j).weight := by
        intro j
        by_cases hjh : j = h
        · rw [hjh]; exact g2
        · rw [(hf1 j).2.1, hrd0 j hjh]
      have hc1 : ∀ j, j ≠ h → (rd n1 j).count = (rd ns j).count := by
        intro j hjh
        rw [(hf1 j).2.2.1, hrd0 j hjh]
      have hcS : TreeRefinement.Counted ns (pick ZL ZR) := by
        cases ZL with
        | nil => exact hcn0.2.2
        | node a b d => exact hcn0.2.1
      have hwS : wsum ns (.node ZL z ZR) = wsum ns (pick ZL ZR) + (rd ns z).weight.toNat := by
        rcases hcase with e1 | e1
        · subst e1; simp only [wsum, pick]; omega
        · subst e1; cases ZL <;> simp only [wsum, pick] <;> omega
      have hwl : ∀ l, wl n1 l = wl ns l := fun l => by simp [wl, hw1]
      refine hcnt (counted_congr hw1 (fun j hj => hc1 j (hmem j (hSt j hj))) hcS) ?_ ?_
      · rw [wsum_congr hw1, hw1 z, ← hwS]
        exact countedCtx_congr hw1 (fun j hj => hc1 j (path_mem hp j hj).1) hcc
      · rw [wsum_congr hw1, hwl, hwl]
        rw [wsum_eq_wl, e, inorder_plug, wl_append, wl_append, ← wsum_eq_wl, hwS] at hwt
        omega
  · intro j
    by_cases hjh : j = h
    · rw [hjh, hhd]; exact g4
    · exact (hfld j hjh).2.2
  · refine shape_links hsz' (fun j hj => ?_) hs1
    have hjt := hSt j hj
    rw [SameLinks, hot j (fun e2 => hzn (by rw [inorder_plug, ← e2]; simp [hj])) (hmem j hjt)]
    split <;> exact ⟨rfl, rfl, rfl⟩
  · have hl' : (rd ns' h).left = (rd n1 h).left := by rw [hhd]
    rw [hl']
    refine path_links hsz' (fun j hj => ?_) hp1
    rw [SameLinks, hot j (mem_ne hj hzc) (hmem j (hctx j hj))]
    split <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The in-order successor of a hook with two children -/

/-- A nonempty tree is its leftmost hook `y`, with right subtree `YR`, in
a context of left frames. -/
theorem min_split : ∀ (t : T), t ≠ .nil →
    ∃ cy y YR, t = plug cy (.node .nil y YR) ∧ before cy = [] ∧
      ∀ f ∈ cy, ∃ j r, f = Frame.L j r := by
  intro t
  induction t with
  | nil => intro hne; exact absurd rfl hne
  | node l i r ihl _ =>
    intro _
    cases l with
    | nil => exact ⟨[], i, r, rfl, rfl, by simp⟩
    | node a b d =>
      obtain ⟨cy, y, YR, e, hb, hf⟩ := ihl (by simp)
      refine ⟨cy ++ [.L i r], y, YR, by rw [plug_append, ← e]; rfl,
        by rw [before_append, hb]; rfl, ?_⟩
      intro f hf'
      rw [List.mem_append] at hf'
      rcases hf' with e2 | e2
      · exact hf f e2
      · exact ⟨i, r, by simpa using e2⟩

/-- The descent of `tree_unlink` to the leftmost hook of a subtree. Fuel:
more than the height. -/
theorem desc_loop (ns : Array TreeNode) (h : UInt32) : ∀ (t : T) (p l x : UInt32) (fuel : Nat),
    Shape ns h t p l → t.height < fuel →
    tree_unlink.loop1 ns h x l fuel = some (t.inorder.head?.getD x, h) := by
  intro t
  induction t with
  | nil =>
    intro p l x fuel hs hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel => simp [tree_unlink.loop1, T.inorder]
  | node ll i rr ihl ihr =>
    intro p l x fuel hs hf
    simp only [Shape] at hs
    obtain ⟨rfl, hih, hisz, hp, hl, hr⟩ := hs
    simp only [T.height] at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold tree_unlink.loop1
      have hne : (l != h) = true := by simpa using hih
      simp only [hne, ↓reduceIte, getD_rd]
      rw [ihl _ _ _ fuel hl (by omega)]
      simp only [T.inorder, head?_append_cons]

/-- Subtract `w` (wrapping) from a hook's count. -/
def drop (w : UInt32) (n : TreeNode) : TreeNode := { n with count := n.count - w }

/-- `tree_unlink.loop2` from the parent of a hole subtracts `yw` from the
count of every hook on the path up to, and not including, the hook `y`
above the context, and changes nothing else. Fuel: more than the length
of the path. -/
theorem drop_loop (h y yw : UInt32) : ∀ (c : List Frame) (ns : Array TreeNode)
    (p x x0 : UInt32) (fuel : Nat),
    Path ns h c p x y x0 → y ∉ spine c → (before c ++ after c).Nodup → c.length < fuel →
    ∃ ns', tree_unlink.loop2 ns y yw p fuel = some (ns', y) ∧ ns'.size = ns.size ∧
      ∀ k, rd ns' k = if k ∈ spine c then drop yw (rd ns k) else rd ns k := by
  intro c
  induction c with
  | nil =>
    intro ns p x x0 fuel hp _ _ hf
    simp only [Path] at hp
    obtain ⟨rfl, _⟩ := hp
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      exact ⟨ns, by simp [tree_unlink.loop2], rfl, by simp [spine]⟩
  | cons f c ih =>
    intro ns p x x0 fuel hp hys hn hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hf
      obtain ⟨hpf, _, hpsz, hp'⟩ := path_cons hp
      obtain ⟨hnp, hn'⟩ := ctx_cons_nodup hn
      rw [← hpf] at hnp
      have hpy : p ≠ y := fun e => hys (by simp [spine, ← hpf, e])
      have hys' : y ∉ spine c := fun hm => hys (by simp [spine] at hm ⊢; exact Or.inr hm)
      have hsz1 : (upd ns p (drop yw)).size = ns.size := size_upd _ _ _
      have hpar : (rd (upd ns p (drop yw)) p).parent = (rd ns p).parent := by
        rw [rd_upd _ _ _ _ hpsz]; simp [drop]
      have hp1 : Path (upd ns p (drop yw)) h c (rd ns p).parent p y x0 := by
        refine path_congr hsz1 (fun k hk => ?_) hp'
        rw [rd_upd _ _ _ _ hpsz, if_neg (mem_ne hk hnp)]
      obtain ⟨ns', e, hsz', hpt⟩ := ih (upd ns p (drop yw)) _ p x0 fuel hp1 hys' hn' hf
      refine ⟨ns', ?_, hsz'.trans hsz1, ?_⟩
      · unfold tree_unlink.loop2
        have hne : (p != y) = true := by simpa using hpy
        simp only [hne, ↓reduceIte, getD_rd]
        have e1 : ns.setIfInBounds p.toNat
            { rd ns p with count := (rd ns p).count - yw } = upd ns p (drop yw) := rfl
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

/-- A context of left frames whose hole gets the root index `x'` and whose
top hook gets the parent link `p0'`: the hooks on the path keep their
right links, the innermost one names `x'` on the left, the top one names
`p0'` as parent, and the sibling subtrees are untouched. -/
theorem pathL_retop {ns ns' : Array TreeNode} {h : UInt32} (hsz : ns'.size = ns.size) :
    ∀ {c : List Frame} {p x x' p0 p0' x0 : UInt32}, c ≠ [] →
      (∀ f ∈ c, ∃ j r, f = Frame.L j r) → (before c ++ after c).Nodup →
      (∀ j ∈ before c ++ after c, j ∉ spine c → rd ns' j = rd ns j) →
      (∀ j ∈ spine c, (rd ns' j).right = (rd ns j).right ∧
        (rd ns' j).left = (if j = p then x' else (rd ns j).left) ∧
        (rd ns' j).parent = (if j = x0 then p0' else (rd ns j).parent)) →
      Path ns h c p x p0 x0 → Path ns' h c p x' p0' x0 := by
  intro c
  induction c with
  | nil => intro p x x' p0 p0' x0 hne; exact absurd rfl hne
  | cons f c ih =>
    intro p x x' p0 p0' x0 _ hall hn hsib hsp hp
    obtain ⟨j, r, rfl⟩ := hall f (by simp)
    obtain ⟨rfl, hjh, hjsz, hl, hr, hp'⟩ := hp
    obtain ⟨hnp, hn'⟩ := ctx_cons_nodup hn
    simp only [Frame.idx] at hnp
    obtain ⟨e1, e2, e3⟩ := hsp p (by simp [spine, Frame.idx])
    rw [if_pos rfl] at e2
    have hrs : Shape ns' h r p (rd ns' p).right := by
      rw [e1]
      refine shape_congr hsz (fun k hk => hsib k (by simp [before, after, hk]) ?_) hr
      intro hm
      simp only [spine, List.map_cons, List.mem_cons, Frame.idx] at hm
      simp only [before, after] at hn
      rcases hm with e | hm
      · grind
      · have := spine_sub c k hm
        grind
    cases c with
    | nil =>
      obtain ⟨e4, e5⟩ := hp'
      rw [if_pos e5] at e3
      exact ⟨rfl, hjh, by omega, e2, hrs, e3, e5⟩
    | cons f2 c2 =>
      have hx0 : x0 ∈ before (f2 :: c2) ++ after (f2 :: c2) := by
        have : ∀ (c : List Frame) (p x : UInt32), c ≠ [] → Path ns h c p x p0 x0 →
            x0 ∈ spine c := by
          intro c
          induction c with
          | nil => intro p x hne; exact absurd rfl hne
          | cons g c ih2 =>
            intro p x _ hpp
            obtain ⟨hg, _, _, hpp'⟩ := path_cons hpp
            cases c with
            | nil =>
              obtain ⟨_, e⟩ := hpp'
              simp [spine, ← hg, e]
            | cons g2 c3 =>
              have := ih2 _ _ (by simp) hpp'
              simp only [spine, List.map_cons, List.mem_cons] at this ⊢
              exact Or.inr this
        exact spine_sub _ x0 (this _ _ _ (by simp) hp')
      have hpx0 : p ≠ x0 := fun e => hnp (e ▸ hx0)
      rw [if_neg hpx0] at e3
      refine ⟨rfl, hjh, by omega, e2, hrs, ?_⟩
      rw [e3]
      have hp2 := (path_cons hp').1
      have hl2 : (rd ns (rd ns p).parent).left = p := by
        obtain ⟨j2, r2, rfl⟩ := hall f2 (by simp)
        obtain ⟨_, _, _, e, _, _⟩ := hp'
        rw [hp2]
        exact e
      refine ih (by simp) (fun g hg => hall g (by simp [hg])) hn' (fun k hk hks => ?_) (fun k hk => ?_) hp'
      · refine hsib k (ctx_mono hk) ?_
        intro hm
        simp only [spine, List.map_cons, List.mem_cons, Frame.idx] at hm hks
        rcases hm with e | hm
        · exact hnp (e ▸ hk)
        · exact hks hm
      · have hkc := spine_sub _ k hk
        have hkp : k ≠ p := fun e => hnp (e ▸ hkc)
        obtain ⟨a1, a2, a3⟩ := hsp k (by
          simp only [spine, List.map_cons, List.mem_cons] at hk ⊢
          exact Or.inr hk)
        rw [if_neg hkp] at a2
        refine ⟨a1, ?_, a3⟩
        by_cases e : k = (rd ns p).parent
        · rw [if_pos e, a2, e, hl2]
        · rw [if_neg e, a2]

/-! ## The middle, for a hook with two children -/

/-- The last six stores of the middle for a hook `z` with two children:
the child link of `z`'s parent (chosen by `g`), then the parent link, the
left link, the color and the count of the successor `y`, and the parent
link of `z`'s left child `zl`. The color and the count are read from `z`
when they are stored, as the code does. -/
def six (n : Array TreeNode) (zp y zl z : UInt32) (g : TreeNode → TreeNode) : Array TreeNode :=
  let a4 := upd (upd (upd (upd n zp g) y (fun a => { a with parent := zp })) y
    (fun a => { a with left := zl })) zl (fun a => { a with parent := y })
  let a5 := upd a4 y (fun a => { a with meta_ := (rd a4 z).meta_ })
  upd a5 y (fun a => { a with count := (rd a5 z).count - (rd a5 z).weight })

theorem size_six (n : Array TreeNode) (zp y zl z : UInt32) (g : TreeNode → TreeNode) :
    (six n zp y zl z g).size = n.size := by
  simp only [six, size_upd]

theorem rd_six {n : Array TreeNode} {zp y zl z : UInt32} {g : TreeNode → TreeNode}
    (hzp : zp.toNat < n.size) (hy : y.toNat < n.size) (hzl : zl.toNat < n.size)
    (h1 : y ≠ zp) (h2 : zl ≠ zp) (h3 : zl ≠ y) (k1 : z ≠ zp) (k2 : z ≠ y) (k3 : z ≠ zl)
    (j : UInt32) :
    rd (six n zp y zl z g) j =
      if j = y then { rd n y with parent := zp, left := zl, meta_ := (rd n z).meta_,
                                   count := (rd n z).count - (rd n z).weight }
      else if j = zl then { rd n zl with parent := y }
      else if j = zp then g (rd n zp) else rd n j := by
  simp only [six, rd_upd, size_upd, hzp, hy, hzl]
  by_cases e1 : j = y
  · subst e1
    simp [h1, h3.symm, k1, k2, k3]
  by_cases e2 : j = zl
  · subst e2
    simp [h2, h3]
  by_cases e3 : j = zp
  · subst e3
    simp [e1, e2]
  simp [e1, e2, e3]

/-- The context of a relinked position: the child link of the hole's
parent (the header's root link when the context is empty) names the new
root `y`, and the other hooks of the context keep their links. -/
theorem slot_path {n0 n1 : Array TreeNode} {h z zp y : UInt32} {c : List Frame}
    {g : TreeNode → TreeNode} (hsz1 : n1.size = n0.size)
    (hp : Path n0 h c zp z h (rd n0 h).left) (hcn : (before c ++ after c).Nodup)
    (hsame : ∀ j ∈ before c ++ after c, j ≠ zp → SameLinks n0 n1 j)
    (hzpr : c ≠ [] → rd n1 zp = g (rd n0 zp))
    (hhr : (rd n1 h).left = if h = zp then (g (rd n0 h)).left else (rd n0 h).left)
    (hgl : (c = [] ∨ ∃ j r c', c = .L j r :: c') → g = (fun n => { n with left := y }))
    (hgr : (∃ l j c', c = .R l j :: c') → g = (fun n => { n with right := y })) :
    Path n1 h c zp y h (rd n1 h).left := by
  have hzp := path_parent hp
  have hleft : (rd n1 h).left = newRoot c y (rd n0 h).left := by
    rw [hhr]
    cases c with
    | nil =>
      obtain ⟨e, _⟩ := hp
      rw [if_pos e.symm, hgl (Or.inl rfl)]
      rfl
    | cons f c' =>
      rcases hzp with ⟨hc, _, _⟩ | ⟨_, hne, _⟩
      · exact absurd hc (by simp)
      · rw [if_neg (fun e => hne e.symm)]
        rfl
  have hrel : Relinked n0 n1 y c := by
    cases c with
    | nil => trivial
    | cons f c' =>
      have hzj := (path_cons hp).1
      have hr := hzpr (by simp)
      cases f with
      | L j r =>
        have hzj' : zp = j := hzj
        rw [← hzj']
        show (rd n1 zp).left = y ∧ (rd n1 zp).right = (rd n0 zp).right ∧
          (rd n1 zp).parent = (rd n0 zp).parent
        rw [hr, hgl (Or.inr ⟨_, _, _, rfl⟩)]
        exact ⟨rfl, rfl, rfl⟩
      | R l j =>
        have hzj' : zp = j := hzj
        rw [← hzj']
        show (rd n1 zp).right = y ∧ (rd n1 zp).left = (rd n0 zp).left ∧
          (rd n1 zp).parent = (rd n0 zp).parent
        rw [hr, hgr ⟨_, _, _, rfl⟩]
        exact ⟨rfl, rfl, rfl⟩
  rw [hleft]
  exact path_relink_links hsz1 hcn hsame hrel hp

/-- The six stores put the successor `y`, already above the right subtree
`R'`, into the place of `z`, above `z`'s left subtree `ZL`. -/
theorem six_spec {nC : Array TreeNode} {h z zp y : UInt32} {c : List Frame} {ZL R' : T}
    {g : TreeNode → TreeNode} (hh : h.toNat < nC.size)
    (hp : Path nC h c zp z h (rd nC h).left) (hl : Shape nC h ZL z (rd nC z).left)
    (hZL : ZL ≠ .nil) (hr : Shape nC h R' y (rd nC y).right) (hyh : y ≠ h)
    (hysz : y.toNat < nC.size)
    (hnd : (before c ++ ((ZL.inorder ++ y :: R'.inorder) ++ after c)).Nodup)
    (hz : z ∉ before c ++ ((ZL.inorder ++ y :: R'.inorder) ++ after c)) (hzh : z ≠ h)
    (hg : g = (fun n => { n with left := y }) ∨ g = (fun n => { n with right := y }))
    (hgl : (c = [] ∨ ∃ j r c', c = .L j r :: c') → g = (fun n => { n with left := y }))
    (hgr : (∃ l j c', c = .R l j :: c') → g = (fun n => { n with right := y })) :
    ∀ n1, n1 = six nC zp y (rd nC z).left z g →
      n1.size = nC.size ∧ Shape n1 h (.node ZL y R') zp y ∧ Path n1 h c zp y h (rd n1 h).left ∧
      (∀ j, (rd n1 j).key = (rd nC j).key ∧ (rd n1 j).weight = (rd nC j).weight) ∧
      (∀ j, j ≠ y → (rd n1 j).meta_ = (rd nC j).meta_ ∧ (rd n1 j).count = (rd nC j).count) ∧
      (rd n1 y).meta_ = (rd nC z).meta_ ∧
      (rd n1 y).count = (rd nC z).count - (rd nC z).weight ∧
      (rd n1 y).right = (rd nC y).right ∧
      (∀ j, j ≠ zp → j ≠ y → j ≠ (rd nC z).left → rd n1 j = rd nC j) ∧
      (rd n1 h).right = (rd nC h).right ∧ rd n1 z = rd nC z := by
  intro n1 hn1
  obtain ⟨zl, hzl⟩ : ∃ zl, (rd nC z).left = zl := ⟨_, rfl⟩
  rw [hzl] at hl hn1 ⊢
  obtain ⟨hcn, hSn, hdis⟩ := sub_disjoint hnd
  have hzp := path_parent hp
  have hzpsz : zp.toNat < nC.size := by
    rcases hzp with ⟨_, e, _⟩ | ⟨_, _, e, _⟩
    · rw [e]; exact hh
    · exact e
  have hzlm : zl ∈ ZL.inorder ∧ zl ≠ h ∧ zl.toNat < nC.size := by
    cases ZL with
    | nil => exact absurd rfl hZL
    | node a b d =>
      obtain ⟨e, e2, e3, _⟩ := hl
      rw [e]
      exact ⟨by simp [T.inorder], e2, e3⟩
  obtain ⟨hzlZ, hzlh, hzlsz⟩ := hzlm
  have hyS : y ∈ ZL.inorder ++ y :: R'.inorder := by simp
  have hzlS : zl ∈ ZL.inorder ++ y :: R'.inorder := by simp [hzlZ]
  have hSzp : ∀ j ∈ ZL.inorder ++ y :: R'.inorder, j ≠ h → j ≠ zp := by
    intro j hj hjh
    rcases hzp with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · rw [e]; exact hjh
    · exact fun e2 => hdis j hj (e2 ▸ e)
  have h1 : y ≠ zp := hSzp y hyS hyh
  have h2 : zl ≠ zp := hSzp zl hzlS hzlh
  have h3 : zl ≠ y := by grind
  have hzc : z ∉ before c ++ after c := by grind
  have k1 : z ≠ zp := by
    rcases hzp with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · rw [e]; exact hzh
    · exact fun e2 => hzc (e2 ▸ e)
  have k2 : z ≠ y := by grind
  have k3 : z ≠ zl := by grind
  have hsz1 : n1.size = nC.size := by rw [hn1, size_six]
  have hrd : ∀ j, rd n1 j =
      if j = y then { rd nC y with parent := zp, left := zl, meta_ := (rd nC z).meta_,
                                    count := (rd nC z).count - (rd nC z).weight }
      else if j = zl then { rd nC zl with parent := y }
      else if j = zp then g (rd nC zp) else rd nC j := by
    intro j
    rw [hn1]
    exact rd_six hzpsz hysz hzlsz h1 h2 h3 k1 k2 k3 j
  have hgf : ∀ n, (g n).key = n.key ∧ (g n).weight = n.weight ∧ (g n).count = n.count ∧
      (g n).meta_ = n.meta_ := by
    intro n
    rcases hg with e | e <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hother : ∀ j, j ≠ zp → j ≠ y → j ≠ zl → rd n1 j = rd nC j := by
    intro j e1 e2 e3
    rw [hrd, if_neg e2, if_neg e3, if_neg e1]
  have hSj : ∀ j ∈ before c ++ after c, j ≠ y ∧ j ≠ zl :=
    fun j hj => ⟨fun e => hdis y hyS (e ▸ hj), fun e => hdis zl hzlS (e ▸ hj)⟩
  have hhy : h ≠ y := fun e => hyh e.symm
  have hhzl : h ≠ zl := fun e => hzlh e.symm
  have hgh : h = zp → g = (fun n => { n with left := y }) := by
    intro e
    rcases hzp with ⟨hc, _, _⟩ | ⟨_, hne, _⟩
    · exact hgl (Or.inl hc)
    · exact absurd e.symm hne
  refine ⟨hsz1, ⟨rfl, hyh, by omega, by rw [hrd, if_pos rfl], ?_, ?_⟩, ?_, ?_, ?_, by rw [hrd, if_pos rfl],
    by rw [hrd, if_pos rfl], by rw [hrd, if_pos rfl], hother, ?_, hother z k1 k2 k3⟩
  · have e : (rd n1 y).left = zl := by rw [hrd, if_pos rfl]
    rw [e]
    refine shape_reparent hsz1 (hSn.sublist (by simp)) (fun j hj hjzl => ?_) (fun _ => ?_) hl
    · have hjS : j ∈ ZL.inorder ++ y :: R'.inorder := by simp [hj]
      exact hother j (hSzp j hjS (shape_mem hl j hj).1) (by grind) hjzl
    · rw [hrd, if_neg h3, if_pos rfl]
      exact ⟨rfl, rfl, rfl⟩
  · have e : (rd n1 y).right = (rd nC y).right := by rw [hrd, if_pos rfl]
    rw [e]
    refine shape_congr hsz1 (fun j hj => ?_) hr
    have hjS : j ∈ ZL.inorder ++ y :: R'.inorder := by simp [hj]
    exact hother j (hSzp j hjS (shape_mem hr j hj).1) (by grind) (by grind)
  · refine slot_path hsz1 hp hcn (fun j hj hjzp => ?_) (fun _ => ?_) ?_ hgl hgr
    · rw [SameLinks, hother j hjzp (hSj j hj).1 (hSj j hj).2]
      exact ⟨rfl, rfl, rfl⟩
    · rw [hrd, if_neg (fun e => h1 e.symm), if_neg (fun e => h2 e.symm), if_pos rfl]
    · rw [hrd, if_neg hhy, if_neg hhzl]
      by_cases e : h = zp
      · rw [if_pos e, if_pos e, e]
      · rw [if_neg e, if_neg e]
  · intro j
    rw [hrd]
    by_cases e1 : j = y
    · rw [if_pos e1, e1]; exact ⟨rfl, rfl⟩
    rw [if_neg e1]
    by_cases e2 : j = zl
    · rw [if_pos e2, e2]; exact ⟨rfl, rfl⟩
    rw [if_neg e2]
    by_cases e3 : j = zp
    · rw [if_pos e3, e3]; exact ⟨(hgf _).1, (hgf _).2.1⟩
    · rw [if_neg e3]; exact ⟨rfl, rfl⟩
  · intro j e1
    rw [hrd, if_neg e1]
    by_cases e2 : j = zl
    · rw [if_pos e2, e2]; exact ⟨rfl, rfl⟩
    rw [if_neg e2]
    by_cases e3 : j = zp
    · rw [if_pos e3, e3]; exact ⟨(hgf _).2.2.2, (hgf _).2.2.1⟩
    · rw [if_neg e3]; exact ⟨rfl, rfl⟩
  · rw [hrd, if_neg hhy, if_neg hhzl]
    by_cases e : h = zp
    · rw [if_pos e, hgh e, ← e]
    · rw [if_neg e]

theorem path_append {ns : Array TreeNode} {h : UInt32} : ∀ {c1 c2 : List Frame}
    {p x pm xm p0 x0 : UInt32}, Path ns h c1 p x pm xm → Path ns h c2 pm xm p0 x0 →
    Path ns h (c1 ++ c2) p x p0 x0 := by
  intro c1
  induction c1 with
  | nil =>
    intro c2 p x pm xm p0 x0 h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    exact h2
  | cons f c1 ih =>
    intro c2 p x pm xm p0 x0 h1 h2
    cases f with
    | L j r =>
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
      exact ⟨a1, a2, a3, a4, a5, ih a6 h2⟩
    | R l j =>
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
      exact ⟨a1, a2, a3, a4, a5, ih a6 h2⟩

theorem split_facts {A B C D : List UInt32} {z y : UInt32}
    (hn : (A ++ ((B ++ z :: y :: C) ++ D)).Nodup) :
    (A ++ ((B ++ y :: C) ++ D)).Nodup ∧ z ∉ A ++ ((B ++ y :: C) ++ D) ∧
      (∀ j ∈ C, j ≠ y ∧ j ≠ z ∧ j ∉ B ∧ j ∉ A ++ D) ∧
      (∀ j ∈ B, j ≠ y ∧ j ≠ z ∧ j ∉ C ∧ j ∉ A ++ D) ∧
      (∀ j ∈ A ++ D, j ≠ y ∧ j ≠ z ∧ j ∉ C) ∧ z ≠ y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The state before the six stores: the successor `y` is detached from
the right subtree, which is `plug cy YR` below `y`; `parent` and `child`
name the position `y` left. -/
structure Detached (n0 nC : Array TreeNode) (h y : UInt32) (cy : List Frame) (YR : T)
    (parent child : UInt32) : Prop where
  size : nC.size = n0.size
  hole : Shape nC h YR parent child
  path : Path nC h cy parent child y (rd nC y).right
  other : ∀ j, j ∉ (plug cy YR).inorder → j ≠ h → j ≠ y → rd nC j = rd n0 j
  fields : ∀ j, (rd nC j).key = (rd n0 j).key ∧ (rd nC j).weight = (rd n0 j).weight ∧
    (rd nC j).meta_ = (rd n0 j).meta_
  header : (rd nC h).left = (rd n0 h).left ∧ (rd nC h).right = (rd n0 h).right ∧
    (rd nC h).count = (rd n0 h).count
  counted : TreeRefinement.Counted n0 (plug cy (.node .nil y YR)) →
    TreeRefinement.Counted nC (plug cy YR)

/-- From the detached state, the six stores give the relinked subtree
`node ZL y (plug cy YR)` in the place of `z`. -/
theorem midB_finish {n0 nC : Array TreeNode} {h z zp y parent child : UInt32} {c cy : List Frame}
    {ZL YR : T} {g : TreeNode → TreeNode} (hh : h.toNat < n0.size)
    (hs : Shape n0 h (.node ZL z (plug cy (.node .nil y YR))) zp z)
    (hp : Path n0 h c zp z h (rd n0 h).left)
    (hnd : (plug c (.node ZL z (plug cy (.node .nil y YR)))).inorder.Nodup)
    (hZL : ZL ≠ .nil) (hbc : before cy = [])
    (hd : Detached n0 nC h y cy YR parent child)
    (hg : g = (fun n => { n with left := y }) ∨ g = (fun n => { n with right := y }))
    (hgl : (c = [] ∨ ∃ j r c', c = .L j r :: c') → g = (fun n => { n with left := y }))
    (hgr : (∃ l j c', c = .R l j :: c') → g = (fun n => { n with right := y })) :
    ∀ n1, n1 = six nC zp y (rd n0 z).left z g →
      n1.size = n0.size ∧ Shape n1 h (.node ZL y (plug cy YR)) zp y ∧
      Path n1 h c zp y h (rd n1 h).left ∧
      (∀ j, (rd n1 j).key = (rd n0 j).key ∧ (rd n1 j).weight = (rd n0 j).weight) ∧
      (∀ j, j ≠ y → (rd n1 j).meta_ = (rd n0 j).meta_) ∧ (rd n1 y).meta_ = (rd n0 z).meta_ ∧
      (∀ j, j ∉ (plug c (.node ZL z (plug cy (.node .nil y YR)))).inorder → j ≠ h →
        rd n1 j = rd n0 j) ∧
      rd n1 z = rd n0 z ∧ (rd n1 h).right = (rd n0 h).right ∧
      (rd n1 h).count = (rd n0 h).count ∧
      (∀ j ∈ before c ++ after c, (rd n1 j).count = (rd n0 j).count) ∧
      (TreeRefinement.Counted n0 (.node ZL z (plug cy (.node .nil y YR))) →
        TreeRefinement.Counted n1 (.node ZL y (plug cy YR))) ∧
      Shape n1 h YR parent child ∧
      Path n1 h (cy ++ .R ZL y :: c) parent child h (rd n1 h).left := by
  intro n1 hn1
  have hZRio : (plug cy (.node .nil y YR)).inorder = y :: (plug cy YR).inorder := by
    rw [inorder_plug, inorder_plug, hbc]; simp [T.inorder]
  have hYRsub : ∀ j ∈ YR.inorder, j ∈ (plug cy YR).inorder := by
    intro j hj; rw [inorder_plug]; simp [hj]
  have hcysub : ∀ j ∈ before cy ++ after cy, j ∈ (plug cy YR).inorder := by
    intro j hj
    rw [inorder_plug]
    rw [List.mem_append] at hj ⊢
    rcases hj with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_append_right _ e)
  obtain ⟨_, hzh, hzsz, hzp, hl, hr⟩ := hs
  have hym := shape_mem hr y (by rw [hZRio]; simp)
  have hio := inorder_plug c (.node ZL z (plug cy (.node .nil y YR)))
  rw [hio] at hnd
  simp only [T.inorder] at hnd hio
  rw [hZRio] at hnd hio
  obtain ⟨hnd', hz', hC, hB, hAD, hzy⟩ := split_facts hnd
  have hzC : rd nC z = rd n0 z := hd.other z (fun hm => (hC z hm).2.1 rfl) hzh hzy
  have hzpm := path_parent hp
  have hpC : Path nC h c zp z h (rd nC h).left := by
    rw [hd.header.1]
    exact path_congr hd.size (fun j hj => hd.other j (hAD j hj).2.2 (path_mem hp j hj).1 (hAD j hj).1)
      hp
  have hlC : Shape nC h ZL z (rd nC z).left := by
    rw [hzC]
    exact shape_congr hd.size (fun j hj => hd.other j (hB j hj).2.2.1 (shape_mem hl j hj).1
      (hB j hj).1) hl
  have hrC : Shape nC h (plug cy YR) y (rd nC y).right :=
    (shape_plug cy YR _ _).mpr ⟨parent, child, hd.hole, hd.path⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ :=
    six_spec (by rw [hd.size]; exact hh) hpC hlC hZL hrC hym.1 (by rw [hd.size]; exact hym.2) hnd' hz'
      hzh hg hgl hgr n1 (by rw [hzC]; exact hn1)
  rw [hzC] at s6 s7 s9
  have hzlZ : (rd n0 z).left ∈ ZL.inorder := by
    cases ZL with
    | nil => exact absurd rfl hZL
    | node a b d =>
      obtain ⟨e, _⟩ := hl
      rw [e]; simp [T.inorder]
  have hw : ∀ j, (rd n1 j).weight = (rd n0 j).weight :=
    fun j => (s4 j).2.trans (hd.fields j).2.1
  have hcntR : ∀ j ∈ (plug cy YR).inorder, rd n1 j = rd nC j := by
    intro j hj
    refine s9 j ?_ (hC j hj).1 (fun e => (hC j hj).2.2.1 (e ▸ hzlZ))
    rcases hzpm with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
    · rw [e]; exact (shape_mem hrC j hj).1
    · exact fun e2 => (hC j hj).2.2.2 (e2 ▸ e)
  refine ⟨s1.trans hd.size, s2, s3, fun j => ⟨(s4 j).1.trans (hd.fields j).1, hw j⟩,
    fun j hjy => (s5 j hjy).1.trans (hd.fields j).2.2, s6, ?_, s11.trans hzC,
    s10.trans hd.header.2.1, (s5 h (fun e => hym.1 e.symm)).2.trans hd.header.2.2, ?_, ?_, ?_, ?_⟩
  · intro j hjt hjh
    rw [hio] at hjt
    have hjy : j ≠ y := by grind
    have hjR : j ∉ (plug cy YR).inorder := by grind
    have hjzl : j ≠ (rd n0 z).left := by
      intro e
      rw [e] at hjt
      grind
    have hjzp : j ≠ zp := by
      rcases hzpm with ⟨_, e, _⟩ | ⟨_, _, _, e⟩
      · rw [e]; exact hjh
      · intro e2
        rw [e2] at hjt
        grind
    rw [s9 j hjzp hjy hjzl, hd.other j hjR hjh hjy]
  · intro j hj
    rw [(s5 j (hAD j hj).1).2, hd.other j (hAD j hj).2.2 (path_mem hp j hj).1 (hAD j hj).1]
  · intro hc
    obtain ⟨hcz, hcl, hcr⟩ := hc
    have hcR := hd.counted hcr
    refine ⟨?_, counted_congr hw (fun j hj => ?_) hcl,
      counted_congr (fun j => (s4 j).2) (fun j hj => (s5 j (hC j hj).1).2) hcR⟩
    · have hwR : wsum n0 (plug cy (.node .nil y YR)) =
          (rd n0 y).weight.toNat + wsum n0 (plug cy YR) := by
        rw [wsum_eq_wl, hZRio, wl_cons, ← wsum_eq_wl]
      simp only [wsum] at hcz ⊢
      rw [s7, sub_toNat (by omega), hcz, wsum_congr hw, wsum_congr hw, hw y, hwR]
      omega
    · rw [(s5 j (hB j hj).1).2, hd.other j (hB j hj).2.2.1 (shape_mem hl j hj).1 (hB j hj).1]
  · exact shape_congr s1 (fun j hj => hcntR j (hYRsub j hj)) hd.hole
  · obtain ⟨_, a1, a2, a3, a4, _⟩ := s2
    refine path_append (pm := y) (xm := (rd n1 y).right) ?_ ⟨rfl, a1, a2, rfl, a4, by rw [a3]; exact s3⟩
    rw [s8]
    exact path_congr s1 (fun j hj => hcntR j (hcysub j hj)) hd.path

/-- What the middle of `tree_unlink` gives for a hook `z` with two
children whose successor `y` sits in the context `cy` of left frames
inside `z`'s right subtree: a detached state `nC`, the slot store `g`, and
the evaluation of `midCode` as the six stores on `nC`. -/
def MidB (n0 : Array TreeNode) (h z zp y : UInt32) (c cy : List Frame) (YR : T) (fuel : Nat) :
    Prop :=
  ∃ nC parent child g, Detached n0 nC h y cy YR parent child ∧
    (g = (fun n => { n with left := y }) ∨ g = (fun n => { n with right := y })) ∧
    ((c = [] ∨ ∃ j r c', c = .L j r :: c') → g = (fun n => { n with left := y })) ∧
    ((∃ l j c', c = .R l j :: c') → g = (fun n => { n with right := y })) ∧
    midCode n0 h z fuel =
      some (six nC zp y (rd n0 z).left z g, child, parent, (rd n0 y).meta_)

/-- `tree_unlink` of a hook with two children, from the middle (`MidB`)
to the conclusion. -/
theorem unlink_two_assemble {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hfc : FirstCached ns h t) {pre rest : List UInt32} {z y : UInt32}
    (he : t.inorder = pre ++ z :: rest) {c cy : List Frame} {ZL YR : T}
    (e : t = plug c (.node ZL z (plug cy (.node .nil y YR)))) (hZL : ZL ≠ .nil)
    (hbc : before cy = []) (fuel : Nat) (hfuel : t.height < fuel)
    (hmid : ∀ n0, n0.size = ns.size →
      Shape n0 h (.node ZL z (plug cy (.node .nil y YR))) (rd ns z).parent z →
      Path n0 h c (rd ns z).parent z h (rd n0 h).left → rd n0 z = rd ns z →
      MidB n0 h z (rd ns z).parent y c cy YR fuel) :
    ∃ res ns', tree_unlink ns h z fuel = some (res, ns') ∧
      Removed ns ns' h t (plug c (.node ZL y (plug cy YR))) z pre rest ∧
      res.meta_ = (rd ns y).meta_ ∧
      (∀ j, j ≠ y → (rd ns' j).meta_ = (rd ns j).meta_) ∧
      (rd ns' y).meta_ = (rd ns z).meta_ ∧
      Shape ns' h YR res.parent res.child ∧
      Path ns' h (cy ++ .R ZL y :: c) res.parent res.child h (rd ns' h).left := by
  have hZRio : (plug cy (.node .nil y YR)).inorder = y :: (plug cy YR).inorder := by
    rw [inorder_plug, inorder_plug, hbc]; simp [T.inorder]
  have hsh := ht.shape
  rw [e] at hsh
  obtain ⟨p, x, hs, hp⟩ := (shape_plug c _ _ _).mp hsh
  have hs' := hs
  obtain ⟨rfl, hzh, hzsz, rfl, hl, hr⟩ := hs'
  obtain ⟨zp, hzpe⟩ : ∃ zp, (rd ns x).parent = zp := ⟨_, rfl⟩
  rw [hzpe] at hs hp hmid
  have hndt := ht.nodup
  have e2 : t.inorder = (before c ++ ZL.inorder) ++
      x :: ((plug cy (.node .nil y YR)).inorder ++ after c) := by
    rw [e, inorder_plug]; simp [T.inorder]
  have hndt' := hndt
  rw [he] at hndt'
  obtain ⟨hpre, hrest⟩ := nodup_split_unique hndt' (he.symm.trans e2)
  have hnd := hndt
  rw [e] at hnd
  have hndl := hnd
  rw [inorder_plug] at hndl
  obtain ⟨hcn, hsubn, hdis⟩ := sub_disjoint hndl
  have hzc : x ∉ before c ++ after c := hdis x (by simp [T.inorder])
  have hhsz := ht.header
  have hsz := ht.size
  have hmem : ∀ j ∈ t.inorder, j ≠ h := fun j hj => (shape_mem ht.shape j hj).1
  have hzt : x ∈ t.inorder := by rw [he]; simp
  have hyt : y ∈ t.inorder := by rw [e2, hZRio]; simp
  have hyh : y ≠ h := hmem y hyt
  have hctx : ∀ j ∈ before c ++ after c, j ∈ t.inorder := by
    intro j hj
    rw [e, inorder_plug]
    rw [List.mem_append] at hj ⊢
    rcases hj with e3 | e3
    · exact Or.inl e3
    · exact Or.inr (List.mem_append_right _ e3)
  -- The cached first element.
  obtain ⟨n0, hfirst, hsz0, hrd0, hrd0h⟩ := first_spec ht hfc he fuel hfuel
  have hs0 : Shape n0 h (.node ZL x (plug cy (.node .nil y YR))) zp x :=
    shape_congr hsz0 (fun j hj => hrd0 j (hmem j (by rw [e, inorder_plug]; simp [hj]))) hs
  have hleft0 : (rd n0 h).left = (rd ns h).left := by rw [hrd0h]
  have hp0 : Path n0 h c zp x h (rd n0 h).left := by
    rw [hleft0]
    exact path_congr hsz0 (fun j hj => hrd0 j (path_mem hp j hj).1) hp
  have hz0 : rd n0 x = rd ns x := hrd0 x hzh
  -- The relink.
  obtain ⟨nC, parent, child, g, hd, hg, hgl, hgr, hev⟩ := hmid n0 hsz0 hs0 hp0 hz0
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ :=
    midB_finish (by omega) hs0 hp0 hnd hZL hbc hd hg hgl hgr _ rfl
  obtain ⟨n1, hn1⟩ : ∃ n1, n1 = six nC zp y (rd n0 x).left x g := ⟨_, rfl⟩
  rw [← hn1] at m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 hev
  have hnew : (plug c (.node ZL y (plug cy YR))).inorder = pre ++ rest := by
    rw [inorder_plug, hpre, hrest, hZRio]; simp [T.inorder]
  have hnewt : ∀ j ∈ (plug c (.node ZL y (plug cy YR))).inorder, j ∈ t.inorder ∧ j ≠ x := by
    intro j hj
    rw [hnew] at hj
    rw [he]
    constructor
    · rw [List.mem_append] at hj ⊢
      rcases hj with e3 | e3
      · exact Or.inl e3
      · exact Or.inr (List.mem_cons_of_mem _ e3)
    · grind
  have hnd' : (plug c (.node ZL y (plug cy YR))).inorder.Nodup := by
    rw [hnew]; exact hndt'.sublist (by simp)
  have hzn : x ∉ (plug c (.node ZL y (plug cy YR))).inorder := fun hm => (hnewt x hm).2 rfl
  have hlen : c.length < fuel := by
    have := height_plug c (.node ZL x (plug cy (.node .nil y YR)))
    rw [← e] at this
    simp only [T.height] at this
    omega
  -- The tail.
  obtain ⟨ns', htail, hsz', hot, hhd, hzd, htree, hcnt⟩ :=
    tail_spec (by omega) (by omega) m2 m3 hnd' hzn hzh (by omega) child parent (rd n0 y).meta_ fuel
      hlen
  rw [hrd0 y hyh] at htail hev
  have hfld : ∀ j, j ≠ h → (rd ns' j).key = (rd ns j).key ∧
      (rd ns' j).weight = (rd ns j).weight ∧ (rd ns' j).meta_ = (rd n1 j).meta_ := by
    intro j hjh
    obtain ⟨k1, k2⟩ := m4 j
    rw [hrd0 j hjh] at k1 k2
    by_cases hjz : j = x
    · rw [hjz, hzd]
      rw [hjz] at k1 k2
      exact ⟨k1, k2, rfl⟩
    · rw [hot j hjz hjh]
      split
      · exact ⟨k1, k2, rfl⟩
      · exact ⟨k1, k2, rfl⟩
  obtain ⟨g1, g2⟩ := m4 h
  rw [hrd0h] at g1 g2 m9 m10
  have hw' : ∀ j, (rd ns' j).weight = (rd ns j).weight := by
    intro j
    by_cases hjh : j = h
    · rw [hjh, hhd]; exact g2
    · exact (hfld j hjh).2.1
  have hsp : ∀ j ∈ spine c, j ∈ t.inorder := fun j hj => hctx j (spine_sub c j hj)
  have hmh : (rd n1 h).meta_ = (rd ns h).meta_ := by
    rw [m5 h (fun e3 => hyh e3.symm), hrd0h]
  refine ⟨⟨child, parent, (rd ns y).meta_⟩, ns', ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [unlink_eq, hfirst]
    simp only [bind, Option.bind, hev, getD_rd, hz0, hzpe]
    exact htail
  · refine ⟨htree, he, hnew, hsz'.trans (m1.trans hsz0), fun j hjh => (hfld j hjh).1, hw', ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhd]; exact congrArg (· - 1) g1
    · rw [hhd]; exact m10
    · rw [hhd]; exact hmh
    · intro j hjt hjh
      have hjz : j ≠ x := fun e3 => hjt (e3 ▸ hzt)
      have hjs : j ∉ spine c := fun hm => hjt (hsp j hm)
      rw [hot j hjz hjh, if_neg hjs, m7 j (by rw [← e]; exact hjt) hjh, hrd0 j hjh]
    · rw [hzd, m8, hz0]
      exact ⟨rfl, rfl⟩
    · unfold FirstCached
      rw [hnew, hhd]
      show (rd n1 h).right = _
      rw [m9]
    · intro hso
      unfold Sorted at hso ⊢
      rw [hnew]
      rw [he] at hso
      exact pairwise_key_congr (fun j hj => (hfld j (hmem j (by
        rw [he]
        rw [List.mem_append] at hj ⊢
        rcases hj with e3 | e3
        · exact Or.inl e3
        · exact Or.inr (List.mem_cons_of_mem _ e3)))).1) (hso.sublist (by simp))
    · intro hc
      have hwt := counted_lt hc
      rw [e] at hc
      obtain ⟨hcZ, hcc⟩ := (counted_plug c _).mp hc
      have hw0 : ∀ j, (rd n0 j).weight = (rd ns j).weight := by
        intro j
        by_cases hjh : j = h
        · rw [hjh, hrd0h]
        · rw [hrd0 j hjh]
      have hw1 : ∀ j, (rd n1 j).weight = (rd ns j).weight := fun j => (m4 j).2.trans (hw0 j)
      have hcZ0 : TreeRefinement.Counted n0 (.node ZL x (plug cy (.node .nil y YR))) :=
        counted_congr hw0 (fun j hj => by
          rw [hrd0 j (hmem j (by rw [e, inorder_plug]; simp [hj]))]) hcZ
      have hwl : ∀ l, wl n1 l = wl ns l := fun l => by simp [wl, hw1]
      have hwS : wsum ns (.node ZL x (plug cy (.node .nil y YR))) =
          wsum ns (.node ZL y (plug cy YR)) + (rd ns x).weight.toNat := by
        rw [wsum_eq_wl, wsum_eq_wl]
        simp only [T.inorder, hZRio, wl_append, wl_cons]
        omega
      refine hcnt (m12 hcZ0) ?_ ?_
      · rw [wsum_congr hw1, hw1 x, ← hwS]
        exact countedCtx_congr hw1 (fun j hj => by
          rw [m11 j hj, hrd0 j (path_mem hp j hj).1]) hcc
      · rw [wsum_congr hw1, hwl, hwl]
        rw [wsum_eq_wl, e, inorder_plug, wl_append, wl_append, ← wsum_eq_wl, hwS] at hwt
        omega
  · intro j hjy
    by_cases hjh : j = h
    · rw [hjh, hhd]; exact hmh
    · rw [(hfld j hjh).2.2, m5 j hjy, hrd0 j hjh]
  · rw [(hfld y hyh).2.2, m6, hz0]
  · refine shape_links hsz' (fun j hj => ?_) m13
    have hjn : j ∈ (plug c (.node ZL y (plug cy YR))).inorder := by
      rw [inorder_plug]
      simp only [T.inorder, inorder_plug cy YR, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hj)))))
    rw [SameLinks, hot j (hnewt j hjn).2 (hmem j (hnewt j hjn).1)]
    split <;> exact ⟨rfl, rfl, rfl⟩
  · have hl' : (rd ns' h).left = (rd n1 h).left := by rw [hhd]
    rw [hl']
    refine path_links hsz' (fun j hj => ?_) m14
    have hjn : j ∈ (plug c (.node ZL y (plug cy YR))).inorder := by
      have e3 : plug c (.node ZL y (plug cy YR)) = plug (cy ++ .R ZL y :: c) YR := by
        rw [plug_append]; rfl
      rw [e3, inorder_plug]
      rw [List.mem_append] at hj ⊢
      rcases hj with e4 | e4
      · exact Or.inl e4
      · exact Or.inr (List.mem_append_right _ e4)
    rw [SameLinks, hot j (hnewt j hjn).2 (hmem j (hnewt j hjn).1)]
    split <;> exact ⟨rfl, rfl, rfl⟩

/-- Which child link of `z`'s parent the code stores to: the left one
when `z` is the root or a left child, the right one otherwise. -/
theorem slot_choice {n0 : Array TreeNode} {h z zp : UInt32} {c : List Frame}
    (hp : Path n0 h c zp z h (rd n0 h).left) (hzh : z ≠ h) (hzc : z ∉ before c ++ after c) :
    ∃ b : Bool, ((rd n0 zp).left == z) = b ∧
      ((c = [] ∨ ∃ j r c', c = .L j r :: c') → b = true) ∧
      ((∃ l j c', c = .R l j :: c') → b = false) := by
  cases c with
  | nil =>
    obtain ⟨e1, e2⟩ := hp
    refine ⟨true, by rw [e1, ← e2]; simp, fun _ => rfl, ?_⟩
    rintro ⟨_, _, _, e⟩
    cases e
  | cons f c' =>
    cases f with
    | L j r =>
      obtain ⟨e1, _, _, e2, _, _⟩ := hp
      refine ⟨true, by rw [e1, e2]; simp, fun _ => rfl, ?_⟩
      rintro ⟨_, _, _, e⟩
      cases e
    | R l j =>
      obtain ⟨e1, _, _, e2, hlj, _⟩ := hp
      have hne : (rd n0 j).left ≠ z := by
        rcases shape_root_mem hlj with e | e
        · rw [e]; exact fun e3 => hzh e3.symm
        · intro e3
          rw [e3] at e
          exact hzc (by simp [before, e])
      refine ⟨false, by rw [e1]; simpa using hne, ?_, fun _ => rfl⟩
      rintro (e | ⟨_, _, _, e⟩)
      · cases e
      · cases e

/-- The slot store as a function of the code's test. -/
def slotFn (b : Bool) (y : UInt32) : TreeNode → TreeNode :=
  if b then (fun n => { n with left := y }) else (fun n => { n with right := y })

/-- The middle for a hook with two children whose right child has no left
child: the successor is the right child itself. -/
theorem midB1 {n0 : Array TreeNode} {h z zp y : UInt32} {c : List Frame} {ZL YR : T}
    (hs : Shape n0 h (.node ZL z (plug [] (.node .nil y YR))) zp z)
    (hp : Path n0 h c zp z h (rd n0 h).left)
    (hnd : (plug c (.node ZL z (plug [] (.node .nil y YR)))).inorder.Nodup) (hZL : ZL ≠ .nil)
    (fuel : Nat) (hfuel : 0 < fuel) : MidB n0 h z zp y c [] YR fuel := by
  obtain ⟨_, hzh, hzsz, hzp, hl, hr⟩ := hs
  obtain ⟨hzr, hyh, hysz, hyp, hyl, hyr⟩ := hr
  have hyl' : (rd n0 y).left = h := hyl
  rw [inorder_plug] at hnd
  obtain ⟨_, _, hdis⟩ := sub_disjoint hnd
  have hzc : z ∉ before c ++ after c := hdis z (by simp [T.inorder])
  have hzlh : (rd n0 z).left ≠ h := by
    cases ZL with
    | nil => exact absurd rfl hZL
    | node a b d =>
      obtain ⟨e3, e4, _⟩ := hl
      rw [e3]; exact e4
  obtain ⟨b, hb, hbl, hbr⟩ := slot_choice hp hzh hzc
  have hcond : ((rd n0 z).left == h || y == h) = false := by simp [hzlh, hyh]
  have hdesc : tree_unlink.loop1 n0 h y (rd n0 y).left fuel = some (y, h) := by
    have := desc_loop n0 h .nil y (rd n0 y).left y fuel hyl (by simp only [T.height]; exact hfuel)
    simpa [T.inorder] using this
  have hypz : ((rd n0 y).parent == z) = true := by simp [hyp]
  refine ⟨n0, y, (rd n0 y).right, slotFn b y,
    ⟨rfl, hyr, ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      fun hc => hc.2.2⟩, ?_, ?_, ?_, ?_⟩
  · cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro hc
    rw [hbl hc]; rfl
  · intro hc
    rw [hbr hc]; rfl
  · unfold midCode
    simp only [getD_rd, hzp, hzr, hcond, hdesc, hypz, hb, bind, Option.bind, pure,
      Bool.false_eq_true, ↓reduceIte]
    cases b <;> rfl

theorem sub_as_add (a b : UInt32) : a - b = a + (0 - b) := by
  rw [UInt32.zero_sub, UInt32.sub_eq_add_neg]

theorem top_mem_spine {ns : Array TreeNode} {h p0 x0 : UInt32} : ∀ (c : List Frame) (p x : UInt32),
    c ≠ [] → Path ns h c p x p0 x0 → x0 ∈ spine c := by
  intro c
  induction c with
  | nil => intro p x hne; exact absurd rfl hne
  | cons g c ih =>
    intro p x _ hpp
    obtain ⟨hg, _, _, hpp'⟩ := path_cons hpp
    cases c with
    | nil =>
      obtain ⟨_, e⟩ := hpp'
      simp [spine, ← hg, e]
    | cons g2 c3 =>
      have := ih _ _ (by simp) hpp'
      simp only [spine, List.map_cons, List.mem_cons] at this ⊢
      exact Or.inr this

/-- The four stores that detach the successor `y` from its old position
(below `yp`, with right child `child`) and put `z`'s right child `zr`
below it. -/
def four (n : Array TreeNode) (yp child y zr : UInt32) : Array TreeNode :=
  upd (upd (upd (upd n yp (fun a => { a with left := child })) child
    (fun a => { a with parent := yp })) y (fun a => { a with right := zr })) zr
    (fun a => { a with parent := y })

/-- The successor `y`, deeper than `z`'s right child, is detached: its
right subtree `YR` takes its place, `z`'s right child becomes its right
child, and the counts between lose its weight. -/
theorem detach_spec {n0 : Array TreeNode} {h z y yp child zr : UInt32} {cy : List Frame} {YR : T}
    (hh : h.toNat < n0.size) (hcy : cy ≠ []) (hall : ∀ f ∈ cy, ∃ j r, f = Frame.L j r)
    (hyh : y ≠ h) (hysz : y.toNat < n0.size) (hyr : Shape n0 h YR y child)
    (hpy : Path n0 h cy yp y z zr)
    (hnd : (before cy ++ ((T.node .nil y YR).inorder ++ after cy)).Nodup)
    (fuel : Nat) (hf : cy.length < fuel) :
    ∃ nC, tree_unlink.loop2 (four n0 yp child y zr) y (rd (four n0 yp child y zr) y).weight yp fuel
        = some (nC, y) ∧
      Detached n0 nC h y cy YR yp child := by
  obtain ⟨hcn, hyYn, hdis⟩ := sub_disjoint hnd
  simp only [T.inorder, List.nil_append] at hyYn hdis
  have hyc : y ∉ before cy ++ after cy := hdis y (by simp)
  have hYc : ∀ j ∈ YR.inorder, j ∉ before cy ++ after cy := fun j hj => hdis j (by simp [hj])
  have hyY : y ∉ YR.inorder := by grind
  have hypm : yp ∈ spine cy := by
    cases cy with
    | nil => exact absurd rfl hcy
    | cons f c' => simp [spine, (path_cons hpy).1]
  have hzrm : zr ∈ spine cy := top_mem_spine cy yp y hcy hpy
  have hypc := spine_sub cy yp hypm
  have hzrc := spine_sub cy zr hzrm
  have hcm := shape_root_mem hyr
  have hchsz : child.toNat < n0.size := by
    rcases hcm with e | e
    · rw [e]; exact hh
    · exact (shape_mem hyr child e).2
  have hypsz := (path_mem hpy yp hypc).2
  have hzrsz := (path_mem hpy zr hzrc).2
  have hcc : ∀ j ∈ before cy ++ after cy, j ≠ child := by
    intro j hj
    rcases hcm with e | e
    · rw [e]; exact (path_mem hpy j hj).1
    · exact fun e2 => hYc child e (e2 ▸ hj)
  have d1 : child ≠ yp := fun e => hcc yp hypc e.symm
  have d2 : child ≠ zr := fun e => hcc zr hzrc e.symm
  have d3 : y ≠ yp := fun e => hyc (e ▸ hypc)
  have d4 : y ≠ zr := fun e => hyc (e ▸ hzrc)
  have d5 : y ≠ child := by
    rcases hcm with e | e
    · rw [e]; exact hyh
    · exact fun e2 => hyY (e2 ▸ e)
  obtain ⟨nB, hnB⟩ : ∃ nB, nB = four n0 yp child y zr := ⟨_, rfl⟩
  have hszB : nB.size = n0.size := by rw [hnB]; simp only [four, size_upd]
  have hrdB : ∀ j, rd nB j =
      if j = zr then
        (if zr = yp then { rd n0 yp with left := child, parent := y }
          else { rd n0 zr with parent := y })
      else if j = y then { rd n0 y with right := zr }
      else if j = child then { rd n0 child with parent := yp }
      else if j = yp then { rd n0 yp with left := child } else rd n0 j := by
    intro j
    rw [hnB]
    simp only [four, rd_upd, size_upd, hypsz, hchsz, hysz, hzrsz]
    by_cases e1 : j = zr
    · subst e1
      by_cases e5 : j = yp
      · subst e5
        simp [d1.symm, d3.symm]
      · simp [d2.symm, d4.symm, e5]
    by_cases e2 : j = y
    · subst e2
      simp [e1, d5, d3]
    by_cases e3 : j = child
    · subst e3
      simp [e1, e2, d1]
    by_cases e4 : j = yp
    · subst e4
      simp [e1, e2, e3]
    simp [e1, e2, e3, e4]
  have hBother : ∀ j, j ≠ yp → j ≠ child → j ≠ y → j ≠ zr → rd nB j = rd n0 j := by
    intro j e4 e3 e2 e1
    rw [hrdB, if_neg e1, if_neg e2, if_neg e3, if_neg e4]
  have hBf : ∀ j, (rd nB j).key = (rd n0 j).key ∧ (rd nB j).weight = (rd n0 j).weight ∧
      (rd nB j).meta_ = (rd n0 j).meta_ ∧ (rd nB j).count = (rd n0 j).count := by
    intro j
    rw [hrdB]
    by_cases e1 : j = zr
    · rw [if_pos e1, e1]
      by_cases e5 : zr = yp
      · rw [if_pos e5, e5]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [if_neg e5]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [if_neg e1]
    by_cases e2 : j = y
    · rw [if_pos e2, e2]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [if_neg e2]
    by_cases e3 : j = child
    · rw [if_pos e3, e3]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [if_neg e3]
    by_cases e4 : j = yp
    · rw [if_pos e4, e4]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [if_neg e4]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hBsp : ∀ j ∈ spine cy, (rd nB j).right = (rd n0 j).right ∧
      (rd nB j).left = (if j = yp then child else (rd n0 j).left) ∧
      (rd nB j).parent = (if j = zr then y else (rd n0 j).parent) := by
    intro j hj
    have hjc := spine_sub cy j hj
    have e2 : j ≠ y := fun e => hyc (e ▸ hjc)
    have e3 : j ≠ child := hcc j hjc
    rw [hrdB]
    by_cases e1 : j = zr
    · rw [if_pos e1, if_pos e1, e1]
      by_cases e5 : zr = yp
      · rw [if_pos e5, if_pos e5, e5]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg e5, if_neg e5]; exact ⟨rfl, rfl, rfl⟩
    rw [if_neg e1, if_neg e2, if_neg e3, if_neg e1]
    by_cases e4 : j = yp
    · rw [if_pos e4, if_pos e4, e4]; exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg e4, if_neg e4]; exact ⟨rfl, rfl, rfl⟩
  have hpB : Path nB h cy yp child y zr :=
    pathL_retop hszB hcy hall hcn (fun j hj hjs => hBother j (fun e => hjs (e ▸ hypm)) (hcc j hj)
      (fun e => hyc (e ▸ hj)) (fun e => hjs (e ▸ hzrm))) hBsp hpy
  have hys : y ∉ spine cy := fun hm => hyc (spine_sub cy y hm)
  obtain ⟨nC, hloop, hszC, hrdC⟩ :=
    drop_loop h y (rd nB y).weight cy nB yp child zr fuel hpB hys hcn hf
  have hCns : ∀ j, j ∉ spine cy → rd nC j = rd nB j := fun j hj => by rw [hrdC, if_neg hj]
  have hCf : ∀ j, (rd nC j).key = (rd nB j).key ∧ (rd nC j).weight = (rd nB j).weight ∧
      (rd nC j).meta_ = (rd nB j).meta_ := by
    intro j
    rw [hrdC]
    split <;> exact ⟨rfl, rfl, rfl⟩
  have hCl : ∀ j, SameLinks nB nC j := by
    intro j
    rw [SameLinks, hrdC]
    split <;> exact ⟨rfl, rfl, rfl⟩
  have hYs : ∀ j ∈ YR.inorder, j ∉ spine cy := fun j hj hm => hYc j hj (spine_sub cy j hm)
  have hchs : child ∉ spine cy := fun hm => hcc child (spine_sub cy child hm) rfl
  have hhs : h ∉ spine cy := fun hm => (path_mem hpy h (spine_sub cy h hm)).1 rfl
  have hRio := inorder_plug cy YR
  refine ⟨nC, by rw [← hnB]; exact hloop, hszC.trans hszB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine shape_reparent (hszC.trans hszB) (hyYn.sublist (by simp)) (fun j hj hjc => ?_)
      (fun hne => ?_) hyr
    · have a1 : j ≠ yp := fun e => hYc j hj (by rw [e]; exact hypc)
      have a2 : j ≠ y := fun e => hyY (by rw [← e]; exact hj)
      have a3 : j ≠ zr := fun e => hYc j hj (by rw [e]; exact hzrc)
      rw [hCns j (hYs j hj), hBother j a1 hjc a2 a3]
    · rw [hCns child hchs, hrdB, if_neg d2, if_neg d5.symm, if_pos rfl]
      exact ⟨rfl, rfl, rfl⟩
  · have e : (rd nC y).right = zr := by
      rw [hCns y hys, hrdB, if_neg d4, if_pos rfl]
    rw [e]
    exact path_links hszC (fun j _ => hCl j) hpB
  · intro j hjR hjh hjy
    rw [hRio] at hjR
    have hjs : j ∉ spine cy := fun hm => hjR (by
      have := spine_sub cy j hm
      rw [List.mem_append] at this ⊢
      rcases this with e | e
      · exact Or.inl e
      · exact Or.inr (List.mem_append_right _ e))
    have hjch : j ≠ child := by
      rcases hcm with e | e
      · rw [e]; exact hjh
      · exact fun e2 => hjR (by rw [e2]; simp [e])
    rw [hCns j hjs, hBother j (fun e => hjs (e ▸ hypm)) hjch hjy (fun e => hjs (e ▸ hzrm))]
  · intro j
    exact ⟨(hCf j).1.trans (hBf j).1, (hCf j).2.1.trans (hBf j).2.1,
      (hCf j).2.2.trans (hBf j).2.2.1⟩
  · have b1 : h ≠ zr := fun e => hhs (by rw [e]; exact hzrm)
    have b2 : h ≠ yp := fun e => hhs (by rw [e]; exact hypm)
    rw [hCns h hhs, hrdB, if_neg b1, if_neg (fun e => hyh e.symm)]
    by_cases e3 : h = child
    · rw [if_pos e3, ← e3]; exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg e3, if_neg b2]; exact ⟨rfl, rfl, rfl⟩
  · intro hc
    have hwt := counted_lt hc
    obtain ⟨hcy0, hcc0⟩ := (counted_plug cy _).mp hc
    have hw : ∀ j, (rd nC j).weight = (rd n0 j).weight :=
      fun j => (hCf j).2.1.trans (hBf j).2.1
    rw [counted_plug]
    refine ⟨counted_congr hw (fun j hj => ?_) hcy0.2.2, ?_⟩
    · rw [hCns j (hYs j hj), (hBf j).2.2.2]
    · rw [wsum_congr hw]
      have hyw : (rd nB y).weight = (rd n0 y).weight := (hBf y).2.1
      simp only [wsum] at hcc0
      have hsh := shift_sub 0 (rd n0 y).weight (0 + (rd n0 y).weight.toNat + wsum n0 YR) (by omega)
      have e : 0 + (rd n0 y).weight.toNat + wsum n0 YR - (rd n0 y).weight.toNat +
          (0 : UInt32).toNat = wsum n0 YR := by
        have : (0 : UInt32).toNat = 0 := rfl
        omega
      rw [e] at hsh
      refine countedCtx_shift cy _ _ hcn (fun j _ => hw j) (fun j hj => ?_) (fun j hj hjs => ?_) hsh
        ?_ hcc0
      · rw [hrdC, if_pos hj, ← hyw, ← (hBf j).2.2.2]
        exact sub_as_add _ _
      · rw [hCns j hjs, (hBf j).2.2.2]
      · rw [wsum_eq_wl, inorder_plug, wl_append, wl_append, ← wsum_eq_wl] at hwt
        simp only [wsum] at hwt
        omega

/-- The middle for a hook with two children whose successor is deeper
than its right child. Fuel: more than the height of the right subtree. -/
theorem midB2 {n0 : Array TreeNode} {h z zp y : UInt32} {c cy : List Frame} {ZL YR : T}
    (hh : h.toNat < n0.size)
    (hs : Shape n0 h (.node ZL z (plug cy (.node .nil y YR))) zp z)
    (hp : Path n0 h c zp z h (rd n0 h).left)
    (hnd : (plug c (.node ZL z (plug cy (.node .nil y YR)))).inorder.Nodup) (hZL : ZL ≠ .nil)
    (hcy : cy ≠ []) (hall : ∀ f ∈ cy, ∃ j r, f = Frame.L j r) (hbc : before cy = [])
    (fuel : Nat) (hfuel : (plug cy (.node .nil y YR)).height < fuel) :
    MidB n0 h z zp y c cy YR fuel := by
  have hZRio : (plug cy (.node .nil y YR)).inorder = y :: (plug cy YR).inorder := by
    rw [inorder_plug, inorder_plug, hbc]; simp [T.inorder]
  obtain ⟨_, hzh, hzsz, hzp, hl, hr⟩ := hs
  obtain ⟨zr, hzr⟩ : ∃ zr, (rd n0 z).right = zr := ⟨_, rfl⟩
  rw [hzr] at hr
  obtain ⟨yp, y', hsy, hpy⟩ := (shape_plug cy _ _ _).mp hr
  obtain ⟨e, hyh, hysz, hyp, _, hyr⟩ := hsy
  rw [e] at hpy
  rw [inorder_plug] at hnd
  obtain ⟨_, hsubn, hdis⟩ := sub_disjoint hnd
  simp only [T.inorder] at hsubn hdis
  have hzc : z ∉ before c ++ after c := hdis z (by simp)
  have hndR : (before cy ++ ((T.node .nil y YR).inorder ++ after cy)).Nodup := by
    rw [← inorder_plug]
    exact hsubn.sublist (by simp)
  have hzR : z ∉ (plug cy (.node .nil y YR)).inorder := by grind
  have hf : cy.length < fuel := by
    have := height_plug cy (.node .nil y YR)
    simp only [T.height] at this
    omega
  obtain ⟨nC, hloop2, hd⟩ := detach_spec hh hcy hall hyh hysz hyr hpy hndR fuel hf
  have hypm : yp ∈ spine cy := by
    cases cy with
    | nil => exact absurd rfl hcy
    | cons f c' => simp [spine, (path_cons hpy).1]
  have hctxR : ∀ j ∈ before cy ++ after cy, j ∈ (plug cy (.node .nil y YR)).inorder := by
    intro j hj
    rw [inorder_plug]
    rw [List.mem_append] at hj ⊢
    rcases hj with e3 | e3
    · exact Or.inl e3
    · exact Or.inr (List.mem_append_right _ e3)
  have hypz : (yp == z) = false := by
    have : yp ≠ z := fun e3 => hzR (e3 ▸ hctxR yp (spine_sub cy yp hypm))
    simpa using this
  have hzlh : (rd n0 z).left ≠ h := by
    cases ZL with
    | nil => exact absurd rfl hZL
    | node a b d =>
      obtain ⟨e3, e4, _⟩ := hl
      rw [e3]; exact e4
  obtain ⟨a, b, d, hZR⟩ : ∃ a b d, plug cy (.node .nil y YR) = T.node a b d := by
    cases hq : plug cy (.node .nil y YR) with
    | nil => rw [hq] at hZRio; simp [T.inorder] at hZRio
    | node a b d => exact ⟨a, b, d, rfl⟩
  rw [hZR] at hr hfuel hZRio
  obtain ⟨hzrb, hbh, _, _, hla, _⟩ := hr
  have hcond : ((rd n0 z).left == h || zr == h) = false := by
    have : zr ≠ h := by rw [hzrb]; exact hbh
    simp [hzlh, this]
  have hdesc : tree_unlink.loop1 n0 h zr (rd n0 zr).left fuel = some (y, h) := by
    simp only [T.height] at hfuel
    have := desc_loop n0 h a b (rd n0 b).left b fuel hla (by omega)
    rw [hzrb, this]
    have e3 : a.inorder.head?.getD b = y := by
      have := congrArg (fun l => l.head?.getD b) hZRio
      simp only [T.inorder, head?_append_cons] at this
      simpa using this
    rw [e3]
  have hmemR : ∀ j ∈ (plug cy YR).inorder, j ∈ (plug cy (.node .nil y YR)).inorder := by
    intro j hj
    rw [hZR, hZRio]
    exact List.mem_cons_of_mem _ hj
  have hpC : Path nC h c zp z h (rd nC h).left := by
    rw [hd.header.1]
    refine path_congr hd.size (fun j hj => hd.other j ?_ (path_mem hp j hj).1 ?_) hp
    · intro hm
      exact hdis j (by simp [hmemR j hm]) hj
    · intro e3
      refine hdis y ?_ (e3 ▸ hj)
      rw [hZR, hZRio]
      simp
  obtain ⟨bb, hb, hbl, hbr⟩ := slot_choice hpC hzh hzc
  refine ⟨nC, yp, (rd n0 y).right, slotFn bb y, hd, ?_, ?_, ?_, ?_⟩
  · cases bb
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro hc
    rw [hbl hc]; rfl
  · intro hc
    rw [hbr hc]; rfl
  · have hl2 := hloop2
    simp only [four, upd] at hl2
    unfold midCode
    simp only [getD_rd, hzp, hzr, hcond, hdesc, hyp, hypz, hl2, hb, bind, Option.bind, pure,
      Bool.false_eq_true, ↓reduceIte]
    cases bb <;> rfl

/-- The middle of `tree_unlink` for a hook with two children. Fuel: more
than the height of the right subtree. -/
theorem midB_spec {n0 : Array TreeNode} {h z zp y : UInt32} {c cy : List Frame} {ZL YR : T}
    (hh : h.toNat < n0.size)
    (hs : Shape n0 h (.node ZL z (plug cy (.node .nil y YR))) zp z)
    (hp : Path n0 h c zp z h (rd n0 h).left)
    (hnd : (plug c (.node ZL z (plug cy (.node .nil y YR)))).inorder.Nodup) (hZL : ZL ≠ .nil)
    (hall : ∀ f ∈ cy, ∃ j r, f = Frame.L j r) (hbc : before cy = [])
    (fuel : Nat) (hfuel : (plug cy (.node .nil y YR)).height < fuel) :
    MidB n0 h z zp y c cy YR fuel := by
  cases cy with
  | nil => exact midB1 hs hp hnd hZL fuel (by omega)
  | cons f c' => exact midB2 hh hs hp hnd hZL (by simp) hall hbc fuel hfuel

/-- `tree_unlink` of an element `z` with two children: its in-order
successor `y`, the leftmost hook of its right subtree, is relinked into
its place with its color, and the removed position is `y`'s old one. The
result is `Removed`; `y` is the only hook whose color changes; the
returned `meta` is the old color of `y`, and the returned `child` and
`parent` are the root index of `y`'s old right subtree `S` (the header
when it is empty) and the hook above that position, in the context `C`.
Fuel: more than the height. -/
theorem tree_unlink_two_children_spec {ns : Array TreeNode} {h : UInt32} {t : T}
    (ht : Tree ns h t) (hfc : FirstCached ns h t) {pre rest : List UInt32} {z : UInt32}
    (he : t.inorder = pre ++ z :: rest) (hzl : (rd ns z).left ≠ h) (hzr : (rd ns z).right ≠ h)
    (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ res ns' C S y, tree_unlink ns h z fuel = some (res, ns') ∧
      Removed ns ns' h t (plug C S) z pre rest ∧ rest.head? = some y ∧
      res.meta_ = (rd ns y).meta_ ∧ (∀ j, j ≠ y → (rd ns' j).meta_ = (rd ns j).meta_) ∧
      (rd ns' y).meta_ = (rd ns z).meta_ ∧ Shape ns' h S res.parent res.child ∧
      Path ns' h C res.parent res.child h (rd ns' h).left ∧
      ∃ c cy ZL, t = plug c (.node ZL z (plug cy (.node .nil y S))) ∧
        C = cy ++ .R ZL y :: c := by
  obtain ⟨c, ZL, ZR, e, _, hrest, hs, _⟩ := ht.at he
  obtain ⟨_, _, _, _, hl, hr⟩ := hs
  have hZL : ZL ≠ .nil := fun e3 => by
    rw [e3] at hl
    exact hzl hl
  have hZR : ZR ≠ .nil := fun e3 => by
    rw [e3] at hr
    exact hzr hr
  obtain ⟨cy, y, YR, e2, hbc, hall⟩ := min_split ZR hZR
  rw [e2] at e
  have hht := height_plug c (.node ZL z (plug cy (.node .nil y YR)))
  rw [← e] at hht
  simp only [T.height] at hht
  obtain ⟨res, ns', h1, h2, h3, h4, h5, h6, h7⟩ :=
    unlink_two_assemble ht hfc he e hZL hbc fuel hfuel (fun n0 hsz0 hs0 hp0 _ =>
      midB_spec (by rw [hsz0]; exact ht.header) hs0 hp0 (by rw [← e]; exact ht.nodup) hZL hall hbc
        fuel (by omega))
  have e3 : plug c (.node ZL y (plug cy YR)) = plug (cy ++ .R ZL y :: c) YR := by
    rw [plug_append]; rfl
  rw [e3] at h2
  refine ⟨res, ns', cy ++ .R ZL y :: c, YR, y, h1, h2, ?_, h3, h4, h5, h6, h7,
    c, cy, ZL, e, rfl⟩
  rw [hrest, e2, inorder_plug, hbc]
  simp [T.inorder]

/-- `tree_unlink` of any element `z` of a well-formed tree with an exact
cached leftmost element. The result is `Removed`: a well-formed tree whose
in-order sequence is the old one without `z`, with the keys of elements,
the weights and the hooks outside the tree kept, `z` unlinked, the cached
leftmost element exact, and the search order and the count invariant
kept. For the fix-up: the removed position is the hole of the context `C`,
now holding the subtree `S`, whose root index and parent are the returned
`child` and `parent`; the returned `meta` is the old color of a hook `y`
(`z` itself, or its successor when `z` has two children), the only hook
whose color may have changed, and `y` now has the old color of `z`. Fuel:
more than the height. -/
theorem tree_unlink_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hfc : FirstCached ns h t) {pre rest : List UInt32} {z : UInt32}
    (he : t.inorder = pre ++ z :: rest) (fuel : Nat) (hfuel : t.height < fuel) :
    ∃ res ns' C S y, tree_unlink ns h z fuel = some (res, ns') ∧
      Removed ns ns' h t (plug C S) z pre rest ∧
      res.meta_ = (rd ns y).meta_ ∧ (∀ j, j ≠ y → (rd ns' j).meta_ = (rd ns j).meta_) ∧
      (rd ns' y).meta_ = (rd ns z).meta_ ∧ Shape ns' h S res.parent res.child ∧
      Path ns' h C res.parent res.child h (rd ns' h).left := by
  by_cases hone : (rd ns z).left = h ∨ (rd ns z).right = h
  · obtain ⟨res, ns', c, S, h1, h2, h3, h4, h5, h6, _⟩ :=
      tree_unlink_one_child_spec ht hfc he hone fuel hfuel
    exact ⟨res, ns', c, S, z, h1, h2, h3, fun j _ => h4 j, h4 z, h5, h6⟩
  · obtain ⟨res, ns', C, S, y, h1, h2, _, h3, h4, h5, h6, h7, _⟩ :=
      tree_unlink_two_children_spec ht hfc he (fun e => hone (Or.inl e)) (fun e => hone (Or.inr e))
        fuel hfuel
    exact ⟨res, ns', C, S, y, h1, h2, h3, h4, h5, h6, h7⟩

end Oak.Stdlib.Intrusive.TreeErase
