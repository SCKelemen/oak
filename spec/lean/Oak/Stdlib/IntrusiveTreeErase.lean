import Oak.Stdlib.IntrusiveTreeColoring

/-!
# Oak.Stdlib.IntrusiveTreeErase — `tree_unlink` of a hook with a missing child

Universal statements about the extracted `tree_unlink`
(`stdlib/intrusive_tree.oak`), over the abstraction of
`IntrusiveTreeRefinement.lean`. `tree_unlink` removes an element from the
shape without rebalancing; `rb_erase` is `tree_unlink` followed by
`rb_erase_fixup` when a black position was removed.

## What is proved

1. `unlink_eq`: `tree_unlink` is three parts in sequence, each a verbatim
   piece of the extraction — `firstCode` (the cached leftmost element),
   `midCode` (the relink of the removed position) and `tailCode` (the
   cached size, the counts on the path to the root, the unlinked state of
   the removed hook).
2. `first_spec`: the first part leaves the cached leftmost element exact
   for the sequence without the removed hook and changes nothing else.
3. `tail_spec`: the last part, on any well-formed tree `plug c S` from
   which the hook is gone, lowers the counts on the path from the hole of
   `c` to the root by the weight of the hook, lowers the header's key by
   one, puts the hook in the unlinked state, keeps the tree well-formed
   and restores the count invariant. It does not depend on how the middle
   relinked the position, so it serves both cases of the middle.
4. `midA_spec` and `tree_unlink_one_child_spec`: for an element `z` whose
   left or right link is the header (at most one child), `tree_unlink`
   returns a result that is `Removed` — a well-formed tree whose in-order
   sequence is the old one without `z`, keys of elements and all weights
   kept, hooks outside the tree untouched, `z` unlinked, the cached
   leftmost element exact, the search order and the count invariant kept —
   with no color changed, the returned `meta` the color of `z`, and the
   returned `child` and `parent` the root index of the subtree that took
   `z`'s place (the header when it is empty) and the hook above it.

## What is not proved

The middle for an element with two children (the in-order successor is
relinked into the removed position; `tree_unlink.loop2` lowers the counts
between the successor's old position and the new one), and all of
`rb_erase_fixup` and `rb_erase`. For those the decided instances of
`IntrusiveTreeLaws.lean` and the tests are the evidence.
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
      Path ns' h c res.parent res.child h (rd ns' h).left := by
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
  refine ⟨⟨y, zp, (rd ns z).meta_⟩, ns', c, pick ZL ZR, ?_, ?_, rfl, ?_, ?_, ?_⟩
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

end Oak.Stdlib.Intrusive.TreeErase
