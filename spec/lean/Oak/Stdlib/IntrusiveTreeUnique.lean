import Oak.Stdlib.IntrusiveTreeColoring

/-!
# Oak.Stdlib.IntrusiveTreeUnique — the unique and the hinted insert

Universal statements about the extracted `tree_link_unique`,
`rb_insert_unique`, `tree_link_after` and `rb_insert_after`
(`stdlib/intrusive_tree.oak`, `intrusive_bulk.oak`), over the abstraction
of `IntrusiveTreeRefinement.lean` and the coloring of
`IntrusiveTreeColoring.lean`.

## What is proved

1. `tree_link_unique_spec`: on a search tree, either no element has the
   key of the unlinked hook `i`, and `i` is linked between the elements
   with a smaller key and those with a greater key (the result is
   `Inserted` and a search tree, and `i` is returned); or an element with
   that key is returned and the hook array is unchanged — the counts the
   descent raised are lowered again by `tree_count_path`.
2. `rb_insert_unique_spec`: the same with the fix-up; in the first case
   the result is `Fixed` and keeps the red-black coloring.
3. `rb_insert_after_spec` (a finger that is an element) and
   `rb_insert_after_nil_spec` (no finger): on a search tree with the
   red-black coloring, `i` is linked after every element whose key is not
   greater and before every element whose key is greater, whether or not
   the hint fits; the result is `Fixed`, a search tree, and keeps the
   coloring. `tree_link_after_spec`/`_nil_spec` state when the hint fits.
-/

namespace Oak.Stdlib.Intrusive.TreeUnique

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring

/-! ## Helpers -/

theorem spine_mem_plug (c : List Frame) (s : T) {k : UInt32} (hk : k ∈ spine c) :
    k ∈ (plug c s).inorder := by
  have := spine_sub c k hk
  rw [inorder_plug]
  rw [List.mem_append] at this ⊢
  rcases this with e | e
  · exact Or.inl e
  · exact Or.inr (List.mem_append_right _ e)

/-- Two hook arrays of the same size, below `2 ^ 32`, with the same hook
at every index are equal. -/
theorem ext_rd {ns ns' : Array TreeNode} (hsz : ns'.size = ns.size) (hb : ns.size < 4294967296)
    (hrd : ∀ k, rd ns' k = rd ns k) : ns' = ns := by
  apply Array.ext hsz
  intro j h1 h2
  have := hrd (UInt32.ofNat j)
  have hj : (UInt32.ofNat j).toNat = j := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [rd, hj, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
    Array.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

theorem bump_undo (w : UInt32) (n : TreeNode) : bump (0 - w) (bump w n) = n := by
  cases n
  simp only [bump, TreeNode.mk.injEq, true_and, and_true]
  rw [UInt32.add_assoc]
  have : w + (0 - w) = 0 := by
    rw [UInt32.zero_sub, UInt32.add_right_neg]
  rw [this, UInt32.add_zero]

/-! ## The descent of `tree_link_unique` -/

/-- The descent of `tree_link_unique` on a search tree. Either no hook has
the key and it stops at the empty position between the smaller and the
greater keys, or it stops at a hook `e` with the key. In both cases the
weight was added to the count of every hook passed. Fuel: more than the
height. -/
theorem link_unique_loop (h : UInt32) (key : UInt64) (w : UInt32) :
    ∀ (s : T) (ns : Array TreeNode) (q x p : UInt32) (gl lm : Bool) (fuel : Nat),
    Shape ns h s q x → s.inorder.Nodup → Sorted ns s → ns.size < 4294967296 → s.height < fuel →
    (∃ ns1 p' gl' lm' c1,
      tree_link_unique.loop1 ns h key p x gl lm NIL w fuel = some (ns1, p', h, gl', lm', NIL) ∧
      plug c1 .nil = s ∧ c1.length ≤ s.height ∧ ns1.size = ns.size ∧
      (∀ k, rd ns1 k = if k ∈ spine c1 then bump w (rd ns k) else rd ns k) ∧
      (∀ a ∈ before c1, (rd ns a).key < key) ∧ (∀ b ∈ after c1, key < (rd ns b).key) ∧
      (c1 = [] → p' = p ∧ gl' = gl ∧ lm' = lm) ∧
      (c1 ≠ [] → Hole h c1 p' gl' ∧ (lm' = true ↔ (lm = true ∧ before c1 = [])))) ∨
    (∃ ns1 p' gl' lm' c1 l e r,
      tree_link_unique.loop1 ns h key p x gl lm NIL w fuel = some (ns1, p', e, gl', lm', e) ∧
      plug c1 (.node l e r) = s ∧ c1.length < s.height ∧ ns1.size = ns.size ∧
      (∀ k, rd ns1 k = if k ∈ spine c1 then bump w (rd ns k) else rd ns k) ∧
      (rd ns e).key = key ∧
      (c1 = [] → p' = p) ∧ (∀ f c, c1 = f :: c → p' = f.idx)) := by
  intro s
  induction s with
  | nil =>
    intro ns q x p gl lm fuel hs _ _ _ hf
    simp only [Shape] at hs
    subst hs
    cases fuel with
    | zero => omega
    | succ fuel =>
      exact Or.inl ⟨ns, p, gl, lm, [], by simp [tree_link_unique.loop1], rfl, by simp, rfl,
        by simp [spine], by simp [before], by simp [after], fun _ => ⟨rfl, rfl, rfl⟩,
        fun hne => absurd rfl hne⟩
  | node l j r ihl ihr =>
    intro ns q x p gl lm fuel hs hn hso hsize hf
    simp only [Shape] at hs
    obtain ⟨rfl, hjh, hjsz, _, hl, hr⟩ := hs
    obtain ⟨hsl, hsr, hle, hge⟩ := sorted_node hso
    simp only [T.height] at hf
    simp only [T.inorder] at hn
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : (x != h) = true := by simpa using hjh
      by_cases heq : key = (rd ns x).key
      · -- Found at `x`: one more step to leave the loop.
        have hxnil : x ≠ NIL := by
          have e : NIL.toNat = 4294967295 := rfl
          exact fun e2 => by rw [e2, e] at hjsz; omega
        cases fuel with
        | zero => omega
        | succ fuel =>
          refine Or.inr ⟨ns, p, gl, lm, [], l, x, r, ?_, rfl, by simp [T.height], rfl,
            by simp [spine], heq.symm, fun _ => rfl, fun f c hc => by cases hc⟩
          unfold tree_link_unique.loop1
          simp only [hne, beq_self_eq_true, Bool.and_self, ↓reduceIte, getD_rd, heq]
          unfold tree_link_unique.loop1
          simp [hjh, hxnil]
      · have hkeq : (key == (rd ns x).key) = false := by simpa using heq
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
        have hxl' : x ∉ l.inorder := by grind
        have hxr' : x ∉ r.inorder := by grind
        unfold tree_link_unique.loop1
        simp only [hne, beq_self_eq_true, Bool.and_self, ↓reduceIte, getD_rd, e1, hxl, hxr,
          hkeq, Bool.false_eq_true]
        by_cases hlt : key < (rd ns x).key
        · have hsl1 : Sorted (upd ns x (bump w)) l := by
            unfold Sorted at hsl ⊢
            simpa [hk1] using hsl
          rcases ihl (upd ns x (bump w)) x (rd ns x).left x true lm fuel
              (shape_links hsz1 (fun k _ => hl1 k) hl) (by grind) hsl1 (by rw [hsz1]; exact hsize)
              (by omega) with
            ⟨ns1, p', gl', lm', c2, e, hpl, hlen, hsz, hpt, hbk, hak, hnil, hcons⟩ |
            ⟨ns1, p', gl', lm', c2, l2, e2, r2, e, hpl, hlen, hsz, hpt, hke, hnil, hcons⟩
          · have hxs : x ∉ spine c2 := fun hm => hxl' (by rw [← hpl]; exact spine_mem_plug c2 _ hm)
            refine Or.inl ⟨ns1, p', gl', lm', c2 ++ [Frame.L x r], by simpa [hlt] using e, ?_, ?_,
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
          · have hxs : x ∉ spine c2 := fun hm => hxl' (by rw [← hpl]; exact spine_mem_plug c2 _ hm)
            refine Or.inr ⟨ns1, p', gl', lm', c2 ++ [Frame.L x r], l2, e2, r2,
              by simpa [hlt] using e, ?_, ?_, hsz.trans hsz1, ?_, by rw [← hk1]; exact hke,
              fun hc => absurd hc (by simp), ?_⟩
            · rw [plug_append, hpl]; rfl
            · simp only [List.length_append, List.length_cons, List.length_nil, T.height]; omega
            · intro k
              rw [hpt, hn1, spine_append]
              by_cases hk : k = x
              · rw [hk]
                rw [if_neg hxs, if_pos rfl, if_pos (by simp [spine, Frame.idx])]
              · simp [hk, spine, Frame.idx]
            · intro f c hc
              cases c2 with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at hc
                rw [hnil rfl, ← hc.1]
                rfl
              | cons f2 c2' =>
                simp only [List.cons_append, List.cons.injEq] at hc
                rw [hcons f2 c2' rfl, hc.1]
        · have hgt : (rd ns x).key < key := by
            rw [UInt64.lt_iff_toNat_lt] at hlt ⊢
            have : key.toNat ≠ (rd ns x).key.toNat := fun e2 => heq (UInt64.toNat_inj.mp e2)
            omega
          have hsr1 : Sorted (upd ns x (bump w)) r := by
            unfold Sorted at hsr ⊢
            simpa [hk1] using hsr
          rcases ihr (upd ns x (bump w)) x (rd ns x).right x false false fuel
              (shape_links hsz1 (fun k _ => hl1 k) hr) (by grind) hsr1 (by rw [hsz1]; exact hsize)
              (by omega) with
            ⟨ns1, p', gl', lm', c2, e, hpl, hlen, hsz, hpt, hbk, hak, hnil, hcons⟩ |
            ⟨ns1, p', gl', lm', c2, l2, e2, r2, e, hpl, hlen, hsz, hpt, hke, hnil, hcons⟩
          · have hxs : x ∉ spine c2 := fun hm => hxr' (by rw [← hpl]; exact spine_mem_plug c2 _ hm)
            refine Or.inl ⟨ns1, p', gl', lm', c2 ++ [Frame.R l x], by simpa [hlt] using e, ?_, ?_,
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
                rw [UInt64.lt_iff_toNat_lt] at hgt ⊢
                rw [UInt64.le_iff_toNat_le] at h1
                omega
              · exact hgt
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
          · have hxs : x ∉ spine c2 := fun hm => hxr' (by rw [← hpl]; exact spine_mem_plug c2 _ hm)
            refine Or.inr ⟨ns1, p', gl', lm', c2 ++ [Frame.R l x], l2, e2, r2,
              by simpa [hlt] using e, ?_, ?_, hsz.trans hsz1, ?_, by rw [← hk1]; exact hke,
              fun hc => absurd hc (by simp), ?_⟩
            · rw [plug_append, hpl]; rfl
            · simp only [List.length_append, List.length_cons, List.length_nil, T.height]; omega
            · intro k
              rw [hpt, hn1, spine_append]
              by_cases hk : k = x
              · rw [hk]
                rw [if_neg hxs, if_pos rfl, if_pos (by simp [spine, Frame.idx])]
              · simp [hk, spine, Frame.idx]
            · intro f c hc
              cases c2 with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at hc
                rw [hnil rfl, ← hc.1]
                rfl
              | cons f2 c2' =>
                simp only [List.cons_append, List.cons.injEq] at hc
                rw [hcons f2 c2' rfl, hc.1]

/-! ## `tree_link_unique` and `rb_insert_unique` -/

/-- A link at a position between the elements with a key not greater and
those with a key not less keeps the search order. -/
theorem inserted_sorted {ns ns' : Array TreeNode} {h : UInt32} {t t' : T} {i m : UInt32}
    {pre post : List UInt32} (ht : Tree ns h t) (hso : Sorted ns t)
    (hins : Inserted ns ns' h t t' i m pre post) (hih : i ≠ h)
    (hpre : ∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key)
    (hpost : ∀ b ∈ post, (rd ns i).key ≤ (rd ns b).key) : Sorted ns' t' := by
  unfold Sorted at hso ⊢
  rw [hins.new]
  rw [hins.old] at hso
  have hmem : ∀ j ∈ pre ++ post, j ≠ h :=
    fun j hj => (shape_mem ht.shape j (by rw [hins.old]; exact hj)).1
  refine pairwise_key_congr (ns := ns) (fun j hj => hins.kept.key j ?_) ?_
  · simp only [List.mem_append, List.mem_cons] at hj
    rcases hj with hj | rfl | hj
    · exact hmem j (by simp [hj])
    · exact hih
    · exact hmem j (by simp [hj])
  · rw [List.pairwise_append] at hso ⊢
    refine ⟨hso.1, ?_, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨hpost, hso.2.1⟩
    · intro a ha b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hpre a ha
      · exact hso.2.2 a ha b hb

/-- **`tree_link_unique`** — the link step of `rb_insert_unique`, before
the fix-up — on a search tree. Either it links the unlinked hook `i`
between the elements with a smaller key and the elements with a greater
key and returns `i` (so no element had the key of `i`), and the result is
a search tree; or it returns an element with the key of `i` and the hook
array is unchanged. Fuel: more than the height. -/
theorem tree_link_unique_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat) (hfuel : t.height < fuel) :
    (∃ ns' t' pre post, tree_link_unique ns h i m fuel = some (i, ns') ∧
      Inserted ns ns' h t t' i m pre post ∧
      (∀ a ∈ pre, (rd ns a).key < (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t') ∨
    (∃ e, tree_link_unique ns h i m fuel = some (e, ns) ∧ e ∈ t.inorder ∧
      (rd ns e).key = (rd ns i).key) := by
  rcases link_unique_loop h (rd ns i).key (rd ns i).weight t ns h (rd ns h).left h true true fuel
      ht.shape ht.nodup hso ht.size hfuel with
    ⟨ns1, p', gl', lm', c1, e, hpl, _, hsz1, hpt1, hbk, hak, hnil, hcons⟩ |
    ⟨ns1, p', gl', lm', c1, l, x, r, e, hpl, hlen, hsz1, hpt1, hke, hnil, hcons⟩
  · left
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
    refine ⟨_, _, before c1, after c1, ?_, hins, hbk, hak,
      inserted_sorted ht hso hins hih (fun a ha => UInt64.le_of_lt (hbk a ha))
        (fun b hb => UInt64.le_of_lt (hak b hb))⟩
    simp only [tree_link_unique, getD_rd, e, tree_attach_eq]
    rfl
  · right
    have hxt : x ∈ t.inorder := by rw [← hpl, inorder_plug]; simp [T.inorder]
    have hxn : x ≠ NIL := fun e2 => ht.nil_not_mem (by rw [← e2]; exact hxt)
    have hsh := ht.shape
    rw [← hpl] at hsh
    obtain ⟨pp, xx, _, hp⟩ := (shape_plug c1 _ _ _).mp hsh
    have hpp : pp = p' := by
      cases c1 with
      | nil =>
        simp only [Path] at hp
        rw [hnil rfl]
        exact hp.1
      | cons f c =>
        rw [hcons f c rfl]
        exact (path_cons hp).1
    rw [hpp] at hp
    have hnd : (before c1 ++ after c1).Nodup :=
      (mid_not_mem (ctx_nodup (by rw [hpl]; exact ht.nodup))).2
    have hl1 : ∀ k, SameLinks ns ns1 k := by
      intro k
      rw [SameLinks, hpt1]
      by_cases hk : k ∈ spine c1 <;> simp [hk, bump]
    have hp1 : Path ns1 h c1 p' xx h (rd ns h).left := path_links hsz1 (fun k _ => hl1 k) hp
    have hlen' : c1.length < fuel := by
      have := height_plug c1 (.node l x r)
      rw [hpl] at this
      simp only [T.height] at this
      omega
    obtain ⟨d, hd⟩ : ∃ d, d = 0 - (rd ns i).weight := ⟨_, rfl⟩
    obtain ⟨ns2, e2, hsz2, hpt2⟩ := count_path_loop h d c1 ns1 p' xx _ fuel hp1 hnd hlen'
    have hns2 : ns2 = ns := ext_rd (hsz2.trans hsz1) ht.size (fun k => by
      rw [hpt2, hpt1, hd]
      by_cases hk : k ∈ spine c1
      · rw [if_pos hk, if_pos hk, bump_undo]
      · rw [if_neg hk, if_neg hk])
    refine ⟨x, ?_, hxt, hke⟩
    simp only [tree_link_unique, getD_rd, e]
    rw [← hd]
    simp [hxn, tree_count_path, e2, hns2]

/-- **`rb_insert_unique`** on a search tree with the red-black coloring.
Either no element has the key of the unlinked hook `i`: `i` is inserted
between the elements with a smaller key and those with a greater key and
returned, and the result is a search tree with the red-black coloring. Or
an element with the key of `i` is returned and the hook array is
unchanged. Fuel: more than `2 * log2 (n + 1) + 1` for `n` elements. -/
theorem rb_insert_unique_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    (∃ ns' t' pre post, rb_insert_unique ns h i fuel = some (i, ns') ∧
      Fixed ns ns' h t t' i pre post ∧
      (∀ a ∈ pre, (rd ns a).key < (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t' ∧ RedBlack ns' h t') ∨
    (∃ e, rb_insert_unique ns h i fuel = some (e, ns) ∧ e ∈ t.inorder ∧
      (rd ns e).key = (rd ns i).key) := by
  have hfl := hrb.fuel hfuel
  rcases tree_link_unique_spec ht hso hi hih hit 1 fuel (by omega) with
    ⟨n1, t1, pre, post, e1, hins, hpre, hpost, hso1⟩ | ⟨e, e1, het, hke⟩
  · obtain ⟨ns', t', e2, hfx, hk, hin, hrb'⟩ :=
      fixup_after_insert_colored hins hih hit ht hrb fuel hfl
    exact Or.inl ⟨ns', t', pre, post, by simp [rb_insert_unique, e1, e2], hfx, hpre, hpost,
      hk.sorted hin hso1, hrb'⟩
  · have hei : e ≠ i := fun e2 => hit (by rw [← e2]; exact het)
    exact Or.inr ⟨e, by simp [rb_insert_unique, e1, hei], het, hke⟩

/-! ## The hinted insert: `tree_link_after` and `rb_insert_after` -/

/-- **`tree_link_after` with no finger** on a search tree: when the tree
is empty or the key of the unlinked hook `i` is less than the first key,
`i` is linked before every element and `true` is returned; otherwise
`false` is returned and the hook array is unchanged. Fuel: more than the
height. -/
theorem tree_link_after_nil_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (hso : Sorted ns t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) (m : UInt32) (fuel : Nat) (hfuel : t.height < fuel) :
    (∃ ns' t', tree_link_after ns h NIL i m fuel = some (true, ns') ∧
      Inserted ns ns' h t t' i m [] t.inorder ∧
      (∀ b ∈ t.inorder, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t') ∨
    (tree_link_after ns h NIL i m fuel = some (false, ns) ∧
      ∃ a ∈ t.inorder, ¬ (rd ns i).key < (rd ns a).key) := by
  obtain ⟨n1, t1, e1, hins⟩ := tree_attach_after_nil_spec ht hf hi hih hit m fuel hfuel
  have hfits : (∀ b ∈ t.inorder, (rd ns i).key < (rd ns b).key) →
      Sorted n1 t1 := fun hb =>
    inserted_sorted ht hso hins hih (fun a ha => by simp at ha)
      (fun b hb' => UInt64.le_of_lt (hb b hb'))
  unfold FirstCached at hf
  cases hin : t.inorder with
  | nil =>
    rw [hin] at hf hins
    refine Or.inl ⟨n1, t1, ?_, hins, fun b hb => by simp at hb,
      hfits (fun b hb => by rw [hin] at hb; simp at hb)⟩
    simp only [tree_link_after, getD_rd, hf]
    simp [e1]
  | cons a rest =>
    rw [hin] at hf hins
    have hah : a ≠ h := (shape_mem ht.shape a (by simp [hin])).1
    have hfa : (rd ns h).right = a := by simpa using hf
    by_cases hlt : (rd ns i).key < (rd ns a).key
    · have hall : ∀ b ∈ a :: rest, (rd ns i).key < (rd ns b).key := by
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hlt
        · unfold Sorted at hso
          rw [hin, List.pairwise_cons] at hso
          have h1 := hso.1 b hb
          rw [UInt64.lt_iff_toNat_lt] at hlt ⊢
          rw [UInt64.le_iff_toNat_le] at h1
          omega
      refine Or.inl ⟨n1, t1, ?_, hins, hall, hfits (fun b hb => hall b (by rw [← hin]; exact hb))⟩
      simp only [tree_link_after, getD_rd, hfa]
      simp [hlt, e1]
    · refine Or.inr ⟨?_, a, by simp, hlt⟩
      simp only [tree_link_after, getD_rd, hfa]
      simp [hah, hlt]

/-- **`tree_link_after`** with a finger that is an element of a search
tree: when the key of the unlinked hook `i` is not less than the finger's
key and is less than the key of the next element (or there is none), `i`
is linked directly after the finger and `true` is returned; otherwise
`false` is returned and the hook array is unchanged. Fuel: more than the
height. -/
theorem tree_link_after_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h)
    (hit : i ∉ t.inorder) (m : UInt32) {finger : UInt32} {pre rest : List UInt32}
    (he : t.inorder = pre ++ finger :: rest) (fuel : Nat) (hfuel : t.height < fuel) :
    (∃ ns' t', tree_link_after ns h finger i m fuel = some (true, ns') ∧
      Inserted ns ns' h t t' i m (pre ++ [finger]) rest ∧
      (∀ a ∈ pre ++ [finger], (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ rest, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t') ∨
    tree_link_after ns h finger i m fuel = some (false, ns) := by
  have hft : finger ∈ t.inorder := by simp [he]
  have hfn : finger ≠ NIL := fun e2 => ht.nil_not_mem (by rw [← e2]; exact hft)
  have eaft := tree_after_spec ht he fuel hfuel
  by_cases hlt : (rd ns i).key < (rd ns finger).key
  · right
    simp only [tree_link_after, getD_rd]
    simp [hfn, hlt]
  · obtain ⟨n1, t1, e1, hins⟩ := tree_attach_after_spec ht hi hih hit m he fuel hfuel
    have hso' := hso
    unfold Sorted at hso'
    rw [he, List.pairwise_append, List.pairwise_cons] at hso'
    have hpre : ∀ a ∈ pre ++ [finger], (rd ns a).key ≤ (rd ns i).key := by
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rw [UInt64.lt_iff_toNat_lt] at hlt
      rw [UInt64.le_iff_toNat_le]
      rcases ha with ha | rfl
      · have h1 := hso'.2.2 a ha finger (by simp)
        rw [UInt64.le_iff_toNat_le] at h1
        omega
      · omega
    have hfits : (∀ b ∈ rest, (rd ns i).key < (rd ns b).key) → Sorted n1 t1 := fun hb =>
      inserted_sorted ht hso hins hih hpre (fun b hb' => UInt64.le_of_lt (hb b hb'))
    cases hr : rest with
    | nil =>
      rw [hr] at eaft hins
      refine Or.inl ⟨n1, t1, ?_, hins, hpre, fun b hb => by simp at hb,
        hfits (fun b hb => by rw [hr] at hb; simp at hb)⟩
      simp only [tree_link_after, getD_rd]
      simp [hfn, hlt, eaft, e1]
    | cons b rest' =>
      rw [hr] at eaft hins
      have hbh : b ≠ h := (shape_mem ht.shape b (by simp [he, hr])).1
      by_cases hlb : (rd ns i).key < (rd ns b).key
      · have hall : ∀ b' ∈ b :: rest', (rd ns i).key < (rd ns b').key := by
          intro b' hb'
          simp only [List.mem_cons] at hb'
          rcases hb' with rfl | hb'
          · exact hlb
          · have h1 := hso'.2.1.2
            rw [hr, List.pairwise_cons] at h1
            have h2 := h1.1 b' hb'
            rw [UInt64.lt_iff_toNat_lt] at hlb ⊢
            rw [UInt64.le_iff_toNat_le] at h2
            omega
        refine Or.inl ⟨n1, t1, ?_, hins, hpre, hall,
          hfits (fun b' hb' => hall b' (by rw [← hr]; exact hb'))⟩
        simp only [tree_link_after, getD_rd]
        simp [hfn, hlt, eaft, hlb, e1]
      · right
        simp only [tree_link_after, getD_rd]
        simp [hfn, hlt, eaft, hbh, hlb]

/-- **`rb_insert_after` with no finger** on a search tree with the
red-black coloring inserts the unlinked hook `i` after every element whose
key is not greater than its own and before every element whose key is
greater, whether or not the hint fits; the result is a search tree with
the red-black coloring. Fuel: more than `2 * log2 (n + 1) + 1`. -/
theorem rb_insert_after_nil_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hf : FirstCached ns h t) (hso : Sorted ns t) (hrb : RedBlack ns h t) {i : UInt32}
    (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    ∃ ns' t' pre post, rb_insert_after ns h NIL i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i pre post ∧
      (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t' ∧ RedBlack ns' h t' := by
  have hfl := hrb.fuel hfuel
  rcases tree_link_after_nil_spec ht hf hso hi hih hit 1 fuel (by omega) with
    ⟨n1, t1, e1, hins, hpost, hso1⟩ | ⟨e1, _⟩
  · obtain ⟨ns', t', e2, hfx, hk, hin, hrb'⟩ :=
      fixup_after_insert_colored hins hih hit ht hrb fuel hfl
    exact ⟨ns', t', [], t.inorder, by simp [rb_insert_after, e1, e2], hfx,
      fun a ha => by simp at ha, hpost, hk.sorted hin hso1, hrb'⟩
  · obtain ⟨ns', t', pre, post, e2, rest⟩ := rb_insert_equal_balanced ht hso hrb hi hih hit fuel hfuel
    exact ⟨ns', t', pre, post, by simp [rb_insert_after, e1, e2], rest⟩

/-- **`rb_insert_after`** with a finger that is an element, on a search
tree with the red-black coloring, inserts the unlinked hook `i` after
every element whose key is not greater than its own and before every
element whose key is greater, whether or not the hint fits; the result is
a search tree with the red-black coloring. Fuel: more than
`2 * log2 (n + 1) + 1`. -/
theorem rb_insert_after_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hrb : RedBlack ns h t) {i : UInt32} (hi : i.toNat < ns.size)
    (hih : i ≠ h) (hit : i ∉ t.inorder) {finger : UInt32} {pre0 rest : List UInt32}
    (he : t.inorder = pre0 ++ finger :: rest) (fuel : Nat)
    (hfuel : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel) :
    ∃ ns' t' pre post, rb_insert_after ns h finger i fuel = some ((), ns') ∧
      Fixed ns ns' h t t' i pre post ∧
      (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) ∧ Sorted ns' t' ∧ RedBlack ns' h t' := by
  have hfl := hrb.fuel hfuel
  rcases tree_link_after_spec ht hso hi hih hit 1 he fuel (by omega) with
    ⟨n1, t1, e1, hins, hpre, hpost, hso1⟩ | e1
  · obtain ⟨ns', t', e2, hfx, hk, hin, hrb'⟩ :=
      fixup_after_insert_colored hins hih hit ht hrb fuel hfl
    exact ⟨ns', t', pre0 ++ [finger], rest, by simp [rb_insert_after, e1, e2], hfx, hpre, hpost,
      hk.sorted hin hso1, hrb'⟩
  · obtain ⟨ns', t', pre, post, e2, rest'⟩ :=
      rb_insert_equal_balanced ht hso hrb hi hih hit fuel hfuel
    exact ⟨ns', t', pre, post, by simp [rb_insert_after, e1, e2], rest'⟩

end Oak.Stdlib.Intrusive.TreeUnique
