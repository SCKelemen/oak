import Oak.Stdlib.IntrusiveTreeBuild

/-!
# Oak.Stdlib.IntrusiveTreeBulk — `tree_clear_unlink`

Universal theorems over the *extracted* bulk operations of the intrusive
tree that are not a build (`stdlib/intrusive_bulk.oak`).

## What is proved

- `tree_clear_unlink_spec`: on a well-formed tree, with fuel above twice
  the number of elements, the call returns the number of elements; the
  header is the header `tree_init` writes (the empty tree); every former
  element keeps its key, balance word, count and weight and has its parent
  link pointing at itself and both child links at the header (the unlinked
  state the package tests: `tree_is_linked` compares the parent link with
  the hook's own index); every other hook is untouched.
  `clear_loop` is the loop: the walk is at the root `x` of a subtree `S`
  in a context `c`, descends while `S` has a child and detaches `x` when
  it has none; `2 * n - |c|` bounds the remaining iterations.
-/

namespace Oak.Stdlib.Intrusive.TreeBulk

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeBuild (set_parent set_left set_right)

/-! ## `tree_clear_unlink` -/

/-- Detach the leaf `x`: its parent's link to it becomes the header, and
its own parent link becomes itself. -/
def detach (ns : Array TreeNode) (h x : UInt32) : Array TreeNode :=
  upd (if (rd ns (rd ns x).parent).left = x
      then upd ns (rd ns x).parent (fun n => { n with left := h })
      else upd ns (rd ns x).parent (fun n => { n with right := h })) x
    (fun n => { n with parent := x })

theorem size_detach (ns : Array TreeNode) (h x : UInt32) : (detach ns h x).size = ns.size := by
  unfold detach
  split <;> simp [size_upd]

theorem rd_detach {ns : Array TreeNode} {h x : UInt32} (hxz : x.toNat < ns.size)
    (hpz : (rd ns x).parent.toNat < ns.size) (hpx : (rd ns x).parent ≠ x) (k : UInt32) :
    rd (detach ns h x) k =
      if k = x then { rd ns x with parent := x }
      else if k = (rd ns x).parent then
        (if (rd ns (rd ns x).parent).left = x then { rd ns k with left := h }
          else { rd ns k with right := h })
      else rd ns k := by
  unfold detach
  by_cases ht : (rd ns (rd ns x).parent).left = x
  · simp only [ht, ↓reduceIte, rd_upd, size_upd, hxz, hpz]
    by_cases hk : k = x
    · simp [hk, Ne.symm hpx]
    · by_cases hk2 : k = (rd ns x).parent
      · simp [hk2, Ne.symm hpx]
      · simp [hk, hk2]
  · simp only [ht, ↓reduceIte, rd_upd, size_upd, hxz, hpz]
    by_cases hk : k = x
    · simp [hk, Ne.symm hpx]
    · by_cases hk2 : k = (rd ns x).parent
      · simp [hk2, Ne.symm hpx]
      · simp [hk, hk2]

/-- One iteration of the loop of `tree_clear_unlink`. -/
theorem clear_eq (ns : Array TreeNode) (h count x : UInt32) (fuel : Nat) :
    tree_clear_unlink.loop1 ns h count x (fuel + 1) =
      if x = h then some (ns, count, x)
      else if (rd ns x).left ≠ h then tree_clear_unlink.loop1 ns h count (rd ns x).left fuel
      else if (rd ns x).right ≠ h then tree_clear_unlink.loop1 ns h count (rd ns x).right fuel
      else tree_clear_unlink.loop1 (detach ns h x) h (count + 1) (rd ns x).parent fuel := by
  rw [tree_clear_unlink.loop1]
  simp only [getD_rd, set_left, set_right]
  by_cases hx : x = h
  · simp [hx]
  · by_cases hl : (rd ns x).left = h
    · by_cases hr : (rd ns x).right = h
      · by_cases ht : (rd ns (rd ns x).parent).left = x
        · simp only [hx, hl, hr, ht, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
            beq_self_eq_true, ↓reduceIte, pure, bind, Option.bind, set_parent, detach]
        · have ht' : ((rd ns (rd ns x).parent).left == x) = false := by simpa using ht
          simp only [hx, hl, hr, ht, ht', bne_iff_ne, ne_eq, not_false_eq_true,
            not_true_eq_false, Bool.false_eq_true, ↓reduceIte, pure, bind, Option.bind,
            set_parent, detach]
      · simp [hx, hl, hr]
    · simp [hx, hl]

theorem ctx_len : ∀ (c : List Frame), c.length ≤ (before c).length + (after c).length := by
  intro c
  induction c with
  | nil => simp
  | cons f c ih =>
    cases f with
    | L j r => simp only [List.length_cons, before, after, List.length_append]; omega
    | R l j => simp only [List.length_cons, before, after, List.length_append]; omega

theorem plug_len (c : List Frame) (s : T) :
    c.length + s.inorder.length ≤ (plug c s).inorder.length := by
  rw [inorder_plug]
  have := ctx_len c
  simp only [List.length_append]
  omega

theorem leaf_eq (n : TreeNode) (h x : UInt32) (hl : n.left = h) (hr : n.right = h) :
    { n with parent := x } = { n with parent := x, left := h, right := h } := by
  cases n
  simp only at hl hr
  subst hl hr
  rfl

theorem nd_L {A R C : List UInt32} {x p : UInt32} (hn : (A ++ x :: (p :: R ++ C)).Nodup) :
    x ≠ p ∧ x ∉ A ++ C ∧ p ∉ A ++ C ∧ x ∉ R ∧ p ∉ R := by
  grind

theorem nd_R {A Lt C : List UInt32} {x p : UInt32}
    (hn : ((A ++ (Lt ++ [p])) ++ x :: C).Nodup) :
    x ≠ p ∧ x ∉ A ++ C ∧ p ∉ A ++ C ∧ x ∉ Lt ∧ p ∉ Lt := by
  grind

theorem nd_drop {A B : List UInt32} {x : UInt32} (hn : (A ++ x :: B).Nodup) :
    (A ++ B).Nodup ∧ x ∉ A ++ B := by
  grind

/-- The bookkeeping after a leaf `x` with parent `pj` is detached and the
rest of the tree cleared. -/
theorem clear_finish {ns ns1 ns' : Array TreeNode} {h x pj : UInt32} {A B : List UInt32}
    {count cnt : UInt32} (hn : (A ++ x :: B).Nodup) (hpj : pj ∈ A ++ B) (hxh : x ≠ h)
    (hx1 : rd ns1 x = { rd ns x with parent := x }) (hxl : (rd ns x).left = h)
    (hxr : (rd ns x).right = h)
    (hp1 : rd ns1 pj = { rd ns pj with left := h } ∨ rd ns1 pj = { rd ns pj with right := h })
    (ho1 : ∀ k, k ≠ x → k ≠ pj → rd ns1 k = rd ns k)
    (hcnt : cnt.toNat = (count + 1).toNat + (A ++ B).length)
    (hc1 : count.toNat + (A ++ x :: B).length < 4294967296)
    (hin : ∀ j ∈ A ++ B, rd ns' j = { rd ns1 j with parent := j, left := h, right := h })
    (hout : ∀ j, j ∉ A ++ B → j ≠ h → rd ns' j = rd ns1 j) :
    cnt.toNat = count.toNat + (A ++ x :: B).length ∧
    (∀ j ∈ A ++ x :: B, rd ns' j = { rd ns j with parent := j, left := h, right := h }) ∧
    (∀ j, j ∉ A ++ x :: B → j ≠ h → rd ns' j = rd ns j) := by
  obtain ⟨_, hxAB⟩ := nd_drop hn
  have h1 : (1 : UInt32).toNat = 1 := rfl
  simp only [List.length_append, List.length_cons] at hc1 hcnt ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hcnt, add_toNat (by rw [h1]; omega), h1]
    omega
  · intro j hj
    by_cases hjx : j = x
    · rw [hjx, hout x hxAB hxh, hx1]
      exact leaf_eq _ _ _ hxl hxr
    · have hjAB : j ∈ A ++ B := by
        simp only [List.mem_append, List.mem_cons] at hj ⊢
        rcases hj with hj | hj | hj
        · exact Or.inl hj
        · exact absurd hj hjx
        · exact Or.inr hj
      rw [hin j hjAB]
      by_cases hjp : j = pj
      · rw [hjp]
        rcases hp1 with e | e <;> rw [e]
      · rw [ho1 j hjx hjp]
  · intro j hj hjh
    have hjx : j ≠ x := fun e => hj (by rw [e]; simp)
    have hjAB : j ∉ A ++ B := fun hm => hj (by
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (Or.inr hm))
    have hjp : j ≠ pj := fun e => hjAB (by rw [e]; exact hpj)
    rw [hout j hjAB hjh, ho1 j hjx hjp]

/-- **The loop of `tree_clear_unlink`.** The walk is at the root `x` of the
subtree `S` in the context `c`. It returns with every hook of the tree
unlinked and counted, and nothing else but the header changed. -/
theorem clear_loop (h : UInt32) : ∀ (fuel : Nat) (ns : Array TreeNode) (c : List Frame) (S : T)
    (p x count : UInt32), ns.size < 4294967296 → h.toNat < ns.size → Shape ns h S p x →
    Path ns h c p x h (rd ns h).left → (plug c S).inorder.Nodup → (S = .nil → c = []) →
    2 * (plug c S).inorder.length < fuel + c.length →
    count.toNat + (plug c S).inorder.length < 4294967296 →
    ∃ ns' cnt, tree_clear_unlink.loop1 ns h count x fuel = some (ns', cnt, h) ∧
      cnt.toNat = count.toNat + (plug c S).inorder.length ∧ ns'.size = ns.size ∧
      (∀ j ∈ (plug c S).inorder,
        rd ns' j = { rd ns j with parent := j, left := h, right := h }) ∧
      (∀ j, j ∉ (plug c S).inorder → j ≠ h → rd ns' j = rd ns j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ns c S p x count _ _ hs hp hn hnil hf _
    exfalso
    have := plug_len c S
    cases S with
    | nil =>
      rw [hnil rfl] at hf
      simp [plug, T.inorder] at hf
    | node l i r =>
      simp only [T.inorder, List.length_append, List.length_cons] at this
      omega
  | succ fuel ih =>
    intro ns c S p x count hsz hh hs hp hn hnil hf hcnt
    cases S with
    | nil =>
      have hc := hnil rfl
      subst hc
      have hx : x = h := hs
      refine ⟨ns, count, ?_, by simp [plug, T.inorder], rfl,
        fun j hj => by simp [plug, T.inorder] at hj, fun _ _ _ => rfl⟩
      rw [clear_eq, if_pos hx, hx]
    | node l i r =>
      obtain ⟨hxi, hih, hiz, hpar, hl, hr⟩ := shape_node.mp hs
      subst hxi
      rw [clear_eq, if_neg hih]
      cases l with
      | node ll li lr =>
        have hl' := shape_node.mp hl
        have hlne : (rd ns x).left ≠ h := by rw [hl'.1]; exact hl'.2.1
        rw [if_pos hlne]
        have hp' : Path ns h (.L x r :: c) x (rd ns x).left h (rd ns h).left :=
          ⟨rfl, hih, hiz, rfl, hr, by rw [hpar]; exact hp⟩
        exact ih ns (.L x r :: c) (.node ll li lr) x (rd ns x).left count hsz hh hl hp' hn
          (fun e => by cases e)
          (by
            simp only [List.length_cons]
            show 2 * (plug c (.node (.node ll li lr) x r)).inorder.length < fuel + (c.length + 1)
            omega) hcnt
      | nil =>
        have hlh : (rd ns x).left = h := hl
        rw [if_neg (fun hne => hne hlh)]
        cases r with
        | node rl ri rr =>
          have hr' := shape_node.mp hr
          have hrne : (rd ns x).right ≠ h := by rw [hr'.1]; exact hr'.2.1
          rw [if_pos hrne]
          have hp' : Path ns h (.R .nil x :: c) x (rd ns x).right h (rd ns h).left :=
            ⟨rfl, hih, hiz, rfl, hl, by rw [hpar]; exact hp⟩
          exact ih ns (.R .nil x :: c) (.node rl ri rr) x (rd ns x).right count hsz hh hr hp' hn
            (fun e => by cases e)
            (by
              simp only [List.length_cons]
              show 2 * (plug c (.node .nil x (.node rl ri rr))).inorder.length <
                fuel + (c.length + 1)
              omega) hcnt
        | nil =>
          have hrh : (rd ns x).right = h := hr
          rw [if_neg (fun hne => hne hrh), hpar]
          have h1 : (1 : UInt32).toNat = 1 := rfl
          have hsz1 : (detach ns h x).size = ns.size := size_detach ns h x
          cases c with
          | nil =>
            obtain ⟨hph, hxroot⟩ : p = h ∧ x = (rd ns h).left := hp
            subst hph
            have hd := fun k => rd_detach (h := p) hiz (by rw [hpar]; exact hh)
              (by rw [hpar]; exact Ne.symm hih) k
            simp only [hpar, ← hxroot, ↓reduceIte] at hd
            have hlen : (plug [] (.node .nil x .nil)).inorder = [x] := rfl
            rw [hlen] at hf hcnt ⊢
            simp only [List.length_cons, List.length_nil] at hf hcnt ⊢
            obtain ⟨f', hf'⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
            rw [hf', clear_eq, if_pos rfl]
            refine ⟨detach ns p x, count + 1, rfl, ?_, hsz1, ?_, ?_⟩
            · rw [add_toNat (by rw [h1]; omega), h1]
            · intro j hj
              rw [List.mem_singleton.mp hj, hd, if_pos rfl]
              exact leaf_eq _ _ _ hlh hrh
            · intro j hj hjp
              have hjx : j ≠ x := fun e => hj (by rw [e]; simp)
              rw [hd, if_neg hjx, if_neg hjp]
          | cons f c1 =>
            cases f with
            | L j r' =>
              obtain ⟨hpj, hjh, hjz, hjl, hjr, hpath⟩ := hp
              subst hpj
              have e1 : (plug (.L p r' :: c1) (.node .nil x .nil)).inorder =
                  before c1 ++ x :: (p :: r'.inorder ++ after c1) := by
                show (plug c1 (.node (.node .nil x .nil) p r')).inorder = _
                rw [inorder_plug]
                simp [T.inorder]
              have e2 : (plug c1 (.node .nil p r')).inorder =
                  before c1 ++ (p :: r'.inorder ++ after c1) := by
                rw [inorder_plug]
                simp [T.inorder]
              rw [e1] at hn hf hcnt ⊢
              obtain ⟨hxp, hxc, hpc, hxr', hpr'⟩ := nd_L hn
              obtain ⟨hn', _⟩ := nd_drop hn
              have hd := fun k => rd_detach (h := h) hiz (by rw [hpar]; exact hjz)
                (by rw [hpar]; exact Ne.symm hxp) k
              simp only [hpar, hjl, ↓reduceIte] at hd
              have hx1 : rd (detach ns h x) x = { rd ns x with parent := x } := by
                rw [hd, if_pos rfl]
              have hp1 : rd (detach ns h x) p = { rd ns p with left := h } := by
                rw [hd, if_neg (Ne.symm hxp), if_pos rfl]
              have ho1 : ∀ k, k ≠ x → k ≠ p → rd (detach ns h x) k = rd ns k := by
                intro k a b; rw [hd, if_neg a, if_neg b]
              have hshape : Shape (detach ns h x) h (.node .nil p r') (rd ns p).parent p := by
                refine shape_node.mpr ⟨rfl, hjh, by rw [hsz1]; exact hjz, by rw [hp1], ?_, ?_⟩
                · show (rd (detach ns h x) p).left = h
                  rw [hp1]
                · rw [hp1]
                  exact shape_congr hsz1 (fun k hk => ho1 k (fun e => hxr' (by rw [← e]; exact hk))
                    (fun e => hpr' (by rw [← e]; exact hk))) hjr
              have hh1 : rd (detach ns h x) h = rd ns h := ho1 h (Ne.symm hih) (Ne.symm hjh)
              have hpath' : Path (detach ns h x) h c1 (rd ns p).parent p h
                  (rd (detach ns h x) h).left := by
                rw [hh1]
                exact path_congr hsz1 (fun k hk => ho1 k (fun e => hxc (by rw [← e]; exact hk))
                  (fun e => hpc (by rw [← e]; exact hk))) hpath
              simp only [List.length_append, List.length_cons] at hf hcnt
              obtain ⟨ns', cnt, e, hc, hsz', hin, hout⟩ :=
                ih (detach ns h x) c1 (.node .nil p r') (rd ns p).parent p (count + 1)
                  (by rw [hsz1]; exact hsz) (by rw [hsz1]; exact hh) hshape hpath'
                  (by rw [e2]; exact hn') (fun e => by cases e)
                  (by rw [e2]; simp only [List.length_append, List.length_cons]; omega)
                  (by
                    rw [e2, add_toNat (by rw [h1]; omega), h1]
                    simp only [List.length_append, List.length_cons]; omega)
              rw [e2] at hc hin hout
              obtain ⟨g1, g2, g3⟩ := clear_finish hn (pj := p) (by simp) hih hx1 hlh hrh
                (Or.inl hp1) ho1 hc (by simp only [List.length_append, List.length_cons]; omega)
                hin hout
              exact ⟨ns', cnt, e, g1, hsz'.trans hsz1, g2, g3⟩
            | R l' j =>
              obtain ⟨hpj, hjh, hjz, hjr, hjl, hpath⟩ := hp
              subst hpj
              have e1 : (plug (.R l' p :: c1) (.node .nil x .nil)).inorder =
                  (before c1 ++ (l'.inorder ++ [p])) ++ x :: after c1 := by
                show (plug c1 (.node l' p (.node .nil x .nil))).inorder = _
                rw [inorder_plug]
                simp [T.inorder]
              have e2 : (plug c1 (.node l' p .nil)).inorder =
                  (before c1 ++ (l'.inorder ++ [p])) ++ after c1 := by
                rw [inorder_plug]
                simp [T.inorder]
              rw [e1] at hn hf hcnt ⊢
              obtain ⟨hxp, hxc, hpc, hxl', hpl'⟩ := nd_R hn
              obtain ⟨hn', _⟩ := nd_drop hn
              have hne : (rd ns p).left ≠ x := by
                rcases shape_root_mem hjl with e | e
                · rw [e]; exact Ne.symm hih
                · exact fun e2 => hxl' (by rw [← e2]; exact e)
              have hd := fun k => rd_detach (h := h) hiz (by rw [hpar]; exact hjz)
                (by rw [hpar]; exact Ne.symm hxp) k
              simp only [hpar, hne, ↓reduceIte] at hd
              have hx1 : rd (detach ns h x) x = { rd ns x with parent := x } := by
                rw [hd, if_pos rfl]
              have hp1 : rd (detach ns h x) p = { rd ns p with right := h } := by
                rw [hd, if_neg (Ne.symm hxp), if_pos rfl]
              have ho1 : ∀ k, k ≠ x → k ≠ p → rd (detach ns h x) k = rd ns k := by
                intro k a b; rw [hd, if_neg a, if_neg b]
              have hshape : Shape (detach ns h x) h (.node l' p .nil) (rd ns p).parent p := by
                refine shape_node.mpr ⟨rfl, hjh, by rw [hsz1]; exact hjz, by rw [hp1], ?_, ?_⟩
                · rw [hp1]
                  exact shape_congr hsz1 (fun k hk => ho1 k (fun e => hxl' (by rw [← e]; exact hk))
                    (fun e => hpl' (by rw [← e]; exact hk))) hjl
                · show (rd (detach ns h x) p).right = h
                  rw [hp1]
              have hh1 : rd (detach ns h x) h = rd ns h := ho1 h (Ne.symm hih) (Ne.symm hjh)
              have hpath' : Path (detach ns h x) h c1 (rd ns p).parent p h
                  (rd (detach ns h x) h).left := by
                rw [hh1]
                exact path_congr hsz1 (fun k hk => ho1 k (fun e => hxc (by rw [← e]; exact hk))
                  (fun e => hpc (by rw [← e]; exact hk))) hpath
              simp only [List.length_append, List.length_cons, List.length_nil] at hf hcnt
              obtain ⟨ns', cnt, e, hc, hsz', hin, hout⟩ :=
                ih (detach ns h x) c1 (.node l' p .nil) (rd ns p).parent p (count + 1)
                  (by rw [hsz1]; exact hsz) (by rw [hsz1]; exact hh) hshape hpath'
                  (by rw [e2]; exact hn') (fun e => by cases e)
                  (by
                    rw [e2]
                    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
                  (by
                    rw [e2, add_toNat (by rw [h1]; omega), h1]
                    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              rw [e2] at hc hin hout
              obtain ⟨g1, g2, g3⟩ := clear_finish hn (pj := p) (by simp) hih hx1 hlh hrh
                (Or.inr hp1) ho1 hc
                (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
                hin hout
              exact ⟨ns', cnt, e, g1, hsz'.trans hsz1, g2, g3⟩

/-- **`tree_clear_unlink` empties the tree and unlinks every element.** On
a well-formed tree, with fuel above twice the number of elements: the call
returns the number of elements; the header is the one `tree_init` writes;
every former element has its parent link at itself and its child links at
the header, and keeps its key, balance word, count and weight; every other
hook is untouched. -/
theorem tree_clear_unlink_spec {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (fuel : Nat) (hf : 2 * t.inorder.length < fuel) :
    ∃ ns' cnt, tree_clear_unlink ns h fuel = some (cnt, ns') ∧
      cnt.toNat = t.inorder.length ∧ ns'.size = ns.size ∧
      rd ns' h =
        { key := 0, parent := h, left := h, right := h, meta_ := 0, count := 0, weight := 0 } ∧
      (∀ j ∈ t.inorder, rd ns' j = { rd ns j with parent := j, left := h, right := h }) ∧
      (∀ j, j ∉ t.inorder → j ≠ h → rd ns' j = rd ns j) := by
  have hlen := TreeValidate.Tree.length_lt ht
  have hsz := ht.size
  have z0 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨n1, cnt, e, hc, hsz1, hin, hout⟩ :=
    clear_loop h fuel ns [] t h (rd ns h).left 0 hsz ht.header ht.shape ⟨rfl, rfl⟩ ht.nodup
      (fun _ => rfl) (by show 2 * t.inorder.length < fuel + 0; omega) (by rw [z0]; show 0 + t.inorder.length < _; omega)
  have hplug : plug [] t = t := rfl
  rw [hplug] at hc hin hout
  have hh1 : h.toNat < n1.size := by rw [hsz1]; exact ht.header
  refine ⟨n1.setIfInBounds h.toNat
      ({ key := 0, parent := h, left := h, right := h, meta_ := 0, count := 0, weight := 0 } :
        TreeNode), cnt, ?_, by rw [hc, z0]; omega, by simp [hsz1], ?_, ?_, ?_⟩
  · unfold tree_clear_unlink
    simp only [getD_rd, e, tree_init, bind, Option.bind, pure]
  · rw [rd_set _ _ _ _ hh1, if_pos rfl]
  · intro j hj
    rw [rd_set _ _ _ _ hh1, if_neg (shape_mem ht.shape j hj).1]
    exact hin j hj
  · intro j hj hjh
    rw [rd_set _ _ _ _ hh1, if_neg hjh]
    exact hout j hj hjh

end Oak.Stdlib.Intrusive.TreeBulk
