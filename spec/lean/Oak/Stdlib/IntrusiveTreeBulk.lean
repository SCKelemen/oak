import Oak.Stdlib.IntrusiveTreeBuild

/-!
# Oak.Stdlib.IntrusiveTreeBulk — `tree_clear_unlink` and `tree_find_batch`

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
- `tree_find_batch_spec`: for every hook array (no tree hypothesis), if
  `tree_find` returns for each key with fuel `d`, then with fuel
  `keys.size + d + 13` the batch returns, leaves the hook array unchanged
  and writes, at every index below `keys.size`, the hook `tree_find`
  returns for that key; `out` is unchanged from `keys.size` on.
  Hypotheses: `keys.size < 2 ^ 32` (a span length) and
  `keys.size ≤ out.size` (the precondition the package states).
  `find_char` and `tree_find_unique`: what `tree_find` returns is where
  the descent `fstep` stops, whatever the fuel. The lanes of a batch are
  that descent run side by side (`pass_loop`: one step in every lane;
  `passes_loop`: until no lane moves).
  `tree_find_batch_tree` instantiates it on a well-formed sorted tree with
  `tree_find_spec`: every output is a hook with the key when one exists
  and `NIL` otherwise.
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

/-! ## `tree_find_batch` -/

/-- The descent for `key` stops at `x`: the header, or a hook with the key. -/
def Done (ns : Array TreeNode) (h : UInt32) (key : UInt64) (x : UInt32) : Prop :=
  x = h ∨ key = (rd ns x).key

instance (ns : Array TreeNode) (h : UInt32) (key : UInt64) (x : UInt32) :
    Decidable (Done ns h key x) := by
  unfold Done
  infer_instance

/-- One step of the descent for `key`. -/
def fstep (ns : Array TreeNode) (h : UInt32) (key : UInt64) (x : UInt32) : UInt32 :=
  if Done ns h key x then x
  else if key < (rd ns x).key then (rd ns x).left else (rd ns x).right

/-- `n` steps. -/
def iter (f : UInt32 → UInt32) : Nat → UInt32 → UInt32
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_succ (f : UInt32 → UInt32) : ∀ (n : Nat) (x : UInt32),
    iter f (n + 1) x = f (iter f n x)
  | 0, _ => rfl
  | n + 1, x => by
    show iter f (n + 1) (f x) = f (iter f n (f x))
    exact iter_succ f n (f x)

theorem fstep_done {ns : Array TreeNode} {h : UInt32} {key : UInt64} {x : UInt32}
    (hd : Done ns h key x) : fstep ns h key x = x := by
  simp [fstep, hd]

theorem iter_stable {ns : Array TreeNode} {h : UInt32} {key : UInt64} {x : UInt32} {m : Nat}
    (hd : Done ns h key (iter (fstep ns h key) m x)) :
    ∀ k, m ≤ k → iter (fstep ns h key) k x = iter (fstep ns h key) m x := by
  intro k hk
  induction k with
  | zero =>
    have : m = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · rw [hmk]
    · rw [iter_succ, ih (by omega), fstep_done hd]

/-- The result of a descent that stopped at `x`. -/
def fres (h x : UInt32) : UInt32 := if x = h then NIL else x

theorem find_eq (ns : Array TreeNode) (h : UInt32) (key : UInt64) (x : UInt32) (s : Bool)
    (fuel : Nat) :
    tree_find.loop1 ns h key x s (fuel + 1) =
      if s = true then
        (if key = (rd ns x).key then tree_find.loop1 ns h key x false fuel
          else tree_find.loop1 ns h key
            (if key < (rd ns x).key then (rd ns x).left else (rd ns x).right)
            ((if key < (rd ns x).key then (rd ns x).left else (rd ns x).right) != h) fuel)
      else some (x, s) := by
  rw [tree_find.loop1]
  simp only [getD_rd]
  cases s <;> by_cases hk : key = (rd ns x).key <;> simp [hk]
  by_cases hlt : key < (rd ns x).key <;> simp [hlt]

theorem find_iter (ns : Array TreeNode) (h : UInt32) (key : UInt64) :
    ∀ (fuel : Nat) (x : UInt32) (s : Bool) (y : UInt32) (s' : Bool),
    tree_find.loop1 ns h key x s fuel = some (y, s') → (s = true → x ≠ h) →
    (s = false → Done ns h key x) →
    ∃ m, m < fuel ∧ y = iter (fstep ns h key) m x ∧ Done ns h key y := by
  intro fuel
  induction fuel with
  | zero => intro x s y s' e; simp [tree_find.loop1] at e
  | succ fuel ih =>
    intro x s y s' e hs1 hs2
    rw [find_eq] at e
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      exact ⟨0, by omega, by rw [← e.1]; rfl, by rw [← e.1]; exact hs2 rfl⟩
    | true =>
      have hxh := hs1 rfl
      rw [if_pos rfl] at e
      by_cases hk : key = (rd ns x).key
      · rw [if_pos hk] at e
        obtain ⟨m, hm, e1, e2⟩ := ih x false y s' e (by simp) (fun _ => Or.inr hk)
        exact ⟨m, by omega, e1, e2⟩
      · rw [if_neg hk] at e
        have hnd : ¬ Done ns h key x := fun hd => hd.elim hxh hk
        have hstep : fstep ns h key x =
            (if key < (rd ns x).key then (rd ns x).left else (rd ns x).right) := by
          simp [fstep, hnd]
        rw [← hstep] at e
        obtain ⟨m, hm, e1, e2⟩ := ih (fstep ns h key x) (fstep ns h key x != h) y s' e
          (by simp) (by intro hf; left; simpa using hf)
        exact ⟨m + 1, by omega, e1, e2⟩

/-- What `tree_find` returns: the descent from the root stopped within the
fuel, and the result is where it stopped. -/
theorem find_char {ns ns' : Array TreeNode} {h : UInt32} {key : UInt64} {d : Nat} {res : UInt32}
    (e : tree_find ns h key d = some (res, ns')) :
    ∃ m, m < d ∧ Done ns h key (iter (fstep ns h key) m (rd ns h).left) ∧
      res = fres h (iter (fstep ns h key) m (rd ns h).left) := by
  unfold tree_find at e
  simp only [getD_rd, bind, Option.bind, pure] at e
  rcases e1 : tree_find.loop1 ns h key (rd ns h).left ((rd ns h).left != h) d with _ | ⟨y, s'⟩
  · rw [e1] at e
    simp at e
  · rw [e1] at e
    simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨m, hm, ey, hd⟩ := find_iter ns h key d _ _ y s' e1 (by simp)
      (by intro hf; left; simpa using hf)
    exact ⟨m, hm, by rw [← ey]; exact hd, by rw [← ey, fres]; exact e.1.symm⟩

/-- The result of `tree_find` does not depend on the fuel. -/
theorem tree_find_unique {ns n1 n2 : Array TreeNode} {h : UInt32} {key : UInt64} {d1 d2 : Nat}
    {r1 r2 : UInt32} (e1 : tree_find ns h key d1 = some (r1, n1))
    (e2 : tree_find ns h key d2 = some (r2, n2)) : r1 = r2 := by
  obtain ⟨m1, _, hd1, rfl⟩ := find_char e1
  obtain ⟨m2, _, hd2, rfl⟩ := find_char e2
  rcases Nat.le_total m1 m2 with hle | hle
  · rw [iter_stable hd1 m2 hle]
  · rw [iter_stable hd2 m1 hle]

theorem getD_set32 (a : Array UInt32) (i j : Nat) (v : UInt32) (hi : i < a.size) :
    (a.setIfInBounds i v).getD j 0 = if j = i then v else a.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · have : ¬ i = j := fun e => hj e.symm
    simp [hj, this]

theorem succ_toNat {g w : UInt32} (hlt : g.toNat < w.toNat) : (g + 1).toNat = g.toNat + 1 := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have := UInt32.toNat_lt w
  rw [add_toNat (by rw [h1]; omega), h1]

/-! ### The lanes are set to the root -/

theorem init_eq (cur : Array UInt32) (root width g : UInt32) (fuel : Nat) :
    tree_find_batch.loop2 cur root width g (fuel + 1) =
      if g < width then
        tree_find_batch.loop2 (cur.setIfInBounds g.toNat root) root width (g + 1) fuel
      else some (cur, g) := by
  rw [tree_find_batch.loop2]
  by_cases hg : g < width <;> simp [hg]

theorem init_loop (root width : UInt32) (hw : width.toNat ≤ 8) :
    ∀ (fuel : Nat) (g : UInt32) (cur : Array UInt32), cur.size = 8 → g.toNat ≤ width.toNat →
    width.toNat - g.toNat < fuel →
    ∃ cur', tree_find_batch.loop2 cur root width g fuel = some (cur', width) ∧ cur'.size = 8 ∧
      (∀ j, g.toNat ≤ j → j < width.toNat → cur'.getD j 0 = root) ∧
      (∀ j, j < g.toNat → cur'.getD j 0 = cur.getD j 0) := by
  intro fuel
  induction fuel with
  | zero => intro g cur _ _ hf; omega
  | succ fuel ih =>
    intro g cur hsz hg hf
    rw [init_eq]
    by_cases hlt : g < width
    · have hltN := UInt32.lt_iff_toNat_lt.mp hlt
      have hg1 := succ_toNat hltN
      rw [if_pos hlt]
      obtain ⟨cur', e, hsz', ha, hb⟩ := ih (g + 1) (cur.setIfInBounds g.toNat root)
        (by simpa using hsz) (by omega) (by omega)
      refine ⟨cur', e, hsz', ?_, ?_⟩
      · intro j h1 h2
        by_cases hj : j = g.toNat
        · rw [hb j (by omega), getD_set32 _ _ _ _ (by omega), if_pos hj]
        · exact ha j (by omega) h2
      · intro j hj
        rw [hb j (by omega), getD_set32 _ _ _ _ (by omega), if_neg (by omega)]
    · rw [if_neg hlt]
      have hge : ¬ g.toNat < width.toNat := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
      have : g = width := UInt32.toNat_inj.mp (by omega)
      subst this
      exact ⟨cur, rfl, hsz, fun j a b => by omega, fun _ _ => rfl⟩

/-! ### One pass: every lane takes one step -/

theorem pass_eq (ns : Array TreeNode) (h : UInt32) (keys : Array UInt64) (cur : Array UInt32)
    (base width g active : UInt32) (fuel : Nat) :
    tree_find_batch.loop4 ns h keys cur base width g active (fuel + 1) =
      if g < width then
        (if Done ns h (keys.getD (base + g).toNat 0) (cur.getD g.toNat 0) then
          tree_find_batch.loop4 ns h keys cur base width (g + 1) active fuel
        else tree_find_batch.loop4 ns h keys
          (cur.setIfInBounds g.toNat
            (fstep ns h (keys.getD (base + g).toNat 0) (cur.getD g.toNat 0)))
          base width (g + 1) (active + 1) fuel)
      else some (cur, g, active) := by
  rw [tree_find_batch.loop4]
  simp only [getD_rd]
  generalize cur.getD g.toNat 0 = x
  generalize keys.getD (base + g).toNat 0 = key
  by_cases hg : g < width
  · by_cases hx : x = h
    · simp [hg, hx, Done]
    · by_cases hk : key = (rd ns x).key
      · simp [hg, hx, hk, Done]
      · simp [hg, hx, hk, Done, fstep]
        by_cases hlt : key < (rd ns x).key <;> simp [hlt]
  · simp [hg]

theorem pass_loop (ns : Array TreeNode) (h : UInt32) (keys : Array UInt64) (base width : UInt32)
    (hw : width.toNat ≤ 8) (hb : base.toNat + width.toNat < 4294967296) :
    ∀ (fuel : Nat) (g : UInt32) (cur : Array UInt32) (active : UInt32), cur.size = 8 →
    g.toNat ≤ width.toNat → width.toNat - g.toNat < fuel → active.toNat ≤ g.toNat →
    ∃ cur' act', tree_find_batch.loop4 ns h keys cur base width g active fuel =
        some (cur', width, act') ∧ cur'.size = 8 ∧
      (∀ j, g.toNat ≤ j → j < width.toNat →
        cur'.getD j 0 = fstep ns h (keys.getD (base.toNat + j) 0) (cur.getD j 0)) ∧
      (∀ j, j < g.toNat → cur'.getD j 0 = cur.getD j 0) ∧
      active.toNat ≤ act'.toNat ∧
      (act'.toNat = active.toNat ↔ ∀ j, g.toNat ≤ j → j < width.toNat →
        Done ns h (keys.getD (base.toNat + j) 0) (cur.getD j 0)) := by
  intro fuel
  induction fuel with
  | zero => intro g cur active _ _ hf; omega
  | succ fuel ih =>
    intro g cur active hsz hg hf hact
    rw [pass_eq]
    by_cases hlt : g < width
    · have hltN := UInt32.lt_iff_toNat_lt.mp hlt
      have hg1 := succ_toNat hltN
      have hbg : (base + g).toNat = base.toNat + g.toNat := add_toNat (by omega)
      rw [if_pos hlt, hbg]
      by_cases hd : Done ns h (keys.getD (base.toNat + g.toNat) 0) (cur.getD g.toNat 0)
      · rw [if_pos hd]
        obtain ⟨cur', act', e, hsz', ha, hb', h1, h3⟩ :=
          ih (g + 1) cur active hsz (by omega) (by omega) (by omega)
        refine ⟨cur', act', e, hsz', ?_, ?_, h1, ?_⟩
        · intro j a b
          by_cases hj : j = g.toNat
          · rw [hb' j (by omega), hj, fstep_done hd]
          · exact ha j (by omega) b
        · intro j hj
          exact hb' j (by omega)
        · rw [h3]
          constructor
          · intro H j a b
            by_cases hj : j = g.toNat
            · rw [hj]; exact hd
            · exact H j (by omega) b
          · intro H j a b
            exact H j (by omega) b
      · rw [if_neg hd]
        have ha1 : (active + 1).toNat = active.toNat + 1 := by
          have h1 : (1 : UInt32).toNat = 1 := rfl
          rw [add_toNat (by rw [h1]; omega), h1]
        obtain ⟨cur', act', e, hsz', ha, hb', h1, h3⟩ :=
          ih (g + 1) (cur.setIfInBounds g.toNat
            (fstep ns h (keys.getD (base.toNat + g.toNat) 0) (cur.getD g.toNat 0))) (active + 1)
            (by simpa using hsz) (by omega) (by omega) (by omega)
        refine ⟨cur', act', e, hsz', ?_, ?_, by omega, ?_⟩
        · intro j a b
          by_cases hj : j = g.toNat
          · rw [hb' j (by omega), getD_set32 _ _ _ _ (by omega), if_pos hj, hj]
          · rw [ha j (by omega) b, getD_set32 _ _ _ _ (by omega), if_neg hj]
        · intro j hj
          rw [hb' j (by omega), getD_set32 _ _ _ _ (by omega), if_neg (by omega)]
        · constructor
          · intro H
            omega
          · intro H
            exact absurd (H g.toNat (Nat.le_refl _) hltN) hd
    · rw [if_neg hlt]
      have hge : ¬ g.toNat < width.toNat := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
      have : g = width := UInt32.toNat_inj.mp (by omega)
      subst this
      exact ⟨cur, active, rfl, hsz, fun j a b => by omega, fun _ _ => rfl, Nat.le_refl _,
        ⟨fun _ j a b => by omega, fun _ => rfl⟩⟩

/-! ### Passes until no lane moves -/

theorem passes_eq (ns : Array TreeNode) (h : UInt32) (keys : Array UInt64) (cur : Array UInt32)
    (base width g active : UInt32) (fuel : Nat) :
    tree_find_batch.loop3 ns h keys cur base width g active (fuel + 1) =
      if active ≠ 0 then
        (tree_find_batch.loop4 ns h keys cur base width 0 0 fuel).bind (fun r =>
          tree_find_batch.loop3 ns h keys r.1 base width r.2.1 r.2.2 fuel)
      else some (cur, g, active) := by
  rw [tree_find_batch.loop3]
  by_cases ha : active = 0
  · simp [ha]
  · simp only [bne_iff_ne, ne_eq, ha, not_false_eq_true, ↓reduceIte]
    rfl

theorem passes_loop (ns : Array TreeNode) (h : UInt32) (keys : Array UInt64)
    (base width root : UInt32) (hw : width.toNat ≤ 8)
    (hb : base.toNat + width.toNat < 4294967296) (D : Nat)
    (hD : ∀ j, j < width.toNat → Done ns h (keys.getD (base.toNat + j) 0)
      (iter (fstep ns h (keys.getD (base.toNat + j) 0)) D root)) :
    ∀ (fuel m : Nat) (cur : Array UInt32) (g active : UInt32), cur.size = 8 →
      (∀ j, j < width.toNat →
        cur.getD j 0 = iter (fstep ns h (keys.getD (base.toNat + j) 0)) m root) →
      (active = 0 → ∀ j, j < width.toNat →
        Done ns h (keys.getD (base.toNat + j) 0) (cur.getD j 0)) →
      1 ≤ fuel → (active ≠ 0 → D - m + 11 ≤ fuel) →
      ∃ cur' g', tree_find_batch.loop3 ns h keys cur base width g active fuel =
          some (cur', g', 0) ∧ cur'.size = 8 ∧
        ∀ j, j < width.toNat →
          cur'.getD j 0 = iter (fstep ns h (keys.getD (base.toNat + j) 0)) D root := by
  intro fuel
  induction fuel with
  | zero => intro m cur g active _ _ _ hf; omega
  | succ fuel ih =>
    intro m cur g active hsz hcur hact hf1 hf
    have z0 : (0 : UInt32).toNat = 0 := rfl
    rw [passes_eq]
    by_cases ha : active = 0
    · rw [if_neg (fun hne => hne ha)]
      refine ⟨cur, g, by rw [ha], hsz, ?_⟩
      intro j hj
      have hdj := hact ha j hj
      rw [hcur j hj] at hdj ⊢
      rcases Nat.le_total m D with hle | hle
      · exact (iter_stable hdj D hle).symm
      · exact iter_stable (hD j hj) m hle
    · rw [if_pos ha]
      have hfa := hf ha
      obtain ⟨cur1, act1, e1, hsz1, hc1, _, _, hiff⟩ :=
        pass_loop ns h keys base width hw hb fuel 0 cur 0 hsz (by rw [z0]; omega)
          (by rw [z0]; omega) (by rw [z0]; omega)
      rw [e1]
      simp only [Option.bind_some]
      have hcur1 : ∀ j, j < width.toNat →
          cur1.getD j 0 = iter (fstep ns h (keys.getD (base.toNat + j) 0)) (m + 1) root := by
        intro j hj
        rw [hc1 j (by rw [z0]; omega) hj, hcur j hj, iter_succ]
      have hdone1 : act1 = 0 → ∀ j, j < width.toNat →
          Done ns h (keys.getD (base.toNat + j) 0) (cur1.getD j 0) := by
        intro ha1 j hj
        have hdj := hiff.mp (by rw [ha1]) j (by rw [z0]; omega) hj
        rw [hc1 j (by rw [z0]; omega) hj, fstep_done hdj]
        exact hdj
      refine ih (m + 1) cur1 width act1 hsz1 hcur1 hdone1 (by omega) ?_
      intro ha1
      have hm : m < D := by
        apply Classical.byContradiction
        intro hge
        apply ha1
        apply UInt32.toNat_inj.mp
        refine hiff.mpr ?_
        intro j _ hj
        rw [hcur j hj, iter_stable (hD j hj) m (by omega)]
        exact hD j hj
      omega

/-! ### The results are written -/

theorem out_eq (h : UInt32) (out cur : Array UInt32) (base width g : UInt32) (fuel : Nat) :
    tree_find_batch.loop5 h out cur base width g (fuel + 1) =
      if g < width then
        tree_find_batch.loop5 h
          (out.setIfInBounds (base + g).toNat (fres h (cur.getD g.toNat 0))) cur base width
          (g + 1) fuel
      else some (out, g) := by
  rw [tree_find_batch.loop5]
  generalize cur.getD g.toNat 0 = x
  by_cases hg : g < width <;> simp [hg, fres]

theorem out_loop (h : UInt32) (cur : Array UInt32) (base width : UInt32)
    (hb : base.toNat + width.toNat < 4294967296) :
    ∀ (fuel : Nat) (g : UInt32) (out : Array UInt32), base.toNat + width.toNat ≤ out.size →
    g.toNat ≤ width.toNat → width.toNat - g.toNat < fuel →
    ∃ out', tree_find_batch.loop5 h out cur base width g fuel = some (out', width) ∧
      out'.size = out.size ∧
      ∀ k, out'.getD k 0 =
        if base.toNat + g.toNat ≤ k ∧ k < base.toNat + width.toNat then
          fres h (cur.getD (k - base.toNat) 0)
        else out.getD k 0 := by
  intro fuel
  induction fuel with
  | zero => intro g out _ _ hf; omega
  | succ fuel ih =>
    intro g out ho hg hf
    rw [out_eq]
    by_cases hlt : g < width
    · have hltN := UInt32.lt_iff_toNat_lt.mp hlt
      have hg1 := succ_toNat hltN
      have hbg : (base + g).toNat = base.toNat + g.toNat := add_toNat (by omega)
      rw [if_pos hlt, hbg]
      obtain ⟨out', e, hsz', hres⟩ := ih (g + 1)
        (out.setIfInBounds (base.toNat + g.toNat) (fres h (cur.getD g.toNat 0)))
        (by simpa using ho) (by omega) (by omega)
      refine ⟨out', e, by simpa using hsz', ?_⟩
      intro k
      rw [hres k, hg1, getD_set32 _ _ _ _ (by omega)]
      by_cases hk : k = base.toNat + g.toNat
      · rw [if_neg (by omega), if_pos hk, if_pos (by omega), hk, Nat.add_sub_cancel_left]
      · rw [if_neg hk]
        by_cases hk2 : base.toNat + (g.toNat + 1) ≤ k ∧ k < base.toNat + width.toNat
        · rw [if_pos hk2, if_pos (by omega)]
        · rw [if_neg hk2, if_neg (by omega)]
    · rw [if_neg hlt]
      have hge : ¬ g.toNat < width.toNat := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
      have : g = width := UInt32.toNat_inj.mp (by omega)
      subst this
      exact ⟨out, rfl, rfl, fun k => by rw [if_neg (by omega)]⟩

/-! ### The batches -/

theorem batch_loop (ns : Array TreeNode) (h : UInt32) (keys : Array UInt64) (n root : UInt32)
    (D : Nat) (hn : n.toNat = keys.size)
    (hD : ∀ k, k < keys.size →
      Done ns h (keys.getD k 0) (iter (fstep ns h (keys.getD k 0)) D root)) :
    ∀ (fuel : Nat) (base : UInt32) (out cur : Array UInt32), cur.size = 8 →
      base.toNat ≤ keys.size → keys.size ≤ out.size →
      (keys.size - base.toNat) + D + 13 ≤ fuel →
      ∃ out' cur' base', tree_find_batch.loop1 ns h keys out n cur root base fuel =
          some (out', cur', base') ∧ out'.size = out.size ∧
        ∀ k, out'.getD k 0 =
          if base.toNat ≤ k ∧ k < keys.size then
            fres h (iter (fstep ns h (keys.getD k 0)) D root)
          else out.getD k 0 := by
  intro fuel
  induction fuel with
  | zero => intro base out cur _ _ _ hf; omega
  | succ fuel ih =>
    intro base out cur hsz hbase ho hf
    have z0 : (0 : UInt32).toNat = 0 := rfl
    have hnlt := UInt32.toNat_lt n
    by_cases hlt : base < n
    · have hltN := UInt32.lt_iff_toNat_lt.mp hlt
      rw [hn] at hltN
      obtain ⟨W, hW⟩ : ∃ W, W = (if n - base < 8 then n - base else 8) := ⟨_, rfl⟩
      have hsub : (n - base).toNat = keys.size - base.toNat := by
        rw [sub_toNat (by omega), hn]
      have h8 : (8 : UInt32).toNat = 8 := rfl
      have hWN : 1 ≤ W.toNat ∧ W.toNat ≤ 8 ∧ base.toNat + W.toNat ≤ keys.size := by
        by_cases hc : n - base < 8
        · have hcN := UInt32.lt_iff_toNat_lt.mp hc
          rw [hW, if_pos hc, hsub]
          rw [hsub, h8] at hcN
          omega
        · have hcN : ¬ (n - base).toNat < (8 : UInt32).toNat :=
            fun hc2 => hc (UInt32.lt_iff_toNat_lt.mpr hc2)
          rw [hW, if_neg hc, h8]
          rw [hsub, h8] at hcN
          omega
      obtain ⟨hW1, hW8, hWk⟩ := hWN
      have hb : base.toNat + W.toNat < 4294967296 := by omega
      have hbW : (base + W).toNat = base.toNat + W.toNat := add_toNat hb
      obtain ⟨cur2, e2, hsz2, hc2, _⟩ := init_loop root W hW8 fuel 0 cur hsz (by rw [z0]; omega)
        (by rw [z0]; omega)
      have hW0 : W ≠ 0 := fun e => by rw [e, z0] at hW1; omega
      obtain ⟨cur3, g3, e3, hsz3, hc3⟩ := passes_loop ns h keys base W root hW8 hb D
        (fun j hj => hD (base.toNat + j) (by omega)) fuel 0 cur2 W W hsz2
        (fun j hj => hc2 j (by rw [z0]; omega) hj) (fun e => absurd e hW0) (by omega)
        (fun _ => by omega)
      obtain ⟨out5, e5, hsz5, hres5⟩ := out_loop h cur3 base W hb fuel 0 out (by omega)
        (by rw [z0]; omega) (by rw [z0]; omega)
      obtain ⟨out', cur', base', e, hsz', hres⟩ := ih (base + W) out5 cur3 hsz3
        (by rw [hbW]; omega) (by rw [hsz5]; exact ho) (by rw [hbW]; omega)
      refine ⟨out', cur', base', ?_, hsz'.trans hsz5, ?_⟩
      · rw [tree_find_batch.loop1]
        simp only [hlt, decide_true, ↓reduceIte, decide_eq_true_eq, ← hW, e2, bind, Option.bind,
          e3, e5]
        exact e
      · intro k
        rw [hres k, hbW]
        by_cases hk1 : base.toNat + W.toNat ≤ k ∧ k < keys.size
        · rw [if_pos hk1, if_pos (by omega)]
        · rw [if_neg hk1, hres5 k, z0]
          by_cases hk2 : base.toNat + 0 ≤ k ∧ k < base.toNat + W.toNat
          · rw [if_pos hk2, if_pos (by omega), hc3 (k - base.toNat) (by omega),
              show base.toNat + (k - base.toNat) = k by omega]
          · rw [if_neg hk2, if_neg (by omega)]
    · have hge : ¬ base.toNat < n.toNat := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
      refine ⟨out, cur, base, ?_, rfl, fun k => by rw [if_neg (by omega)]⟩
      rw [tree_find_batch.loop1]
      simp [hlt]

/-- **`tree_find_batch` writes what `tree_find` returns.** For every hook
array: if `tree_find` returns `r k` for `keys[k]` with fuel `d`, for every
`k`, then with fuel `keys.size + d + 13` the batch returns, leaves the hook
array unchanged, and `out[k]` is `r k` for every `k` below `keys.size`;
`out` is unchanged from `keys.size` on. `keys.size ≤ out.size` is the
precondition the package states. -/
theorem tree_find_batch_spec {ns : Array TreeNode} {h : UInt32} {keys : Array UInt64}
    {out : Array UInt32} (hk : keys.size < 4294967296) (ho : keys.size ≤ out.size) (d : Nat)
    (r : Nat → UInt32)
    (hfind : ∀ k, k < keys.size → tree_find ns h (keys.getD k 0) d = some (r k, ns))
    (fuel : Nat) (hf : keys.size + d + 13 ≤ fuel) :
    ∃ out', tree_find_batch ns h keys out fuel = some ((), ns, out') ∧ out'.size = out.size ∧
      (∀ k, k < keys.size → out'.getD k 0 = r k) ∧
      (∀ k, keys.size ≤ k → out'.getD k 0 = out.getD k 0) := by
  have z0 : (0 : UInt32).toNat = 0 := rfl
  have hn : keys.size.toUInt32.toNat = keys.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hk
  have hD : ∀ k, k < keys.size → Done ns h (keys.getD k 0)
      (iter (fstep ns h (keys.getD k 0)) d (rd ns h).left) ∧
      r k = fres h (iter (fstep ns h (keys.getD k 0)) d (rd ns h).left) := by
    intro k hk'
    obtain ⟨m, hm, hd, hr⟩ := find_char (hfind k hk')
    rw [iter_stable hd d (by omega)]
    exact ⟨hd, hr⟩
  obtain ⟨out', cur', base', e, hsz', hres⟩ :=
    batch_loop ns h keys keys.size.toUInt32 (rd ns h).left d hn (fun k hk' => (hD k hk').1) fuel 0
      out (Array.replicate 8 0) (by simp) (by rw [z0]; omega) ho (by rw [z0]; omega)
  refine ⟨out', ?_, hsz', ?_, ?_⟩
  · unfold tree_find_batch
    simp only [getD_rd, e, bind, Option.bind, pure]
  · intro k hk'
    rw [hres k, if_pos ⟨by rw [z0]; omega, hk'⟩, (hD k hk').2]
  · intro k hk'
    rw [hres k, if_neg (by omega)]

/-- **`tree_find_batch` on a sorted tree.** Every output is what
`tree_find` returns for its key (with any fuel above the height), hence a
hook with the key when one exists and `NIL` otherwise. -/
theorem tree_find_batch_tree {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) {keys : Array UInt64} {out : Array UInt32}
    (hk : keys.size < 4294967296) (ho : keys.size ≤ out.size) (fuel : Nat)
    (hf : keys.size + t.height + 14 ≤ fuel) :
    ∃ out', tree_find_batch ns h keys out fuel = some ((), ns, out') ∧ out'.size = out.size ∧
      (∀ k, k < keys.size → ∀ f, t.height < f →
        tree_find ns h (keys.getD k 0) f = some (out'.getD k 0, ns)) ∧
      (∀ k, k < keys.size →
        (out'.getD k 0 = NIL ∧ ∀ j ∈ t.inorder, (rd ns j).key ≠ keys.getD k 0) ∨
        (out'.getD k 0 ∈ t.inorder ∧ (rd ns (out'.getD k 0)).key = keys.getD k 0)) ∧
      (∀ k, keys.size ≤ k → out'.getD k 0 = out.getD k 0) := by
  obtain ⟨r, hr⟩ : ∃ r : Nat → UInt32, ∀ k,
      r k = ((tree_find ns h (keys.getD k 0) (t.height + 1)).map (fun v => v.1)).getD 0 :=
    ⟨_, fun _ => rfl⟩
  have hfind : ∀ k, k < keys.size →
      tree_find ns h (keys.getD k 0) (t.height + 1) = some (r k, ns) := by
    intro k _
    obtain ⟨res, e, _⟩ := tree_find_spec ht hso (keys.getD k 0) (t.height + 1) (by omega)
    rw [hr k, e]
    rfl
  obtain ⟨out', e, hsz', hin, hout⟩ :=
    tree_find_batch_spec hk ho (t.height + 1) r hfind fuel (by omega)
  refine ⟨out', e, hsz', ?_, ?_, hout⟩
  · intro k hk' f hf'
    obtain ⟨res, e2, _⟩ := tree_find_spec ht hso (keys.getD k 0) f hf'
    rw [hin k hk', ← tree_find_unique e2 (hfind k hk')]
    exact e2
  · intro k hk'
    obtain ⟨res, e2, hres⟩ := tree_find_spec ht hso (keys.getD k 0) (t.height + 1) (by omega)
    rw [hin k hk', ← tree_find_unique e2 (hfind k hk')]
    exact hres

end Oak.Stdlib.Intrusive.TreeBulk
