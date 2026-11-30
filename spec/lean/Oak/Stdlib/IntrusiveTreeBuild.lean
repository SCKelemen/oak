import Oak.Stdlib.IntrusiveTreeColoring
import Oak.Stdlib.IntrusiveTreeValidate

/-!
# Oak.Stdlib.IntrusiveTreeBuild — `rb_build_sorted` refines the median-split tree

`rb_build_sorted` (`stdlib/intrusive_bulk.oak`) links a run of hooks into an
empty tree in one preorder walk, without comparisons or rotations. This
file proves, for the *extracted* function and every hook array, that the
result is the tree `build order 0 n`: the root of every subtree is the
median of its run.

## What is proved

- `build`, `run`, `inorder_build`: the median-split tree of a run and its
  in-order sequence, which is the run.
- `painted_colored`: a median-split tree whose hooks at depth greater than
  `full` are red and the others black, with `2 ^ full ≤ n + 1 <
  2 ^ (full + 1)`, satisfies the red-black coloring invariant.
- `tree_bits_spec`: `tree_bits m` is the bit length of `m`.
- `walk`: the loop of `rb_build_sorted`, started at a pending hook (its run
  bounds in its child fields, its depth in its balance word), builds the
  subtree of that run and continues with the step that follows the
  subtree. By strong induction on the length of the run.
- `rb_build_sorted_spec`: for a nonempty run of distinct hooks in range,
  none of them the header, with total weight below `2 ^ 32`, the call
  returns, and the result is a well-formed tree whose in-order sequence is
  the run, with exact counts, cached first element and size, and the
  red-black coloring; hooks outside the run other than the header are
  untouched, and keys and weights of the run are kept. Fuel: `n + 34`
  (one iteration per hook, and the climb is bounded by the height, at most
  32).

The hooks of the run need not be unlinked or initialized: every link,
balance word and count of a hook of the run is overwritten. The header's
balance word and count are not written, so they must be zero beforehand
(they are after `tree_init`). The total weight bound is needed for the
count invariant without overflow and is not checked by the code.
-/

namespace Oak.Stdlib.Intrusive.TreeBuild

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring

/-! ## The median-split tree -/

/-- The median-split tree of the run `order[lo .. lo + m)`. -/
def build (order : Array UInt32) (lo m : Nat) : T :=
  if m = 0 then .nil
  else .node (build order lo (m / 2)) (order.getD (lo + m / 2) 0)
    (build order (lo + m / 2 + 1) (m - 1 - m / 2))
termination_by m
decreasing_by all_goals omega

theorem build_zero (order : Array UInt32) (lo : Nat) : build order lo 0 = .nil := by
  rw [build]; rfl

theorem build_pos (order : Array UInt32) (lo : Nat) {m : Nat} (hm : m ≠ 0) :
    build order lo m = .node (build order lo (m / 2)) (order.getD (lo + m / 2) 0)
      (build order (lo + m / 2 + 1) (m - 1 - m / 2)) := by
  rw [build]; simp [hm]

/-- The run `order[lo .. lo + m)`. -/
def run (order : Array UInt32) (lo m : Nat) : List UInt32 :=
  (List.range' lo m).map (fun k => order.getD k 0)

theorem run_split (order : Array UInt32) (lo : Nat) {m : Nat} (hm : m ≠ 0) :
    run order lo m = run order lo (m / 2) ++ order.getD (lo + m / 2) 0 ::
      run order (lo + m / 2 + 1) (m - 1 - m / 2) := by
  have e : m = m / 2 + (1 + (m - 1 - m / 2)) := by omega
  conv => lhs; rw [e]
  unfold run
  rw [← List.range'_append_1, ← List.range'_append_1]
  simp [List.range'_one]

theorem inorder_build (order : Array UInt32) : ∀ (m lo : Nat),
    (build order lo m).inorder = run order lo m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro lo
    by_cases hm : m = 0
    · subst hm
      rw [build_zero]
      rfl
    · rw [build_pos order lo hm, run_split order lo hm]
      simp only [T.inorder]
      rw [ih (m / 2) (by omega), ih (m - 1 - m / 2) (by omega)]

theorem mem_run {order : Array UInt32} {lo m : Nat} {j : UInt32} :
    j ∈ run order lo m ↔ ∃ k, lo ≤ k ∧ k < lo + m ∧ order.getD k 0 = j := by
  unfold run
  simp only [List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, e⟩; exact ⟨k, h1, h2, e⟩
  · rintro ⟨k, h1, h2, e⟩; exact ⟨k, ⟨h1, h2⟩, e⟩

theorem run_all (order : Array UInt32) : run order 0 order.size = order.toList := by
  apply List.ext_getElem
  · simp [run]
  · intro k h1 h2
    simp only [run, List.length_map, List.length_range'] at h1
    simp [run, Array.getD_eq_getD_getElem?, h1]

theorem height_build_le (order : Array UInt32) : ∀ (m lo : Nat),
    (build order lo m).height ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro lo
    by_cases hm : m = 0
    · subst hm
      rw [build_zero]
      exact Nat.le_refl _
    · rw [build_pos order lo hm]
      simp only [T.height]
      have h1 := ih (m / 2) (by omega) lo
      have h2 := ih (m - 1 - m / 2) (by omega) (lo + m / 2 + 1)
      omega

/-- A median-split tree of fewer than `2 ^ (k + 1)` hooks has height at
most `k + 1`. -/
theorem height_build (order : Array UInt32) : ∀ (k m lo : Nat), m + 1 ≤ 2 ^ (k + 1) →
    (build order lo m).height ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro m lo hm
    have := height_build_le order m lo
    omega
  | succ k ih =>
    intro m lo hm
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    by_cases hm0 : m = 0
    · subst hm0
      rw [build_zero]
      simp [T.height]
    · rw [build_pos order lo hm0]
      simp only [T.height]
      have h1 := ih (m / 2) lo (by omega)
      have h2 := ih (m - 1 - m / 2) (lo + m / 2 + 1) (by omega)
      omega

/-! ## The coloring of a median-split tree -/

/-- Hooks at depth greater than `full` are red (1), the others black (0);
the root of the tree is at depth `d`. -/
def Painted (ns : Array TreeNode) (full : Nat) : Nat → T → Prop
  | _, .nil => True
  | d, .node l i r => (rd ns i).meta_ = (if d > full then 1 else 0) ∧
      Painted ns full (d + 1) l ∧ Painted ns full (d + 1) r

theorem painted_congr {ns ns' : Array TreeNode} {full : Nat} : ∀ {s : T} {d : Nat},
    (∀ j ∈ s.inorder, (rd ns' j).meta_ = (rd ns j).meta_) → Painted ns full d s →
      Painted ns' full d s := by
  intro s
  induction s with
  | nil => intro _ _ _; trivial
  | node l i r ihl ihr =>
    intro d hm hp
    simp only [Painted] at hp ⊢
    rw [hm i (by simp [T.inorder])]
    exact ⟨hp.1, ihl (fun j hj => hm j (by simp [T.inorder, hj])) hp.2.1,
      ihr (fun j hj => hm j (by simp [T.inorder, hj])) hp.2.2⟩

/-- A median-split tree of `m` hooks with `2 ^ k - 1 ≤ m ≤ 2 ^ (k + 1) - 1`
has every missing child `k` or `k + 1` levels below its root. Painting the
levels beyond `full = d + k - 1` red makes it a red-black subtree of black
height `k`, black-rooted when `k ≥ 1`. -/
theorem painted_colored {ns : Array TreeNode} {order : Array UInt32} {full : Nat} :
    ∀ (k m lo d : Nat), 2 ^ k ≤ m + 1 → m + 1 ≤ 2 ^ (k + 1) → d + k = full + 1 →
      Painted ns full d (build order lo m) →
      Colored ns (build order lo m) ∧ bh ns (build order lo m) = k ∧
        (1 ≤ k → Black ns (build order lo m)) := by
  intro k
  induction k with
  | zero =>
    intro m lo d h1 h2 hd hp
    by_cases hm : m = 0
    · subst hm
      rw [build_zero]
      exact ⟨trivial, rfl, fun _ => trivial⟩
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [build_pos order lo (by omega)] at hp ⊢
      simp only [show 1 / 2 = 0 from rfl, show 1 - 1 - 0 = 0 from rfl, build_zero] at hp ⊢
      simp only [Painted] at hp
      have hmeta : (rd ns (order.getD (lo + 0) 0)).meta_ = 1 := by
        rw [hp.1, if_pos (by omega)]
      refine ⟨?_, ?_, fun hk => by omega⟩
      · rw [colored_node]
        exact ⟨Or.inr ⟨hmeta, trivial, trivial⟩, rfl, trivial, trivial⟩
      · rw [bh_node, hmeta]
        rfl
  | succ k ih =>
    intro m lo d h1 h2 hd hp
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpow2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hm : m ≠ 0 := by omega
    rw [build_pos order lo hm] at hp ⊢
    simp only [Painted] at hp
    have hmeta : (rd ns (order.getD (lo + m / 2) 0)).meta_ = 0 := by
      rw [hp.1, if_neg (by omega)]
    obtain ⟨cl, bl, _⟩ := ih (m / 2) lo (d + 1) (by omega) (by omega) (by omega) hp.2.1
    obtain ⟨cr, br, _⟩ := ih (m - 1 - m / 2) (lo + m / 2 + 1) (d + 1) (by omega) (by omega)
      (by omega) hp.2.2
    refine ⟨?_, ?_, fun _ => ?_⟩
    · rw [colored_node]
      exact ⟨Or.inl hmeta, by rw [bl, br], cl, cr⟩
    · rw [bh_node, hmeta, bl]
      rfl
    · rw [black_node]
      exact hmeta

/-! ## `tree_bits` -/

theorem shr1_toNat (a : UInt32) : (a >>> (1 : UInt32)).toNat = a.toNat / 2 := by
  rw [UInt32.toNat_shiftRight]
  rfl

theorem bits_loop : ∀ (k : Nat) (x b : UInt32) (fuel : Nat), x.toNat < 2 ^ k → k < fuel →
    k ≤ 32 → ∃ r : UInt32, tree_bits.loop1 b x fuel = some (b + r, 0) ∧ r.toNat ≤ k ∧
      (x.toNat = 0 → r = 0) ∧
      (x.toNat ≠ 0 → 2 ^ r.toNat ≤ 2 * x.toNat ∧ x.toNat < 2 ^ r.toNat) := by
  intro k
  induction k with
  | zero =>
    intro x b fuel hx hf _
    have hx0 : x = 0 := UInt32.toNat_inj.mp (by simpa using hx)
    subst hx0
    cases fuel with
    | zero => omega
    | succ fuel =>
      exact ⟨0, by simp [tree_bits.loop1], by simp, fun _ => rfl, fun hne => absurd rfl hne⟩
  | succ k ih =>
    intro x b fuel hx hf hk
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨0, by simp [tree_bits.loop1], by simp, fun _ => rfl, fun hne => absurd rfl hne⟩
      · have hxn : x.toNat ≠ 0 := fun e => hx0 (UInt32.toNat_inj.mp e)
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        obtain ⟨r, e, hr, hr0, hrx⟩ := ih (x >>> 1) (b + 1) fuel (by rw [shr1_toNat]; omega)
          (by omega) (by omega)
        have h1 : (1 : UInt32).toNat = 1 := rfl
        have hsum : ((1 : UInt32) + r).toNat = 1 + r.toNat :=
          add_toNat (by rw [h1]; omega)
        refine ⟨1 + r, ?_, by rw [hsum]; omega, fun e0 => absurd e0 hxn, fun _ => ?_⟩
        · unfold tree_bits.loop1
          simp only [bne_iff_ne, ne_eq, hx0, not_false_eq_true, ↓reduceIte]
          rw [e, UInt32.add_assoc]
        · rw [hsum]
          have hpr : 2 ^ (1 + r.toNat) = 2 * 2 ^ r.toNat := by
            rw [Nat.add_comm, Nat.pow_succ]; omega
          rw [hpr]
          by_cases hh : (x >>> 1).toNat = 0
          · rw [hr0 hh]
            rw [shr1_toNat] at hh
            have hx1 : x.toNat = 1 := by omega
            rw [hx1]
            decide
          · obtain ⟨h3, h4⟩ := hrx hh
            rw [shr1_toNat] at h3 h4
            omega

/-- `tree_bits m` is the bit length of `m`. -/
theorem tree_bits_spec (m : UInt32) (hm : m ≠ 0) (fuel : Nat) (hf : 32 < fuel) :
    ∃ r : UInt32, tree_bits m fuel = some r ∧ 1 ≤ r.toNat ∧ r.toNat ≤ 32 ∧
      2 ^ r.toNat ≤ 2 * m.toNat ∧ m.toNat < 2 ^ r.toNat := by
  obtain ⟨r, e, hr, _, hx⟩ := bits_loop 32 m 0 fuel (UInt32.toNat_lt m) hf (by omega)
  have hmn : m.toNat ≠ 0 := fun e => hm (UInt32.toNat_inj.mp e)
  obtain ⟨h1, h2⟩ := hx hmn
  refine ⟨r, ?_, ?_, hr, h1, h2⟩
  · simp [tree_bits, e]
  · rcases Nat.eq_zero_or_pos r.toNat with h0 | h0
    · rw [h0] at h2
      omega
    · exact h0

/-! ## The loop of `rb_build_sorted`, in pieces -/

/-- The step after a finished subtree rooted at `child` with parent `p`:
verbatim the innermost branch of the loop. -/
def up (nodes : Array TreeNode) (h child p : UInt32) (fuel : Nat) :
    Option (Array TreeNode × UInt32) := do
  let nodes ← (if (p != h) then (do
      let nodes := nodes.setIfInBounds p.toNat { (nodes.getD p.toNat (default : TreeNode)) with count := ((nodes.getD p.toNat (default : TreeNode)).count + (nodes.getD child.toNat (default : TreeNode)).count) }
      pure nodes)
    else (do
      pure nodes))
  let (nodes, _, p) ← rb_build_sorted.loop2 nodes h child p fuel
  let x := (if (p == h) then h else (nodes.getD p.toNat (default : TreeNode)).right)
  pure (nodes, x)

/-- A hook made pending: its parent, its run bounds and its depth. -/
def pend (ns : Array TreeNode) (c x lo hi d : UInt32) : Array TreeNode :=
  upd (upd (upd (upd ns c (fun n => { n with parent := x })) c (fun n => { n with left := lo }))
    c (fun n => { n with right := hi })) c (fun n => { n with meta_ := d })

theorem size_pend (ns : Array TreeNode) (c x lo hi d : UInt32) :
    (pend ns c x lo hi d).size = ns.size := by
  simp [pend, size_upd]

theorem rd_pend (ns : Array TreeNode) (c x lo hi d j : UInt32) (hc : c.toNat < ns.size) :
    rd (pend ns c x lo hi d) j =
      if j = c then { rd ns c with parent := x, left := lo, right := hi, meta_ := d }
      else rd ns j := by
  simp only [pend, rd_upd, size_upd, hc, ↓reduceIte]
  by_cases hj : j = c <;> simp [hj]

/-- A hook expanded: its child links, its color and its own weight as its
count. -/
def fin (ns : Array TreeNode) (x l r col : UInt32) : Array TreeNode :=
  upd (upd (upd (upd ns x (fun n => { n with left := l })) x (fun n => { n with right := r }))
    x (fun n => { n with meta_ := col })) x (fun n => { n with count := n.weight })

theorem size_fin (ns : Array TreeNode) (x l r col : UInt32) :
    (fin ns x l r col).size = ns.size := by
  simp [fin, size_upd]

theorem rd_fin (ns : Array TreeNode) (x l r col j : UInt32) (hx : x.toNat < ns.size) :
    rd (fin ns x l r col) j =
      if j = x then
        { rd ns x with left := l, right := r, meta_ := col, count := (rd ns x).weight }
      else rd ns j := by
  simp only [fin, rd_upd, size_upd, hx, ↓reduceIte]
  by_cases hj : j = x <;> simp [hj]

/-- The count of a finished child joins its parent's. -/
def addc (ns : Array TreeNode) (p child : UInt32) : Array TreeNode :=
  upd ns p (fun n => { n with count := n.count + (rd ns child).count })

theorem size_addc (ns : Array TreeNode) (p child : UInt32) : (addc ns p child).size = ns.size :=
  size_upd _ _ _

theorem rd_addc (ns : Array TreeNode) (p child j : UInt32) (hp : p.toNat < ns.size) :
    rd (addc ns p child) j =
      if j = p then { rd ns p with count := (rd ns p).count + (rd ns child).count }
      else rd ns j := by
  rw [addc, rd_upd _ _ _ _ hp]

theorem set_parent (ns : Array TreeNode) (i v : UInt32) :
    ns.setIfInBounds i.toNat { rd ns i with parent := v } =
      upd ns i (fun n => { n with parent := v }) := rfl

theorem set_left (ns : Array TreeNode) (i v : UInt32) :
    ns.setIfInBounds i.toNat { rd ns i with left := v } =
      upd ns i (fun n => { n with left := v }) := rfl

theorem set_right (ns : Array TreeNode) (i v : UInt32) :
    ns.setIfInBounds i.toNat { rd ns i with right := v } =
      upd ns i (fun n => { n with right := v }) := rfl

theorem set_meta (ns : Array TreeNode) (i v : UInt32) :
    ns.setIfInBounds i.toNat { rd ns i with meta_ := v } =
      upd ns i (fun n => { n with meta_ := v }) := rfl

theorem set_cw (ns : Array TreeNode) (i : UInt32) :
    ns.setIfInBounds i.toNat { rd ns i with count := (rd ns i).weight } =
      upd ns i (fun n => { n with count := n.weight }) := rfl

theorem set_addc (ns : Array TreeNode) (p child : UInt32) :
    ns.setIfInBounds p.toNat { rd ns p with count := (rd ns p).count + (rd ns child).count } =
      addc ns p child := rfl

/-- The climbing loop, one step. -/
theorem loop2_eq (ns : Array TreeNode) (h child p : UInt32) (fuel : Nat) :
    rb_build_sorted.loop2 ns h child p (fuel + 1) =
      if p ≠ h ∧ ((rd ns p).right = child ∨ (rd ns p).right = h) then
        rb_build_sorted.loop2
          (if (rd ns p).parent ≠ h then addc ns (rd ns p).parent p else ns) h p (rd ns p).parent fuel
      else some (ns, child, p) := by
  rw [rb_build_sorted.loop2]
  simp only [getD_rd, set_addc]
  by_cases hc : p ≠ h ∧ ((rd ns p).right = child ∨ (rd ns p).right = h)
  · have hc' : ((p != h) && ((rd ns p).right == child || (rd ns p).right == h)) = true := by
      simpa using hc
    rw [if_pos hc]
    simp only [hc', ↓reduceIte]
    by_cases hp : (rd ns p).parent = h <;> simp [hp]
  · have hc' : ((p != h) && ((rd ns p).right == child || (rd ns p).right == h)) = false := by
      simpa using hc
    rw [if_neg hc]
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The step after a finished subtree: the count joins the parent's, then
the climb. -/
theorem up_eq (ns : Array TreeNode) (h child p : UInt32) (fuel : Nat) :
    up ns h child p fuel =
      (rb_build_sorted.loop2 (if p ≠ h then addc ns p child else ns) h child p fuel).bind
        (fun v => some (v.1, if v.2.2 = h then h else (rd v.1 v.2.2).right)) := by
  unfold up
  simp only [getD_rd, set_addc]
  by_cases hp : p = h
  · simp [hp]
  · simp [hp]

/-- One iteration at a hook with a left and a right child. -/
theorem step_two {ns : Array TreeNode} {h : UInt32} {order : Array UInt32} {full x : UInt32}
    {lo hi d mid : UInt32} (hx : x ≠ h) (hlo : (rd ns x).left = lo) (hhi : (rd ns x).right = hi)
    (hd : (rd ns x).meta_ = d) (hmid : lo + ((hi - lo) >>> (1 : UInt32)) = mid) (h1 : mid > lo)
    (h2 : hi > mid + 1) (l r : UInt32)
    (hl : order.getD (lo + ((mid - lo) >>> (1 : UInt32))).toNat 0 = l)
    (hr : order.getD ((mid + 1) + (((hi - mid) - 1) >>> (1 : UInt32))).toNat 0 = r)
    (hlh : l ≠ h) (fuel : Nat) :
    rb_build_sorted.loop1 ns h order full x (fuel + 1) =
      rb_build_sorted.loop1 (fin (pend (pend ns l x lo mid (d + 1)) r x (mid + 1) hi (d + 1)) x l r
        (if d > full then 1 else 0)) h order full l fuel := by
  rw [rb_build_sorted.loop1]
  simp only [getD_rd, set_parent, set_left, set_right, set_meta, set_cw, hlo, hhi, hd, hmid, h1,
    h2, hl, hr, hx, hlh, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, decide_eq_true_eq,
    ↓reduceIte, pure, bind, Option.bind]
  rfl

/-- One iteration at a hook with a left child only. -/
theorem step_left {ns : Array TreeNode} {h : UInt32} {order : Array UInt32} {full x : UInt32}
    {lo hi d mid : UInt32} (hx : x ≠ h) (hlo : (rd ns x).left = lo) (hhi : (rd ns x).right = hi)
    (hd : (rd ns x).meta_ = d) (hmid : lo + ((hi - lo) >>> (1 : UInt32)) = mid) (h1 : mid > lo)
    (h2 : ¬ hi > mid + 1) (l : UInt32)
    (hl : order.getD (lo + ((mid - lo) >>> (1 : UInt32))).toNat 0 = l) (hlh : l ≠ h)
    (fuel : Nat) :
    rb_build_sorted.loop1 ns h order full x (fuel + 1) =
      rb_build_sorted.loop1 (fin (pend ns l x lo mid (d + 1)) x l h (if d > full then 1 else 0))
        h order full l fuel := by
  rw [rb_build_sorted.loop1]
  simp only [getD_rd, set_parent, set_left, set_right, set_meta, set_cw, hlo, hhi, hd, hmid, h1,
    h2, hl, hx, hlh, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, decide_false,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, pure, bind, Option.bind]
  rfl

/-- One iteration at a hook with no child: expand, then climb. -/
theorem step_leaf {ns : Array TreeNode} {h : UInt32} {order : Array UInt32} {full x : UInt32}
    {lo hi d mid p : UInt32} (hx : x ≠ h) (hxz : x.toNat < ns.size)
    (hlo : (rd ns x).left = lo) (hhi : (rd ns x).right = hi)
    (hd : (rd ns x).meta_ = d) (hp : (rd ns x).parent = p)
    (hmid : lo + ((hi - lo) >>> (1 : UInt32)) = mid) (h1 : ¬ mid > lo)
    (h2 : ¬ hi > mid + 1) (fuel : Nat) :
    rb_build_sorted.loop1 ns h order full x (fuel + 1) =
      (up (fin ns x h h (if d > full then 1 else 0)) h x p fuel).bind
        (fun res => rb_build_sorted.loop1 res.1 h order full res.2 fuel) := by
  have hp2 : (rd (fin ns x h h (if d > full then 1 else 0)) x).parent = p := by
    rw [rd_fin _ _ _ _ _ _ hxz, if_pos rfl]; exact hp
  have hfin : upd (upd (upd (upd ns x (fun n => { n with left := h })) x
      (fun n => { n with right := h })) x
      (fun n => { n with meta_ := if d > full then 1 else 0 })) x
      (fun n => { n with count := n.weight }) = fin ns x h h (if d > full then 1 else 0) := rfl
  rw [← hp2, rb_build_sorted.loop1, up_eq]
  simp only [getD_rd, set_left, set_right, set_meta, set_cw, hlo, hhi, hd, hmid, h1, h2, hx,
    bne_iff_ne, ne_eq, not_false_eq_true, decide_false, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte, pure, bind, Option.bind, not_true_eq_false, hfin, set_addc]
  by_cases hph : (rd (fin ns x h h (if d > full then 1 else 0)) x).parent = h
  · simp only [hph, not_true_eq_false, ↓reduceIte]
    rcases rb_build_sorted.loop2 (fin ns x h h (if d > full then 1 else 0)) h x h fuel with
      _ | v <;> simp
  · simp only [hph, not_false_eq_true, ↓reduceIte]
    rcases rb_build_sorted.loop2 (addc (fin ns x h h (if d > full then 1 else 0))
      (rd (fin ns x h h (if d > full then 1 else 0)) x).parent x) h x
      (rd (fin ns x h h (if d > full then 1 else 0)) x).parent fuel with _ | v <;> simp

/-! ## Climbing -/

theorem loop2_mono (h : UInt32) : ∀ (g : Nat) (ns : Array TreeNode) (child p : UInt32) (f : Nat)
    (res : Array TreeNode × UInt32 × UInt32),
    rb_build_sorted.loop2 ns h child p g = some res → g ≤ f →
      rb_build_sorted.loop2 ns h child p f = some res := by
  intro g
  induction g with
  | zero => intro ns child p f res e; simp [rb_build_sorted.loop2] at e
  | succ g ih =>
    intro ns child p f res e hgf
    cases f with
    | zero => omega
    | succ f =>
      rw [loop2_eq] at e ⊢
      split
      · rename_i hc
        rw [if_pos hc] at e
        exact ih _ _ _ f res e (by omega)
      · rename_i hc
        rw [if_neg hc] at e
        exact e

theorem up_mono {ns : Array TreeNode} {h child p : UInt32} {g f : Nat}
    {res : Array TreeNode × UInt32} (e : up ns h child p g = some res) (hgf : g ≤ f) :
    up ns h child p f = some res := by
  rw [up_eq] at e ⊢
  rcases ev : rb_build_sorted.loop2 (if p ≠ h then addc ns p child else ns) h child p g with
    _ | v
  · rw [ev] at e
    simp at e
  · rw [ev] at e
    rw [loop2_mono h g _ _ _ f v ev hgf]
    exact e

/-- Climbing stops at a parent whose right child is still pending: the
walk continues there. -/
theorem up_stop {ns : Array TreeNode} {h child p : UInt32} (hp : p ≠ h)
    (hpz : p.toNat < ns.size) {r : UInt32} (hr : (rd ns p).right = r) (hrc : r ≠ child)
    (hrh : r ≠ h) (g : Nat) : up ns h child p (g + 1) = some (addc ns p child, r) := by
  have hr2 : (rd (addc ns p child) p).right = r := by
    rw [rd_addc _ _ _ _ hpz, if_pos rfl]; exact hr
  rw [up_eq, if_pos hp, loop2_eq, hr2, if_neg (by simp [hrc, hrh])]
  simp [hp, hr2]

/-- Climbing passes a parent whose right child is the finished subtree, or
is missing: the parent's subtree is finished. -/
theorem up_step {ns : Array TreeNode} {h child p : UInt32} (hp : p ≠ h)
    (hpz : p.toNat < ns.size) (hr : (rd ns p).right = child ∨ (rd ns p).right = h) (g : Nat) :
    up ns h child p (g + 1) = up (addc ns p child) h p (rd ns p).parent g := by
  have hr2 : (rd (addc ns p child) p).right = (rd ns p).right := by
    rw [rd_addc _ _ _ _ hpz, if_pos rfl]
  have hp2 : (rd (addc ns p child) p).parent = (rd ns p).parent := by
    rw [rd_addc _ _ _ _ hpz, if_pos rfl]
  rw [up_eq, up_eq, if_pos hp, loop2_eq, hr2, hp2, if_pos ⟨hp, hr⟩]

/-- Above the root: the walk ends. -/
theorem up_top (ns : Array TreeNode) (h child : UInt32) (g : Nat) :
    up ns h child h (g + 1) = some (ns, h) := by
  rw [up_eq, loop2_eq]
  simp

/-! ## The walk -/

/-- What the walk needs of the run: it fits a span, its hooks are distinct,
in range, and none is the header. -/
structure Ord (order : Array UInt32) (h : UInt32) (N : Nat) : Prop where
  small : order.size + 1 < 4294967296
  inj : ∀ k1 k2, k1 < order.size → k2 < order.size → order.getD k1 0 = order.getD k2 0 → k1 = k2
  range : ∀ k, k < order.size → (order.getD k 0).toNat < N ∧ order.getD k 0 ≠ h

theorem Ord.not_mem {order : Array UInt32} {h : UInt32} {N : Nat} (ho : Ord order h N)
    {lo m k : Nat} (hle : lo + m ≤ order.size) (hk : k < order.size)
    (hout : k < lo ∨ lo + m ≤ k) : order.getD k 0 ∉ run order lo m := by
  intro hm
  obtain ⟨k2, h1, h2, e⟩ := mem_run.mp hm
  have := ho.inj k2 k (by omega) hk e
  omega

theorem run_mono {order : Array UInt32} {lo m lo' m' : Nat} {j : UInt32}
    (hj : j ∈ run order lo' m') (h1 : lo ≤ lo') (h2 : lo' + m' ≤ lo + m) :
    j ∈ run order lo m := by
  obtain ⟨k, a, b, e⟩ := mem_run.mp hj
  exact mem_run.mpr ⟨k, by omega, by omega, e⟩

theorem self_mem_run {order : Array UInt32} {lo m k : Nat} (h1 : lo ≤ k) (h2 : k < lo + m) :
    order.getD k 0 ∈ run order lo m := mem_run.mpr ⟨k, h1, h2, rfl⟩

theorem wl_congr {ns ns' : Array TreeNode}
    (hw : ∀ j, (rd ns' j).weight = (rd ns j).weight) (l : List UInt32) : wl ns' l = wl ns l := by
  simp [wl, hw]

theorem painted_node {ns : Array TreeNode} {full d : Nat} {l r : T} {i : UInt32} :
    Painted ns full d (.node l i r) ↔ (rd ns i).meta_ = (if d > full then 1 else 0) ∧
      Painted ns full (d + 1) l ∧ Painted ns full (d + 1) r := Iff.rfl

theorem counted_node {ns : Array TreeNode} {l r : T} {i : UInt32} :
    TreeRefinement.Counted ns (.node l i r) ↔
      (rd ns i).count.toNat = wsum ns l + (rd ns i).weight.toNat + wsum ns r ∧
        TreeRefinement.Counted ns l ∧ TreeRefinement.Counted ns r := Iff.rfl

theorem wsum_node (ns : Array TreeNode) (l r : T) (i : UInt32) :
    wsum ns (.node l i r) = wsum ns l + (rd ns i).weight.toNat + wsum ns r := rfl

/-- The index arithmetic of one expansion, in natural numbers. -/
theorem mid_facts {lo hi : UInt32} {m : Nat} (hm : hi.toNat = lo.toNat + m) (h1 : 1 ≤ m) :
    (lo + ((hi - lo) >>> (1 : UInt32))).toNat = lo.toNat + m / 2 ∧
    (lo + (((lo + ((hi - lo) >>> (1 : UInt32))) - lo) >>> (1 : UInt32))).toNat =
      lo.toNat + m / 2 / 2 ∧
    ((lo + ((hi - lo) >>> (1 : UInt32))) + 1).toNat = lo.toNat + m / 2 + 1 ∧
    (((lo + ((hi - lo) >>> (1 : UInt32))) + 1) +
      (((hi - (lo + ((hi - lo) >>> (1 : UInt32)))) - 1) >>> (1 : UInt32))).toNat =
      lo.toNat + m / 2 + 1 + (m - 1 - m / 2) / 2 := by
  have hhi : hi.toNat < 4294967296 := UInt32.toNat_lt hi
  have e1 : (hi - lo).toNat = m := by rw [sub_toNat (by omega)]; omega
  have e2 : ((hi - lo) >>> (1 : UInt32)).toNat = m / 2 := by rw [shr1_toNat, e1]
  have e3 : (lo + ((hi - lo) >>> (1 : UInt32))).toNat = lo.toNat + m / 2 := by
    rw [add_toNat (by rw [e2]; omega), e2]
  generalize lo + ((hi - lo) >>> (1 : UInt32)) = mid at e3 ⊢
  have e4 : (mid - lo).toNat = m / 2 := by rw [sub_toNat (by omega)]; omega
  have e5 : ((mid - lo) >>> (1 : UInt32)).toNat = m / 2 / 2 := by rw [shr1_toNat, e4]
  have e6 : (lo + ((mid - lo) >>> (1 : UInt32))).toNat = lo.toNat + m / 2 / 2 := by
    rw [add_toNat (by rw [e5]; omega), e5]
  have h1' : (1 : UInt32).toNat = 1 := rfl
  have e7 : (mid + 1).toNat = lo.toNat + m / 2 + 1 := by
    rw [add_toNat (by rw [h1']; omega), h1', e3]
  have e8 : (hi - mid).toNat = m - m / 2 := by rw [sub_toNat (by omega)]; omega
  have e9 : ((hi - mid) - 1).toNat = m - 1 - m / 2 := by
    rw [sub_toNat (by rw [h1', e8]; omega), e8, h1']; omega
  have e10 : (((hi - mid) - 1) >>> (1 : UInt32)).toNat = (m - 1 - m / 2) / 2 := by
    rw [shr1_toNat, e9]
  have e11 : ((mid + 1) + (((hi - mid) - 1) >>> (1 : UInt32))).toNat =
      lo.toNat + m / 2 + 1 + (m - 1 - m / 2) / 2 := by
    rw [add_toNat (by rw [e7, e10]; omega), e7, e10]
  exact ⟨e3, e6, e7, e11⟩

/-- **The walk builds the median-split tree.** Started at a pending hook
`x` (run bounds `lo`, `hi` in its child fields, depth `d` in its balance
word, parent `p`), the loop reaches, after one iteration per hook of the
run, the array `nd` in which the subtree of the run is built, and
continues with the step that follows a finished subtree (`up`). -/
theorem walk {order : Array UInt32} {h full : UInt32} {N : Nat} (ho : Ord order h N) :
    ∀ (m : Nat) (ns : Array TreeNode) (lo hi d x p : UInt32),
      ns.size = N → 1 ≤ m → hi.toNat = lo.toNat + m → hi.toNat ≤ order.size →
      x = order.getD (lo.toNat + m / 2) 0 →
      (rd ns x).left = lo → (rd ns x).right = hi → (rd ns x).meta_ = d → (rd ns x).parent = p →
      d.toNat + m < 4294967296 → wl ns (run order lo.toNat m) < 4294967296 →
      ∃ nd, nd.size = N ∧ Shape nd h (build order lo.toNat m) p x ∧
        Painted nd full.toNat d.toNat (build order lo.toNat m) ∧
        TreeRefinement.Counted nd (build order lo.toNat m) ∧
        (rd nd x).count.toNat = wsum nd (build order lo.toNat m) ∧
        (∀ j, j ∉ run order lo.toNat m → rd nd j = rd ns j) ∧
        (∀ j, (rd nd j).key = (rd ns j).key ∧ (rd nd j).weight = (rd ns j).weight) ∧
        ∀ g f res, up nd h x p g = some res → g + (build order lo.toNat m).height ≤ f →
          rb_build_sorted.loop1 ns h order full x (f + m) =
            rb_build_sorted.loop1 res.1 h order full res.2 f := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro ns lo hi d x p hsz h1 hm hhi hxdef hlo hhi' hd hp hdm hw
    have hm0 : m ≠ 0 := by omega
    have hxk : lo.toNat + m / 2 < order.size := by omega
    have hxr := ho.range _ hxk
    rw [← hxdef] at hxr
    obtain ⟨hxz, hxh⟩ := hxr
    rw [← hsz] at hxz
    have hxrun : x ∈ run order lo.toNat m := by
      rw [hxdef]; exact self_mem_run (by omega) (by omega)
    obtain ⟨hmidN, hlN, hmid1, hrN⟩ := mid_facts hm h1
    obtain ⟨mid, hmid⟩ : ∃ mid, lo + ((hi - lo) >>> (1 : UInt32)) = mid := ⟨_, rfl⟩
    rw [hmid] at hmidN hlN hmid1 hrN
    have hwsplit : wl ns (run order lo.toNat m) = wl ns (run order lo.toNat (m / 2)) +
        (rd ns x).weight.toNat + wl ns (run order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)) := by
      rw [run_split order lo.toNat hm0, wl_append, wl_cons, ← hxdef]; omega
    have hcol : (if d > full then (1 : UInt32) else 0) =
        if d.toNat > full.toNat then 1 else 0 := by
      by_cases hc : d > full
      · rw [if_pos hc, if_pos (UInt32.lt_iff_toNat_lt.mp hc)]
      · rw [if_neg hc, if_neg (fun hc2 => hc (UInt32.lt_iff_toNat_lt.mpr hc2))]
    have hd1 : (d + 1).toNat = d.toNat + 1 := by
      have e1 : (1 : UInt32).toNat = 1 := rfl
      rw [add_toNat (by rw [e1]; omega), e1]
    rw [build_pos order lo.toNat hm0, ← hxdef]
    by_cases ha : 0 < m / 2
    · have hlk : lo.toNat + m / 2 / 2 < order.size := by omega
      obtain ⟨l, hl⟩ : ∃ l, order.getD (lo + ((mid - lo) >>> (1 : UInt32))).toNat 0 = l :=
        ⟨_, rfl⟩
      have hldef : l = order.getD (lo.toNat + m / 2 / 2) 0 := by rw [← hl, hlN]
      have hlr := ho.range _ hlk
      rw [← hldef] at hlr
      obtain ⟨hlz, hlh⟩ := hlr
      rw [← hsz] at hlz
      have hlrun : l ∈ run order lo.toNat (m / 2) := by
        rw [hldef]; exact self_mem_run (by omega) (by omega)
      have hxL : x ∉ run order lo.toNat (m / 2) := by
        rw [hxdef]; exact ho.not_mem (by omega) hxk (Or.inr (by omega))
      have hlx : l ≠ x := fun e => hxL (by rw [← e]; exact hlrun)
      have hgt : mid > lo := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have hLmem : ∀ j ∈ (build order lo.toNat (m / 2)).inorder, j ≠ x := by
        intro j hj e
        rw [inorder_build, e] at hj
        exact hxL hj
      by_cases hb : 0 < m - 1 - m / 2
      · -- a left and a right child
        have hrk : lo.toNat + m / 2 + 1 + (m - 1 - m / 2) / 2 < order.size := by omega
        obtain ⟨r, hr⟩ : ∃ r,
            order.getD ((mid + 1) + (((hi - mid) - 1) >>> (1 : UInt32))).toNat 0 = r := ⟨_, rfl⟩
        have hrdef : r = order.getD (lo.toNat + m / 2 + 1 + (m - 1 - m / 2) / 2) 0 := by
          rw [← hr, hrN]
        have hrr := ho.range _ hrk
        rw [← hrdef] at hrr
        obtain ⟨hrz, hrh⟩ := hrr
        rw [← hsz] at hrz
        have hrrun : r ∈ run order (lo.toNat + m / 2 + 1) (m - 1 - m / 2) := by
          rw [hrdef]; exact self_mem_run (by omega) (by omega)
        have hxR : x ∉ run order (lo.toNat + m / 2 + 1) (m - 1 - m / 2) := by
          rw [hxdef]; exact ho.not_mem (by omega) hxk (Or.inl (by omega))
        have hrx : r ≠ x := fun e => hxR (by rw [← e]; exact hrrun)
        have hLR : ∀ j, j ∈ run order lo.toNat (m / 2) →
            j ∉ run order (lo.toNat + m / 2 + 1) (m - 1 - m / 2) := by
          intro j hj hj2
          obtain ⟨k1, a1, b1, e1⟩ := mem_run.mp hj
          obtain ⟨k2, a2, b2, e2⟩ := mem_run.mp hj2
          have := ho.inj k1 k2 (by omega) (by omega) (e1.trans e2.symm)
          omega
        have hrl : r ≠ l := fun e => hLR l hlrun (by rw [← e]; exact hrrun)
        have hrL : r ∉ run order lo.toNat (m / 2) := fun hm' => hLR r hm' hrrun
        have hRmem : ∀ j ∈ (build order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)).inorder,
            j ≠ x := by
          intro j hj e
          rw [inorder_build, e] at hj
          exact hxR hj
        have hgt2 : hi > mid + 1 := UInt32.lt_iff_toNat_lt.mpr (by omega)
        obtain ⟨ns1, hns1⟩ : ∃ ns1, ns1 = fin (pend (pend ns l x lo mid (d + 1)) r x (mid + 1)
            hi (d + 1)) x l r (if d > full then 1 else 0) := ⟨_, rfl⟩
        have hsz1 : ns1.size = N := by rw [hns1, size_fin, size_pend, size_pend]; exact hsz
        have hrz' : r.toNat < (pend ns l x lo mid (d + 1)).size := by rw [size_pend]; exact hrz
        have hxz' : x.toNat < (pend (pend ns l x lo mid (d + 1)) r x (mid + 1) hi
            (d + 1)).size := by rw [size_pend, size_pend]; exact hxz
        have hx1 : rd ns1 x = { rd ns x with
              left := l, right := r,
              meta_ := (if d > full then 1 else 0), count := (rd ns x).weight } := by
          rw [hns1, rd_fin _ _ _ _ _ _ hxz', if_pos rfl, rd_pend _ _ _ _ _ _ _ hrz',
            if_neg (Ne.symm hrx), rd_pend _ _ _ _ _ _ _ hlz, if_neg (Ne.symm hlx)]
        have hl1 : rd ns1 l = { rd ns l with
              parent := x, left := lo, right := mid,
              meta_ := d + 1 } := by
          rw [hns1, rd_fin _ _ _ _ _ _ hxz', if_neg hlx, rd_pend _ _ _ _ _ _ _ hrz',
            if_neg (Ne.symm hrl), rd_pend _ _ _ _ _ _ _ hlz, if_pos rfl]
        have hr1 : rd ns1 r = { rd ns r with
              parent := x, left := mid + 1, right := hi,
              meta_ := d + 1 } := by
          rw [hns1, rd_fin _ _ _ _ _ _ hxz', if_neg hrx, rd_pend _ _ _ _ _ _ _ hrz', if_pos rfl,
            rd_pend _ _ _ _ _ _ _ hlz, if_neg hrl]
        have ho1 : ∀ j, j ≠ x → j ≠ l → j ≠ r → rd ns1 j = rd ns j := by
          intro j h1 h2 h3
          rw [hns1, rd_fin _ _ _ _ _ _ hxz', if_neg h1, rd_pend _ _ _ _ _ _ _ hrz', if_neg h3,
            rd_pend _ _ _ _ _ _ _ hlz, if_neg h2]
        have hkw1 : ∀ j, (rd ns1 j).key = (rd ns j).key ∧
            (rd ns1 j).weight = (rd ns j).weight := by
          intro j
          by_cases h1 : j = x
          · rw [h1, hx1]; exact ⟨rfl, rfl⟩
          · by_cases h2 : j = l
            · rw [h2, hl1]; exact ⟨rfl, rfl⟩
            · by_cases h3 : j = r
              · rw [h3, hr1]; exact ⟨rfl, rfl⟩
              · rw [ho1 j h1 h2 h3]; exact ⟨rfl, rfl⟩
        obtain ⟨ndl, hszl, hshl, hpl, hcl, hcntl, hfrl, hkwl, hcontl⟩ :=
          ih (m / 2) (by omega) ns1 lo mid (d + 1) l x hsz1 (by omega) hmidN (by omega) hldef
            (by rw [hl1]) (by rw [hl1]) (by rw [hl1]) (by rw [hl1]) (by rw [hd1]; omega)
            (by rw [wl_congr (fun j => (hkw1 j).2)]; omega)
        rw [hd1] at hpl
        have hxl : rd ndl x = rd ns1 x := hfrl x hxL
        have hxzl : x.toNat < ndl.size := by rw [hszl, ← hsz]; exact hxz
        obtain ⟨nA, hnA⟩ : ∃ nA, nA = addc ndl x l := ⟨_, rfl⟩
        have hszA : nA.size = N := by rw [hnA, size_addc]; exact hszl
        have hxA : rd nA x = { rd ns1 x with
            count := (rd ns1 x).count + (rd ndl l).count } := by
          rw [hnA, rd_addc _ _ _ _ hxzl, if_pos rfl, hxl]
        have hoA : ∀ j, j ≠ x → rd nA j = rd ndl j := by
          intro j hj; rw [hnA, rd_addc _ _ _ _ hxzl, if_neg hj]
        have hkwA : ∀ j, (rd nA j).key = (rd ndl j).key ∧
            (rd nA j).weight = (rd ndl j).weight := by
          intro j
          by_cases h1 : j = x
          · rw [h1, hxA, hxl]; exact ⟨rfl, rfl⟩
          · rw [hoA j h1]; exact ⟨rfl, rfl⟩
        have hrA : rd nA r = rd ns1 r := by rw [hoA r hrx, hfrl r hrL]
        have hwA : ∀ j, (rd nA j).weight = (rd ns j).weight := fun j => by
          rw [(hkwA j).2, (hkwl j).2, (hkw1 j).2]
        obtain ⟨ndr, hszr, hshr, hpr, hcr, hcntr, hfrr, hkwr, hcontr⟩ :=
          ih (m - 1 - m / 2) (by omega) nA (mid + 1) hi (d + 1) r x hszA (by omega)
            (by rw [hmid1]; omega) hhi (by rw [hmid1]; exact hrdef)
            (by rw [hrA, hr1]) (by rw [hrA, hr1]) (by rw [hrA, hr1]) (by rw [hrA, hr1])
            (by rw [hd1]; omega) (by rw [hmid1, wl_congr hwA]; omega)
        rw [hmid1] at hshr hpr hcr hcntr hfrr hcontr
        rw [hd1] at hpr
        have hxr : rd ndr x = rd nA x := hfrr x hxR
        have hxzr : x.toNat < ndr.size := by rw [hszr, ← hsz]; exact hxz
        obtain ⟨nd, hnd⟩ : ∃ nd, nd = addc ndr x r := ⟨_, rfl⟩
        have hszd : nd.size = N := by rw [hnd, size_addc]; exact hszr
        have hxd : rd nd x = { rd nA x with count := (rd nA x).count + (rd ndr r).count } := by
          rw [hnd, rd_addc _ _ _ _ hxzr, if_pos rfl, hxr]
        have hod : ∀ j, j ≠ x → rd nd j = rd ndr j := by
          intro j hj; rw [hnd, rd_addc _ _ _ _ hxzr, if_neg hj]
        have hkwd : ∀ j, (rd nd j).key = (rd ndr j).key ∧
            (rd nd j).weight = (rd ndr j).weight := by
          intro j
          by_cases h1 : j = x
          · rw [h1, hxd, hxr]; exact ⟨rfl, rfl⟩
          · rw [hod j h1]; exact ⟨rfl, rfl⟩
        have hLd : ∀ j ∈ (build order lo.toNat (m / 2)).inorder, rd nd j = rd ndl j := by
          intro j hj
          have hjx := hLmem j hj
          rw [inorder_build] at hj
          rw [hod j hjx, hfrr j (hLR j hj), hoA j hjx]
        have hRd : ∀ j ∈ (build order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)).inorder,
            rd nd j = rd ndr j := fun j hj => hod j (hRmem j hj)
        have hwr : ∀ j, (rd ndr j).weight = (rd ns j).weight := fun j => by
          rw [(hkwr j).2, hwA j]
        have hwd : ∀ j, (rd nd j).weight = (rd ns j).weight := fun j => by
          rw [(hkwd j).2, hwr j]
        have hwl' : ∀ j, (rd ndl j).weight = (rd ns j).weight := fun j => by
          rw [(hkwl j).2, (hkw1 j).2]
        have hwL : wsum nd (build order lo.toNat (m / 2)) =
            wl ns (run order lo.toNat (m / 2)) := by
          rw [wsum_eq_wl, inorder_build]; exact wl_congr hwd _
        have hwLl : wsum ndl (build order lo.toNat (m / 2)) =
            wl ns (run order lo.toNat (m / 2)) := by
          rw [wsum_eq_wl, inorder_build]; exact wl_congr hwl' _
        have hwR : wsum nd (build order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)) =
            wl ns (run order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)) := by
          rw [wsum_eq_wl, inorder_build]; exact wl_congr hwd _
        have hwRr : wsum ndr (build order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)) =
            wl ns (run order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)) := by
          rw [wsum_eq_wl, inorder_build]; exact wl_congr hwr _
        have hcx : (rd nd x).count.toNat = wsum nd (build order lo.toNat (m / 2)) +
            (rd nd x).weight.toNat +
            wsum nd (build order (lo.toNat + m / 2 + 1) (m - 1 - m / 2)) := by
          rw [hxd, hxA, hx1]
          show (((rd ns x).weight + (rd ndl l).count) + (rd ndr r).count).toNat =
            _ + (rd ns x).weight.toNat + _
          have e1 : ((rd ns x).weight + (rd ndl l).count).toNat =
              (rd ns x).weight.toNat + wl ns (run order lo.toNat (m / 2)) := by
            rw [add_toNat (by rw [hcntl, hwLl]; omega), hcntl, hwLl]
          rw [add_toNat (by rw [e1, hcntr, hwRr]; omega), e1, hcntr, hwRr, hwL, hwR]
          omega
        refine ⟨nd, hszd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have el : (rd nd x).left = l := by rw [hxd, hxA, hx1]
          have er : (rd nd x).right = r := by rw [hxd, hxA, hx1]
          refine shape_node.mpr ⟨rfl, hxh, by rw [hszd, ← hsz]; exact hxz, ?_, ?_, ?_⟩
          · rw [hxd, hxA, hx1]; exact hp
          · rw [el]
            exact shape_congr (by rw [hszd, hszl]) hLd hshl
          · rw [er]
            exact shape_congr (by rw [hszd, hszr]) hRd hshr
        · exact painted_node.mpr ⟨by rw [hxd, hxA, hx1]; exact hcol,
            painted_congr (fun j hj => by rw [hLd j hj]) hpl,
            painted_congr (fun j hj => by rw [hRd j hj]) hpr⟩
        · exact counted_node.mpr ⟨hcx,
            counted_congr_on (fun j hj => by rw [hLd j hj]) (fun j hj => by rw [hLd j hj]) hcl,
            counted_congr_on (fun j hj => by rw [hRd j hj]) (fun j hj => by rw [hRd j hj]) hcr⟩
        · rw [wsum_node]; exact hcx
        · intro j hj
          have h1 : j ≠ x := fun e => hj (by rw [e]; exact hxrun)
          have h2 : j ∉ run order lo.toNat (m / 2) :=
            fun hm' => hj (run_mono hm' (by omega) (by omega))
          have h3 : j ≠ l := fun e => h2 (by rw [e]; exact hlrun)
          have h4 : j ∉ run order (lo.toNat + m / 2 + 1) (m - 1 - m / 2) :=
            fun hm' => hj (run_mono hm' (by omega) (by omega))
          have h5 : j ≠ r := fun e => h4 (by rw [e]; exact hrrun)
          rw [hod j h1, hfrr j h4, hoA j h1, hfrl j h2, ho1 j h1 h3 h5]
        · intro j
          rw [(hkwd j).1, (hkwd j).2, (hkwr j).1, (hkwr j).2, (hkwA j).1, (hkwA j).2,
            (hkwl j).1, (hkwl j).2]
          exact hkw1 j
        · intro g f res e hgf
          simp only [T.height] at hgf
          have hf : f + m = ((f + (m - 1 - m / 2)) + m / 2) + 1 := by omega
          rw [hf, step_two hxh hlo hhi' hd hmid hgt hgt2 l r hl hr hlh, ← hns1]
          have e1 : up ndl h l x 1 = some (nA, r) := by
            rw [hnA]; exact up_stop hxh hxzl (by rw [hxl, hx1]) hrl hrh 0
          rw [hcontl 1 (f + (m - 1 - m / 2)) (nA, r) e1 (by omega)]
          refine hcontr (g + 1) f res ?_ (by omega)
          have hr0 : (rd ndr x).right = r := by rw [hxr, hxA, hx1]
          have hp0 : (rd ndr x).parent = p := by rw [hxr, hxA, hx1]; exact hp
          rw [up_step hxh hxzr (Or.inl hr0), hp0, ← hnd]
          exact e
      · -- a left child only
        have hb0 : m - 1 - m / 2 = 0 := by omega
        rw [hb0, build_zero]
        have hnr : ¬ hi > mid + 1 := fun hc => by
          have := UInt32.lt_iff_toNat_lt.mp hc; omega
        obtain ⟨ns1, hns1⟩ : ∃ ns1, ns1 = fin (pend ns l x lo mid (d + 1)) x l h
            (if d > full then 1 else 0) := ⟨_, rfl⟩
        have hsz1 : ns1.size = N := by rw [hns1, size_fin, size_pend]; exact hsz
        have hxz' : x.toNat < (pend ns l x lo mid (d + 1)).size := by
          rw [size_pend]; exact hxz
        have hx1 : rd ns1 x = { rd ns x with
              left := l, right := h,
              meta_ := (if d > full then 1 else 0), count := (rd ns x).weight } := by
          rw [hns1, rd_fin _ _ _ _ _ _ hxz', if_pos rfl, rd_pend _ _ _ _ _ _ _ hlz,
            if_neg (Ne.symm hlx)]
        have hl1 : rd ns1 l = { rd ns l with
              parent := x, left := lo, right := mid,
              meta_ := d + 1 } := by
          rw [hns1, rd_fin _ _ _ _ _ _ hxz', if_neg hlx, rd_pend _ _ _ _ _ _ _ hlz, if_pos rfl]
        have ho1 : ∀ j, j ≠ x → j ≠ l → rd ns1 j = rd ns j := by
          intro j h1 h2
          rw [hns1, rd_fin _ _ _ _ _ _ hxz', if_neg h1, rd_pend _ _ _ _ _ _ _ hlz, if_neg h2]
        have hkw1 : ∀ j, (rd ns1 j).key = (rd ns j).key ∧
            (rd ns1 j).weight = (rd ns j).weight := by
          intro j
          by_cases h1 : j = x
          · rw [h1, hx1]; exact ⟨rfl, rfl⟩
          · by_cases h2 : j = l
            · rw [h2, hl1]; exact ⟨rfl, rfl⟩
            · rw [ho1 j h1 h2]; exact ⟨rfl, rfl⟩
        obtain ⟨ndl, hszl, hshl, hpl, hcl, hcntl, hfrl, hkwl, hcontl⟩ :=
          ih (m / 2) (by omega) ns1 lo mid (d + 1) l x hsz1 (by omega) hmidN (by omega) hldef
            (by rw [hl1]) (by rw [hl1]) (by rw [hl1]) (by rw [hl1]) (by rw [hd1]; omega)
            (by rw [wl_congr (fun j => (hkw1 j).2)]; omega)
        rw [hd1] at hpl
        have hxl : rd ndl x = rd ns1 x := hfrl x hxL
        have hxzl : x.toNat < ndl.size := by rw [hszl, ← hsz]; exact hxz
        obtain ⟨nd, hnd⟩ : ∃ nd, nd = addc ndl x l := ⟨_, rfl⟩
        have hszd : nd.size = N := by rw [hnd, size_addc]; exact hszl
        have hxd : rd nd x = { rd ns1 x with
            count := (rd ns1 x).count + (rd ndl l).count } := by
          rw [hnd, rd_addc _ _ _ _ hxzl, if_pos rfl, hxl]
        have hod : ∀ j, j ≠ x → rd nd j = rd ndl j := by
          intro j hj; rw [hnd, rd_addc _ _ _ _ hxzl, if_neg hj]
        have hkwd : ∀ j, (rd nd j).key = (rd ndl j).key ∧
            (rd nd j).weight = (rd ndl j).weight := by
          intro j
          by_cases h1 : j = x
          · rw [h1, hxd, hxl]; exact ⟨rfl, rfl⟩
          · rw [hod j h1]; exact ⟨rfl, rfl⟩
        have hLd : ∀ j ∈ (build order lo.toNat (m / 2)).inorder, rd nd j = rd ndl j :=
          fun j hj => hod j (hLmem j hj)
        have hwl' : ∀ j, (rd ndl j).weight = (rd ns j).weight := fun j => by
          rw [(hkwl j).2, (hkw1 j).2]
        have hwd : ∀ j, (rd nd j).weight = (rd ns j).weight := fun j => by
          rw [(hkwd j).2, hwl' j]
        have hwL : wsum nd (build order lo.toNat (m / 2)) =
            wl ns (run order lo.toNat (m / 2)) := by
          rw [wsum_eq_wl, inorder_build]; exact wl_congr hwd _
        have hwLl : wsum ndl (build order lo.toNat (m / 2)) =
            wl ns (run order lo.toNat (m / 2)) := by
          rw [wsum_eq_wl, inorder_build]; exact wl_congr hwl' _
        have hcx : (rd nd x).count.toNat = wsum nd (build order lo.toNat (m / 2)) +
            (rd nd x).weight.toNat + wsum nd .nil := by
          rw [hxd, hx1]
          show ((rd ns x).weight + (rd ndl l).count).toNat = _ + (rd ns x).weight.toNat + 0
          rw [add_toNat (by rw [hcntl, hwLl]; omega), hcntl, hwLl, hwL]
          omega
        refine ⟨nd, hszd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have el : (rd nd x).left = l := by rw [hxd, hx1]
          have er : (rd nd x).right = h := by rw [hxd, hx1]
          refine shape_node.mpr ⟨rfl, hxh, by rw [hszd, ← hsz]; exact hxz, ?_, ?_, er⟩
          · rw [hxd, hx1]; exact hp
          · rw [el]
            exact shape_congr (by rw [hszd, hszl]) hLd hshl
        · exact painted_node.mpr ⟨by rw [hxd, hx1]; exact hcol,
            painted_congr (fun j hj => by rw [hLd j hj]) hpl, trivial⟩
        · exact counted_node.mpr ⟨hcx,
            counted_congr_on (fun j hj => by rw [hLd j hj]) (fun j hj => by rw [hLd j hj]) hcl,
            trivial⟩
        · rw [wsum_node]; exact hcx
        · intro j hj
          have h1 : j ≠ x := fun e => hj (by rw [e]; exact hxrun)
          have h2 : j ∉ run order lo.toNat (m / 2) :=
            fun hm' => hj (run_mono hm' (by omega) (by omega))
          have h3 : j ≠ l := fun e => h2 (by rw [e]; exact hlrun)
          rw [hod j h1, hfrl j h2, ho1 j h1 h3]
        · intro j
          rw [(hkwd j).1, (hkwd j).2, (hkwl j).1, (hkwl j).2]
          exact hkw1 j
        · intro g f res e hgf
          simp only [T.height] at hgf
          have hf : f + m = (f + m / 2) + 1 := by omega
          rw [hf, step_left hxh hlo hhi' hd hmid hgt hnr l hl hlh, ← hns1]
          refine hcontl (g + 1) f res ?_ (by omega)
          have hr0 : (rd ndl x).right = h := by rw [hxl, hx1]
          have hp0 : (rd ndl x).parent = p := by rw [hxl, hx1]; exact hp
          rw [up_step hxh hxzl (Or.inr hr0), hp0, ← hnd]
          exact e
    · -- no child
      have ha0 : m / 2 = 0 := by omega
      have hb0 : m - 1 - m / 2 = 0 := by omega
      have hm1 : m = 1 := by omega
      rw [hb0, ha0, build_zero, build_zero]
      have hnl : ¬ mid > lo := fun hc => by
        have := UInt32.lt_iff_toNat_lt.mp hc; omega
      have hnr : ¬ hi > mid + 1 := fun hc => by
        have := UInt32.lt_iff_toNat_lt.mp hc; omega
      have hxd : rd (fin ns x h h (if d > full then 1 else 0)) x =
          { rd ns x with
              left := h, right := h, meta_ := (if d > full then 1 else 0),
              count := (rd ns x).weight } := by
        rw [rd_fin _ _ _ _ _ _ hxz, if_pos rfl]
      have hcx : (rd (fin ns x h h (if d > full then 1 else 0)) x).count.toNat =
          wsum (fin ns x h h (if d > full then 1 else 0)) .nil +
          (rd (fin ns x h h (if d > full then 1 else 0)) x).weight.toNat +
          wsum (fin ns x h h (if d > full then 1 else 0)) .nil := by
        rw [hxd]
        show (rd ns x).weight.toNat = 0 + (rd ns x).weight.toNat + 0
        omega
      refine ⟨fin ns x h h (if d > full then 1 else 0), by rw [size_fin]; exact hsz,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine shape_node.mpr ⟨rfl, hxh, by rw [size_fin]; exact hxz, ?_, ?_, ?_⟩
        · rw [hxd]; exact hp
        · show (rd (fin ns x h h (if d > full then 1 else 0)) x).left = h
          rw [hxd]
        · show (rd (fin ns x h h (if d > full then 1 else 0)) x).right = h
          rw [hxd]
      · exact painted_node.mpr ⟨by rw [hxd]; exact hcol, trivial, trivial⟩
      · exact counted_node.mpr ⟨hcx, trivial, trivial⟩
      · rw [wsum_node]; exact hcx
      · intro j hj
        rw [rd_fin _ _ _ _ _ _ hxz, if_neg (fun e => hj (by rw [e]; exact hxrun))]
      · intro j
        by_cases hj : j = x
        · rw [hj, hxd]; exact ⟨rfl, rfl⟩
        · rw [rd_fin _ _ _ _ _ _ hxz, if_neg hj]; exact ⟨rfl, rfl⟩
      · intro g f res e hgf
        rw [hm1, step_leaf hxh hxz hlo hhi' hd hp hmid hnl hnr f, up_mono e (by omega)]
        rfl

/-! ## `rb_build_sorted` -/

theorem getD_toList (order : Array UInt32) {k : Nat} (hk : k < order.size) :
    order.getD k 0 = order.toList[k]'(by simpa using hk) := by
  simp [Array.getD_eq_getD_getElem?, hk]

theorem loop1_done (ns : Array TreeNode) (h : UInt32) (order : Array UInt32) (full : UInt32)
    (f : Nat) : rb_build_sorted.loop1 ns h order full h (f + 1) = some (ns, h) := by
  rw [rb_build_sorted.loop1]
  simp

theorem set_key (ns : Array TreeNode) (i : UInt32) (v : UInt64) :
    ns.setIfInBounds i.toNat { rd ns i with key := v } =
      upd ns i (fun n => { n with key := v }) := rfl

/-- The stores before the loop: the root made pending, then the header. -/
theorem build_code (ns : Array TreeNode) (h : UInt32) (order : Array UInt32) (fuel : Nat)
    (hn0 : order.size.toUInt32 ≠ 0) :
    rb_build_sorted ns h order fuel =
      (tree_bits (order.size.toUInt32 + 1) fuel).bind (fun r1 =>
        (rb_build_sorted.loop1
          (upd (upd (upd
            (pend ns (order.getD (order.size.toUInt32 >>> (1 : UInt32)).toNat 0) h 0
              order.size.toUInt32 1) h
            (fun nd => { nd with
              left := order.getD (order.size.toUInt32 >>> (1 : UInt32)).toNat 0 })) h
            (fun nd => { nd with right := order.getD 0 0 })) h
            (fun nd => { nd with key := order.size.toUInt32.toUInt64 }))
          h order (r1 - 1) (order.getD (order.size.toUInt32 >>> (1 : UInt32)).toNat 0) fuel).bind
          (fun v => some ((), v.1))) := by
  unfold rb_build_sorted
  simp only [getD_rd, hn0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, set_parent,
    set_left, set_right, set_meta, set_key, bind, Option.bind, pure, pend]
  rcases tree_bits (order.size.toUInt32 + 1) fuel with _ | r1
  · rfl
  · simp only []
    generalize rb_build_sorted.loop1 _ h order (r1 - 1) _ fuel = X
    cases X <;> rfl

/-- **`rb_build_sorted` builds the median-split tree of the run.** For a
nonempty run of distinct hooks in range, none of them the header, with
total weight below `2 ^ 32`: the call returns; the result spells
`build order 0 n`, whose in-order sequence is the run (`inorder_build`,
`run_all`); the cached first element, the counts and the red-black
coloring hold; the header gets its root link, first element and size and
keeps its other fields; keys of the other hooks and all weights are kept;
hooks outside the run other than the header are untouched. -/
theorem rb_build_sorted_spec {ns : Array TreeNode} {h : UInt32} {order : Array UInt32}
    (hsz : ns.size < 4294967296) (hh : h.toNat < ns.size) (hnd : order.toList.Nodup)
    (hr : ∀ j ∈ order.toList, j.toNat < ns.size ∧ j ≠ h) (hne : order.size ≠ 0)
    (hw : wl ns order.toList < 4294967296) (fuel : Nat) (hf : order.size + 34 ≤ fuel) :
    ∃ ns', rb_build_sorted ns h order fuel = some ((), ns') ∧
      Tree ns' h (build order 0 order.size) ∧ FirstCached ns' h (build order 0 order.size) ∧
      TreeRefinement.Counted ns' (build order 0 order.size) ∧
      Colored ns' (build order 0 order.size) ∧ Black ns' (build order 0 order.size) ∧
      rd ns' h = { rd ns h with
        left := order.getD (order.size / 2) 0, right := order.getD 0 0,
        key := order.size.toUInt32.toUInt64 } ∧
      (∀ j, j ≠ h → (rd ns' j).key = (rd ns j).key) ∧
      (∀ j, (rd ns' j).weight = (rd ns j).weight) ∧
      (∀ j, j ∉ order.toList → j ≠ h → rd ns' j = rd ns j) := by
  have hlen : order.size + 1 ≤ ns.size := by
    have hn : (h :: order.toList).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => (hr h hm).2 rfl, hnd⟩
    have := TreeValidate.length_le_of_bounded ns.size (h :: order.toList) hn (fun j hj => by
      rcases List.mem_cons.mp hj with e | hj
      · rw [e]; exact hh
      · exact (hr j hj).1)
    simpa using this
  have ho : Ord order h ns.size := by
    refine ⟨by omega, ?_, ?_⟩
    · intro k1 k2 h1 h2 e
      rw [getD_toList order h1, getD_toList order h2] at e
      have hpw := List.pairwise_iff_getElem.mp hnd
      rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
      · exact absurd e (hpw k1 k2 (by simpa using h1) (by simpa using h2) hlt)
      · exact heq
      · exact absurd e.symm (hpw k2 k1 (by simpa using h2) (by simpa using h1) hgt)
    · intro k hk
      exact hr _ (by rw [getD_toList order hk]; exact List.getElem_mem _)
  obtain ⟨n, hn⟩ : ∃ n, n = order.size.toUInt32 := ⟨_, rfl⟩
  have hnN : n.toNat = order.size := by
    rw [hn, Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have z0 : (0 : UInt32).toNat = 0 := rfl
  have h1' : (1 : UInt32).toNat = 1 := rfl
  have hn0 : n ≠ 0 := fun e => hne (by rw [← hnN, e, z0])
  have hn1N : (n + 1).toNat = order.size + 1 := by
    rw [add_toNat (by rw [hnN, h1']; omega), hnN, h1']
  have hn1 : n + 1 ≠ 0 := fun e => by
    have := congrArg UInt32.toNat e
    rw [hn1N, z0] at this
    omega
  obtain ⟨r1, eb, hr1a, hr1b, hr1c, hr1d⟩ := tree_bits_spec (n + 1) hn1 fuel (by omega)
  rw [hn1N] at hr1c hr1d
  obtain ⟨full, hfull⟩ : ∃ full, full = r1 - 1 := ⟨_, rfl⟩
  have hfullN : full.toNat + 1 = r1.toNat := by
    rw [hfull, sub_toNat (by rw [h1']; omega), h1']; omega
  obtain ⟨root, hroot⟩ : ∃ root, root = order.getD (n >>> (1 : UInt32)).toNat 0 := ⟨_, rfl⟩
  have hroot2 : root = order.getD (order.size / 2) 0 := by rw [hroot, shr1_toNat, hnN]
  have hrootdef : root = order.getD ((0 : UInt32).toNat + order.size / 2) 0 := by
    rw [hroot2, z0, Nat.zero_add]
  have hrr := ho.range (order.size / 2) (by omega)
  rw [← hroot2] at hrr
  obtain ⟨hrootz, hrooth⟩ := hrr
  obtain ⟨nsH, hnsH⟩ : ∃ nsH, nsH = upd (upd (upd (pend ns root h 0 n 1) h
      (fun nd => { nd with left := root })) h (fun nd => { nd with right := order.getD 0 0 })) h
      (fun nd => { nd with key := n.toUInt64 }) := ⟨_, rfl⟩
  have hszH : nsH.size = ns.size := by rw [hnsH]; simp only [size_upd, size_pend]
  have hhp : h.toNat < (pend ns root h 0 n 1).size := by rw [size_pend]; exact hh
  have hHh : rd nsH h = { rd ns h with
      left := root, right := order.getD 0 0, key := n.toUInt64 } := by
    rw [hnsH]
    simp only [rd_upd, size_upd, hhp, ↓reduceIte]
    rw [rd_pend _ _ _ _ _ _ _ hrootz, if_neg (Ne.symm hrooth)]
  have hHo : ∀ j, j ≠ h → rd nsH j = rd (pend ns root h 0 n 1) j := by
    intro j hj
    rw [hnsH]
    simp only [rd_upd, size_upd, hhp, hj, ↓reduceIte]
  have hHroot : rd nsH root = { rd ns root with
      parent := h, left := 0, right := n, meta_ := 1 } := by
    rw [hHo root hrooth, rd_pend _ _ _ _ _ _ _ hrootz, if_pos rfl]
  have hHw : ∀ j, (rd nsH j).weight = (rd ns j).weight := by
    intro j
    by_cases hj : j = h
    · rw [hj, hHh]
    · rw [hHo j hj, rd_pend _ _ _ _ _ _ _ hrootz]
      by_cases hj2 : j = root
      · rw [if_pos hj2, hj2]
      · rw [if_neg hj2]
  have hHk : ∀ j, j ≠ h → (rd nsH j).key = (rd ns j).key := by
    intro j hj
    rw [hHo j hj, rd_pend _ _ _ _ _ _ _ hrootz]
    by_cases hj2 : j = root
    · rw [if_pos hj2, hj2]
    · rw [if_neg hj2]
  obtain ⟨nd, hszd, hsh, hpaint, hcnt, _, hfr, hkw, hcont⟩ :=
    walk (full := full) ho order.size nsH 0 n 1 root h hszH (by omega) (by rw [hnN, z0]; omega)
      (by rw [hnN]; exact Nat.le_refl _) hrootdef
      (by rw [hHroot]) (by rw [hHroot]) (by rw [hHroot]) (by rw [hHroot]) (by rw [h1']; omega)
      (by rw [wl_congr hHw, z0, run_all]; exact hw)
  rw [z0] at hsh hpaint hcnt hfr hcont
  rw [h1'] at hpaint
  have hp : 2 ^ (full.toNat + 1) = 2 * 2 ^ full.toNat := by rw [Nat.pow_succ]; omega
  rw [← hfullN] at hr1c hr1d
  have hloop : rb_build_sorted.loop1 nsH h order full root fuel = some (nd, h) := by
    have hfe : fuel = (fuel - order.size) + order.size := by omega
    have hht := height_build order full.toNat order.size 0 (by omega)
    rw [hfe, hcont 1 (fuel - order.size) (nd, h) (up_top nd h root 0) (by omega)]
    obtain ⟨f', hf'⟩ : ∃ f', fuel - order.size = f' + 1 := ⟨fuel - order.size - 1, by omega⟩
    rw [hf']
    exact loop1_done _ _ _ _ _
  have hrun : rb_build_sorted ns h order fuel = some ((), nd) := by
    rw [build_code _ _ _ _ (by rw [← hn]; exact hn0), ← hn, eb]
    simp only [Option.bind_some]
    rw [← hfull, ← hroot, ← hnsH, hloop]
    rfl
  have hhN : rd nd h = rd nsH h :=
    hfr h (fun hm => (hr h (by rw [← run_all]; exact hm)).2 rfl)
  have hpos : 0 < order.size := by omega
  have hfull1 : 1 ≤ full.toNat := by
    rcases Nat.eq_zero_or_pos full.toNat with h0 | h0
    · rw [h0] at hr1d
      simp at hr1d
      omega
    · exact h0
  obtain ⟨hcol, _, hblack⟩ := painted_colored (ns := nd) (order := order) (full := full.toNat)
    full.toNat order.size 0 1 (by omega) (by omega) (by omega) hpaint
  refine ⟨nd, hrun, ⟨by rw [hszd]; exact hsz, by rw [hszd]; exact hh, ?_, ?_⟩, ?_, hcnt, hcol,
    hblack hfull1, ?_, ?_, ?_, ?_⟩
  · rw [hhN, hHh]
    exact hsh
  · rw [inorder_build, run_all]
    exact hnd
  · unfold FirstCached
    rw [hhN, hHh, inorder_build, run_all]
    simp [List.head?_eq_getElem?, Array.getD_eq_getD_getElem?, hpos]
  · rw [hhN, hHh, hroot2, hn]
  · intro j hj
    rw [(hkw j).1]
    exact hHk j hj
  · intro j
    rw [(hkw j).2]
    exact hHw j
  · intro j hj hjh
    rw [hfr j (by rw [run_all]; exact hj), hHo j hjh, rd_pend _ _ _ _ _ _ _ hrootz,
      if_neg (fun e => hj (by
        rw [e, hroot2, getD_toList order (by omega)]; exact List.getElem_mem _))]

end Oak.Stdlib.Intrusive.TreeBuild
