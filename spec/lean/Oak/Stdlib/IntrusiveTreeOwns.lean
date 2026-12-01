import Oak.Stdlib.IntrusiveTreeValidate

/-!
# Oak.Stdlib.IntrusiveTreeOwns — `rb_owns` decides membership

`rb_owns` is the membership walk of the safe-mode erase `rb_try_erase`: it
climbs the parent links from a hook, checks at every step that the parent
names the hook as a child, and accepts when the climb ends at the header
with the header's root link naming the last hook. It stops after 64 steps.

## What is proved

For the extracted `rb_owns`, on a well-formed tree (`Tree`) with the
red-black coloring (`RedBlack`), for every hook index other than the
header and fuel at least 66:

- `rb_owns_mem`: on an element it returns true.
- `rb_owns_not_mem`: on a hook that is not an element it returns false,
  whatever the hook's links are (stale links into the tree, or the links
  of another tree of the same hook array).
- `rb_owns_total`: for any hook array and any links it returns within fuel
  66 and leaves the array unchanged.

The red-black coloring is used only for the height bound: an element is at
most `2 * log2 (n + 1) ≤ 64` links below the root, so the limit of 64
steps cuts no element off.

## What is not proved

That the generated code does not trap: the extraction reads a default for
an index out of range. The walk tests `p < len(nodes)` before it reads hook
`p`; the first read, of hook `i`, is guarded by the caller's check.
-/

namespace Oak.Stdlib.Intrusive.TreeOwns

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring

theorem lt_size {ns : Array TreeNode} (hsz : ns.size < 4294967296) (p : UInt32) :
    p < ns.size.toUInt32 ↔ p.toNat < ns.size := by
  rw [UInt32.lt_iff_toNat_lt]
  have e : ns.size.toUInt32.toNat = ns.size := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  rw [e]

theorem steps_succ {s : UInt32} (h : s.toNat < 64) : (s + 1).toNat = s.toNat + 1 := by
  have e : (s + 1).toNat = (s.toNat + 1) % 4294967296 := by
    rw [UInt32.toNat_add]
    rfl
  rw [e]
  omega

/-- The walk returns within `64 - steps + 1` rounds, for any hook array. -/
theorem owns_loop_total (ns : Array TreeNode) (h n : UInt32) : ∀ (fuel : Nat) (x p steps : UInt32),
    steps.toNat ≤ 64 → 64 - steps.toNat < fuel →
    ∃ r, rb_owns.loop1 ns h n x p steps fuel = some r := by
  intro fuel
  induction fuel with
  | zero => intro x p steps _ hf; omega
  | succ fuel ih =>
    intro x p steps hs hf
    unfold rb_owns.loop1
    split
    · rename_i hc
      have h64 : steps.toNat < 64 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have := UInt32.lt_iff_toNat_lt.mp hc.1.1.1
        simpa using this
      have e := steps_succ h64
      exact ih _ _ _ (by omega) (by omega)
    · exact ⟨_, rfl⟩

/-- **`rb_owns` returns**, with the hook array unchanged, for any hook
array and fuel at least 66. -/
theorem rb_owns_total (ns : Array TreeNode) (h i : UInt32) (fuel : Nat) (hf : 66 ≤ fuel) :
    ∃ b, rb_owns ns h i fuel = some (b, ns) := by
  obtain ⟨r, e⟩ := owns_loop_total ns h ns.size.toUInt32 fuel i
    (ns.getD i.toNat (default : TreeNode)).parent 0 (by decide)
    (by have : (0 : UInt32).toNat = 0 := rfl; omega)
  unfold rb_owns
  simp only [e, bind, Option.bind, pure]
  exact ⟨_, rfl⟩

/-- A hook that an element names as a child is an element, unless it is
the header (the missing child). -/
theorem child_mem {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t) {j x : UInt32}
    (hj : j ∈ t.inorder) (hc : (rd ns j).left = x ∨ (rd ns j).right = x) (hx : x ≠ h) :
    x ∈ t.inorder := by
  obtain ⟨pre, rest, he⟩ := List.append_of_mem hj
  obtain ⟨c, l, r, _, e1, e2, hs, _⟩ := ht.at he
  obtain ⟨_, _, _, _, hl, hr⟩ := shape_node.mp hs
  rw [he, e1, e2]
  rcases hc with hc | hc
  · rcases shape_root_mem hl with e | e
    · exact absurd (hc.symm.trans e) hx
    · rw [hc] at e
      simp [e]
  · rcases shape_root_mem hr with e | e
    · exact absurd (hc.symm.trans e) hx
    · rw [hc] at e
      simp [e]

/-- Soundness of the walk: when it ends at the header with the header's
root link naming the last hook, the hook it started from is an element. -/
theorem owns_loop_sound {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (n : UInt32) : ∀ (fuel : Nat) (x p steps x' p' s' : UInt32), x ≠ h →
    rb_owns.loop1 ns h n x p steps fuel = some (x', p', s') → p' = h → (rd ns h).left = x' →
    x ∈ t.inorder := by
  intro fuel
  induction fuel with
  | zero => intro x p steps x' p' s' _ e; simp [rb_owns.loop1] at e
  | succ fuel ih =>
    intro x p steps x' p' s' hx e hp hl
    unfold rb_owns.loop1 at e
    split at e
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        beq_iff_eq, getD_rd] at hc
      have hpm := ih _ _ _ _ _ _ hc.1.1.2 e hp hl
      exact child_mem ht hpm hc.2 hx
    · simp only [pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, _⟩ := e
      rcases shape_root_mem ht.shape with e2 | e2
      · exact absurd (hl.symm.trans e2) hx
      · rw [hl] at e2
        exact e2

/-- Completeness of the walk: along the context of an element it climbs to
the header and ends on the root. -/
theorem owns_loop_path {ns : Array TreeNode} {h : UInt32} (hsz : ns.size < 4294967296) :
    ∀ (c : List Frame) (p x x0 steps : UInt32) (fuel : Nat), Path ns h c p x h x0 →
    steps.toNat + c.length ≤ 64 → c.length < fuel →
    ∃ s', rb_owns.loop1 ns h ns.size.toUInt32 x p steps fuel = some (x0, h, s') := by
  intro c
  induction c with
  | nil =>
    intro p x x0 steps fuel hp _ hf
    simp only [Path] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      unfold rb_owns.loop1
      simp
  | cons f c ih =>
    intro p x x0 steps fuel hp hs hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.length_cons] at hs hf
      have h64 : steps < 64 := by
        rw [UInt32.lt_iff_toNat_lt]
        have : (64 : UInt32).toNat = 64 := rfl
        omega
      have hsucc := steps_succ (s := steps) (by omega)
      cases f with
      | L j r =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjs, hl, _, hp⟩ := hp
        obtain ⟨s', e⟩ := ih _ _ x0 (steps + 1) fuel hp (by omega) (by omega)
        unfold rb_owns.loop1
        have hlt := (lt_size hsz p).mpr hjs
        have hb : (p != h) = true := bne_iff_ne.mpr hjh
        simp only [getD_rd, h64, hlt, hl, hb, decide_true, Bool.and_self, beq_self_eq_true,
          Bool.true_or, ↓reduceIte]
        exact ⟨s', e⟩
      | R l j =>
        simp only [Path] at hp
        obtain ⟨rfl, hjh, hjs, hr, _, hp⟩ := hp
        obtain ⟨s', e⟩ := ih _ _ x0 (steps + 1) fuel hp (by omega) (by omega)
        unfold rb_owns.loop1
        have hlt := (lt_size hsz p).mpr hjs
        have hb : (p != h) = true := bne_iff_ne.mpr hjh
        simp only [getD_rd, h64, hlt, hr, hb, decide_true, Bool.and_self, beq_self_eq_true,
          Bool.or_true, ↓reduceIte]
        exact ⟨s', e⟩

/-- The height of a red-black tree of a hook array is at most 64. -/
theorem height_le_64 {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) : t.height ≤ 64 := by
  have hh := hrb.height_le
  have hl : t.inorder.length < 4294967296 := by
    have := TreeValidate.Tree.length_lt ht
    have := ht.size
    omega
  have h1 : Nat.log2 (t.inorder.length + 1) < 33 :=
    (Nat.log2_lt (by omega)).mpr
      (Nat.lt_of_lt_of_le (show t.inorder.length + 1 < 4294967297 by omega) (by decide))
  omega

/-- **`rb_owns` on an element returns true.** -/
theorem rb_owns_mem {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hrb : RedBlack ns h t) {z : UInt32} (hz : z ∈ t.inorder) (fuel : Nat) (hf : 66 ≤ fuel) :
    rb_owns ns h z fuel = some (true, ns) := by
  obtain ⟨pre, rest, he⟩ := List.append_of_mem hz
  obtain ⟨c, l, r, et, _, _, _, hp⟩ := ht.at he
  have hc : c.length < 64 := by
    have h1 := height_plug c (.node l z r)
    have h2 := height_le_64 ht hrb
    rw [et] at h2
    simp only [T.height] at h1
    omega
  obtain ⟨s', e⟩ := owns_loop_path ht.size c _ z _ 0 fuel hp
    (by have : (0 : UInt32).toNat = 0 := rfl; omega) (by omega)
  unfold rb_owns
  simp only [getD_rd, e, bind, Option.bind, pure]
  simp

/-- **`rb_owns` on a hook that is not an element returns false**, for any
links of that hook. -/
theorem rb_owns_not_mem {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {z : UInt32} (hzh : z ≠ h) (hz : z ∉ t.inorder) (fuel : Nat) (hf : 66 ≤ fuel) :
    rb_owns ns h z fuel = some (false, ns) := by
  obtain ⟨⟨x', p', s'⟩, e⟩ := owns_loop_total ns h ns.size.toUInt32 fuel z
    (ns.getD z.toNat (default : TreeNode)).parent 0 (by decide)
    (by have : (0 : UInt32).toNat = 0 := rfl; omega)
  simp only [getD_rd] at e
  unfold rb_owns
  simp only [getD_rd, e, bind, Option.bind, pure]
  by_cases hb : p' = h ∧ (rd ns h).left = x'
  · exact absurd (owns_loop_sound ht _ fuel _ _ _ _ _ _ hzh e hb.1 hb.2) hz
  · have : (p' == h && (rd ns h).left == x') = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1 : p' = h
      · right
        exact beq_false_of_ne fun h2 => hb ⟨h1, h2⟩
      · left
        exact beq_false_of_ne h1
    rw [this]

end Oak.Stdlib.Intrusive.TreeOwns
