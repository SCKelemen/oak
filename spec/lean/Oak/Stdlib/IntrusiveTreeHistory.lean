import Oak.Stdlib.IntrusiveTreeUnique
import Oak.Stdlib.IntrusiveTreeValidate
import Oak.Stdlib.IntrusiveTreeEraseFixup
import Oak.Stdlib.IntrusiveTreeBuild
import Oak.Stdlib.IntrusiveTreeBulk
import Oak.Stdlib.IntrusiveTreeOwns

/-!
# Oak.Stdlib.IntrusiveTreeHistory — every history of inserts and erases is valid

The closing corollary of the red-black tree refinement
(`IntrusiveTreeRefinement.lean`, `IntrusiveTreeColoring.lean`,
`IntrusiveTreeUnique.lean`, `IntrusiveTreeValidate.lean`,
`IntrusiveTreeErase.lean`, `IntrusiveTreeEraseFixup.lean`): the hook array
after any sequence of the extracted `rb_insert_equal`, `rb_insert_unique`,
`rb_insert_after`, `rb_link_after`, `rb_link_before`, `rb_erase`,
`tree_set_weight` and the safe-mode `rb_try_insert_equal`,
`rb_try_insert_unique` and `rb_try_erase`, started from `tree_init`,
spells a tree that the package's own validator accepts.

## What is proved

- `Good ns h t`: the invariant. `Valid` (everything `tree_validate`
  checks), `RedBlack`, and the count invariant without overflow.
- `good_init`, `good_insert_equal`, `good_insert_unique`,
  `good_insert_after`, `good_link_after`, `good_link_before`,
  `good_erase`: each operation, on a `Good` tree and an admissible
  argument, with fuel at least 66, returns and gives a `Good` tree.
  Admissible: an insert takes a hook in range that is not the header and
  not an element, whose weight keeps the total below `2 ^ 32`;
  `rb_insert_after` takes a finger that is `NIL` or an element;
  `rb_link_after` and `rb_link_before` take a position that is `NIL` or an
  element (`AtAfter`, `AtBefore`) and a hook whose key agrees with that
  position (`KeyFits`: not less than the key of the element directly
  before, not greater than the key of the element directly after); an
  erase takes an element. 66 exceeds `2 * log2 (n + 1) + 1` for every `n`
  below `2 ^ 32`.
- `good_set_weight`: `tree_set_weight` on an element, with fuel at least
  66 and the new total weight below `2 ^ 32`, keeps `Good`.
  `good_set_weight_unlinked`: on a hook in range that is not the header
  and is unlinked (its parent link is itself; `elem_parent_ne`: so it is
  not an element), for any weight and fuel, it sets the hook's weight and
  count, changes nothing else, and keeps `Good`.
  `set_weight_header_rejected`: on the header itself it is not admissible;
  after `tree_init` it sets the header's count and `rb_validate` returns
  false (evaluated in the kernel).
- The safe-mode forms. `rb_try_insert_equal_ok`, `rb_try_insert_unique_ok`,
  `rb_try_erase_ok`: for any hook array, on an argument that passes the
  check (`tree_insert_check_ok`, `tree_erase_check_ok`, and for the erase
  the membership walk `rb_owns`, `IntrusiveTreeOwns.lean`) the safe-mode
  form is the normal-mode form with `Ok i` (or `Err Duplicate` when
  `rb_insert_unique` returns another hook). `rb_try_erase_refused`: when
  the walk returns false the safe-mode erase is `Err NotLinked` with the
  array unchanged. On a `Good` tree, for every
  hook index: `good_try_insert_equal` and `good_try_insert_unique`
  (`Err OutOfBounds` or `Err AlreadyLinked` with the array unchanged, or
  the normal-mode insert and a `Good` result, or for the unique form
  `Err Duplicate` with the array unchanged; the only hypothesis is that
  the total weight stays below `2 ^ 32` when the hook is inserted) and
  `good_try_erase` (for an element the normal-mode erase and a `Good`
  result; for every other hook index `Err OutOfBounds` or `Err NotLinked`
  with the array unchanged, including a hook that is linked but is not an
  element of this tree: one with stale links, or an element of another
  tree of the same hook array). `try_erase_foreign_refused` evaluates
  that last case in the kernel on two trees in one hook array.
- `Reach h ns`: `ns` is the hook array after such a sequence.
  `reach_good`, and from it `reach_valid` (a reached array spells a tree
  that is `Valid` and `RedBlack`, of height at most `2 * log2 (n + 1)`
  for its `n` elements) and `reach_validates` (`rb_validate` returns true
  on it and leaves it unchanged, by `rb_validate_decides`).
- `KeyFits` is needed and the package does not check it:
  `link_after_unfit_rejected` and `link_before_unfit_rejected` evaluate,
  in the kernel, a two-element history in which the second hook is linked
  at a position its key does not agree with, and `rb_validate` returns
  false on the result. `insert_after_unfit_accepted`: `rb_insert_after`
  with the same finger and hook is accepted (the hint is checked).

- `good_build_sorted`: `rb_build_sorted` (`IntrusiveTreeBuild.lean`) on an
  empty `Good` tree and a run of distinct hooks in range, none the header,
  with non-decreasing keys and total weight below `2 ^ 32`, gives a `Good`
  tree whose in-order sequence is the run. A step of `Reach`, with fuel at
  least `n + 34`.

- `good_clear_unlink`: `tree_clear_unlink` (`IntrusiveTreeBulk.lean`) on a
  well-formed tree, with fuel at least twice the size of the hook array,
  gives the empty `Good` tree, returns the number of elements, leaves
  every former element unlinked and every other hook but the header
  untouched. `tree_clear` and `tree_clear_unlink` are steps of `Reach`.

## What is not proved

Histories whose total weight reaches `2 ^ 32`: the count equations modulo
`2 ^ 32` that `tree_validate` checks are proved to be kept only through
the count invariant without overflow. `tree_set_weight` on a hook linked
under another header of the same hook array is not a step of `Reach`.
-/

namespace Oak.Stdlib.Intrusive.TreeHistory

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring
open Oak.Stdlib.Intrusive.TreeUnique
open Oak.Stdlib.Intrusive.TreeValidate
open Oak.Stdlib.Intrusive.TreeErase
open Oak.Stdlib.Intrusive.TreeEraseFixup
open Oak.Stdlib.Intrusive.TreeBuild
open Oak.Stdlib.Intrusive.TreeBulk
open Oak.Stdlib.Intrusive.TreeOwns

/-- The invariant of a tree built by inserts and erases: everything
`tree_validate` checks, the red-black coloring, and the count invariant
without overflow. -/
structure Good (ns : Array TreeNode) (h : UInt32) (t : T) : Prop where
  valid : Valid ns h t
  rb : RedBlack ns h t
  counted : TreeRefinement.Counted ns t

theorem valid_of {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (hso : Sorted ns t) (hfc : FirstCached ns h t) (hc : TreeRefinement.Counted ns t)
    (hk : (rd ns h).key.toNat = t.inorder.length) (hb : (rd ns h).meta_ = 0)
    (h0 : (rd ns h).count = 0) : Valid ns h t :=
  ⟨ht, hso, hfc, ((counted_iff_wrap h0 ht.shape).mp hc).1, hk, hb, h0⟩

/-- Fuel 66 exceeds `2 * log2 (n + 1) + 1` for every tree of a hook
array. -/
theorem fuel_ok {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t) {fuel : Nat}
    (hf : 66 ≤ fuel) : 2 * Nat.log2 (t.inorder.length + 1) + 1 < fuel := by
  have hl := TreeValidate.Tree.length_lt ht
  have hs := ht.size
  have h1 : Nat.log2 (t.inorder.length + 1) < 33 :=
    (Nat.log2_lt (by omega)).mpr
      (Nat.lt_of_lt_of_le (show t.inorder.length + 1 < 4294967297 by omega) (by decide))
  omega

theorem key_succ {k : UInt64} {n : Nat} (hk : k.toNat = n) (hn : n < 4294967296) :
    (k + 1).toNat = n + 1 := by
  have e : (k + 1).toNat = (k.toNat + 1) % 18446744073709551616 := by
    rw [UInt64.toNat_add]
    rfl
  rw [e, hk]
  omega

theorem key_pred {k : UInt64} {n : Nat} (hk : k.toNat = n + 1) : (k - 1).toNat = n := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1, hk]; omega)), h1, hk]
  rfl

/-- **`tree_init`** gives the empty `Good` tree. -/
theorem good_init {ns : Array TreeNode} {h : UInt32} (hsz : ns.size < 4294967296)
    (hh : h.toNat < ns.size) (fuel : Nat) :
    ∃ ns', tree_init ns h fuel = some ((), ns') ∧ Good ns' h .nil := by
  obtain ⟨ns', e, ht, hrb, hfc, hc, h0, _⟩ := tree_init_spec hsz hh fuel
  refine ⟨ns', e, valid_of ht List.Pairwise.nil hfc hc ?_ hrb.header h0, hrb, hc⟩
  have e2 : ns' = ns.setIfInBounds h.toNat
      ({ key := 0, parent := h, left := h, right := h, meta_ := 0, count := 0, weight := 0 } :
        TreeNode) := by
    have e3 : tree_init ns h fuel = some ((), ns.setIfInBounds h.toNat
        ({ key := 0, parent := h, left := h, right := h, meta_ := 0, count := 0, weight := 0 } :
          TreeNode)) := rfl
    rw [e] at e3
    exact (Prod.mk.inj (Option.some.inj e3)).2
  rw [e2, rd_set _ _ _ _ hh, if_pos rfl]
  rfl

/-- **`rb_insert_equal` keeps `Good`.** -/
theorem good_insert_equal {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (hw : wsum ns t + (rd ns i).weight.toNat < 4294967296) (fuel : Nat) (hf : 66 ≤ fuel) :
    ∃ ns' t' pre post, rb_insert_equal ns h i fuel = some ((), ns') ∧ Good ns' h t' ∧
      t.inorder = pre ++ post ∧ t'.inorder = pre ++ i :: post := by
  have ht := hg.valid.tree
  obtain ⟨ns', t', pre, post, e, hfx, _, _, hso', hrb'⟩ :=
    rb_insert_equal_balanced ht hg.valid.sorted hg.rb hi hih hit fuel (fuel_ok ht hf)
  have hc' := hfx.counted hg.counted hg.valid.count hw
  have hlen : t.inorder.length < 4294967296 := by
    have := TreeValidate.Tree.length_lt ht
    have := ht.size
    omega
  refine ⟨ns', t', pre, post, e, ⟨valid_of hfx.tree hso' (hfx.first hg.valid.first) hc' ?_
    hfx.header_black (hfx.hcount.trans hg.valid.count), hrb', hc'⟩, hfx.old, hfx.new⟩
  rw [hfx.hkey, key_succ hg.valid.size hlen, hfx.new, hfx.old]
  simp only [List.length_append, List.length_cons]
  omega

/-- **`rb_insert_unique` keeps `Good`**, whether it inserts the hook or
finds its key present. -/
theorem good_insert_unique {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (hw : wsum ns t + (rd ns i).weight.toNat < 4294967296) (fuel : Nat) (hf : 66 ≤ fuel) :
    ∃ r ns' t', rb_insert_unique ns h i fuel = some (r, ns') ∧ Good ns' h t' := by
  have ht := hg.valid.tree
  rcases rb_insert_unique_spec ht hg.valid.sorted hg.rb hi hih hit fuel (fuel_ok ht hf) with
    ⟨ns', t', pre, post, e, hfx, _, _, hso', hrb'⟩ | ⟨r, e, _, _⟩
  · have hc' := hfx.counted hg.counted hg.valid.count hw
    have hlen : t.inorder.length < 4294967296 := by
      have := TreeValidate.Tree.length_lt ht
      have := ht.size
      omega
    refine ⟨i, ns', t', e, valid_of hfx.tree hso' (hfx.first hg.valid.first) hc' ?_
      hfx.header_black (hfx.hcount.trans hg.valid.count), hrb', hc'⟩
    rw [hfx.hkey, key_succ hg.valid.size hlen, hfx.new, hfx.old]
    simp only [List.length_append, List.length_cons]
    omega
  · exact ⟨r, ns, t, e, hg⟩

/-- **`rb_erase` keeps `Good`.** -/
theorem good_erase {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t) {z : UInt32}
    (hz : z ∈ t.inorder) (fuel : Nat) (hf : 66 ≤ fuel) :
    ∃ ns' t' pre rest, rb_erase ns h z fuel = some ((), ns') ∧ Good ns' h t' ∧
      t.inorder = pre ++ z :: rest ∧ t'.inorder = pre ++ rest := by
  have ht := hg.valid.tree
  obtain ⟨pre, rest, he⟩ := List.append_of_mem hz
  have hfl := fuel_ok ht hf
  obtain ⟨ns', t', e, hrm, hrb', hso', hc'⟩ :=
    rb_erase_balanced ht hg.valid.first hg.rb hg.valid.sorted hg.counted hg.valid.count he fuel
      (by omega)
  refine ⟨ns', t', pre, rest, e, ⟨valid_of hrm.tree hso' hrm.first hc' ?_
    (hrm.hmeta.trans hg.valid.black) (hrm.hcount.trans hg.valid.count), hrb', hc'⟩, he, hrm.new⟩
  have hk : (rd ns h).key.toNat = (pre ++ rest).length + 1 := by
    rw [hg.valid.size, he]
    simp only [List.length_append, List.length_cons]
    omega
  rw [hrm.hkey, key_pred hk, hrm.new]

/-! ## The positional inserts -/

/-- A `Fixed` insert whose hook's key fits between the elements before and
after it keeps the search order. -/
theorem fixed_sorted {ns ns' : Array TreeNode} {h : UInt32} {t t' : T} {i : UInt32}
    {pre post : List UInt32} (ht : Tree ns h t) (hso : Sorted ns t)
    (hfx : Fixed ns ns' h t t' i pre post) (hih : i ≠ h)
    (hpre : ∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key)
    (hpost : ∀ b ∈ post, (rd ns i).key ≤ (rd ns b).key) : Sorted ns' t' := by
  unfold Sorted at hso ⊢
  rw [hfx.new]
  rw [hfx.old] at hso
  have hmem : ∀ j ∈ pre ++ post, j ≠ h :=
    fun j hj => (shape_mem ht.shape j (by rw [hfx.old]; exact hj)).1
  refine pairwise_key_congr (ns := ns) (fun j hj => hfx.key j ?_) ?_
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

/-- A `Fixed` insert that keeps the search order and the coloring keeps
`Good`, when the new total weight is below `2 ^ 32`. -/
theorem good_of_fixed {ns ns' : Array TreeNode} {h : UInt32} {t t' : T} {i : UInt32}
    {pre post : List UInt32} (hg : Good ns h t) (hfx : Fixed ns ns' h t t' i pre post)
    (hso' : Sorted ns' t') (hrb' : RedBlack ns' h t')
    (hw : wsum ns t + (rd ns i).weight.toNat < 4294967296) : Good ns' h t' := by
  have ht := hg.valid.tree
  have hc' := hfx.counted hg.counted hg.valid.count hw
  have hlen : t.inorder.length < 4294967296 := by
    have := TreeValidate.Tree.length_lt ht
    have := ht.size
    omega
  refine ⟨valid_of hfx.tree hso' (hfx.first hg.valid.first) hc' ?_
    hfx.header_black (hfx.hcount.trans hg.valid.count), hrb', hc'⟩
  rw [hfx.hkey, key_succ hg.valid.size hlen, hfx.new, hfx.old]
  simp only [List.length_append, List.length_cons]
  omega

/-- **`rb_insert_after` keeps `Good`**, for a finger that is `NIL` or an
element, whether or not the hint fits. -/
theorem good_insert_after {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (hw : wsum ns t + (rd ns i).weight.toNat < 4294967296) {finger : UInt32}
    (hfin : finger = NIL ∨ finger ∈ t.inorder) (fuel : Nat) (hf : 66 ≤ fuel) :
    ∃ ns' t' pre post, rb_insert_after ns h finger i fuel = some ((), ns') ∧ Good ns' h t' ∧
      t.inorder = pre ++ post ∧ t'.inorder = pre ++ i :: post ∧
      (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key < (rd ns b).key) := by
  have ht := hg.valid.tree
  have hfl := fuel_ok ht hf
  rcases hfin with rfl | hfin
  · obtain ⟨ns', t', pre, post, e, hfx, hpre, hpost, hso', hrb'⟩ :=
      rb_insert_after_nil_spec ht hg.valid.first hg.valid.sorted hg.rb hi hih hit fuel hfl
    exact ⟨ns', t', pre, post, e, good_of_fixed hg hfx hso' hrb' hw, hfx.old, hfx.new, hpre,
      hpost⟩
  · obtain ⟨pre0, rest, he⟩ := List.append_of_mem hfin
    obtain ⟨ns', t', pre, post, e, hfx, hpre, hpost, hso', hrb'⟩ :=
      rb_insert_after_spec ht hg.valid.sorted hg.rb hi hih hit he fuel hfl
    exact ⟨ns', t', pre, post, e, good_of_fixed hg hfx hso' hrb' hw, hfx.old, hfx.new, hpre,
      hpost⟩

/-- The position directly after `finger`: the in-order sequence splits as
`pre ++ post` with `finger` the last hook of `pre`, or `pre` empty for
`NIL`. -/
def AtAfter (finger : UInt32) (pre : List UInt32) : Prop :=
  (finger = NIL ∧ pre = []) ∨ pre.getLast? = some finger

/-- The position directly before `pos`: `pos` is the first hook of `post`,
or `post` is empty for `NIL`. -/
def AtBefore (pos : UInt32) (post : List UInt32) : Prop :=
  (pos = NIL ∧ post = []) ∨ post.head? = some pos

/-- The key of hook `i` agrees with the position between `pre` and `post`:
it is not less than the key of the element directly before and not greater
than the key of the element directly after. `rb_link_after` and
`rb_link_before` compare no keys, so this is the caller's obligation. -/
def KeyFits (ns : Array TreeNode) (pre post : List UInt32) (i : UInt32) : Prop :=
  (∀ a, pre.getLast? = some a → (rd ns a).key ≤ (rd ns i).key) ∧
    (∀ b, post.head? = some b → (rd ns i).key ≤ (rd ns b).key)

/-- In a sorted sequence, agreeing with the two neighbors is agreeing with
every element. -/
theorem keyFits_all {ns : Array TreeNode} {pre post : List UInt32} {i : UInt32}
    (hp : (pre ++ post).Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key))
    (hk : KeyFits ns pre post i) :
    (∀ a ∈ pre, (rd ns a).key ≤ (rd ns i).key) ∧
      (∀ b ∈ post, (rd ns i).key ≤ (rd ns b).key) := by
  rw [List.pairwise_append] at hp
  constructor
  · intro a ha
    rcases List.eq_nil_or_concat pre with e | ⟨L, l, e⟩
    · rw [e] at ha
      simp at ha
    · have hl := hk.1 l (by rw [e]; simp)
      have hp1 := hp.1
      rw [e] at ha hp1
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at ha
      simp only [List.concat_eq_append, List.pairwise_append] at hp1
      rcases ha with ha | ha
      · exact UInt64.le_trans (hp1.2.2 a ha l (by simp)) hl
      · rw [ha]
        exact hl
  · intro b hb
    cases post with
    | nil => simp at hb
    | cons p post =>
      have hp0 := hk.2 p (by simp)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hp0
      · exact UInt64.le_trans hp0 ((List.pairwise_cons.mp hp.2.1).1 b hb)

/-- **`rb_link_after` keeps `Good`** when the key of the hook agrees with
the position. -/
theorem good_link_after {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (hw : wsum ns t + (rd ns i).weight.toNat < 4294967296) {finger : UInt32}
    {pre post : List UInt32} (he : t.inorder = pre ++ post) (hat : AtAfter finger pre)
    (hk : KeyFits ns pre post i) (fuel : Nat) (hf : 66 ≤ fuel) :
    ∃ ns' t', rb_link_after ns h finger i fuel = some ((), ns') ∧ Good ns' h t' ∧
      t'.inorder = pre ++ i :: post := by
  have ht := hg.valid.tree
  have hfl := fuel_ok ht hf
  have hso := hg.valid.sorted
  unfold Sorted at hso
  rw [he] at hso
  obtain ⟨hpre, hpost⟩ := keyFits_all hso hk
  rcases hat with ⟨rfl, rfl⟩ | hl
  · obtain ⟨ns', t', e, hfx, hrb'⟩ :=
      rb_link_after_nil_balanced ht hg.valid.first hg.rb hi hih hit fuel hfl
    have e2 : t.inorder = post := by simpa using he
    rw [e2] at hfx
    exact ⟨ns', t', e, good_of_fixed hg hfx (fixed_sorted ht hg.valid.sorted hfx hih hpre hpost)
      hrb' hw, hfx.new⟩
  · obtain ⟨pre0, e0⟩ := List.getLast?_eq_some_iff.mp hl
    have he2 : t.inorder = pre0 ++ finger :: post := by rw [he, e0]; simp
    obtain ⟨ns', t', e, hfx, hrb'⟩ := rb_link_after_balanced ht hg.rb hi hih hit he2 fuel hfl
    rw [← e0] at hfx
    exact ⟨ns', t', e, good_of_fixed hg hfx (fixed_sorted ht hg.valid.sorted hfx hih hpre hpost)
      hrb' hw, hfx.new⟩

/-- **`rb_link_before` keeps `Good`** when the key of the hook agrees with
the position. -/
theorem good_link_before {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hit : i ∉ t.inorder)
    (hw : wsum ns t + (rd ns i).weight.toNat < 4294967296) {pos : UInt32}
    {pre post : List UInt32} (he : t.inorder = pre ++ post) (hat : AtBefore pos post)
    (hk : KeyFits ns pre post i) (fuel : Nat) (hf : 66 ≤ fuel) :
    ∃ ns' t', rb_link_before ns h pos i fuel = some ((), ns') ∧ Good ns' h t' ∧
      t'.inorder = pre ++ i :: post := by
  have ht := hg.valid.tree
  have hfl := fuel_ok ht hf
  have hso := hg.valid.sorted
  unfold Sorted at hso
  rw [he] at hso
  obtain ⟨hpre, hpost⟩ := keyFits_all hso hk
  rcases hat with ⟨rfl, rfl⟩ | hl
  · obtain ⟨ns', t', e, hfx, hrb'⟩ := rb_link_before_nil_balanced ht hg.rb hi hih hit fuel hfl
    have e2 : t.inorder = pre := by simpa using he
    rw [e2] at hfx
    exact ⟨ns', t', e, good_of_fixed hg hfx (fixed_sorted ht hg.valid.sorted hfx hih hpre hpost)
      hrb' hw, hfx.new⟩
  · obtain ⟨rest, e0⟩ : ∃ rest, post = pos :: rest := by
      cases post with
      | nil => simp at hl
      | cons p rest => exact ⟨rest, by simp at hl; rw [hl]⟩
    have he2 : t.inorder = pre ++ pos :: rest := by rw [he, e0]
    obtain ⟨ns', t', e, hfx, hrb'⟩ :=
      rb_link_before_balanced ht hg.valid.first hg.rb hi hih hit he2 fuel hfl
    rw [← e0] at hfx
    exact ⟨ns', t', e, good_of_fixed hg hfx (fixed_sorted ht hg.valid.sorted hfx hih hpre hpost)
      hrb' hw, hfx.new⟩

/-! ## `tree_set_weight` -/

/-- An element's parent link is not the element itself: the test by which
the package tells a linked hook from an unlinked one. -/
theorem elem_parent_ne {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    {i : UInt32} (hi : i ∈ t.inorder) : (rd ns i).parent ≠ i := by
  obtain ⟨pre, rest, he⟩ := List.append_of_mem hi
  obtain ⟨c, l, r, e, hpre, hrest, hs, hp⟩ := ht.at he
  have hn2 := ht.nodup
  rw [e, inorder_plug] at hn2
  simp only [T.inorder] at hn2
  have hih : i ≠ h := (shape_mem ht.shape i hi).1
  have hic : i ∉ before c ++ after c := by grind
  rcases path_parent hp with ⟨_, e2, _⟩ | ⟨_, _, _, e2⟩
  · rw [e2]; exact hih.symm
  · exact mem_ne e2 hic

/-- **`tree_set_weight` on an element keeps `Good`** when the new total
weight is below `2 ^ 32`. -/
theorem good_set_weight {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    {i : UInt32} (hi : i ∈ t.inorder) (w : UInt32)
    (hb : wsum ns t - (rd ns i).weight.toNat + w.toNat < 4294967296) (fuel : Nat)
    (hf : 66 ≤ fuel) :
    ∃ ns', tree_set_weight ns h i w fuel = some ((), ns') ∧ Good ns' h t ∧
      (rd ns' i).weight = w ∧ (∀ j, j ≠ i → (rd ns' j).weight = (rd ns j).weight) := by
  have ht := hg.valid.tree
  have hfl := fuel_ok ht hf
  obtain ⟨pre, rest, he⟩ := List.append_of_mem hi
  obtain ⟨ns', e, ht', hc', hrb', _, hwi, hwo, hall, hout, _⟩ :=
    tree_set_weight_balanced ht hg.counted hg.rb he w hb fuel (by omega)
  have hh : rd ns' h = rd ns h := hout h (fun hm => (shape_mem ht.shape h hm).1 rfl)
  refine ⟨ns', e, ⟨valid_of ht' ?_ ?_ hc' ?_ ?_ ?_, hrb', hc'⟩, hwi, hwo⟩
  · exact pairwise_key_congr (fun j _ => (hall j).2.1) hg.valid.sorted
  · unfold FirstCached
    rw [hh]
    exact hg.valid.first
  · rw [hh]; exact hg.valid.size
  · rw [hh]; exact hg.valid.black
  · rw [hh]; exact hg.valid.count

/-- **`tree_set_weight` on an unlinked hook keeps `Good`**: the hook gets
the weight, its count becomes the weight, and nothing else changes. No
bound on the weight is needed: the hook is not an element. -/
theorem good_set_weight_unlinked {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    {i : UInt32} (hi : i.toNat < ns.size) (hih : i ≠ h) (hpar : (rd ns i).parent = i)
    (w : UInt32) (fuel : Nat) :
    ∃ ns', tree_set_weight ns h i w fuel = some ((), ns') ∧ Good ns' h t ∧
      rd ns' i = { rd ns i with weight := w, count := w } ∧
      (∀ j, j ≠ i → rd ns' j = rd ns j) := by
  have ht := hg.valid.tree
  have hit : i ∉ t.inorder := fun hm => elem_parent_ne ht hm hpar
  obtain ⟨n1, en1⟩ : ∃ n1, n1 = upd ns i (fun n => { n with weight := w }) := ⟨_, rfl⟩
  have hsz1 : n1.size = ns.size := by rw [en1]; exact size_upd _ _ _
  have hn1 : ∀ k, rd n1 k = if k = i then { rd ns i with weight := w } else rd ns k := by
    intro k; rw [en1, rd_upd _ _ _ _ hi]
  obtain ⟨ns', en2⟩ : ∃ n2, n2 = upd n1 i (fun n => { n with count := w }) := ⟨_, rfl⟩
  have hsz : ns'.size = ns.size := by rw [en2, size_upd]; exact hsz1
  have hrd : ∀ k, rd ns' k =
      if k = i then { rd ns i with weight := w, count := w } else rd ns k := by
    intro k
    rw [en2, rd_upd _ _ _ _ (by rw [hsz1]; exact hi), hn1, hn1]
    by_cases hk : k = i <;> simp [hk]
  have e : tree_set_weight ns h i w fuel = some ((), ns') := by
    have hp1 : (rd n1 i).parent = i := by rw [hn1, if_pos rfl]; exact hpar
    rw [en2]
    rw [en1] at hp1 ⊢
    unfold tree_set_weight
    simp only [getD_rd]
    simp only [upd] at hp1 ⊢
    simp only [hp1, beq_self_eq_true, ↓reduceIte]
    rfl
  have hoff : ∀ j, j ≠ i → rd ns' j = rd ns j := fun j hj => by rw [hrd, if_neg hj]
  have hin : ∀ j ∈ t.inorder, rd ns' j = rd ns j := fun j hj => hoff j (mem_ne hj hit)
  have hh : rd ns' h = rd ns h := hoff h hih.symm
  have hl : ∀ j, SameLinks ns ns' j := by
    intro j
    rw [SameLinks, hrd]
    by_cases hji : j = i
    · rw [hji]; simp
    · simp [hji]
  have hm : ∀ j, (rd ns' j).meta_ = (rd ns j).meta_ := by
    intro j
    rw [hrd]
    by_cases hji : j = i
    · rw [hji]; simp
    · simp [hji]
  have hk : ∀ j, (rd ns' j).key = (rd ns j).key := by
    intro j
    rw [hrd]
    by_cases hji : j = i
    · rw [hji]; simp
    · simp [hji]
  have hc' : TreeRefinement.Counted ns' t :=
    counted_congr_on (fun j hj => by rw [hin j hj]) (fun j hj => by rw [hin j hj]) hg.counted
  refine ⟨ns', e, ⟨valid_of (ht.links hsz hl) ?_ ?_ hc' ?_ ?_ ?_, ?_, hc'⟩, ?_, hoff⟩
  · exact pairwise_key_congr (fun j _ => hk j) hg.valid.sorted
  · unfold FirstCached
    rw [hh]
    exact hg.valid.first
  · rw [hh]; exact hg.valid.size
  · rw [hh]; exact hg.valid.black
  · rw [hh]; exact hg.valid.count
  · exact ⟨by rw [hm]; exact hg.rb.header, (black_congr (fun j _ => hm j)).mpr hg.rb.root,
      colored_congr (fun j _ => hm j) hg.rb.colored⟩
  · rw [hrd, if_pos rfl]

/-! ## The safe-mode forms -/

/-- The insertion check passes (0) on an unlinked hook in range that is
not the header. -/
theorem tree_insert_check_ok {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size) (hih : i ≠ h)
    (hpar : (rd nodes i).parent = i) (fuel : Nat) :
    tree_insert_check nodes h i fuel = some (0, nodes) := by
  have h1 : ¬ h ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  have h2 : ¬ i ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  unfold tree_insert_check
  simp only [getD_rd]
  simp [h1, h2, hih, hpar]

/-- The erase check passes (0) on a linked hook in range that is not the
header. -/
theorem tree_erase_check_ok {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size) (hih : i ≠ h)
    (hpar : (rd nodes i).parent ≠ i) (fuel : Nat) :
    tree_erase_check nodes h i fuel = some (0, nodes) := by
  have h1 : ¬ h ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  have h2 : ¬ i ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  unfold tree_erase_check
  simp only [getD_rd]
  simp [h1, h2, hih, hpar]

/-- **`rb_try_insert_equal` on a hook that passes the check** is
`rb_insert_equal` returning `Ok i`. -/
theorem rb_try_insert_equal_ok {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size) (hih : i ≠ h)
    (hpar : (rd nodes i).parent = i) (fuel : Nat) :
    rb_try_insert_equal nodes h i fuel =
      (rb_insert_equal nodes h i fuel).map (fun r => (Result_u32_Error.Ok i, r.2)) := by
  unfold rb_try_insert_equal
  rw [tree_insert_check_ok hsz hh hi hih hpar]
  rcases e : rb_insert_equal nodes h i fuel with _ | v <;> simp [e]

/-- **`rb_try_insert_unique` on a hook that passes the check** is
`rb_insert_unique`, returning `Ok i` when that returns `i` and
`Err Duplicate` otherwise. -/
theorem rb_try_insert_unique_ok {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size) (hih : i ≠ h)
    (hpar : (rd nodes i).parent = i) (fuel : Nat) :
    rb_try_insert_unique nodes h i fuel =
      (rb_insert_unique nodes h i fuel).map (fun r =>
        (if r.1 == i then Result_u32_Error.Ok i else Result_u32_Error.Err Error.Duplicate,
          r.2)) := by
  unfold rb_try_insert_unique
  rw [tree_insert_check_ok hsz hh hi hih hpar]
  rcases e : rb_insert_unique nodes h i fuel with _ | v <;> simp [e]

/-- **`rb_try_erase` on a hook that passes the check and the membership
walk** is `rb_erase` returning `Ok i`. -/
theorem rb_try_erase_ok {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size) (hih : i ≠ h)
    (hpar : (rd nodes i).parent ≠ i) (fuel : Nat)
    (hown : rb_owns nodes h i fuel = some (true, nodes)) :
    rb_try_erase nodes h i fuel =
      (rb_erase nodes h i fuel).map (fun r => (Result_u32_Error.Ok i, r.2)) := by
  unfold rb_try_erase
  rw [tree_erase_check_ok hsz hh hi hih hpar]
  rcases e : rb_erase nodes h i fuel with _ | v <;> simp [e, hown]

/-- **`rb_try_erase` on a hook that passes the check and fails the
membership walk** is `Err NotLinked`, and the hook array is unchanged. -/
theorem rb_try_erase_refused {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size) (hih : i ≠ h)
    (hpar : (rd nodes i).parent ≠ i) (fuel : Nat)
    (hown : rb_owns nodes h i fuel = some (false, nodes)) :
    rb_try_erase nodes h i fuel = some (.Err .NotLinked, nodes) := by
  unfold rb_try_erase
  rw [tree_erase_check_ok hsz hh hi hih hpar]
  simp [hown]

/-- **`rb_try_insert_equal` on a `Good` tree, for every hook index.** It
returns `Err OutOfBounds` and the unchanged array when the index is out of
range; `Err AlreadyLinked` and the unchanged array when the hook is the
header or linked; and otherwise `Ok i` and the array `rb_insert_equal`
gives, which is `Good` (given that the new total weight is below
`2 ^ 32`). -/
theorem good_try_insert_equal {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    (i : UInt32)
    (hw : i ∉ t.inorder → wsum ns t + (rd ns i).weight.toNat < 4294967296) (fuel : Nat)
    (hf : 66 ≤ fuel) :
    (ns.size ≤ i.toNat ∧
      rb_try_insert_equal ns h i fuel = some (.Err .OutOfBounds, ns)) ∨
    (i.toNat < ns.size ∧ (i = h ∨ (rd ns i).parent ≠ i) ∧
      rb_try_insert_equal ns h i fuel = some (.Err .AlreadyLinked, ns)) ∨
    (i.toNat < ns.size ∧ i ≠ h ∧ (rd ns i).parent = i ∧ i ∉ t.inorder ∧
      ∃ ns' t' pre post, rb_try_insert_equal ns h i fuel = some (.Ok i, ns') ∧
        rb_insert_equal ns h i fuel = some ((), ns') ∧ Good ns' h t' ∧
        t.inorder = pre ++ post ∧ t'.inorder = pre ++ i :: post) := by
  have ht := hg.valid.tree
  by_cases hi : i.toNat < ns.size
  · by_cases hl : i = h ∨ (rd ns i).parent ≠ i
    · exact Or.inr (Or.inl ⟨hi, hl, rb_try_insert_equal_already_linked ht.size ht.header hi hl fuel⟩)
    · have hih : i ≠ h := fun e => hl (Or.inl e)
      have hpar : (rd ns i).parent = i := Classical.byContradiction fun e => hl (Or.inr e)
      have hit : i ∉ t.inorder := fun hm => elem_parent_ne ht hm hpar
      obtain ⟨ns', t', pre, post, e, hg', ho, hn⟩ :=
        good_insert_equal hg hi hih hit (hw hit) fuel hf
      refine Or.inr (Or.inr ⟨hi, hih, hpar, hit, ns', t', pre, post, ?_, e, hg', ho, hn⟩)
      rw [rb_try_insert_equal_ok ht.size ht.header hi hih hpar, e]
      rfl
  · exact Or.inl ⟨by omega,
      rb_try_insert_equal_out_of_bounds ht.size (Or.inr (by omega)) fuel⟩

/-- **`rb_try_insert_unique` on a `Good` tree, for every hook index.**
`Err OutOfBounds` or `Err AlreadyLinked` and the unchanged array as for
`rb_try_insert_equal`; otherwise either `Ok i` and the array
`rb_insert_unique` gives, which is `Good` with `i` a new element, or
`Err Duplicate` and the unchanged array, when an element has the key of
`i`. -/
theorem good_try_insert_unique {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    (i : UInt32)
    (hw : i ∉ t.inorder → wsum ns t + (rd ns i).weight.toNat < 4294967296) (fuel : Nat)
    (hf : 66 ≤ fuel) :
    (ns.size ≤ i.toNat ∧
      rb_try_insert_unique ns h i fuel = some (.Err .OutOfBounds, ns)) ∨
    (i.toNat < ns.size ∧ (i = h ∨ (rd ns i).parent ≠ i) ∧
      rb_try_insert_unique ns h i fuel = some (.Err .AlreadyLinked, ns)) ∨
    (i.toNat < ns.size ∧ i ≠ h ∧ (rd ns i).parent = i ∧ i ∉ t.inorder ∧
      ((∃ ns' t' pre post, rb_try_insert_unique ns h i fuel = some (.Ok i, ns') ∧
          rb_insert_unique ns h i fuel = some (i, ns') ∧ Good ns' h t' ∧
          t.inorder = pre ++ post ∧ t'.inorder = pre ++ i :: post) ∨
        (rb_try_insert_unique ns h i fuel = some (.Err .Duplicate, ns) ∧
          ∃ e ∈ t.inorder, (rd ns e).key = (rd ns i).key))) := by
  have ht := hg.valid.tree
  by_cases hi : i.toNat < ns.size
  · by_cases hl : i = h ∨ (rd ns i).parent ≠ i
    · exact Or.inr (Or.inl ⟨hi, hl,
        rb_try_insert_unique_already_linked ht.size ht.header hi hl fuel⟩)
    · have hih : i ≠ h := fun e => hl (Or.inl e)
      have hpar : (rd ns i).parent = i := Classical.byContradiction fun e => hl (Or.inr e)
      have hit : i ∉ t.inorder := fun hm => elem_parent_ne ht hm hpar
      refine Or.inr (Or.inr ⟨hi, hih, hpar, hit, ?_⟩)
      rcases rb_insert_unique_spec ht hg.valid.sorted hg.rb hi hih hit fuel (fuel_ok ht hf) with
        ⟨ns', t', pre, post, e, hfx, _, _, hso', hrb'⟩ | ⟨r, e, hr, hk⟩
      · refine Or.inl ⟨ns', t', pre, post, ?_, e, good_of_fixed hg hfx hso' hrb' (hw hit),
          hfx.old, hfx.new⟩
        rw [rb_try_insert_unique_ok ht.size ht.header hi hih hpar, e]
        simp
      · refine Or.inr ⟨?_, r, hr, hk⟩
        have hri : r ≠ i := mem_ne hr hit
        rw [rb_try_insert_unique_ok ht.size ht.header hi hih hpar, e]
        simp [hri]
  · exact Or.inl ⟨by omega,
      rb_try_insert_unique_out_of_bounds ht.size (Or.inr (by omega)) fuel⟩

/-- **`rb_try_erase` on a `Good` tree, for every hook index.**
`Err OutOfBounds` and the unchanged array when the index is out of range;
`Err NotLinked` and the unchanged array when the hook is the header or is
not an element of this tree (unlinked, holding stale links, or linked
under another header of the same hook array); and for an element, `Ok z`
and the array `rb_erase` gives, which is `Good`. -/
theorem good_try_erase {ns : Array TreeNode} {h : UInt32} {t : T} (hg : Good ns h t)
    (z : UInt32) (fuel : Nat) (hf : 66 ≤ fuel) :
    (ns.size ≤ z.toNat ∧ rb_try_erase ns h z fuel = some (.Err .OutOfBounds, ns)) ∨
    (z.toNat < ns.size ∧ z ∉ t.inorder ∧
      rb_try_erase ns h z fuel = some (.Err .NotLinked, ns)) ∨
    (z ∈ t.inorder ∧ ∃ ns' t' pre rest, rb_try_erase ns h z fuel = some (.Ok z, ns') ∧
      rb_erase ns h z fuel = some ((), ns') ∧ Good ns' h t' ∧
      t.inorder = pre ++ z :: rest ∧ t'.inorder = pre ++ rest) := by
  have ht := hg.valid.tree
  by_cases hi : z.toNat < ns.size
  · by_cases hl : z = h ∨ (rd ns z).parent = z
    · refine Or.inr (Or.inl ⟨hi, fun hm => ?_,
        rb_try_erase_not_linked ht.size ht.header hi hl fuel⟩)
      rcases hl with e | e
      · exact (shape_mem ht.shape z hm).1 e
      · exact elem_parent_ne ht hm e
    · have hih : z ≠ h := fun e => hl (Or.inl e)
      have hpar : (rd ns z).parent ≠ z := fun e => hl (Or.inr e)
      by_cases hz : z ∈ t.inorder
      · obtain ⟨ns', t', pre, rest, e, hg', ho, hn⟩ := good_erase hg hz fuel hf
        refine Or.inr (Or.inr ⟨hz, ns', t', pre, rest, ?_, e, hg', ho, hn⟩)
        rw [rb_try_erase_ok ht.size ht.header hi hih hpar fuel (rb_owns_mem ht hg.rb hz fuel hf),
          e]
        rfl
      · exact Or.inr (Or.inl ⟨hi, hz, rb_try_erase_refused ht.size ht.header hi hih hpar fuel
          (rb_owns_not_mem ht hih hz fuel hf)⟩)
  · refine Or.inl ⟨by omega, rb_try_erase_out_of_bounds ht.size (Or.inr (by omega)) fuel⟩

/-! ## The bulk operations -/

/-- An empty root link spells the empty tree only. -/
theorem tree_empty {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (he : (rd ns h).left = h) : t = .nil := by
  cases t with
  | nil => rfl
  | node l i r =>
    have hs := shape_node.mp ht.shape
    exact absurd (hs.1.symm.trans he) hs.2.1

/-- **`rb_build_sorted` on an empty `Good` tree gives a `Good` tree whose
in-order sequence is the run.** The run: distinct hooks in range, none the
header, keys non-decreasing along the run, total weight below `2 ^ 32`.
The hooks of the run need not be unlinked. The tree is the median-split
tree `build order 0 n`; keys of hooks other than the header and all
weights are kept, and hooks outside the run other than the header are
untouched. Fuel: `n + 34`. -/
theorem good_build_sorted {ns : Array TreeNode} {h : UInt32} (hg : Good ns h .nil)
    {order : Array UInt32} (hnd : order.toList.Nodup)
    (hr : ∀ j ∈ order.toList, j.toNat < ns.size ∧ j ≠ h)
    (hso : order.toList.Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key))
    (hw : wl ns order.toList < 4294967296) (fuel : Nat) (hf : order.size + 34 ≤ fuel) :
    ∃ ns' t', rb_build_sorted ns h order fuel = some ((), ns') ∧ Good ns' h t' ∧
      t'.inorder = order.toList ∧ t' = build order 0 order.size ∧
      (∀ j, j ≠ h → (rd ns' j).key = (rd ns j).key) ∧
      (∀ j, (rd ns' j).weight = (rd ns j).weight) ∧
      (∀ j, j ∉ order.toList → j ≠ h → rd ns' j = rd ns j) := by
  have ht := hg.valid.tree
  by_cases hne : order.size = 0
  · have e0 : order.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hne)
    refine ⟨ns, .nil, ?_, hg, by rw [e0]; rfl, by rw [hne, build_zero], fun _ _ => rfl,
      fun _ => rfl, fun _ _ _ => rfl⟩
    unfold rb_build_sorted
    simp [hne]
  · obtain ⟨ns', e, ht', hfc, hc, hcol, hbl, hhdr, hk, hwt, hfr⟩ :=
      rb_build_sorted_spec ht.size ht.header hnd hr hne hw fuel hf
    have hin : (build order 0 order.size).inorder = order.toList := by
      rw [inorder_build, run_all]
    refine ⟨ns', _, e, ⟨valid_of ht' ?_ hfc hc ?_ ?_ ?_, ⟨?_, hbl, hcol⟩, hc⟩, hin, rfl, hk, hwt,
      hfr⟩
    · unfold Sorted
      rw [hin]
      exact pairwise_key_congr (fun j hj => hk j (hr j hj).2) hso
    · have hlt := TreeValidate.Tree.length_lt ht'
      have hs' := ht'.size
      rw [hin] at hlt
      rw [hhdr, hin]
      show (order.size.toUInt32.toUInt64).toNat = order.toList.length
      rw [UInt32.toNat_toUInt64, Nat.toUInt32, UInt32.toNat_ofNat']
      simp only [Array.length_toList] at hlt ⊢
      exact Nat.mod_eq_of_lt (by omega)
    · rw [hhdr]; exact hg.valid.black
    · rw [hhdr]; exact hg.valid.count
    · rw [hhdr]; exact hg.valid.black

/-- **`tree_clear_unlink` gives the empty `Good` tree and unlinks every
element.** On a well-formed tree, with fuel at least twice the size of the
hook array: it returns the number of elements; every former element has
its parent link at itself (the unlinked state `tree_is_linked` tests) and
its child links at the header, and keeps its key, balance word, count and
weight; hooks outside the tree other than the header are untouched. -/
theorem good_clear_unlink {ns : Array TreeNode} {h : UInt32} {t : T} (ht : Tree ns h t)
    (fuel : Nat) (hf : 2 * ns.size ≤ fuel) :
    ∃ ns' cnt, tree_clear_unlink ns h fuel = some (cnt, ns') ∧ Good ns' h .nil ∧
      cnt.toNat = t.inorder.length ∧
      (∀ j ∈ t.inorder, rd ns' j = { rd ns j with parent := j, left := h, right := h }) ∧
      (∀ j, j ∉ t.inorder → j ≠ h → rd ns' j = rd ns j) := by
  have hlen := TreeValidate.Tree.length_lt ht
  obtain ⟨ns', cnt, e, hc, hsz, hhdr, hin, hout⟩ := tree_clear_unlink_spec ht fuel (by omega)
  have ht' : Tree ns' h .nil :=
    ⟨by rw [hsz]; exact ht.size, by rw [hsz]; exact ht.header,
      by show (rd ns' h).left = h; rw [hhdr], List.nodup_nil⟩
  refine ⟨ns', cnt, e, ⟨valid_of ht' List.Pairwise.nil ?_ trivial ?_ ?_ ?_,
    ⟨?_, trivial, trivial⟩, trivial⟩, hc, hin, hout⟩
  · unfold FirstCached
    rw [hhdr]
    rfl
  · rw [hhdr]; rfl
  · rw [hhdr]
  · rw [hhdr]
  · rw [hhdr]

/-! ## Histories -/

/-- The hook arrays reached from `tree_init` by the extracted
`rb_insert_equal`, `rb_insert_unique`, `rb_insert_after`, `rb_link_after`,
`rb_link_before`, `rb_erase`, `tree_set_weight` and the `rb_try_*` forms,
each run to completion (with fuel at least 66 where a descent or a climb needs it) on an
admissible argument: an insert takes a hook in range that is not
the header and not an element, whose weight keeps the total weight below
`2 ^ 32`; `rb_insert_after` takes a finger that is `NIL` or an element;
`rb_link_after` and `rb_link_before` take a position that is `NIL` or an
element and a hook whose key agrees with that position (`KeyFits`: they
compare no keys); an erase takes an element; `tree_set_weight` takes an
element and a weight that keeps the total below `2 ^ 32`, or an unlinked
hook in range that is not the header and any weight. The safe-mode
inserts take any hook index, given that the total weight stays below
`2 ^ 32` if the hook is inserted; the safe-mode erase takes any hook index
that is not a linked hook outside the tree. -/
inductive Reach (h : UInt32) : Array TreeNode → Prop
  | init {ns ns' : Array TreeNode} {fuel : Nat} : ns.size < 4294967296 → h.toNat < ns.size →
      tree_init ns h fuel = some ((), ns') → Reach h ns'
  | insertEqual {ns ns' : Array TreeNode} {i : UInt32} {fuel : Nat} : Reach h ns →
      i.toNat < ns.size → i ≠ h →
      (∀ t, Tree ns h t →
        i ∉ t.inorder ∧ wsum ns t + (rd ns i).weight.toNat < 4294967296) →
      66 ≤ fuel → rb_insert_equal ns h i fuel = some ((), ns') → Reach h ns'
  | insertUnique {ns ns' : Array TreeNode} {i r : UInt32} {fuel : Nat} : Reach h ns →
      i.toNat < ns.size → i ≠ h →
      (∀ t, Tree ns h t →
        i ∉ t.inorder ∧ wsum ns t + (rd ns i).weight.toNat < 4294967296) →
      66 ≤ fuel → rb_insert_unique ns h i fuel = some (r, ns') → Reach h ns'
  | insertAfter {ns ns' : Array TreeNode} {finger i : UInt32} {fuel : Nat} : Reach h ns →
      i.toNat < ns.size → i ≠ h →
      (∀ t, Tree ns h t →
        i ∉ t.inorder ∧ wsum ns t + (rd ns i).weight.toNat < 4294967296 ∧
          (finger = NIL ∨ finger ∈ t.inorder)) →
      66 ≤ fuel → rb_insert_after ns h finger i fuel = some ((), ns') → Reach h ns'
  | linkAfter {ns ns' : Array TreeNode} {finger i : UInt32} {fuel : Nat} : Reach h ns →
      i.toNat < ns.size → i ≠ h →
      (∀ t, Tree ns h t →
        i ∉ t.inorder ∧ wsum ns t + (rd ns i).weight.toNat < 4294967296 ∧
          ∃ pre post, t.inorder = pre ++ post ∧ AtAfter finger pre ∧ KeyFits ns pre post i) →
      66 ≤ fuel → rb_link_after ns h finger i fuel = some ((), ns') → Reach h ns'
  | linkBefore {ns ns' : Array TreeNode} {pos i : UInt32} {fuel : Nat} : Reach h ns →
      i.toNat < ns.size → i ≠ h →
      (∀ t, Tree ns h t →
        i ∉ t.inorder ∧ wsum ns t + (rd ns i).weight.toNat < 4294967296 ∧
          ∃ pre post, t.inorder = pre ++ post ∧ AtBefore pos post ∧ KeyFits ns pre post i) →
      66 ≤ fuel → rb_link_before ns h pos i fuel = some ((), ns') → Reach h ns'
  | erase {ns ns' : Array TreeNode} {z : UInt32} {fuel : Nat} : Reach h ns →
      (∀ t, Tree ns h t → z ∈ t.inorder) →
      66 ≤ fuel → rb_erase ns h z fuel = some ((), ns') → Reach h ns'
  | setWeight {ns ns' : Array TreeNode} {i w : UInt32} {fuel : Nat} : Reach h ns →
      (∀ t, Tree ns h t →
        i ∈ t.inorder ∧ wsum ns t - (rd ns i).weight.toNat + w.toNat < 4294967296) →
      66 ≤ fuel → tree_set_weight ns h i w fuel = some ((), ns') → Reach h ns'
  | setWeightUnlinked {ns ns' : Array TreeNode} {i w : UInt32} {fuel : Nat} : Reach h ns →
      i.toNat < ns.size → i ≠ h → (rd ns i).parent = i →
      tree_set_weight ns h i w fuel = some ((), ns') → Reach h ns'
  | tryInsertEqual {ns ns' : Array TreeNode} {i : UInt32} {r : Result_u32_Error} {fuel : Nat} :
      Reach h ns →
      (∀ t, Tree ns h t → i ∉ t.inorder →
        wsum ns t + (rd ns i).weight.toNat < 4294967296) →
      66 ≤ fuel → rb_try_insert_equal ns h i fuel = some (r, ns') → Reach h ns'
  | tryInsertUnique {ns ns' : Array TreeNode} {i : UInt32} {r : Result_u32_Error} {fuel : Nat} :
      Reach h ns →
      (∀ t, Tree ns h t → i ∉ t.inorder →
        wsum ns t + (rd ns i).weight.toNat < 4294967296) →
      66 ≤ fuel → rb_try_insert_unique ns h i fuel = some (r, ns') → Reach h ns'
  | tryErase {ns ns' : Array TreeNode} {z : UInt32} {r : Result_u32_Error} {fuel : Nat} :
      Reach h ns →
      66 ≤ fuel → rb_try_erase ns h z fuel = some (r, ns') → Reach h ns'
  | buildSorted {ns ns' : Array TreeNode} {order : Array UInt32} {fuel : Nat} : Reach h ns →
      (rd ns h).left = h → order.toList.Nodup →
      (∀ j ∈ order.toList, j.toNat < ns.size ∧ j ≠ h) →
      order.toList.Pairwise (fun a b => (rd ns a).key ≤ (rd ns b).key) →
      wl ns order.toList < 4294967296 → order.size + 34 ≤ fuel →
      rb_build_sorted ns h order fuel = some ((), ns') → Reach h ns'
  | clear {ns ns' : Array TreeNode} {fuel : Nat} : Reach h ns →
      tree_clear ns h fuel = some ((), ns') → Reach h ns'
  | clearUnlink {ns ns' : Array TreeNode} {cnt : UInt32} {fuel : Nat} : Reach h ns →
      2 * ns.size ≤ fuel → tree_clear_unlink ns h fuel = some (cnt, ns') → Reach h ns'

/-- **Every reached hook array spells a `Good` tree.** -/
theorem reach_good {h : UInt32} {ns : Array TreeNode} (hr : Reach h ns) : ∃ t, Good ns h t := by
  induction hr with
  | init hsz hh e =>
    obtain ⟨ns2, e2, hg⟩ := good_init hsz hh _
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨.nil, hg⟩
  | insertEqual _ hi hih hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨ns2, t2, _, _, e2, hg2, _⟩ :=
      good_insert_equal hg hi hih (hadm t hg.valid.tree).1 (hadm t hg.valid.tree).2 _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t2, hg2⟩
  | insertUnique _ hi hih hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨r2, ns2, t2, e2, hg2⟩ :=
      good_insert_unique hg hi hih (hadm t hg.valid.tree).1 (hadm t hg.valid.tree).2 _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t2, hg2⟩
  | insertAfter _ hi hih hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨hit, hw, hfin⟩ := hadm t hg.valid.tree
    obtain ⟨ns2, t2, _, _, e2, hg2, _⟩ := good_insert_after hg hi hih hit hw hfin _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t2, hg2⟩
  | linkAfter _ hi hih hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨hit, hw, pre, post, he, hat, hk⟩ := hadm t hg.valid.tree
    obtain ⟨ns2, t2, e2, hg2, _⟩ := good_link_after hg hi hih hit hw he hat hk _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t2, hg2⟩
  | linkBefore _ hi hih hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨hit, hw, pre, post, he, hat, hk⟩ := hadm t hg.valid.tree
    obtain ⟨ns2, t2, e2, hg2, _⟩ := good_link_before hg hi hih hit hw he hat hk _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t2, hg2⟩
  | erase _ hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨ns2, t2, _, _, e2, hg2, _⟩ := good_erase hg (hadm t hg.valid.tree) _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t2, hg2⟩
  | setWeight _ hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨ns2, e2, hg2, _⟩ :=
      good_set_weight hg (hadm t hg.valid.tree).1 _ (hadm t hg.valid.tree).2 _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t, hg2⟩
  | setWeightUnlinked _ hi hih hpar e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨ns2, e2, hg2, _⟩ := good_set_weight_unlinked hg hi hih hpar _ _
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t, hg2⟩
  | tryInsertEqual _ hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    rcases good_try_insert_equal hg _ (hadm t hg.valid.tree) _ hf with
      ⟨_, e2⟩ | ⟨_, _, e2⟩ | ⟨_, _, _, _, ns2, t2, _, _, e2, _, hg2, _⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t, hg⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t, hg⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t2, hg2⟩
  | tryInsertUnique _ hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    rcases good_try_insert_unique hg _ (hadm t hg.valid.tree) _ hf with
      ⟨_, e2⟩ | ⟨_, _, e2⟩ |
      ⟨_, _, _, _, ⟨ns2, t2, _, _, e2, _, hg2, _⟩ | ⟨e2, _⟩⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t, hg⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t, hg⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t2, hg2⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t, hg⟩
  | @tryErase ns ns' z r fuel _ hf e ih =>
    obtain ⟨t, hg⟩ := ih
    rcases good_try_erase hg z fuel hf with
      ⟨_, e2⟩ | ⟨_, _, e2⟩ | ⟨_, ns2, t2, _, _, e2, _, hg2, _⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t, hg⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t, hg⟩
    · rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
      exact ⟨t2, hg2⟩
  | buildSorted _ hemp hnd hrg hso hw hf e ih =>
    obtain ⟨t, hg⟩ := ih
    have e0 := tree_empty hg.valid.tree hemp
    rw [e0] at hg
    obtain ⟨ns2, t2, e2, hg2, _⟩ := good_build_sorted hg hnd hrg hso hw _ hf
    rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
    exact ⟨t2, hg2⟩
  | clear _ e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨ns2, e2, hg2⟩ := good_init hg.valid.tree.size hg.valid.tree.header 0
    have e3 : some ((), _) = some ((), ns2) := e.symm.trans e2
    rw [(Prod.mk.inj (Option.some.inj e3)).2]
    exact ⟨.nil, hg2⟩
  | clearUnlink _ hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨ns2, cnt2, e2, hg2, _⟩ := good_clear_unlink hg.valid.tree _ hf
    rw [(Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2]
    exact ⟨.nil, hg2⟩

/-- **Histories stay valid and balanced.** The hook array after any
sequence of the extracted inserts and erases from `tree_init` spells a
tree that is `Valid` and `RedBlack`, of height at most `2 * log2 (n + 1)`
for its `n` elements. -/
theorem reach_valid {h : UInt32} {ns : Array TreeNode} (hr : Reach h ns) :
    ∃ t, Valid ns h t ∧ RedBlack ns h t ∧
      t.height ≤ 2 * Nat.log2 (t.inorder.length + 1) := by
  obtain ⟨t, hg⟩ := reach_good hr
  exact ⟨t, hg.valid, hg.rb, hg.rb.height_le⟩

/-- **The package's validator accepts every reached hook array**, and
leaves it unchanged. Fuel: the step limit of `tree_validate`. -/
theorem reach_validates {h : UInt32} {ns : Array TreeNode} (hr : Reach h ns) (fuel : Nat)
    (hfuel : 3 * ns.size + 5 ≤ fuel) : rb_validate ns h fuel = some (true, ns) := by
  obtain ⟨t, hg⟩ := reach_good hr
  obtain ⟨b, e, hiff⟩ := rb_validate_decides (h := h) hg.valid.tree.size fuel hfuel
  rw [hiff.mpr ⟨t, hg.valid, hg.rb⟩] at e
  exact e

/-! ## The key condition of the positional links is needed

`rb_link_after` and `rb_link_before` compare no keys. On a hook whose key
does not agree with the position the result is not a search tree, and the
package's validator rejects it. -/

/-- A header and two initialized hooks, with keys 5 and 3. -/
def unfitNodes : Array TreeNode := #[
  { key := 0, parent := 0, left := 0, right := 0, meta_ := 0, count := 0, weight := 0 },
  { key := 5, parent := 1, left := 1, right := 1, meta_ := 0, count := 1, weight := 1 },
  { key := 3, parent := 2, left := 2, right := 2, meta_ := 0, count := 1, weight := 1 }]

/-- `tree_init`, hook 1 linked at the front, one more step, then
`rb_validate`. -/
def unfitRun (second : Array TreeNode → Option (Unit × Array TreeNode)) : Option Bool := do
  let (_, a) ← tree_init unfitNodes 0 8
  let (_, a) ← rb_link_after a 0 NIL 1 8
  let (_, a) ← second a
  let (b, _) ← rb_validate a 0 20
  pure b

/-- Hook 2 (key 3) linked directly after hook 1 (key 5): rejected. -/
theorem link_after_unfit_rejected :
    unfitRun (fun a => rb_link_after a 0 1 2 8) = some false := by decide

/-- Hook 2 (key 3) linked at the back, after hook 1 (key 5): rejected. -/
theorem link_before_unfit_rejected :
    unfitRun (fun a => rb_link_before a 0 NIL 2 8) = some false := by decide

/-- `rb_insert_after` with the same finger and hook: accepted. -/
theorem insert_after_unfit_accepted :
    unfitRun (fun a => rb_insert_after a 0 1 2 8) = some true := by decide

/-- `tree_set_weight` on the header after `tree_init` sets the header's
count, which the validator requires to be zero: rejected. The header is
not a hook whose weight may be set. -/
theorem set_weight_header_rejected :
    (do
      let (_, a) ← tree_init unfitNodes 0 8
      let (_, a) ← tree_set_weight a 0 0 1 8
      let (b, _) ← rb_validate a 0 20
      pure b) = some false := by decide

/-! ## The safe-mode erase refuses a hook of another tree -/

/-- Two headers (0 and 3) and two initialized hooks (1 and 2). -/
def twoTrees : Array TreeNode := #[
  { key := 0, parent := 0, left := 0, right := 0, meta_ := 0, count := 0, weight := 0 },
  { key := 5, parent := 1, left := 1, right := 1, meta_ := 0, count := 1, weight := 1 },
  { key := 3, parent := 2, left := 2, right := 2, meta_ := 0, count := 1, weight := 1 },
  { key := 0, parent := 3, left := 3, right := 3, meta_ := 0, count := 0, weight := 0 }]

/-- Hook 1 inserted under header 0 and hook 2 under header 3. -/
def twoTreesStart : Option (Array TreeNode) := do
  let (_, a) ← tree_init twoTrees 0 8
  let (_, a) ← tree_init a 3 8
  let (_, a) ← rb_insert_equal a 0 1 8
  let (_, a) ← rb_insert_equal a 3 2 8
  pure a

/-- Both trees of `twoTreesStart` are accepted by `rb_validate`. -/
theorem twoTrees_valid :
    (do
      let a ← twoTreesStart
      let (b0, a) ← rb_validate a 0 20
      let (b3, _) ← rb_validate a 3 20
      pure (b0, b3)) = some (true, true) := by decide

/-- `rb_try_erase` under header 0 of hook 2, an element of the tree under
header 3: `Err NotLinked`, and the hook array is unchanged. (Before the
membership walk `rb_owns` was added the check passed, since the hook is
linked, and the erase did not return.) -/
theorem try_erase_foreign_refused :
    (twoTreesStart.bind fun a =>
      (rb_try_erase a 0 2 66).map fun r => (r.1, decide (r.2 = a))) =
      some (.Err .NotLinked, true) := by decide

/-! ## The unchecked preconditions of `rb_build_sorted` are needed -/

/-- A header and two initialized hooks of weight `2 ^ 31`. -/
def heavyNodes : Array TreeNode := #[
  { key := 0, parent := 0, left := 0, right := 0, meta_ := 0, count := 0, weight := 0 },
  { key := 1, parent := 1, left := 1, right := 1, meta_ := 0, count := 2147483648,
    weight := 2147483648 },
  { key := 2, parent := 2, left := 2, right := 2, meta_ := 0, count := 2147483648,
    weight := 2147483648 }]

/-- `tree_init`, `rb_build_sorted` on `order`, then the verdict of
`rb_validate`, the hook `tree_select` gives for position 0, and the count
stored at the root. -/
def buildRun (order : Array UInt32) : Option (Bool × UInt32 × UInt32) := do
  let (_, a) ← tree_init heavyNodes 0 8
  let (_, a) ← rb_build_sorted a 0 order 40
  let (b, a) ← rb_validate a 0 20
  let (sel, a) ← tree_select a 0 0 20
  pure (b, sel, (a.getD (a.getD 0 default).left.toNat default).count)

/-- Total weight `2 ^ 32`: the validator accepts the result (its count
equations are modulo `2 ^ 32`), the root's count is 0, and `tree_select`
finds no element at position 0. The weight bound is the caller's. -/
theorem build_overflow_accepted : buildRun #[1, 2] = some (true, NIL, 0) := by decide

/-- The header in the run: the validator rejects the result. -/
theorem build_header_rejected : (buildRun #[0]).map (·.1) = some false := by decide

/-- A hook twice in the run: the call does not return within fuel 40,
which suffices for every admissible run of two hooks. -/
theorem build_duplicate_stuck : buildRun #[1, 1] = none := by decide

end Oak.Stdlib.Intrusive.TreeHistory
