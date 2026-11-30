import Oak.Stdlib.IntrusiveTreeUnique
import Oak.Stdlib.IntrusiveTreeValidate
import Oak.Stdlib.IntrusiveTreeEraseFixup

/-!
# Oak.Stdlib.IntrusiveTreeHistory — every history of inserts and erases is valid

The closing corollary of the red-black tree refinement
(`IntrusiveTreeRefinement.lean`, `IntrusiveTreeColoring.lean`,
`IntrusiveTreeUnique.lean`, `IntrusiveTreeValidate.lean`,
`IntrusiveTreeErase.lean`, `IntrusiveTreeEraseFixup.lean`): the hook array
after any sequence of the extracted `rb_insert_equal`, `rb_insert_unique`
and `rb_erase`, started from `tree_init`, spells a tree that the package's
own validator accepts.

## What is proved

- `Good ns h t`: the invariant. `Valid` (everything `tree_validate`
  checks), `RedBlack`, and the count invariant without overflow.
- `good_init`, `good_insert_equal`, `good_insert_unique`, `good_erase`:
  each operation, on a `Good` tree and an admissible argument, with fuel
  at least 66, returns and gives a `Good` tree. Admissible: an insert
  takes a hook in range that is not the header and not an element, whose
  weight keeps the total below `2 ^ 32`; an erase takes an element. 66
  exceeds `2 * log2 (n + 1) + 1` for every `n` below `2 ^ 32`.
- `Reach h ns`: `ns` is the hook array after such a sequence.
  `reach_good`, and from it `reach_valid` (a reached array spells a tree
  that is `Valid` and `RedBlack`, of height at most `2 * log2 (n + 1)`
  for its `n` elements) and `reach_validates` (`rb_validate` returns true
  on it and leaves it unchanged, by `rb_validate_decides`).

## What is not proved

Histories whose total weight reaches `2 ^ 32`: the count equations modulo
`2 ^ 32` that `tree_validate` checks are proved to be kept only through
the count invariant without overflow. The other inserts (`rb_insert_after`,
`rb_link_after`, `rb_link_before`), `tree_set_weight`, the `rb_try_*`
forms and the bulk operations are not steps of `Reach`.
-/

namespace Oak.Stdlib.Intrusive.TreeHistory

open Oak.Stdlib.Intrusive.TreeRefinement
open Oak.Stdlib.Intrusive.TreeColoring
open Oak.Stdlib.Intrusive.TreeUnique
open Oak.Stdlib.Intrusive.TreeValidate
open Oak.Stdlib.Intrusive.TreeErase
open Oak.Stdlib.Intrusive.TreeEraseFixup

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

/-- The hook arrays reached from `tree_init` by the extracted
`rb_insert_equal`, `rb_insert_unique` and `rb_erase`, each run to
completion with fuel at least 66 on an admissible argument: an insert
takes a hook in range that is not the header and not an element, whose
weight keeps the total weight below `2 ^ 32`; an erase takes an element. -/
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
  | erase {ns ns' : Array TreeNode} {z : UInt32} {fuel : Nat} : Reach h ns →
      (∀ t, Tree ns h t → z ∈ t.inorder) →
      66 ≤ fuel → rb_erase ns h z fuel = some ((), ns') → Reach h ns'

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
  | erase _ hadm hf e ih =>
    obtain ⟨t, hg⟩ := ih
    obtain ⟨ns2, t2, _, _, e2, hg2, _⟩ := good_erase hg (hadm t hg.valid.tree) _ hf
    have e3 := (Prod.mk.inj (Option.some.inj (e.symm.trans e2))).2
    rw [e3]
    exact ⟨t2, hg2⟩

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

end Oak.Stdlib.Intrusive.TreeHistory
