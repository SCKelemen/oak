import Oak.Stdlib.IntrusiveExtracted

/-!
# Oak.Stdlib.IntrusiveTreeLaws — laws of the intrusive red-black tree

Three kinds of statement, kept apart because they are different evidence.

1. **Hand model** (`Oak.Stdlib.IntrusiveTree`): an inductive binary tree
   with the red-black invariant as an inductive predicate. Proved for
   every tree: a red-black tree of `n` elements has height at most
   `2 * log2 (n + 1)` (`rb_height_bound`), and a rotation preserves the
   in-order sequence and the size. These are theorems about the invariant
   `rb_validate` checks, not about the extracted code.
2. **Universal, on the extraction**: the safe-mode entry points return the
   stated error and the hook array unchanged for an out-of-range index, a
   linked hook on insert, and an unlinked hook on erase.
3. **Decided, on the extraction** (`native_decide`; the trust boundary
   includes Lean's native evaluator): for every insertion order of up to
   five elements followed by every removal order, with distinct, paired
   and all-equal keys, the extracted insert and erase keep the extracted
   validate function true and the in-order walk equal to the sorted-
   multiset model after every single operation; and the O(n) build agrees
   with the fold of inserts for every size up to twelve.

Order statistics (`CTree` in the hand model): a rotation with the code's
count update preserves the count invariant and the in-order weights
(`counted_rotateLeft/Right`, `weights_rotateLeft/Right`); linking a leaf
while adding its weight along the path preserves it (`counted_insertAt`);
select by stored counts is select on the in-order weights
(`select_eq_selectList`), and select and rank are inverse on a sequence of
weights (`selectList_sound`, `selectList_rank`). On the extraction the
count invariant is part of `rb_validate`, so the decided theorems below
cover it, together with `tree_select` and `tree_rank` against the in-order
walk, for every order of up to five elements with unit weights.

Universal statements about the extracted tree are in
`IntrusiveTreeRefinement.lean`, which abstracts a hook array to a binary
tree and uses `CTree.selectList` and `CTree.rankList` of this file as the
model of select and rank: the queries (first, last, next, prev, find,
lower_bound, upper_bound, select and rank for arbitrary weights), the
rotations, the link steps, `tree_set_weight`, and the insert with its
fix-up (order, counts and exactly one new element).
`IntrusiveTreeColoring.lean` proves that the extracted insert fix-up
restores the red-black coloring invariant for every tree and applies
`rb_height_bound` of this file to the trees the extracted inserts build;
`IntrusiveTreeUnique.lean` proves `rb_insert_unique` and the hinted
`rb_insert_after`; `IntrusiveTreeValidate.lean` proves that
`tree_validate` and `rb_validate` decide the invariants.

`IntrusiveTreeErase.lean` proves that `tree_unlink` removes exactly one
element and keeps the order and the count invariant, and
`IntrusiveTreeEraseFixup.lean` that `rb_erase_fixup`, started at a
position one black hook short, restores the balance; its header says
what is and is not proved about `rb_erase`. The decided instances below
do not depend on either.
-/

namespace Oak.Stdlib.IntrusiveTree

inductive Color where
  | red
  | black
  deriving DecidableEq, Repr

/-- A binary tree with a color per node; `nil` is the missing child the
extracted code represents by the header index. -/
inductive Tree where
  | nil : Tree
  | node (c : Color) (l : Tree) (k : Nat) (r : Tree) : Tree

namespace Tree

def size : Tree → Nat
  | nil => 0
  | node _ l _ r => l.size + r.size + 1

def height : Tree → Nat
  | nil => 0
  | node _ l _ r => max l.height r.height + 1

def inorder : Tree → List Nat
  | nil => []
  | node _ l k r => l.inorder ++ k :: r.inorder

/-- Left rotation at the root (CLRS 13.2). -/
def rotateLeft : Tree → Tree
  | node cx a x (node cy b y g) => node cy (node cx a x b) y g
  | t => t

/-- Right rotation at the root. -/
def rotateRight : Tree → Tree
  | node cy (node cx a x b) y g => node cx a x (node cy b y g)
  | t => t

theorem inorder_rotateLeft (t : Tree) : t.rotateLeft.inorder = t.inorder := by
  unfold rotateLeft
  split <;> simp [inorder]

theorem inorder_rotateRight (t : Tree) : t.rotateRight.inorder = t.inorder := by
  unfold rotateRight
  split <;> simp [inorder]

theorem size_rotateLeft (t : Tree) : t.rotateLeft.size = t.size := by
  unfold rotateLeft
  split <;> simp only [size] <;> omega

theorem size_rotateRight (t : Tree) : t.rotateRight.size = t.size := by
  unfold rotateRight
  split <;> simp only [size] <;> omega

end Tree

/-- `RB t c n`: `t` is a red-black tree whose root has color `c` and whose
every path to a missing child passes `n` black nodes (CLRS 13.1,
properties 4 and 5). -/
inductive RB : Tree → Color → Nat → Prop
  | nil : RB .nil .black 0
  | red {l r : Tree} {k n : Nat} : RB l .black n → RB r .black n → RB (.node .red l k r) .red n
  | black {l r : Tree} {k n : Nat} {cl cr : Color} :
      RB l cl n → RB r cr n → RB (.node .black l k r) .black (n + 1)

theorem RB.size_ge {t : Tree} {c : Color} {n : Nat} (h : RB t c n) : 2 ^ n ≤ t.size + 1 := by
  induction h with
  | nil => simp [Tree.size]
  | red _ _ ihl ihr =>
    simp only [Tree.size]
    omega
  | black _ _ ihl ihr =>
    simp only [Tree.size]
    rw [Nat.pow_succ]
    omega

theorem RB.height_le {t : Tree} {c : Color} {n : Nat} (h : RB t c n) :
    t.height ≤ 2 * n + (if c = .red then 1 else 0) := by
  induction h with
  | nil => simp [Tree.height]
  | red _ _ ihl ihr =>
    simp only [Tree.height]
    simp at ihl ihr
    simp
    omega
  | black _ _ ihl ihr =>
    simp only [Tree.height]
    have hl : ∀ c : Color, (if c = Color.red then 1 else 0) ≤ 1 := by
      intro c
      split <;> omega
    have h1 := hl ‹Color›
    rename_i cl cr _ _
    have h2 := hl cl
    have h3 := hl cr
    simp
    omega

/-- A red-black tree with a black root and `n` elements has height at most
`2 * log2 (n + 1)` (CLRS lemma 13.1). -/
theorem rb_height_bound {t : Tree} {n : Nat} (h : RB t .black n) :
    t.height ≤ 2 * Nat.log2 (t.size + 1) := by
  have h1 := h.height_le
  simp at h1
  have h2 := (Nat.le_log2 (by omega)).mpr h.size_ge
  omega

/-! ## Order statistics: the count invariant and select

The extracted tree keeps in every hook the total weight of its subtree
(`count`) and uses it in `tree_select`. This is the hand model of that
augmentation: a tree of weights with a stored count per node. -/

/-- A binary tree of weights with a stored subtree count per node. -/
inductive CTree where
  | nil : CTree
  | node (l : CTree) (w c : Nat) (r : CTree) : CTree

namespace CTree

/-- The stored count; a missing child reads as 0, as the header does. -/
def cnt : CTree → Nat
  | nil => 0
  | node _ _ c _ => c

/-- The total weight, computed from the weights alone. -/
def total : CTree → Nat
  | nil => 0
  | node l w _ r => total l + w + total r

/-- The weights in order. -/
def weights : CTree → List Nat
  | nil => []
  | node l w _ r => weights l ++ w :: weights r

/-- The count invariant `tree_validate` checks: every stored count is the
node's weight plus its children's stored counts. -/
def Counted : CTree → Prop
  | nil => True
  | node l w c r => c = w + cnt l + cnt r ∧ Counted l ∧ Counted r

theorem cnt_eq_total {t : CTree} (h : Counted t) : cnt t = total t := by
  induction t with
  | nil => rfl
  | node l w c r ihl ihr =>
    obtain ⟨hc, hl, hr⟩ := h
    simp only [cnt, total]
    rw [hc, ihl hl, ihr hr]
    omega

theorem total_eq_sum (t : CTree) : total t = (weights t).sum := by
  induction t with
  | nil => rfl
  | node l w c r ihl ihr =>
    simp only [total, weights, List.sum_append, List.sum_cons, ihl, ihr]
    omega

/-- Left rotation with the count update of `tree_rotate_left`: the new
root takes the old root's count, and the old root is recomputed from its
weight and its two new children. -/
def rotateLeft : CTree → CTree
  | node a wx cx (node b wy _ g) => node (node a wx (wx + cnt a + cnt b) b) wy cx g
  | t => t

/-- Right rotation with the count update of `tree_rotate_right`. -/
def rotateRight : CTree → CTree
  | node (node a wx _ b) wy cy g => node a wx cy (node b wy (wy + cnt b + cnt g) g)
  | t => t

/-- A rotation preserves the count invariant. -/
theorem counted_rotateLeft {t : CTree} (h : Counted t) : Counted (rotateLeft t) := by
  unfold rotateLeft
  split
  · rename_i a wx cx b wy cy g
    obtain ⟨hx, ha, hy, hb, hg⟩ := h
    change cx = wx + cnt a + cy at hx
    refine ⟨?_, ⟨rfl, ha, hb⟩, hg⟩
    show cx = wy + (wx + cnt a + cnt b) + cnt g
    omega
  · exact h

theorem counted_rotateRight {t : CTree} (h : Counted t) : Counted (rotateRight t) := by
  unfold rotateRight
  split
  · rename_i a wx cx b wy cy g
    obtain ⟨hy, ⟨hx, ha, hb⟩, hg⟩ := h
    change cy = wy + cx + cnt g at hy
    refine ⟨?_, ha, rfl, hb, hg⟩
    show cy = wx + cnt a + (wy + cnt b + cnt g)
    omega
  · exact h

/-- A rotation preserves the weights in order. -/
theorem weights_rotateLeft (t : CTree) : weights (rotateLeft t) = weights t := by
  unfold rotateLeft
  split <;> simp [weights]

theorem weights_rotateRight (t : CTree) : weights (rotateRight t) = weights t := by
  unfold rotateRight
  split <;> simp [weights]

/-- Linking a leaf of weight `w` at in-order position `p`, adding `w` to
the count of every node on the path: what `tree_attach` does with its
walk to the root. -/
def insertAt : CTree → Nat → Nat → CTree
  | nil, _, w => node nil w w nil
  | node l x c r, p, w =>
    if p ≤ (weights l).length then node (insertAt l p w) x (c + w) r
    else node l x (c + w) (insertAt r (p - (weights l).length - 1) w)

theorem cnt_insertAt (t : CTree) (p w : Nat) : cnt (insertAt t p w) = cnt t + w := by
  cases t with
  | nil => simp [insertAt, cnt]
  | node l x c r =>
    simp only [insertAt]
    split <;> rfl

/-- Linking a leaf preserves the count invariant (the link frame: only
the counts on the path change, each by the new weight). -/
theorem counted_insertAt {t : CTree} (h : Counted t) (p w : Nat) : Counted (insertAt t p w) := by
  induction t generalizing p with
  | nil => exact ⟨by simp [cnt], trivial, trivial⟩
  | node l x c r ihl ihr =>
    obtain ⟨hc, hl, hr⟩ := h
    simp only [insertAt]
    split
    · refine ⟨?_, ihl hl p, hr⟩
      rw [cnt_insertAt]
      omega
    · refine ⟨?_, hl, ihr hr _⟩
      rw [cnt_insertAt]
      omega

/-- Select by stored counts, as `tree_select` descends; the result is the
selected node's index in the in-order sequence. -/
def select : CTree → Nat → Option Nat
  | nil, _ => none
  | node l w _ r, k =>
    if k < cnt l then select l k
    else if k - cnt l < w then some (weights l).length
    else (select r (k - cnt l - w)).map (· + ((weights l).length + 1))

/-- Select on a sequence of weights: the first index whose weight covers
position `k`. -/
def selectList : List Nat → Nat → Option Nat
  | [], _ => none
  | w :: ws, k => if k < w then some 0 else (selectList ws (k - w)).map (· + 1)

/-- The total weight before index `i`: the abstract rank. -/
def rankList (ws : List Nat) (i : Nat) : Nat := (ws.take i).sum

theorem selectList_append (xs ys : List Nat) (k : Nat) :
    selectList (xs ++ ys) k =
      if k < xs.sum then selectList xs k else (selectList ys (k - xs.sum)).map (· + xs.length) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, selectList, List.sum_cons, List.length_cons]
    by_cases h1 : k < x
    · have : k < x + xs.sum := by omega
      simp [h1, this]
    · rw [if_neg h1, ih (k - x)]
      by_cases h2 : k - x < xs.sum
      · have : k < x + xs.sum := by omega
        simp [h1, h2, this]
      · have : ¬ k < x + xs.sum := by omega
        have e : k - x - xs.sum = k - (x + xs.sum) := by omega
        simp only [h1, h2, this, if_false, e, Option.map_map]
        congr 1

/-- On a tree whose counts are right, select by counts is select on the
in-order weights. -/
theorem select_eq_selectList {t : CTree} (h : Counted t) (k : Nat) :
    select t k = selectList (weights t) k := by
  induction t generalizing k with
  | nil => rfl
  | node l w c r ihl ihr =>
    obtain ⟨_, hl, hr⟩ := h
    have hsum : (weights l).sum = cnt l := by rw [← total_eq_sum, cnt_eq_total hl]
    simp only [select, weights, selectList_append, hsum]
    by_cases h1 : k < cnt l
    · simp [h1, ihl hl]
    · simp only [h1, if_false, selectList]
      by_cases h2 : k - cnt l < w
      · simp [h2]
      · simp only [h2, if_false, ihr hr, Option.map_map]
        congr 1
        funext n
        simp only [Function.comp]
        omega

/-- Select and rank are inverse on the model: the selected index `i` has
`rank i <= k < rank i + weight i`. -/
theorem selectList_sound (ws : List Nat) (k i : Nat) (h : selectList ws k = some i) :
    rankList ws i ≤ k ∧ k < rankList ws i + ws.getD i 0 := by
  induction ws generalizing k i with
  | nil => simp [selectList] at h
  | cons w ws ih =>
    simp only [selectList] at h
    by_cases h1 : k < w
    · simp only [h1, if_true, Option.some.injEq] at h
      subst h
      simp [rankList]
      exact h1
    · simp only [h1, if_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      have := ih (k - w) j hj
      simp only [rankList, List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at *
      omega

/-- An index of nonzero weight is selected by its own rank. -/
theorem selectList_rank (ws : List Nat) (i : Nat) (hi : i < ws.length) (hw : 0 < ws.getD i 0) :
    selectList ws (rankList ws i) = some i := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hw
      simp [rankList, selectList, hw]
    | succ j =>
      simp only [List.getD_cons_succ] at hw
      have hj : j < ws.length := by simpa using hi
      have := ih j hj hw
      simp only [rankList, List.take_succ_cons, List.sum_cons, selectList] at *
      have h1 : ¬ w + (ws.take j).sum < w := by omega
      have e : w + (ws.take j).sum - w = (ws.take j).sum := by omega
      simp [h1, e, this]

end CTree

end Oak.Stdlib.IntrusiveTree

namespace Oak.Stdlib.Intrusive

/-! ## Safe mode: errors leave the hook array unchanged (universal) -/

theorem tree_size_toUInt32 {nodes : Array TreeNode} (hsz : nodes.size < 4294967296) :
    nodes.size.toUInt32.toNat = nodes.size := by
  simp [Nat.toUInt32]
  omega

theorem tree_ge_size {nodes : Array TreeNode} (hsz : nodes.size < 4294967296) (x : UInt32) :
    x ≥ nodes.size.toUInt32 ↔ nodes.size ≤ x.toNat := by
  rw [ge_iff_le, UInt32.le_iff_toNat_le, tree_size_toUInt32 hsz]

/-- The insertion check reports an out-of-range header or hook as 1. -/
theorem tree_insert_check_out_of_bounds {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hoob : nodes.size ≤ h.toNat ∨ nodes.size ≤ i.toNat) (fuel : Nat) :
    tree_insert_check nodes h i fuel = some (1, nodes) := by
  have : h ≥ nodes.size.toUInt32 ∨ i ≥ nodes.size.toUInt32 := by
    rw [tree_ge_size hsz, tree_ge_size hsz]
    exact hoob
  simp [tree_insert_check, this]

/-- The insertion check reports a linked hook (parent not itself), or the
header itself, as 2. -/
theorem tree_insert_check_linked {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size)
    (hlinked : i = h ∨ (nodes.getD i.toNat default).parent ≠ i) (fuel : Nat) :
    tree_insert_check nodes h i fuel = some (2, nodes) := by
  have h1 : ¬ h ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  have h2 : ¬ i ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  unfold tree_insert_check
  generalize (nodes.getD i.toNat default).parent = p at hlinked
  simp [h1, h2, hlinked]

/-- The erase check reports an out-of-range header or hook as 1. -/
theorem tree_erase_check_out_of_bounds {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hoob : nodes.size ≤ h.toNat ∨ nodes.size ≤ i.toNat) (fuel : Nat) :
    tree_erase_check nodes h i fuel = some (1, nodes) := by
  have : h ≥ nodes.size.toUInt32 ∨ i ≥ nodes.size.toUInt32 := by
    rw [tree_ge_size hsz, tree_ge_size hsz]
    exact hoob
  simp [tree_erase_check, this]

/-- The erase check reports an unlinked hook (parent itself), or the
header, as 2. -/
theorem tree_erase_check_not_linked {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size)
    (hun : i = h ∨ (nodes.getD i.toNat default).parent = i) (fuel : Nat) :
    tree_erase_check nodes h i fuel = some (2, nodes) := by
  have h1 : ¬ h ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  have h2 : ¬ i ≥ nodes.size.toUInt32 := by rw [tree_ge_size hsz]; omega
  unfold tree_erase_check
  generalize (nodes.getD i.toNat default).parent = p at hun
  simp [h1, h2, hun]

/-- Safe-mode red-black insertion with an index out of range fails and
leaves every hook unchanged. -/
theorem rb_try_insert_equal_out_of_bounds {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hoob : nodes.size ≤ h.toNat ∨ nodes.size ≤ i.toNat) (fuel : Nat) :
    rb_try_insert_equal nodes h i fuel = some (.Err .OutOfBounds, nodes) := by
  simp [rb_try_insert_equal, tree_insert_check_out_of_bounds hsz hoob]

/-- Safe-mode red-black insertion of a linked hook fails and leaves every
hook unchanged. -/
theorem rb_try_insert_equal_already_linked {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size)
    (hlinked : i = h ∨ (nodes.getD i.toNat default).parent ≠ i) (fuel : Nat) :
    rb_try_insert_equal nodes h i fuel = some (.Err .AlreadyLinked, nodes) := by
  simp [rb_try_insert_equal, tree_insert_check_linked hsz hh hi hlinked]

theorem rb_try_insert_unique_out_of_bounds {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hoob : nodes.size ≤ h.toNat ∨ nodes.size ≤ i.toNat) (fuel : Nat) :
    rb_try_insert_unique nodes h i fuel = some (.Err .OutOfBounds, nodes) := by
  simp [rb_try_insert_unique, tree_insert_check_out_of_bounds hsz hoob]

theorem rb_try_insert_unique_already_linked {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size)
    (hlinked : i = h ∨ (nodes.getD i.toNat default).parent ≠ i) (fuel : Nat) :
    rb_try_insert_unique nodes h i fuel = some (.Err .AlreadyLinked, nodes) := by
  simp [rb_try_insert_unique, tree_insert_check_linked hsz hh hi hlinked]

/-- Safe-mode red-black erase with an index out of range fails and leaves
every hook unchanged. -/
theorem rb_try_erase_out_of_bounds {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hoob : nodes.size ≤ h.toNat ∨ nodes.size ≤ i.toNat) (fuel : Nat) :
    rb_try_erase nodes h i fuel = some (.Err .OutOfBounds, nodes) := by
  simp [rb_try_erase, tree_erase_check_out_of_bounds hsz hoob]

/-- Safe-mode red-black erase of an unlinked hook fails and leaves every
hook unchanged. -/
theorem rb_try_erase_not_linked {nodes : Array TreeNode} (hsz : nodes.size < 4294967296)
    {h i : UInt32} (hh : h.toNat < nodes.size) (hi : i.toNat < nodes.size)
    (hun : i = h ∨ (nodes.getD i.toNat default).parent = i) (fuel : Nat) :
    rb_try_erase nodes h i fuel = some (.Err .NotLinked, nodes) := by
  simp [rb_try_erase, tree_erase_check_not_linked hsz hh hi hun]

/-! ## Decided on the extraction: every order of up to five elements -/

namespace DecidedTree

def fuel : Nat := 100000

def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

/-- Every permutation of a list. -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

def walk (nodes : Array TreeNode) (h : UInt32) : Nat → UInt32 → List UInt32 → Option (List UInt32)
  | 0, _, _ => none
  | n + 1, i, acc =>
    if i == NIL then some acc.reverse
    else do
      let (next, _) ← tree_next nodes h i fuel
      walk nodes h n next (i :: acc)

/-- The in-order walk the extracted `tree_first`/`tree_next` produce. -/
def inorderOf (nodes : Array TreeNode) (h : UInt32) : Option (List UInt32) := do
  let (first, _) ← tree_first nodes h fuel
  walk nodes h 64 first []

/-- `tree_select` and `tree_rank` agree with positions in the in-order
walk (unit weights), and select past the end is NIL. -/
def ranksOk (nodes : Array TreeNode) (h : UInt32) (order : List UInt32) : Bool :=
  ((List.range order.length).all fun k =>
    match tree_select nodes h k.toUInt32 fuel, tree_rank nodes h (order.getD k 0) fuel with
    | some (s, _), some (r, _) => s == order.getD k 0 && r == k.toUInt32
    | _, _ => false) &&
  (match tree_select nodes h order.length.toUInt32 fuel with
    | some (s, _) => s == NIL
    | none => false)

/-- The sorted-multiset model: insertion after every key not greater. -/
def modelInsert (m : List (UInt64 × UInt32)) (k : UInt64) (i : UInt32) : List (UInt64 × UInt32) :=
  m.takeWhile (fun e => decide (e.1 ≤ k)) ++ (k, i) :: m.dropWhile (fun e => decide (e.1 ≤ k))

structure Kind where
  insert : Array TreeNode → UInt32 → UInt32 → Nat → Option (Unit × Array TreeNode)
  erase : Array TreeNode → UInt32 → UInt32 → Nat → Option (Unit × Array TreeNode)
  validate : Array TreeNode → UInt32 → Nat → Option (Bool × Array TreeNode)
  build : Array TreeNode → UInt32 → Array UInt32 → Nat → Option (Unit × Array TreeNode)

def rbKind : Kind := ⟨rb_insert_equal, rb_erase, rb_validate, rb_build_sorted⟩

def emptyTree (size : Nat) (h : UInt32) : Option (Array TreeNode) := do
  let (_, nodes) ← tree_init (Array.replicate size default) h fuel
  pure nodes

/-- Run one insertion order then one removal order, checking validate, the
in-order walk against the model, and the unlinked state of each erased
hook, after every operation. -/
def checkSeq (K : Kind) (keyOf : UInt32 → UInt64) (ins del : List UInt32) : Bool :=
  (do
    let nodes ← emptyTree 8 7
    let (nodes, model) ← ins.foldlM (fun (acc : Array TreeNode × List (UInt64 × UInt32)) x => do
      let (_, nodes) ← tree_node_init acc.1 x (keyOf x) fuel
      let (_, nodes) ← K.insert nodes 7 x fuel
      let (ok, _) ← K.validate nodes 7 fuel
      let order ← inorderOf nodes 7
      let model := modelInsert acc.2 (keyOf x) x
      if ok && order == model.map (fun (e : UInt64 × UInt32) => e.2) && ranksOk nodes 7 order then pure (nodes, model) else none) (nodes, [])
    let _ ← del.foldlM (fun (acc : Array TreeNode × List (UInt64 × UInt32)) x => do
      let (_, nodes) ← K.erase acc.1 7 x fuel
      let (ok, _) ← K.validate nodes 7 fuel
      let (linked, _) ← tree_is_linked nodes x fuel
      let order ← inorderOf nodes 7
      let model := acc.2.filter (fun (e : UInt64 × UInt32) => e.2 != x)
      if ok && !linked && order == model.map (fun (e : UInt64 × UInt32) => e.2) && ranksOk nodes 7 order then pure (nodes, model) else none) (nodes, model)
    pure true).getD false

def range32 (n : Nat) : List UInt32 := (List.range n).map (·.toUInt32)

def checkAll (K : Kind) (keyOf : UInt32 → UInt64) (n : Nat) : Bool :=
  (perms (range32 n)).all fun ins => (perms (range32 n)).all fun del => checkSeq K keyOf ins del

def distinct (x : UInt32) : UInt64 := x.toUInt64
def paired (x : UInt32) : UInt64 := (x >>> 1).toUInt64
def equal (_ : UInt32) : UInt64 := 3

/-- The O(n) build of n sorted elements passes validate and has the
in-order walk of the fold of inserts. -/
def checkBuild (K : Kind) (keyOf : UInt32 → UInt64) (n : Nat) : Bool :=
  (do
    let nodes ← emptyTree 16 15
    let nodes ← (range32 n).foldlM (fun (nodes : Array TreeNode) x => do
      let (_, nodes) ← tree_node_init nodes x (keyOf x) fuel
      pure nodes) nodes
    let (_, built) ← K.build nodes 15 (range32 n).toArray fuel
    let folded ← (range32 n).foldlM (fun (nodes : Array TreeNode) x => do
      let (_, nodes) ← K.insert nodes 15 x fuel
      pure nodes) nodes
    let (ok, _) ← K.validate built 15 fuel
    let a ← inorderOf built 15
    let b ← inorderOf folded 15
    pure (ok && a == b && a == range32 n && ranksOk built 15 a)).getD false

theorem rb_insert_erase_all_orders_distinct :
    (List.range 6).all (checkAll rbKind distinct) = true := by native_decide

theorem rb_insert_erase_all_orders_paired :
    (List.range 6).all (checkAll rbKind paired) = true := by native_decide

theorem rb_insert_erase_all_orders_equal :
    (List.range 6).all (checkAll rbKind equal) = true := by native_decide

theorem rb_build_sorted_agrees_with_fold :
    (List.range 13).all (fun n => checkBuild rbKind distinct n && checkBuild rbKind paired n) = true := by
  native_decide

end DecidedTree

end Oak.Stdlib.Intrusive
