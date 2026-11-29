/-!
# Oak.Views — the strided view algebra, hand model

The model of `stdlib/strided.oak`: a view is four extents, four strides and an
offset, and it maps a multi-index to a flat element position. Movement
operations build new views from old ones and never move data, so the whole
correctness question is: does the new view address the element the
sequential meaning of the operation would? Everything here is finite
arithmetic over `Nat`; `Oak.Stdlib.StridedLaws` ties the extraction of the Oak
source (`Oak.Stdlib.StridedExtracted`, `u32` arithmetic) to this model.

Provenance. The first half of this file is `spec/lean/Ml/Views.lean` of the
ml tensor compiler (github.com/SCKelemen/ml, RFC 0006 item 1), renamed into
this library: `contiguous_index`, `expand_index`, `shrink1_index`,
`swap01_index`, `swap12_index`, `swap23_index`, `insertOne2_index`,
`reshape_merge_correct`, `reshape_split_correct`, and the two evaluated
reshape instances. The second half is new with the lift and goes where the
ml proofs stopped:

* in-bounds addressing (`index_le_last`, `index_lt`, `last_attained`): a
  view with positive extents addresses nothing beyond `last`, and `last`
  is attained;
* the general permutation (`permute_index`, `permute_inBounds`,
  `permute_last`) in place of three adjacent transpositions, and the
  general shrink (`shrink_index`, `shrink_inBounds`, `shrink_last_le`);
* composition (`permute_permute`, `permute_id`, `expand_permute`,
  `shrink_shrink`, `shrink_comm`);
* contiguity is exactly row-major addressing (`contiguous_iff_ravel`).

The single-view reshape of `strided.oak` is proved here only in its pairwise
steps (unit axis, merge, split), as in ml; the general regrouping walk is
tested, not proved (stdlib/VERIFICATION.md).
-/

namespace Oak.Views

/-- A view of rank at most four; axes beyond the rank have extent one. -/
structure View where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  offset : Nat
  deriving Repr, DecidableEq

/-- A multi-index. -/
structure Index where
  i0 : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  deriving Repr, DecidableEq

namespace View

/-- The flat element position a view addresses at an index: `strided.address`. -/
def index (v : View) (i : Index) : Nat :=
  v.offset + i.i0 * v.t0 + i.i1 * v.t1 + i.i2 * v.t2 + i.i3 * v.t3

/-- In-bounds indices: `strided.in_shape`. -/
def InBounds (v : View) (i : Index) : Prop :=
  i.i0 < v.s0 ∧ i.i1 < v.s1 ∧ i.i2 < v.s2 ∧ i.i3 < v.s3

/-- Row-major (contiguous) strides for a shape. -/
def contiguous (s0 s1 s2 s3 : Nat) : View :=
  { s0, s1, s2, s3
    t0 := s1 * s2 * s3, t1 := s2 * s3, t2 := s3, t3 := 1
    offset := 0 }

/-- The flat position of an index in row-major order of a shape. -/
def ravel (s1 s2 s3 : Nat) (i : Index) : Nat :=
  ((i.i0 * s1 + i.i1) * s2 + i.i2) * s3 + i.i3

/-- A contiguous view addresses element `ravel i`: the identity between the
view's index expression and row-major layout, which every output buffer
relies on. -/
theorem contiguous_index (s0 s1 s2 s3 : Nat) (i : Index) :
    (contiguous s0 s1 s2 s3).index i = ravel s1 s2 s3 i := by
  simp only [contiguous, index, ravel, Nat.zero_add, Nat.mul_one]
  simp only [Nat.add_mul, Nat.mul_assoc]

/-! ## expand -/

/-- `strided.expand`: an axis of extent one grows to `n` with stride zero;
other axes keep extent and stride. Modeled per axis with a flag saying
whether the axis broadcasts. -/
def expand (v : View) (b0 b1 b2 b3 : Bool) (n0 n1 n2 n3 : Nat) : View :=
  { s0 := if b0 then n0 else v.s0, s1 := if b1 then n1 else v.s1
    s2 := if b2 then n2 else v.s2, s3 := if b3 then n3 else v.s3
    t0 := if b0 then 0 else v.t0, t1 := if b1 then 0 else v.t1
    t2 := if b2 then 0 else v.t2, t3 := if b3 then 0 else v.t3
    offset := v.offset }

/-- The index with broadcast axes zeroed: the source element a broadcast
position reads. -/
def collapse (b0 b1 b2 b3 : Bool) (i : Index) : Index :=
  { i0 := if b0 then 0 else i.i0, i1 := if b1 then 0 else i.i1
    i2 := if b2 then 0 else i.i2, i3 := if b3 then 0 else i.i3 }

/-- Expand reads, at every position, the source element with the broadcast
axes at zero. -/
theorem expand_index (v : View) (b0 b1 b2 b3 : Bool) (n0 n1 n2 n3 : Nat) (i : Index) :
    (v.expand b0 b1 b2 b3 n0 n1 n2 n3).index i = v.index (collapse b0 b1 b2 b3 i) := by
  simp only [expand, collapse, index]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp

/-! ## shrink -/

/-- `strided.shrink` along axis 1: keep `[lo, hi)`, so the offset advances by
`lo * t1`. The general axis is `shrink` below. -/
def shrink1 (v : View) (lo hi : Nat) : View :=
  { v with s1 := hi - lo, offset := v.offset + lo * v.t1 }

/-- Shrink addresses the source element at the shifted index. -/
theorem shrink1_index (v : View) (lo hi : Nat) (i : Index) :
    (v.shrink1 lo hi).index i = v.index { i with i1 := i.i1 + lo } := by
  simp only [shrink1, index, Nat.add_mul]
  ac_rfl

/-! ## permute, by adjacent transpositions -/

/-- `strided.permute` for the transposition of axes 0 and 1: shape and stride
travel together. -/
def swap01 (v : View) : View :=
  { v with s0 := v.s1, s1 := v.s0, t0 := v.t1, t1 := v.t0 }

def swap12 (v : View) : View :=
  { v with s1 := v.s2, s2 := v.s1, t1 := v.t2, t2 := v.t1 }

def swap23 (v : View) : View :=
  { v with s2 := v.s3, s3 := v.s2, t2 := v.t3, t3 := v.t2 }

/-- A permuted view addresses the source at the un-permuted index. Every
permutation of four axes is a product of adjacent transpositions;
`permute_index` below states all twenty-four at once. -/
theorem swap01_index (v : View) (i : Index) :
    v.swap01.index i = v.index { i with i0 := i.i1, i1 := i.i0 } := by
  simp only [swap01, index]; ac_rfl

theorem swap12_index (v : View) (i : Index) :
    v.swap12.index i = v.index { i with i1 := i.i2, i2 := i.i1 } := by
  simp only [swap12, index]; ac_rfl

theorem swap23_index (v : View) (i : Index) :
    v.swap23.index i = v.index { i with i2 := i.i3, i3 := i.i2 } := by
  simp only [swap23, index]; ac_rfl

/-! ## reshape through a view -/

/-- Inserting an extent-one axis (here between axes 1 and 2) changes
nothing about addressing: its stride is irrelevant because its index is
always zero. `strided.reshape` ignores extent-one axes on both sides for this
reason. -/
def insertOne2 (v : View) (t : Nat) : View :=
  { s0 := v.s0, s1 := v.s1, s2 := 1, s3 := v.s2
    t0 := v.t0, t1 := v.t1, t2 := t, t3 := v.t2
    offset := v.offset }

theorem insertOne2_index (v : View) (t : Nat) (i : Index) (h : i.i2 = 0) :
    (v.insertOne2 t).index i = v.index { i0 := i.i0, i1 := i.i1, i2 := i.i3, i3 := 0 } := by
  simp only [insertOne2, index, h, Nat.zero_mul, Nat.add_zero]

/-- Merging axes 2 and 3 into one axis when they are contiguous among
themselves (`t2 = t3 * s3`, the group check in `strided.reshape`): the merged
axis has stride `t3`, and the merged index `i2 * s3 + i3` addresses the
same element. This is the pairwise case of the merge; longer groups are
this lemma applied repeatedly. -/
def merge23 (v : View) : View :=
  { s0 := v.s0, s1 := v.s1, s2 := v.s2 * v.s3, s3 := 1
    t0 := v.t0, t1 := v.t1, t2 := v.t3, t3 := 0
    offset := v.offset }

theorem reshape_merge_correct (v : View) (i : Index) (h : v.t2 = v.t3 * v.s3) :
    v.index i = v.merge23.index { i0 := i.i0, i1 := i.i1, i2 := i.i2 * v.s3 + i.i3, i3 := 0 } := by
  simp only [merge23, index, h, Nat.add_mul, Nat.mul_zero, Nat.add_zero]
  simp only [Nat.mul_assoc, Nat.mul_comm v.s3 v.t3]
  ac_rfl

/-- Splitting is the same identity read the other way: a contiguous axis of
extent `a * b` and stride `t` splits into axes `(a, b)` with strides
`(b * t, t)`. -/
def split2 (v : View) (a b : Nat) : View :=
  { s0 := v.s0, s1 := v.s1, s2 := a, s3 := b
    t0 := v.t0, t1 := v.t1, t2 := b * v.t2, t3 := v.t2
    offset := v.offset }

theorem reshape_split_correct (v : View) (a b : Nat) (i : Index) (h3 : i.i3 = 0) :
    (v.split2 a b).index { i0 := i.i0, i1 := i.i1, i2 := i.i2 / b, i3 := i.i2 % b } =
      v.index i := by
  simp only [split2, index, h3, Nat.zero_mul, Nat.add_zero]
  have hdm : i.i2 / b * (b * v.t2) + i.i2 % b * v.t2 = i.i2 * v.t2 := by
    calc i.i2 / b * (b * v.t2) + i.i2 % b * v.t2
        = (i.i2 / b * b + i.i2 % b) * v.t2 := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ = i.i2 * v.t2 := by rw [Nat.div_add_mod']
  omega

/-- Every in-bounds index of a shape, for the evaluated instances. -/
def allIndices (s0 s1 s2 s3 : Nat) : List Index :=
  (List.range s0).flatMap fun a => (List.range s1).flatMap fun b =>
    (List.range s2).flatMap fun c => (List.range s3).map fun d => ⟨a, b, c, d⟩

/-- Merging axes (2, 3) of a contiguous (4, 1, 2, 3) view into (4, 1, 6, 1):
the merged index is `i2 * 3 + i3`. -/
example : ∀ i ∈ allIndices 4 1 2 3,
    (contiguous 4 1 2 3).index i =
      (merge23 (contiguous 4 1 2 3)).index { i0 := i.i0, i1 := i.i1, i2 := i.i2 * 3 + i.i3, i3 := 0 } := by
  decide

/-- Splitting axis 2 of a contiguous (2, 1, 6, 1) view into (2, 1, 2, 3). -/
example : ∀ i ∈ allIndices 2 1 6 1,
    ((contiguous 2 1 6 1).split2 2 3).index { i0 := i.i0, i1 := i.i1, i2 := i.i2 / 3, i3 := i.i2 % 3 } =
      (contiguous 2 1 6 1).index i := by
  decide

/-! ## In-bounds addressing (new with the lift) -/

/-- The largest position a view with positive extents addresses:
`strided.required_len` is one more. -/
def last (v : View) : Nat :=
  v.offset + (v.s0 - 1) * v.t0 + (v.s1 - 1) * v.t1 + (v.s2 - 1) * v.t2 + (v.s3 - 1) * v.t3

/-- Positive extents. -/
def Pos (v : View) : Prop := 0 < v.s0 ∧ 0 < v.s1 ∧ 0 < v.s2 ∧ 0 < v.s3

/-- A view is valid over a buffer of `n` elements when its extents are
positive and its last position is inside the buffer. -/
def Valid (v : View) (n : Nat) : Prop := v.Pos ∧ v.last < n

/-- No in-bounds index addresses beyond `last`. -/
theorem index_le_last (v : View) (i : Index) (h : v.InBounds i) : v.index i ≤ v.last := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e0 := Nat.mul_le_mul_right v.t0 (Nat.le_sub_one_of_lt h0)
  have e1 := Nat.mul_le_mul_right v.t1 (Nat.le_sub_one_of_lt h1)
  have e2 := Nat.mul_le_mul_right v.t2 (Nat.le_sub_one_of_lt h2)
  have e3 := Nat.mul_le_mul_right v.t3 (Nat.le_sub_one_of_lt h3)
  simp only [index, last]
  omega

/-- **In-bounds addressing.** Every index within the shape of a valid view
maps inside the buffer. -/
theorem index_lt (v : View) (n : Nat) (i : Index) (hv : v.Valid n) (h : v.InBounds i) :
    v.index i < n :=
  Nat.lt_of_le_of_lt (v.index_le_last i h) hv.2

/-- The bound is exact: the last index is in bounds and addresses `last`. -/
theorem last_attained (v : View) (h : v.Pos) :
    v.InBounds ⟨v.s0 - 1, v.s1 - 1, v.s2 - 1, v.s3 - 1⟩ ∧
      v.index ⟨v.s0 - 1, v.s1 - 1, v.s2 - 1, v.s3 - 1⟩ = v.last := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp only <;> omega

/-! ## The general permutation -/

/-- The `k`-th of four values; `k` of three or more selects the last
(`strided.oak` `pick`). -/
def sel {α : Type} (k : Nat) (a b c d : α) : α :=
  if k = 0 then a else if k = 1 then b else if k = 2 then c else d

/-- `strided.permute`: axis `d` of the result is axis `p_d` of the source. -/
def permute (v : View) (p0 p1 p2 p3 : Nat) : View :=
  { s0 := sel p0 v.s0 v.s1 v.s2 v.s3, s1 := sel p1 v.s0 v.s1 v.s2 v.s3
    s2 := sel p2 v.s0 v.s1 v.s2 v.s3, s3 := sel p3 v.s0 v.s1 v.s2 v.s3
    t0 := sel p0 v.t0 v.t1 v.t2 v.t3, t1 := sel p1 v.t0 v.t1 v.t2 v.t3
    t2 := sel p2 v.t0 v.t1 v.t2 v.t3, t3 := sel p3 v.t0 v.t1 v.t2 v.t3
    offset := v.offset }

/-- `p` is a permutation of the four axes. -/
def IsPerm (p0 p1 p2 p3 : Nat) : Prop :=
  p0 < 4 ∧ p1 < 4 ∧ p2 < 4 ∧ p3 < 4 ∧
    p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3

theorem lt_four_cases {p : Nat} (h : p < 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega

end View

/-- The index of the permuted view that reads source index `i`: component
`d` is component `p_d` of `i`. -/
def Index.gather (i : Index) (p0 p1 p2 p3 : Nat) : Index :=
  { i0 := View.sel p0 i.i0 i.i1 i.i2 i.i3, i1 := View.sel p1 i.i0 i.i1 i.i2 i.i3
    i2 := View.sel p2 i.i0 i.i1 i.i2 i.i3, i3 := View.sel p3 i.i0 i.i1 i.i2 i.i3 }

/-- The index shifted by `lo` along one axis: the source index a shrunk
view reads. -/
def Index.shift (i : Index) (axis lo : Nat) : Index :=
  { i0 := if axis = 0 then i.i0 + lo else i.i0, i1 := if axis = 1 then i.i1 + lo else i.i1
    i2 := if axis = 2 then i.i2 + lo else i.i2, i3 := if axis = 3 then i.i3 + lo else i.i3 }

namespace View

/-- **Permute, all twenty-four.** The permuted view at the gathered index
reads the source at the index: shape and stride travel together. -/
theorem permute_index (v : View) (i : Index) (p0 p1 p2 p3 : Nat) (h : IsPerm p0 p1 p2 p3) :
    (v.permute p0 p1 p2 p3).index (i.gather p0 p1 p2 p3) = v.index i := by
  obtain ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩ := h
  rcases lt_four_cases h0 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h1 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h2 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h3 with rfl | rfl | rfl | rfl <;>
  first
    | omega
    | (simp [permute, Index.gather, sel, index] <;> omega)

/-- The gathered index is in the permuted shape exactly when the index is
in the source shape. -/
theorem permute_inBounds (v : View) (i : Index) (p0 p1 p2 p3 : Nat) (h : IsPerm p0 p1 p2 p3) :
    (v.permute p0 p1 p2 p3).InBounds (i.gather p0 p1 p2 p3) ↔ v.InBounds i := by
  obtain ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩ := h
  rcases lt_four_cases h0 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h1 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h2 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h3 with rfl | rfl | rfl | rfl <;>
  first
    | omega
    | (simp [permute, Index.gather, sel, InBounds] <;> omega)

/-- A permutation addresses the same last position, so it keeps validity
over the same buffer. -/
theorem permute_last (v : View) (p0 p1 p2 p3 : Nat) (h : IsPerm p0 p1 p2 p3) :
    (v.permute p0 p1 p2 p3).last = v.last := by
  obtain ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩ := h
  rcases lt_four_cases h0 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h1 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h2 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h3 with rfl | rfl | rfl | rfl <;>
  first
    | omega
    | (simp [permute, sel, last] <;> omega)

theorem permute_pos (v : View) (p0 p1 p2 p3 : Nat) (h : v.Pos) : (v.permute p0 p1 p2 p3).Pos := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Pos, permute, sel]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> assumption

theorem permute_valid (v : View) (n : Nat) (p0 p1 p2 p3 : Nat) (h : IsPerm p0 p1 p2 p3)
    (hv : v.Valid n) : (v.permute p0 p1 p2 p3).Valid n :=
  ⟨v.permute_pos p0 p1 p2 p3 hv.1, by rw [v.permute_last p0 p1 p2 p3 h]; exact hv.2⟩

/-! ## The general shrink -/

/-- `strided.shrink`: keep `[lo, hi)` along `axis`. -/
def shrink (v : View) (axis lo hi : Nat) : View :=
  { s0 := if axis = 0 then hi - lo else v.s0, s1 := if axis = 1 then hi - lo else v.s1
    s2 := if axis = 2 then hi - lo else v.s2, s3 := if axis = 3 then hi - lo else v.s3
    t0 := v.t0, t1 := v.t1, t2 := v.t2, t3 := v.t3
    offset := v.offset + lo * sel axis v.t0 v.t1 v.t2 v.t3 }

theorem shrink1_eq (v : View) (lo hi : Nat) : v.shrink1 lo hi = v.shrink 1 lo hi := by
  simp [shrink1, shrink, sel]

/-- Shrink addresses the source element at the shifted index, on any axis. -/
theorem shrink_index (v : View) (axis lo hi : Nat) (i : Index) (h : axis < 4) :
    (v.shrink axis lo hi).index i = v.index (i.shift axis lo) := by
  rcases lt_four_cases h with rfl | rfl | rfl | rfl <;>
    (simp [shrink, Index.shift, sel, index, Nat.add_mul]; omega)

/-- An index within the shrunk shape shifts to an index within the source
shape. -/
theorem shrink_inBounds (v : View) (axis lo hi : Nat) (i : Index) (h : axis < 4)
    (hhi : hi ≤ sel axis v.s0 v.s1 v.s2 v.s3) (hi' : (v.shrink axis lo hi).InBounds i) :
    v.InBounds (i.shift axis lo) := by
  rcases lt_four_cases h with rfl | rfl | rfl | rfl <;>
    (simp [shrink, Index.shift, sel, InBounds] at *; omega)

/-- A shrink addresses a sub-block: its last position is no later. -/
theorem shrink_last_le (v : View) (axis lo hi : Nat) (h : axis < 4) (hlo : lo < hi)
    (hhi : hi ≤ sel axis v.s0 v.s1 v.s2 v.s3) : (v.shrink axis lo hi).last ≤ v.last := by
  have key : ∀ s t : Nat, hi ≤ s → lo * t + (hi - lo - 1) * t ≤ (s - 1) * t := by
    intro s t hs
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right t (by omega)
  rcases lt_four_cases h with rfl | rfl | rfl | rfl
  · have := key v.s0 v.t0 (by simpa [sel] using hhi)
    simp [shrink, sel, last]; omega
  · have := key v.s1 v.t1 (by simpa [sel] using hhi)
    simp [shrink, sel, last]; omega
  · have := key v.s2 v.t2 (by simpa [sel] using hhi)
    simp [shrink, sel, last]; omega
  · have := key v.s3 v.t3 (by simpa [sel] using hhi)
    simp [shrink, sel, last]; omega

theorem shrink_valid (v : View) (n : Nat) (axis lo hi : Nat) (h : axis < 4) (hlo : lo < hi)
    (hhi : hi ≤ sel axis v.s0 v.s1 v.s2 v.s3) (hv : v.Valid n) : (v.shrink axis lo hi).Valid n := by
  refine ⟨?_, Nat.lt_of_le_of_lt (v.shrink_last_le axis lo hi h hlo hhi) hv.2⟩
  obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := hv
  simp only [Pos, shrink]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega

/-! ## Expand keeps the last position -/

/-- Growing axes of extent one, with stride zero, addresses no new
position. -/
theorem expand_last (v : View) (b0 b1 b2 b3 : Bool) (n0 n1 n2 n3 : Nat)
    (h0 : b0 = true → v.s0 = 1) (h1 : b1 = true → v.s1 = 1)
    (h2 : b2 = true → v.s2 = 1) (h3 : b3 = true → v.s3 = 1) :
    (v.expand b0 b1 b2 b3 n0 n1 n2 n3).last = v.last := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [expand, last]

/-! ## Composition laws -/

theorem sel_sel {α : Type} (q p0 p1 p2 p3 : Nat) (a b c d : α) :
    sel q (sel p0 a b c d) (sel p1 a b c d) (sel p2 a b c d) (sel p3 a b c d) =
      sel (sel q p0 p1 p2 p3) a b c d := by
  unfold sel
  by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> by_cases h2 : q = 2 <;> simp [h0, h1, h2]

/-- **Permute of permute** is one permute by the composed axes: axis `d` of
the result is axis `p (q d)` of the source. -/
theorem permute_permute (v : View) (p0 p1 p2 p3 q0 q1 q2 q3 : Nat) :
    (v.permute p0 p1 p2 p3).permute q0 q1 q2 q3 =
      v.permute (sel q0 p0 p1 p2 p3) (sel q1 p0 p1 p2 p3) (sel q2 p0 p1 p2 p3) (sel q3 p0 p1 p2 p3) := by
  simp only [permute, sel_sel]

/-- The identity permutation changes nothing. -/
theorem permute_id (v : View) : v.permute 0 1 2 3 = v := by
  simp [permute, sel]

/-- A permutation followed by its inverse restores the view. -/
theorem permute_inverse (v : View) (p0 p1 p2 p3 q0 q1 q2 q3 : Nat)
    (h : sel q0 p0 p1 p2 p3 = 0 ∧ sel q1 p0 p1 p2 p3 = 1 ∧ sel q2 p0 p1 p2 p3 = 2 ∧ sel q3 p0 p1 p2 p3 = 3) :
    (v.permute p0 p1 p2 p3).permute q0 q1 q2 q3 = v := by
  rw [permute_permute, h.1, h.2.1, h.2.2.1, h.2.2.2, permute_id]

theorem sel_ite {α : Type} (k : Nat) (b0 b1 b2 b3 : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : α) :
    sel k (if b0 then x0 else y0) (if b1 then x1 else y1) (if b2 then x2 else y2) (if b3 then x3 else y3) =
      if sel k b0 b1 b2 b3 then sel k x0 x1 x2 x3 else sel k y0 y1 y2 y3 := by
  unfold sel
  by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h0, h1, h2]

/-- **Expand after permute** is permute after expand, with the broadcast
flags and extents permuted the same way: the two movement operations
commute up to renaming the axes. -/
theorem expand_permute (v : View) (b0 b1 b2 b3 : Bool) (n0 n1 n2 n3 p0 p1 p2 p3 : Nat) :
    (v.permute p0 p1 p2 p3).expand
        (sel p0 b0 b1 b2 b3) (sel p1 b0 b1 b2 b3) (sel p2 b0 b1 b2 b3) (sel p3 b0 b1 b2 b3)
        (sel p0 n0 n1 n2 n3) (sel p1 n0 n1 n2 n3) (sel p2 n0 n1 n2 n3) (sel p3 n0 n1 n2 n3) =
      (v.expand b0 b1 b2 b3 n0 n1 n2 n3).permute p0 p1 p2 p3 := by
  have hz : ∀ k : Nat, sel k (0 : Nat) 0 0 0 = 0 := by
    intro k; unfold sel; (repeat' split) <;> rfl
  simp only [permute, expand, sel_ite, hz]

/-- **Shrink of shrink** along one axis is one shrink: the windows compose. -/
theorem shrink_shrink (v : View) (axis lo hi lo' hi' : Nat) (h : axis < 4) :
    (v.shrink axis lo hi).shrink axis lo' hi' = v.shrink axis (lo + lo') (lo + hi') := by
  rcases lt_four_cases h with rfl | rfl | rfl | rfl <;>
    (simp [shrink, sel, Nat.add_mul]; omega)

/-- Shrinks along different axes commute. -/
theorem shrink_comm (v : View) (a b lo hi lo' hi' : Nat) (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
    (v.shrink a lo hi).shrink b lo' hi' = (v.shrink b lo' hi').shrink a lo hi := by
  rcases lt_four_cases ha with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases hb with rfl | rfl | rfl | rfl <;>
  first
    | omega
    | (simp [shrink, sel]; omega)

/-! ## Contiguity is row-major addressing -/

/-- `strided.is_contiguous`: offset zero and row-major strides, ignoring axes
of extent one. -/
def IsContiguous (v : View) : Prop :=
  v.offset = 0 ∧ (v.s0 = 1 ∨ v.t0 = v.s1 * v.s2 * v.s3) ∧ (v.s1 = 1 ∨ v.t1 = v.s2 * v.s3) ∧
    (v.s2 = 1 ∨ v.t2 = v.s3) ∧ (v.s3 = 1 ∨ v.t3 = 1)

/-- **Contiguity is exactly row-major addressing.** A view with positive
extents satisfies the contiguity predicate if and only if every index
within its shape addresses the row-major position of that index. -/
theorem contiguous_iff_ravel (v : View) (h : v.Pos) :
    v.IsContiguous ↔ ∀ i : Index, v.InBounds i → v.index i = ravel v.s1 v.s2 v.s3 i := by
  obtain ⟨p0, p1, p2, p3⟩ := h
  constructor
  · rintro ⟨hoff, c0, c1, c2, c3⟩ i ⟨b0, b1, b2, b3⟩
    have e0 : i.i0 * v.t0 = i.i0 * (v.s1 * v.s2 * v.s3) := by
      rcases c0 with c | c
      · have : i.i0 = 0 := by omega
        simp [this]
      · rw [c]
    have e1 : i.i1 * v.t1 = i.i1 * (v.s2 * v.s3) := by
      rcases c1 with c | c
      · have : i.i1 = 0 := by omega
        simp [this]
      · rw [c]
    have e2 : i.i2 * v.t2 = i.i2 * v.s3 := by
      rcases c2 with c | c
      · have : i.i2 = 0 := by omega
        simp [this]
      · rw [c]
    have e3 : i.i3 * v.t3 = i.i3 := by
      rcases c3 with c | c
      · have : i.i3 = 0 := by omega
        simp [this]
      · rw [c, Nat.mul_one]
    simp only [index, ravel, hoff, e0, e1, e2, e3, Nat.zero_add, Nat.add_mul, Nat.mul_assoc]
  · intro hall
    have z := hall ⟨0, 0, 0, 0⟩ ⟨p0, p1, p2, p3⟩
    simp [index, ravel] at z
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · by_cases c : v.s0 = 1
      · exact Or.inl c
      · have u := hall ⟨1, 0, 0, 0⟩ ⟨show 1 < v.s0 by omega, p1, p2, p3⟩
        simp [index, ravel, z] at u
        exact Or.inr u
    · by_cases c : v.s1 = 1
      · exact Or.inl c
      · have u := hall ⟨0, 1, 0, 0⟩ ⟨p0, show 1 < v.s1 by omega, p2, p3⟩
        simp [index, ravel, z] at u
        exact Or.inr u
    · by_cases c : v.s2 = 1
      · exact Or.inl c
      · have u := hall ⟨0, 0, 1, 0⟩ ⟨p0, p1, show 1 < v.s2 by omega, p3⟩
        simp [index, ravel, z] at u
        exact Or.inr u
    · by_cases c : v.s3 = 1
      · exact Or.inl c
      · have u := hall ⟨0, 0, 0, 1⟩ ⟨p0, p1, p2, show 1 < v.s3 by omega⟩
        simp [index, ravel, z] at u
        exact Or.inr u

/-- A contiguous view needs exactly as many elements as it has: its last
position is the element count less one. -/
theorem isContiguous_last (v : View) (hc : v.IsContiguous) (hp : v.Pos) :
    v.last + 1 = v.s0 * v.s1 * v.s2 * v.s3 := by
  have hl := (v.last_attained hp).2
  have hr := (v.contiguous_iff_ravel hp).mp hc _ (v.last_attained hp).1
  obtain ⟨p0, p1, p2, p3⟩ := hp
  rw [← hl, hr]
  simp only [ravel]
  have step : ∀ a s : Nat, 0 < s → a * s + (s - 1) + 1 = (a + 1) * s := by
    intro a s hs
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have e1 : (v.s0 - 1) * v.s1 + (v.s1 - 1) + 1 = v.s0 * v.s1 := by
    rw [step _ _ p1, Nat.sub_add_cancel p0]
  have e2 : ((v.s0 - 1) * v.s1 + (v.s1 - 1)) * v.s2 + (v.s2 - 1) + 1 = v.s0 * v.s1 * v.s2 := by
    rw [step _ _ p2, e1]
  rw [step _ _ p3, e2]

/-- A permutation keeps the element count. -/
theorem permute_numel (v : View) (p0 p1 p2 p3 : Nat) (h : IsPerm p0 p1 p2 p3) :
    (v.permute p0 p1 p2 p3).s0 * (v.permute p0 p1 p2 p3).s1 * (v.permute p0 p1 p2 p3).s2 *
        (v.permute p0 p1 p2 p3).s3 = v.s0 * v.s1 * v.s2 * v.s3 := by
  obtain ⟨h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩ := h
  rcases lt_four_cases h0 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h1 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h2 with rfl | rfl | rfl | rfl <;>
  rcases lt_four_cases h3 with rfl | rfl | rfl | rfl <;>
  first
    | omega
    | (simp [permute, sel] <;> ac_rfl)

/-- The row-major view of a shape is contiguous. -/
theorem contiguous_isContiguous (s0 s1 s2 s3 : Nat) : (contiguous s0 s1 s2 s3).IsContiguous := by
  simp [IsContiguous, contiguous]

end View
end Oak.Views
