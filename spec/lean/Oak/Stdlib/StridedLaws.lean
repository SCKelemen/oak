import Oak.Views
import Oak.Stdlib.StridedExtracted

/-!
# Oak.Stdlib.StridedLaws — the strided package's extraction against the hand model

`Oak.Stdlib.StridedExtracted` is `stdlib/strided.oak` as the compiler extracts it:
`u32` and `u64` machine arithmetic, every value operation straight-line.
`Oak.Views` is the hand model over `Nat` whose theorems say what the
operations mean. This file is the bridge, and it is universal: every
theorem is about the extracted definitions, for every input.

The bridge has one invariant, `Wf v n`: the view's rank is 1 through 4, the
axes beyond the rank are in normal form, the model is `Oak.Views.Valid`
over a buffer of `n` elements, the element count fits in `u32`, and `n` is
a `u32` length. Under it

* `address_spec`: for an index within the shape, `address` is the model's
  `index` with no wrap, and it is below `n` (in-bounds addressing);
* every constructor establishes `Wf` (`contiguous_wf`, `checked_wf`,
  `row_major_wf`) and every movement operation that returns `Ok` keeps it
  over the same buffer and is the model's operation (`permute_wf`,
  `expand_wf`, `shrink_wf`), reshape included for the invariant
  (`reshape_wf`);
* `is_contiguous_iff`: `is_contiguous` holds exactly when the view
  addresses its elements in row-major order.

In ml the corresponding files (`Ml/ViewBridge.lean`, `Ml/ViewArena.lean`,
`Ml/ViewBridgeArena.lean`) proved instances (the transposition of axes 0
and 1 of a rank-4 view, a shrink and an expand of axis 0) through fueled
loops over a global arena whose slots held arrays, and needed an arena
invariant (four-entry arrays, `ArenaOK`) to do it. With views as values of
scalar fields there is no arena, no loop and no array, so that invariant
has nothing left to say and is not ported; the instances become the
general statements above.
-/

namespace Oak.Stdlib.Strided

open Oak.Views

/-- The hand model of an extracted view. -/
def model (v : Strided) : Oak.Views.View :=
  { s0 := v.s0.toNat, s1 := v.s1.toNat, s2 := v.s2.toNat, s3 := v.s3.toNat
    t0 := v.t0.toNat, t1 := v.t1.toNat, t2 := v.t2.toNat, t3 := v.t3.toNat
    offset := v.offset.toNat }

/-- The hand model of an index. -/
def idx (i0 i1 i2 i3 : UInt32) : Index :=
  { i0 := i0.toNat, i1 := i1.toNat, i2 := i2.toNat, i3 := i3.toNat }

/-- The element count of a view, as a natural number. -/
def count (v : Strided) : Nat := v.s0.toNat * v.s1.toNat * v.s2.toNat * v.s3.toNat

/-- **The invariant** every view built by the package satisfies, over a
buffer of `n` elements. -/
structure Wf (v : Strided) (n : Nat) : Prop where
  rank_pos : 1 ≤ v.rank.toNat
  rank_le : v.rank.toNat ≤ 4
  pad1 : v.rank.toNat ≤ 1 → v.s1 = 1 ∧ v.t1 = 0
  pad2 : v.rank.toNat ≤ 2 → v.s2 = 1 ∧ v.t2 = 0
  pad3 : v.rank.toNat ≤ 3 → v.s3 = 1 ∧ v.t3 = 0
  valid : (model v).Valid n
  fits : count v < 2 ^ 32
  len : n < 2 ^ 32

/-! ## Machine arithmetic -/

theorem mul_toNat (a b : UInt32) (h : a.toNat * b.toNat < 2 ^ 32) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem add_toNat (a b : UInt32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt h

theorem sub_toNat (a b : UInt32) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

theorem ne_zero_pos (a : UInt32) (h : a ≠ 0) : 0 < a.toNat := by
  rcases Nat.eq_zero_or_pos a.toNat with hz | hz
  · exact absurd (UInt32.toNat_inj.mp (by simpa using hz)) h
  · exact hz

theorem eq_one_toNat (a : UInt32) (h : a = 1) : a.toNat = 1 := by subst h; rfl
theorem eq_zero_toNat (a : UInt32) (h : a = 0) : a.toNat = 0 := by subst h; rfl

/-- Saturation at `2 ^ 32`: what `clamp` computes. -/
def sat (x : Nat) : Nat := if x > 4294967295 then 4294967296 else x

theorem sat_le (x : Nat) : sat x ≤ 4294967296 := by unfold sat; split <;> omega

theorem sat_of_le (x : Nat) (h : x ≤ 4294967295) : sat x = x := by unfold sat; split <;> omega

theorem sat_small (x : Nat) (h : sat x ≤ 4294967295) : sat x = x := by
  unfold sat at *; split at h <;> split <;> omega

theorem sat_mul (x c : Nat) : sat (sat x * c) = sat (x * c) := by
  by_cases hx : x > 4294967295
  · have hs : sat x = 4294967296 := by unfold sat; simp [hx]
    rw [hs]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have h1 : 4294967296 ≤ 4294967296 * c := Nat.le_mul_of_pos_right _ hc
      have h2 : x ≤ x * c := Nat.le_mul_of_pos_right _ hc
      unfold sat; split <;> split <;> omega
  · rw [sat_of_le x (by omega)]

theorem sat_add (x y : Nat) : sat (sat x + sat y) = sat (x + y) := by
  unfold sat; repeat' split
  all_goals omega

theorem clamp_spec (n : UInt64) (fuel : Nat) :
    ∃ r, clamp n fuel = some r ∧ r.toNat = sat n.toNat := by
  refine ⟨_, rfl, ?_⟩
  by_cases h : n > COUNT_LIMIT
  · have hn : n.toNat > 4294967295 := by
      have := UInt64.lt_iff_toNat_lt.mp h
      simpa [COUNT_LIMIT] using this
    simp [h, sat, hn, COUNT_OVER]
  · have hn : ¬ n.toNat > 4294967295 := by
      intro hc
      exact h (UInt64.lt_iff_toNat_lt.mpr (by simpa [COUNT_LIMIT] using hc))
    simp [h, sat, hn]

theorem mul64 (a b : Nat) (ha : a ≤ 4294967296) (hb : b < 4294967296) :
    a * b < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.le_of_lt_succ hb)) (by decide)

theorem umul64 (a : UInt64) (b : UInt32) (ha : a.toNat ≤ 4294967296) :
    (a * b.toUInt64).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (mul64 _ _ ha b.toNat_lt)

theorem uadd64 (a b : UInt64) (ha : a.toNat ≤ 4294967296) (hb : b.toNat ≤ 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt (by omega)

/-- `count4` is the product of the four extents, saturated. -/
theorem count4_spec (a b c d : UInt32) (fuel : Nat) :
    ∃ r, count4 a b c d fuel = some r ∧ r.toNat = sat (a.toNat * b.toNat * c.toNat * d.toNat) := by
  obtain ⟨r1, h1, e1⟩ := clamp_spec (a.toUInt64 * b.toUInt64) fuel
  obtain ⟨r2, h2, e2⟩ := clamp_spec (r1 * c.toUInt64) fuel
  obtain ⟨r3, h3, e3⟩ := clamp_spec (r2 * d.toUInt64) fuel
  refine ⟨r3, by simp [count4, h1, h2, h3], ?_⟩
  have ha : (a.toUInt64 * b.toUInt64).toNat = a.toNat * b.toNat := by
    rw [umul64 _ _ (by rw [UInt32.toNat_toUInt64]; exact Nat.le_of_lt a.toNat_lt), UInt32.toNat_toUInt64]
  rw [e3, umul64 _ _ (by rw [e2]; exact sat_le _), e2, umul64 _ _ (by rw [e1]; exact sat_le _), e1, ha,
    sat_mul (a.toNat * b.toNat) c.toNat, sat_mul]

/-- `last4` is the last position of the model, saturated, when the extents
are positive. -/
theorem last4_spec (v : Strided) (fuel : Nat) (hp : (model v).Pos) :
    ∃ r, last4 v fuel = some r ∧ r.toNat = sat (model v).last := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  simp only [model] at p0 p1 p2 p3
  have term : ∀ s t : UInt32, 0 < s.toNat →
      ((s - 1).toUInt64 * t.toUInt64).toNat = (s.toNat - 1) * t.toNat := by
    intro s t hs
    rw [umul64 _ _ (by rw [UInt32.toNat_toUInt64]; exact Nat.le_of_lt (s - 1).toNat_lt),
      UInt32.toNat_toUInt64, sub_toNat s 1 hs]
    rfl
  obtain ⟨r1, h1, e1⟩ := clamp_spec ((v.s0 - 1).toUInt64 * v.t0.toUInt64) fuel
  obtain ⟨r2, h2, e2⟩ := clamp_spec (v.offset.toUInt64 + r1) fuel
  obtain ⟨r3, h3, e3⟩ := clamp_spec ((v.s1 - 1).toUInt64 * v.t1.toUInt64) fuel
  obtain ⟨r4, h4, e4⟩ := clamp_spec (r2 + r3) fuel
  obtain ⟨r5, h5, e5⟩ := clamp_spec ((v.s2 - 1).toUInt64 * v.t2.toUInt64) fuel
  obtain ⟨r6, h6, e6⟩ := clamp_spec (r4 + r5) fuel
  obtain ⟨r7, h7, e7⟩ := clamp_spec ((v.s3 - 1).toUInt64 * v.t3.toUInt64) fuel
  obtain ⟨r8, h8, e8⟩ := clamp_spec (r6 + r7) fuel
  refine ⟨r8, by simp only [last4, h1, h2, h3, h4, h5, h6, h7, h8, bind, Option.bind], ?_⟩
  rw [term _ _ p0] at e1
  rw [term _ _ p1] at e3
  rw [term _ _ p2] at e5
  rw [term _ _ p3] at e7
  have ho : v.offset.toUInt64.toNat = sat v.offset.toNat := by
    rw [UInt32.toNat_toUInt64, sat_of_le _ (Nat.le_of_lt_succ v.offset.toNat_lt)]
  have a2 : r2.toNat = sat (v.offset.toNat + (v.s0.toNat - 1) * v.t0.toNat) := by
    rw [e2, uadd64 _ _ (by rw [ho]; exact sat_le _) (by rw [e1]; exact sat_le _), ho, e1, sat_add]
  have a4 : r4.toNat = sat (v.offset.toNat + (v.s0.toNat - 1) * v.t0.toNat + (v.s1.toNat - 1) * v.t1.toNat) := by
    rw [e4, uadd64 _ _ (by rw [a2]; exact sat_le _) (by rw [e3]; exact sat_le _), a2, e3, sat_add]
  have a6 : r6.toNat = sat (v.offset.toNat + (v.s0.toNat - 1) * v.t0.toNat + (v.s1.toNat - 1) * v.t1.toNat
      + (v.s2.toNat - 1) * v.t2.toNat) := by
    rw [e6, uadd64 _ _ (by rw [a4]; exact sat_le _) (by rw [e5]; exact sat_le _), a4, e5, sat_add]
  rw [e8, uadd64 _ _ (by rw [a6]; exact sat_le _) (by rw [e7]; exact sat_le _), a6, e7, sat_add]
  rfl

/-! ## In-bounds addressing -/

theorem in_shape_model (v : Strided) (i0 i1 i2 i3 : UInt32) (fuel : Nat)
    (h : in_shape v i0 i1 i2 i3 fuel = some true) : (model v).InBounds (idx i0 i1 i2 i3) := by
  simp only [in_shape, pure, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  exact ⟨UInt32.lt_iff_toNat_lt.mp h0, UInt32.lt_iff_toNat_lt.mp h1, UInt32.lt_iff_toNat_lt.mp h2,
    UInt32.lt_iff_toNat_lt.mp h3⟩

/-- **`address` is the model's `index`, in bounds, with no wrap.** For a
view satisfying the invariant over a buffer of `n` elements and an index
within the shape, the `u32` computation is the natural-number formula and
its value is below `n`. -/
theorem address_spec (v : Strided) (n : Nat) (i0 i1 i2 i3 : UInt32) (fuel : Nat) (hw : Wf v n)
    (hin : in_shape v i0 i1 i2 i3 fuel = some true) :
    ∃ a, address v i0 i1 i2 i3 fuel = some a ∧ a.toNat = (model v).index (idx i0 i1 i2 i3) ∧
      a.toNat < n := by
  have hb := in_shape_model v i0 i1 i2 i3 fuel hin
  have hlt := (model v).index_lt n _ hw.valid hb
  have hn := hw.len
  refine ⟨_, rfl, ?_⟩
  simp only [View.index, model, idx] at hlt
  have key : ((((v.offset + (i0 * v.t0)) + (i1 * v.t1)) + (i2 * v.t2)) + (i3 * v.t3)).toNat =
      v.offset.toNat + i0.toNat * v.t0.toNat + i1.toNat * v.t1.toNat + i2.toNat * v.t2.toNat
        + i3.toNat * v.t3.toNat := by
    rw [add_toNat, add_toNat, add_toNat, add_toNat, mul_toNat, mul_toNat, mul_toNat, mul_toNat] <;>
      (try rw [mul_toNat]) <;> (try rw [add_toNat]) <;> (try rw [mul_toNat]) <;>
      (try rw [add_toNat]) <;> (try rw [mul_toNat]) <;> (try rw [add_toNat]) <;>
      (try rw [mul_toNat]) <;> omega
  simp only [View.index, model, idx]
  exact ⟨key, by rw [key]; exact hlt⟩

/-! ## Element counts -/

theorem count_parts (v : Strided) (n : Nat) (hw : Wf v n) :
    0 < v.s0.toNat ∧ 0 < v.s1.toNat ∧ 0 < v.s2.toNat ∧ 0 < v.s3.toNat := hw.valid.1

/-- Partial products of the extents are bounded by the count. -/
theorem tail_le (a b c d : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    b * c * d ≤ a * b * c * d ∧ c * d ≤ a * b * c * d ∧ d ≤ a * b * c * d ∧
      a * b ≤ a * b * c * d ∧ a * b * c ≤ a * b * c * d ∨ d = 0 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact Or.inr hd
  · left
    have h1 : b * c * d ≤ a * (b * c * d) := Nat.le_mul_of_pos_left _ ha
    have h2 : c * d ≤ b * (c * d) := Nat.le_mul_of_pos_left _ hb
    have h3 : d ≤ c * d := Nat.le_mul_of_pos_left _ hc
    have h4 : a * b ≤ a * b * c := Nat.le_mul_of_pos_right _ hc
    have h5 : a * b * c ≤ a * b * c * d := Nat.le_mul_of_pos_right _ hd
    have e1 : a * (b * c * d) = a * b * c * d := by simp only [Nat.mul_assoc]
    have e2 : b * (c * d) = b * c * d := by simp only [Nat.mul_assoc]
    omega

/-- `numel` is the element count, with no wrap. -/
theorem numel_spec (v : Strided) (n : Nat) (fuel : Nat) (hw : Wf v n) :
    ∃ c, numel v fuel = some c ∧ c.toNat = count v := by
  obtain ⟨p0, p1, p2, p3⟩ := count_parts v n hw
  have hf := hw.fits
  simp only [count] at hf
  rcases tail_le v.s0.toNat v.s1.toNat v.s2.toNat v.s3.toNat p0 p1 p2 with h | h
  · refine ⟨_, rfl, ?_⟩
    simp only [count]
    rw [mul_toNat, mul_toNat, mul_toNat] <;> (try rw [mul_toNat]) <;> (try rw [mul_toNat]) <;> omega
  · omega

/-! ## Small facts about `u32` values -/

theorem beq_toNat (k c : UInt32) : (k == c) = decide (k.toNat = c.toNat) := by
  by_cases h : k = c
  · subst h; simp
  · have : k.toNat ≠ c.toNat := fun e => h (UInt32.toNat_inj.mp e)
    simp [h, this]

theorem lt4_cases (a : UInt32) (h : a.toNat < 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  rcases View.lt_four_cases h with e | e | e | e
  · exact Or.inl (UInt32.toNat_inj.mp e)
  · exact Or.inr (Or.inl (UInt32.toNat_inj.mp e))
  · exact Or.inr (Or.inr (Or.inl (UInt32.toNat_inj.mp e)))
  · exact Or.inr (Or.inr (Or.inr (UInt32.toNat_inj.mp e)))

/-- `pick` is the model's `sel`. -/
theorem pick_spec (k a b c d : UInt32) (fuel : Nat) :
    pick k a b c d fuel = some (View.sel k.toNat a b c d) := by
  simp [pick, beq_toNat, View.sel]

theorem sel_toNat (k : Nat) (a b c d : UInt32) :
    (View.sel k a b c d).toNat = View.sel k a.toNat b.toNat c.toNat d.toNat := by
  unfold View.sel; (repeat' split) <;> rfl

/-- The axis argument `permute` uses at position `k`: the caller's below
the rank, the identity beyond it. -/
def padAxis (rank k p : UInt32) : UInt32 := if decide (rank > k) then p else k

/-- The extent argument the constructors use at position `k`: the caller's
below the rank, one beyond it. -/
def padExt (rank k d : UInt32) : UInt32 := if decide (rank > k) then d else 1

theorem padExt_of_le (rank k d : UInt32) (h : rank.toNat ≤ k.toNat) : padExt rank k d = 1 := by
  have : ¬ rank > k := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; omega
  simp [padExt, this]

theorem padExt_of_gt (rank k d : UInt32) (h : k.toNat < rank.toNat) : padExt rank k d = d := by
  have : rank > k := UInt32.lt_iff_toNat_lt.mpr h
  simp [padExt, this]

theorem padAxis_of_le (rank k p : UInt32) (h : rank.toNat ≤ k.toNat) : padAxis rank k p = k := by
  have : ¬ rank > k := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; omega
  simp [padAxis, this]

theorem not_gt_toNat (a b : UInt32) (h : ¬ a > b) : a.toNat ≤ b.toNat :=
  Nat.le_of_not_lt (fun c => h (UInt32.lt_iff_toNat_lt.mpr c))

theorem not_lt_toNat (a b : UInt32) (h : ¬ a < b) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt (fun c => h (UInt32.lt_iff_toNat_lt.mpr c))

theorem not_ge_toNat (a b : UInt32) (h : ¬ a ≥ b) : a.toNat < b.toNat :=
  Nat.lt_of_not_le (fun c => h (UInt32.le_iff_toNat_le.mpr c))

/-! ## Constructors establish the invariant -/

/-- What `row_major` returns. -/
def rowMajor (rank e0 e1 e2 e3 : UInt32) : Strided :=
  { rank := rank, s0 := e0, s1 := e1, s2 := e2, s3 := e3
    t0 := (e1 * e2) * e3
    t1 := if decide (rank > (1 : UInt32)) then e2 * e3 else 0
    t2 := if decide (rank > (2 : UInt32)) then e3 else 0
    t3 := if decide (rank > (3 : UInt32)) then 1 else 0
    offset := 0 }

theorem row_major_eq (rank e0 e1 e2 e3 : UInt32) (fuel : Nat) :
    row_major rank e0 e1 e2 e3 fuel = some (rowMajor rank e0 e1 e2 e3) := rfl

/-- The row-major view of a normalized shape whose count fits satisfies the
invariant over exactly `count` elements, and is contiguous. -/
theorem row_major_wf (rank e0 e1 e2 e3 : UInt32)
    (hr1 : 1 ≤ rank.toNat) (hr4 : rank.toNat ≤ 4)
    (q1 : rank.toNat ≤ 1 → e1 = 1) (q2 : rank.toNat ≤ 2 → e2 = 1) (q3 : rank.toNat ≤ 3 → e3 = 1)
    (p0 : 0 < e0.toNat) (p1 : 0 < e1.toNat) (p2 : 0 < e2.toNat) (p3 : 0 < e3.toNat)
    (hc : e0.toNat * e1.toNat * e2.toNat * e3.toNat < 2 ^ 32) :
    Wf (rowMajor rank e0 e1 e2 e3) (count (rowMajor rank e0 e1 e2 e3)) ∧
      (model (rowMajor rank e0 e1 e2 e3)).IsContiguous := by
  refine ⟨?_, ?_⟩
  all_goals
    rcases tail_le e0.toNat e1.toNat e2.toNat e3.toNat p0 p1 p2 with hb | hb
    case inr => omega
  all_goals obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  all_goals
    have m23 : (e2 * e3).toNat = e2.toNat * e3.toNat := mul_toNat _ _ (by omega)
    have m12 : (e1 * e2).toNat = e1.toNat * e2.toNat := mul_toNat _ _ (by
      have : e1.toNat * e2.toNat ≤ e1.toNat * e2.toNat * e3.toNat := Nat.le_mul_of_pos_right _ p3
      omega)
    have m123 : (e1 * e2 * e3).toNat = e1.toNat * e2.toNat * e3.toNat := by
      rw [mul_toNat _ _ (by rw [m12]; omega), m12]
    have hcontig : (model (rowMajor rank e0 e1 e2 e3)).IsContiguous := by
      refine ⟨rfl, Or.inr (by simpa [model, rowMajor] using m123), ?_, ?_, ?_⟩
      · by_cases h : rank > 1
        · exact Or.inr (by simp [model, rowMajor, h, m23])
        · exact Or.inl (eq_one_toNat _ (q1 (not_gt_toNat _ _ h)))
      · by_cases h : rank > 2
        · exact Or.inr (by simp [model, rowMajor, h])
        · exact Or.inl (eq_one_toNat _ (q2 (not_gt_toNat _ _ h)))
      · by_cases h : rank > 3
        · exact Or.inr (by simp [model, rowMajor, h])
        · exact Or.inl (eq_one_toNat _ (q3 (not_gt_toNat _ _ h)))
  · have hpos : (model (rowMajor rank e0 e1 e2 e3)).Pos := ⟨p0, p1, p2, p3⟩
    have hlast := View.isContiguous_last _ hcontig hpos
    refine
      { rank_pos := hr1, rank_le := hr4, pad1 := ?_, pad2 := ?_, pad3 := ?_, valid := ⟨hpos, ?_⟩,
        fits := hc, len := hc }
    · intro h
      have h' : rank.toNat ≤ 1 := h
      have : ¬ rank > 1 := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; simp at this; omega
      exact ⟨q1 h', by simp [rowMajor, this]⟩
    · intro h
      have h' : rank.toNat ≤ 2 := h
      have : ¬ rank > 2 := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; simp at this; omega
      exact ⟨q2 h', by simp [rowMajor, this]⟩
    · intro h
      have h' : rank.toNat ≤ 3 := h
      have : ¬ rank > 3 := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; simp at this; omega
      exact ⟨q3 h', by simp [rowMajor, this]⟩
    · have hlast' : (model (rowMajor rank e0 e1 e2 e3)).last + 1 =
          e0.toNat * e1.toNat * e2.toNat * e3.toNat := hlast
      show (model (rowMajor rank e0 e1 e2 e3)).last < e0.toNat * e1.toNat * e2.toNat * e3.toNat
      omega
  · exact hcontig

/-- Extents that pass the constructors' zero test are positive. -/
theorem nonzero_of_test (a b c d : UInt32)
    (h : ¬ ((((a == (0 : UInt32)) || (b == (0 : UInt32))) || (c == (0 : UInt32))) || (d == (0 : UInt32))) = true) :
    0 < a.toNat ∧ 0 < b.toNat ∧ 0 < c.toNat ∧ 0 < d.toNat := by
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
  exact ⟨ne_zero_pos _ h.1.1.1, ne_zero_pos _ h.1.1.2, ne_zero_pos _ h.1.2, ne_zero_pos _ h.2⟩

/-- A saturated count within the limit is the exact count. -/
theorem count_of_limit (r : UInt64) (x : Nat) (e : r.toNat = sat x) (h : ¬ r > COUNT_LIMIT) :
    x < 2 ^ 32 ∧ r.toNat = x := by
  have hr : r.toNat ≤ 4294967295 := by
    rcases Nat.lt_or_ge 4294967295 r.toNat with c | c
    · exact absurd (UInt64.lt_iff_toNat_lt.mpr (by simpa [COUNT_LIMIT] using c)) h
    · exact c
  have := sat_small x (by rw [← e]; exact hr)
  omega

theorem rank_range (rank : UInt32)
    (h : ¬ ((decide (rank < (1 : UInt32))) || (decide (rank > MAX_RANK))) = true) :
    1 ≤ rank.toNat ∧ rank.toNat ≤ 4 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
  have h1 := not_lt_toNat _ _ h.1
  have h2 := not_gt_toNat _ _ h.2
  simp [MAX_RANK] at h1 h2
  omega

/-- **`contiguous` establishes the invariant**: an accepted shape is a
contiguous view, valid over exactly its element count, with the requested
rank and extents. -/
theorem contiguous_wf (rank d0 d1 d2 d3 : UInt32) (fuel : Nat) (w : Strided)
    (h : contiguous rank d0 d1 d2 d3 fuel = some (.Ok w)) :
    Wf w (count w) ∧ (model w).IsContiguous ∧ w.rank = rank ∧ w.s0 = d0 ∧
      w.s1 = padExt rank 1 d1 ∧ w.s2 = padExt rank 2 d2 ∧ w.s3 = padExt rank 3 d3 := by
  simp only [contiguous, bind, Option.bind, pure] at h
  rw [show (if decide (rank > (1 : UInt32)) then d1 else (1 : UInt32)) = padExt rank 1 d1 from rfl,
    show (if decide (rank > (2 : UInt32)) then d2 else (1 : UInt32)) = padExt rank 2 d2 from rfl,
    show (if decide (rank > (3 : UInt32)) then d3 else (1 : UInt32)) = padExt rank 3 d3 from rfl] at h
  split at h
  · simp at h
  · rename_i hrank
    obtain ⟨hr1, hr4⟩ := rank_range rank hrank
    split at h
    · simp at h
    · rename_i hz
      obtain ⟨p0, p1, p2, p3⟩ := nonzero_of_test _ _ _ _ hz
      obtain ⟨r, hr, er⟩ := count4_spec d0 (padExt rank 1 d1) (padExt rank 2 d2) (padExt rank 3 d3) fuel
      rw [hr] at h
      simp only at h
      split at h
      · simp at h
      · rename_i hlim
        obtain ⟨hfit, -⟩ := count_of_limit r _ er (by simpa using hlim)
        obtain ⟨hwf, hc⟩ :=
          row_major_wf rank d0 (padExt rank 1 d1) (padExt rank 2 d2) (padExt rank 3 d3) hr1 hr4
            (fun c => padExt_of_le _ _ _ c) (fun c => padExt_of_le _ _ _ c) (fun c => padExt_of_le _ _ _ c)
            p0 p1 p2 p3 hfit
        rw [row_major_eq] at h
        simp only [Option.some.injEq, Result_Strided_Error.Ok.injEq] at h
        subst h
        exact ⟨hwf, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- What `checked` returns for an accepted view: the view with the axes
beyond its rank in normal form. -/
def normal (v : Strided) : Strided :=
  { rank := v.rank, s0 := v.s0
    s1 := if decide (v.rank > (1 : UInt32)) then v.s1 else 1
    s2 := if decide (v.rank > (2 : UInt32)) then v.s2 else 1
    s3 := if decide (v.rank > (3 : UInt32)) then v.s3 else 1
    t0 := v.t0
    t1 := if decide (v.rank > (1 : UInt32)) then v.t1 else 0
    t2 := if decide (v.rank > (2 : UInt32)) then v.t2 else 0
    t3 := if decide (v.rank > (3 : UInt32)) then v.t3 else 0
    offset := v.offset }

theorem normal_pads (v : Strided) :
    (v.rank.toNat ≤ 1 → (normal v).s1 = 1 ∧ (normal v).t1 = 0) ∧
    (v.rank.toNat ≤ 2 → (normal v).s2 = 1 ∧ (normal v).t2 = 0) ∧
    (v.rank.toNat ≤ 3 → (normal v).s3 = 1 ∧ (normal v).t3 = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have : ¬ v.rank > 1 := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; simp at this; omega
    simp [normal, this]
  · have : ¬ v.rank > 2 := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; simp at this; omega
    simp [normal, this]
  · have : ¬ v.rank > 3 := fun c => by have := UInt32.lt_iff_toNat_lt.mp c; simp at this; omega
    simp [normal, this]

/-- **`checked` establishes the invariant** over the buffer length it was
given: this is where a view written by hand, or a `Tensor2`'s layout
(`tensor.tensor_view`), enters the algebra. -/
theorem checked_wf (v : Strided) (len : UInt32) (fuel : Nat) (w : Strided)
    (h : checked v len fuel = some (.Ok w)) : w = normal v ∧ Wf w len.toNat := by
  simp only [checked, bind, Option.bind, pure] at h
  split at h
  · simp at h
  · rename_i hrank
    obtain ⟨hr1, hr4⟩ := rank_range v.rank hrank
    change (if ((normal v).s0 == (0 : UInt32) || (normal v).s1 == (0 : UInt32) || (normal v).s2 == (0 : UInt32) || (normal v).s3 == (0 : UInt32)) = true then _ else (match count4 (normal v).s0 (normal v).s1 (normal v).s2 (normal v).s3 fuel with
      | none => none
      | some r3 => if decide (r3 > COUNT_LIMIT) = true then _ else
        (match last4 (normal v) fuel with
          | none => none
          | some r5 => some (if decide (r5 ≥ len.toUInt64) = true then _ else Result_Strided_Error.Ok (normal v))))) = _ at h
    split at h
    · simp at h
    · rename_i hz
      obtain ⟨p0, p1, p2, p3⟩ := nonzero_of_test _ _ _ _ hz
      obtain ⟨r, hr, er⟩ := count4_spec (normal v).s0 (normal v).s1 (normal v).s2 (normal v).s3 fuel
      rw [hr] at h
      simp only at h
      split at h
      · simp at h
      · rename_i hlim
        obtain ⟨hfit, -⟩ := count_of_limit r _ er (by simpa using hlim)
        have hpos : (model (normal v)).Pos := ⟨p0, p1, p2, p3⟩
        obtain ⟨l, hl, el⟩ := last4_spec (normal v) fuel hpos
        rw [hl] at h
        simp only at h
        split at h
        · simp at h
        · rename_i hb
          simp only [Option.some.injEq, Result_Strided_Error.Ok.injEq] at h
          subst h
          have hlt : l.toNat < len.toNat := by
            have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp (by simpa using hb))
            simpa using this
          have hlen := len.toNat_lt
          have hs : sat (model (normal v)).last = (model (normal v)).last :=
            sat_small _ (by rw [← el]; omega)
          obtain ⟨n1, n2, n3⟩ := normal_pads v
          exact ⟨rfl,
            { rank_pos := hr1, rank_le := hr4, pad1 := n1, pad2 := n2, pad3 := n3
              valid := ⟨hpos, by rw [← hs, ← el]; exact hlt⟩, fits := hfit, len := hlen }⟩

/-! ## Movement operations keep the invariant and are the model's -/

/-- Four axes below four whose bit mask is full are a permutation. -/
theorem perm_of_mask (a b c d : UInt32) (ha : a.toNat < 4) (hb : b.toNat < 4) (hc : c.toNat < 4)
    (hd : d.toNat < 4)
    (hm : ((((1 : UInt32) <<< a) ||| ((1 : UInt32) <<< b)) ||| ((1 : UInt32) <<< c)) ||| ((1 : UInt32) <<< d) = 15) :
    View.IsPerm a.toNat b.toNat c.toNat d.toNat := by
  rcases lt4_cases a ha with rfl | rfl | rfl | rfl <;>
  rcases lt4_cases b hb with rfl | rfl | rfl | rfl <;>
  rcases lt4_cases c hc with rfl | rfl | rfl | rfl <;>
  rcases lt4_cases d hd with rfl | rfl | rfl | rfl <;>
  first
    | exact absurd hm (by decide)
    | (unfold View.IsPerm; decide)

/-- **`permute` is the model's permutation and keeps the invariant.** An
accepted call permuted the four axes by a permutation (the caller's axes
below the rank, the identity beyond), the result is the model's `permute`
of the source, so `Oak.Views.View.permute_index` says what it addresses,
and it is valid over the same buffer. -/
theorem permute_wf (v : Strided) (n : Nat) (p0 p1 p2 p3 : UInt32) (fuel : Nat) (w : Strided)
    (hw : Wf v n) (h : permute v p0 p1 p2 p3 fuel = some (.Ok w)) :
    View.IsPerm p0.toNat (padAxis v.rank 1 p1).toNat (padAxis v.rank 2 p2).toNat (padAxis v.rank 3 p3).toNat ∧
      model w = (model v).permute p0.toNat (padAxis v.rank 1 p1).toNat (padAxis v.rank 2 p2).toNat
        (padAxis v.rank 3 p3).toNat ∧
      Wf w n ∧ w.rank = v.rank := by
  simp only [permute, bind, Option.bind, pure, pick_spec] at h
  rw [show (if decide (v.rank > (1 : UInt32)) then p1 else (1 : UInt32)) = padAxis v.rank 1 p1 from rfl,
    show (if decide (v.rank > (2 : UInt32)) then p2 else (2 : UInt32)) = padAxis v.rank 2 p2 from rfl,
    show (if decide (v.rank > (3 : UInt32)) then p3 else (3 : UInt32)) = padAxis v.rank 3 p3 from rfl] at h
  generalize hq1 : padAxis v.rank 1 p1 = q1 at h ⊢
  generalize hq2 : padAxis v.rank 2 p2 = q2 at h ⊢
  generalize hq3 : padAxis v.rank 3 p3 = q3 at h ⊢
  split at h
  · simp at h
  · rename_i hlt
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlt
    obtain ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩ := hlt
    have b0 : p0.toNat < 4 := by have := not_ge_toNat _ _ l0; simpa [MAX_RANK] using this
    have b1 : q1.toNat < 4 := by have := not_ge_toNat _ _ l1; simpa [MAX_RANK] using this
    have b2 : q2.toNat < 4 := by have := not_ge_toNat _ _ l2; simpa [MAX_RANK] using this
    have b3 : q3.toNat < 4 := by have := not_ge_toNat _ _ l3; simpa [MAX_RANK] using this
    split at h
    · simp at h
    · rename_i hmask
      have hperm := perm_of_mask p0 q1 q2 q3 b0 b1 b2 b3 (by simpa using hmask)
      simp only [Option.some.injEq, Result_Strided_Error.Ok.injEq] at h
      subst h
      have hmodel : model
          { rank := v.rank, s0 := View.sel p0.toNat v.s0 v.s1 v.s2 v.s3, s1 := View.sel q1.toNat v.s0 v.s1 v.s2 v.s3,
            s2 := View.sel q2.toNat v.s0 v.s1 v.s2 v.s3, s3 := View.sel q3.toNat v.s0 v.s1 v.s2 v.s3,
            t0 := View.sel p0.toNat v.t0 v.t1 v.t2 v.t3, t1 := View.sel q1.toNat v.t0 v.t1 v.t2 v.t3,
            t2 := View.sel q2.toNat v.t0 v.t1 v.t2 v.t3, t3 := View.sel q3.toNat v.t0 v.t1 v.t2 v.t3,
            offset := v.offset } =
          (model v).permute p0.toNat q1.toNat q2.toNat q3.toNat := by
        simp [model, Oak.Views.View.permute, sel_toNat]
      refine ⟨hperm, hmodel, ?_, rfl⟩
      have hval := View.permute_valid (model v) n _ _ _ _ hperm hw.valid
      have hnum := View.permute_numel (model v) _ _ _ _ hperm
      rw [← hmodel] at hval hnum
      refine
        { rank_pos := hw.rank_pos, rank_le := hw.rank_le, pad1 := ?_, pad2 := ?_, pad3 := ?_,
          valid := hval, fits := ?_, len := hw.len }
      · intro hr
        have e1 : q1 = 1 := by rw [← hq1]; exact padAxis_of_le _ _ _ hr
        subst e1
        exact hw.pad1 hr
      · intro hr
        have e2 : q2 = 2 := by rw [← hq2]; exact padAxis_of_le _ _ _ hr
        subst e2
        exact hw.pad2 hr
      · intro hr
        have e3 : q3 = 3 := by rw [← hq3]; exact padAxis_of_le _ _ _ hr
        subst e3
        exact hw.pad3 hr
      · have := hw.fits
        simp only [count] at this ⊢
        simp only [model] at hnum
        omega

/-- The outcome of `expand`'s admission test: every axis keeps its extent
or grows from one. -/
theorem grow_of_test (a b c d a' b' c' d' : UInt32)
    (h : ¬ (((((a' != a) && (a != (1 : UInt32))) || ((b' != b) && (b != (1 : UInt32)))) ||
      ((c' != c) && (c != (1 : UInt32)))) || ((d' != d) && (d != (1 : UInt32)))) = true) :
    (a' ≠ a → a = 1) ∧ (b' ≠ b → b = 1) ∧ (c' ≠ c → c = 1) ∧ (d' ≠ d → d = 1) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or, not_and, Decidable.not_not] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **`expand` is the model's broadcast and keeps the invariant.** The axes
that changed extent had extent one and now have stride zero, so by
`Oak.Views.View.expand_index` every position along them reads the one
source element, and no new position is addressed. -/
theorem expand_wf (v : Strided) (n : Nat) (d0 d1 d2 d3 : UInt32) (fuel : Nat) (w : Strided)
    (hw : Wf v n) (h : expand v d0 d1 d2 d3 fuel = some (.Ok w)) :
    model w = (model v).expand (decide (d0 ≠ v.s0)) (decide (padExt v.rank 1 d1 ≠ v.s1))
        (decide (padExt v.rank 2 d2 ≠ v.s2)) (decide (padExt v.rank 3 d3 ≠ v.s3))
        d0.toNat (padExt v.rank 1 d1).toNat (padExt v.rank 2 d2).toNat (padExt v.rank 3 d3).toNat ∧
      Wf w n ∧ w.rank = v.rank := by
  simp only [expand, bind, Option.bind, pure] at h
  rw [show (if decide (v.rank > (1 : UInt32)) then d1 else (1 : UInt32)) = padExt v.rank 1 d1 from rfl,
    show (if decide (v.rank > (2 : UInt32)) then d2 else (1 : UInt32)) = padExt v.rank 2 d2 from rfl,
    show (if decide (v.rank > (3 : UInt32)) then d3 else (1 : UInt32)) = padExt v.rank 3 d3 from rfl] at h
  generalize he1 : padExt v.rank 1 d1 = e1 at h ⊢
  generalize he2 : padExt v.rank 2 d2 = e2 at h ⊢
  generalize he3 : padExt v.rank 3 d3 = e3 at h ⊢
  split at h
  · simp at h
  · rename_i hz
    obtain ⟨p0, p1, p2, p3⟩ := nonzero_of_test _ _ _ _ hz
    split at h
    · simp at h
    · rename_i hg
      obtain ⟨g0, g1, g2, g3⟩ := grow_of_test _ _ _ _ _ _ _ _ hg
      obtain ⟨r, hr, er⟩ := count4_spec d0 e1 e2 e3 fuel
      rw [hr] at h
      simp only at h
      split at h
      · simp at h
      · rename_i hlim
        obtain ⟨hfit, -⟩ := count_of_limit r _ er (by simpa using hlim)
        simp only [Option.some.injEq, Result_Strided_Error.Ok.injEq] at h
        subst h
        have hmodel : model
            { rank := v.rank, s0 := d0, s1 := e1, s2 := e2, s3 := e3,
              t0 := (if (d0 == v.s0) then v.t0 else (0 : UInt32)), t1 := (if (e1 == v.s1) then v.t1 else (0 : UInt32)),
              t2 := (if (e2 == v.s2) then v.t2 else (0 : UInt32)), t3 := (if (e3 == v.s3) then v.t3 else (0 : UInt32)),
              offset := v.offset } =
            (model v).expand (decide (d0 ≠ v.s0)) (decide (e1 ≠ v.s1)) (decide (e2 ≠ v.s2)) (decide (e3 ≠ v.s3))
              d0.toNat e1.toNat e2.toNat e3.toNat := by
          by_cases c0 : d0 = v.s0 <;> by_cases c1 : e1 = v.s1 <;> by_cases c2 : e2 = v.s2 <;>
            by_cases c3 : e3 = v.s3 <;> simp [model, Oak.Views.View.expand, c0, c1, c2, c3]
        refine ⟨hmodel, ?_, rfl⟩
        have hlast := View.expand_last (model v) (decide (d0 ≠ v.s0)) (decide (e1 ≠ v.s1)) (decide (e2 ≠ v.s2))
          (decide (e3 ≠ v.s3)) d0.toNat e1.toNat e2.toNat e3.toNat
          (fun c => eq_one_toNat _ (g0 (by simpa using c))) (fun c => eq_one_toNat _ (g1 (by simpa using c)))
          (fun c => eq_one_toNat _ (g2 (by simpa using c))) (fun c => eq_one_toNat _ (g3 (by simpa using c)))
        rw [← hmodel] at hlast
        refine
          { rank_pos := hw.rank_pos, rank_le := hw.rank_le, pad1 := ?_, pad2 := ?_, pad3 := ?_,
            valid := ⟨⟨p0, p1, p2, p3⟩, by rw [hlast]; exact hw.valid.2⟩, fits := hfit, len := hw.len }
        · intro hr
          have e : e1 = 1 := by rw [← he1]; exact padExt_of_le _ _ _ hr
          obtain ⟨a, b⟩ := hw.pad1 hr
          simp [e, a, b]
        · intro hr
          have e : e2 = 1 := by rw [← he2]; exact padExt_of_le _ _ _ hr
          obtain ⟨a, b⟩ := hw.pad2 hr
          simp [e, a, b]
        · intro hr
          have e : e3 = 1 := by rw [← he3]; exact padExt_of_le _ _ _ hr
          obtain ⟨a, b⟩ := hw.pad3 hr
          simp [e, a, b]

/-- **`shrink` is the model's shrink and keeps the invariant.** The axis is
below the rank, the window is non-empty and within the extent, the offset
advances without wrapping, and by `Oak.Views.View.shrink_index` the result
addresses the source at the shifted index: a sub-block of the same
storage. -/
theorem shrink_wf (v : Strided) (n : Nat) (axis lo hi : UInt32) (fuel : Nat) (w : Strided)
    (hw : Wf v n) (h : shrink v axis lo hi fuel = some (.Ok w)) :
    axis.toNat < v.rank.toNat ∧ lo.toNat < hi.toNat ∧
      hi.toNat ≤ View.sel axis.toNat v.s0.toNat v.s1.toNat v.s2.toNat v.s3.toNat ∧
      model w = (model v).shrink axis.toNat lo.toNat hi.toNat ∧ Wf w n ∧ w.rank = v.rank := by
  simp only [shrink, bind, Option.bind, pure, pick_spec] at h
  split at h
  · simp at h
  · rename_i hax
    have hax' : axis.toNat < v.rank.toNat := not_ge_toNat _ _ (by simpa using hax)
    split at h
    · simp at h
    · rename_i hr
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
      have hlo : lo.toNat < hi.toNat := not_ge_toNat _ _ hr.1
      have hhi : hi.toNat ≤ View.sel axis.toNat v.s0.toNat v.s1.toNat v.s2.toNat v.s3.toNat := by
        have := not_gt_toNat _ _ hr.2
        rwa [sel_toNat] at this
      simp only [Option.some.injEq, Result_Strided_Error.Ok.injEq] at h
      subst h
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat := sub_toNat _ _ (Nat.le_of_lt hlo)
      obtain ⟨⟨q0, q1, q2, q3⟩, hlast⟩ := hw.valid
      have hn := hw.len
      have hf := hw.fits
      have r4 := hw.rank_le
      simp only [View.last, model] at hlast q0 q1 q2 q3
      simp only [count] at hf
      have key : ∀ s t : Nat, hi.toNat ≤ s → lo.toNat * t ≤ (s - 1) * t :=
        fun s t hs => Nat.mul_le_mul_right t (by omega)
      rcases lt4_cases axis (by omega) with rfl | rfl | rfl | rfl
      · have hhi0 : hi.toNat ≤ v.s0.toNat := by simpa [View.sel] using hhi
        have k := key _ v.t0.toNat hhi0
        have hoff : (v.offset + lo * v.t0).toNat = v.offset.toNat + lo.toNat * v.t0.toNat := by
          rw [add_toNat, mul_toNat] <;> (try rw [mul_toNat]) <;> omega
        have hmodel : model
            { rank := v.rank, s0 := hi - lo, s1 := v.s1, s2 := v.s2, s3 := v.s3, t0 := v.t0, t1 := v.t1,
              t2 := v.t2, t3 := v.t3, offset := v.offset + lo * v.t0 } =
            (model v).shrink (0 : UInt32).toNat lo.toNat hi.toNat := by
          simp [model, Oak.Views.View.shrink, View.sel, hsub, hoff]
        have hval := View.shrink_valid (model v) n 0 lo.toNat hi.toNat (by omega) hlo
          (by simpa [View.sel, model] using hhi0) hw.valid
        have hc : (hi.toNat - lo.toNat) * v.s1.toNat * v.s2.toNat * v.s3.toNat ≤
            v.s0.toNat * v.s1.toNat * v.s2.toNat * v.s3.toNat :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        refine ⟨hax', hlo, hhi, by simpa [View.sel] using hmodel, ?_, rfl⟩
        simp only [View.sel] at hmodel ⊢
        exact
          { rank_pos := hw.rank_pos, rank_le := hw.rank_le, pad1 := hw.pad1, pad2 := hw.pad2, pad3 := hw.pad3,
            valid := by simpa [hmodel] using hval, fits := by show (hi - lo).toNat * v.s1.toNat * v.s2.toNat * v.s3.toNat < 2 ^ 32; rw [hsub]; omega, len := hn }
      · have hhi0 : hi.toNat ≤ v.s1.toNat := by simpa [View.sel] using hhi
        have k := key _ v.t1.toNat hhi0
        have hoff : (v.offset + lo * v.t1).toNat = v.offset.toNat + lo.toNat * v.t1.toNat := by
          rw [add_toNat, mul_toNat] <;> (try rw [mul_toNat]) <;> omega
        have hmodel : model
            { rank := v.rank, s0 := v.s0, s1 := hi - lo, s2 := v.s2, s3 := v.s3, t0 := v.t0, t1 := v.t1,
              t2 := v.t2, t3 := v.t3, offset := v.offset + lo * v.t1 } =
            (model v).shrink (1 : UInt32).toNat lo.toNat hi.toNat := by
          simp [model, Oak.Views.View.shrink, View.sel, hsub, hoff]
        have hval := View.shrink_valid (model v) n 1 lo.toNat hi.toNat (by omega) hlo
          (by simpa [View.sel, model] using hhi0) hw.valid
        have hc : v.s0.toNat * (hi.toNat - lo.toNat) * v.s2.toNat * v.s3.toNat ≤
            v.s0.toNat * v.s1.toNat * v.s2.toNat * v.s3.toNat :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
        have hr1 : ¬ v.rank.toNat ≤ 1 := by have : (1 : UInt32).toNat = 1 := rfl; omega
        refine ⟨hax', hlo, hhi, by simpa [View.sel] using hmodel, ?_, rfl⟩
        simp only [View.sel] at hmodel ⊢
        exact
          { rank_pos := hw.rank_pos, rank_le := hw.rank_le, pad1 := fun c => absurd c hr1, pad2 := hw.pad2,
            pad3 := hw.pad3, valid := by simpa [hmodel] using hval, fits := by show v.s0.toNat * (hi - lo).toNat * v.s2.toNat * v.s3.toNat < 2 ^ 32; rw [hsub]; omega,
            len := hn }
      · have hhi0 : hi.toNat ≤ v.s2.toNat := by simpa [View.sel] using hhi
        have k := key _ v.t2.toNat hhi0
        have hoff : (v.offset + lo * v.t2).toNat = v.offset.toNat + lo.toNat * v.t2.toNat := by
          rw [add_toNat, mul_toNat] <;> (try rw [mul_toNat]) <;> omega
        have hmodel : model
            { rank := v.rank, s0 := v.s0, s1 := v.s1, s2 := hi - lo, s3 := v.s3, t0 := v.t0, t1 := v.t1,
              t2 := v.t2, t3 := v.t3, offset := v.offset + lo * v.t2 } =
            (model v).shrink (2 : UInt32).toNat lo.toNat hi.toNat := by
          simp [model, Oak.Views.View.shrink, View.sel, hsub, hoff]
        have hval := View.shrink_valid (model v) n 2 lo.toNat hi.toNat (by omega) hlo
          (by simpa [View.sel, model] using hhi0) hw.valid
        have hc : v.s0.toNat * v.s1.toNat * (hi.toNat - lo.toNat) * v.s3.toNat ≤
            v.s0.toNat * v.s1.toNat * v.s2.toNat * v.s3.toNat :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have hr2 : ¬ v.rank.toNat ≤ 2 := by have : (2 : UInt32).toNat = 2 := rfl; omega
        refine ⟨hax', hlo, hhi, by simpa [View.sel] using hmodel, ?_, rfl⟩
        simp only [View.sel] at hmodel ⊢
        exact
          { rank_pos := hw.rank_pos, rank_le := hw.rank_le, pad1 := fun c => absurd (show v.rank.toNat ≤ 2 from Nat.le_trans c (by decide)) hr2,
            pad2 := fun c => absurd c hr2, pad3 := hw.pad3, valid := by simpa [hmodel] using hval,
            fits := by show v.s0.toNat * v.s1.toNat * (hi - lo).toNat * v.s3.toNat < 2 ^ 32; rw [hsub]; omega, len := hn }
      · have hhi0 : hi.toNat ≤ v.s3.toNat := by simpa [View.sel] using hhi
        have k := key _ v.t3.toNat hhi0
        have hoff : (v.offset + lo * v.t3).toNat = v.offset.toNat + lo.toNat * v.t3.toNat := by
          rw [add_toNat, mul_toNat] <;> (try rw [mul_toNat]) <;> omega
        have hmodel : model
            { rank := v.rank, s0 := v.s0, s1 := v.s1, s2 := v.s2, s3 := hi - lo, t0 := v.t0, t1 := v.t1,
              t2 := v.t2, t3 := v.t3, offset := v.offset + lo * v.t3 } =
            (model v).shrink (3 : UInt32).toNat lo.toNat hi.toNat := by
          simp [model, Oak.Views.View.shrink, View.sel, hsub, hoff]
        have hval := View.shrink_valid (model v) n 3 lo.toNat hi.toNat (by omega) hlo
          (by simpa [View.sel, model] using hhi0) hw.valid
        have hc : v.s0.toNat * v.s1.toNat * v.s2.toNat * (hi.toNat - lo.toNat) ≤
            v.s0.toNat * v.s1.toNat * v.s2.toNat * v.s3.toNat :=
          Nat.mul_le_mul_left _ (by omega)
        have hr3 : ¬ v.rank.toNat ≤ 3 := by have : (3 : UInt32).toNat = 3 := rfl; omega
        refine ⟨hax', hlo, hhi, by simpa [View.sel] using hmodel, ?_, rfl⟩
        simp only [View.sel] at hmodel ⊢
        exact
          { rank_pos := hw.rank_pos, rank_le := hw.rank_le, pad1 := fun c => absurd (show v.rank.toNat ≤ 3 from Nat.le_trans c (by decide)) hr3,
            pad2 := fun c => absurd (show v.rank.toNat ≤ 3 from Nat.le_trans c (by decide)) hr3, pad3 := fun c => absurd c hr3,
            valid := by simpa [hmodel] using hval, fits := by show v.s0.toNat * v.s1.toNat * v.s2.toNat * (hi - lo).toNat < 2 ^ 32; rw [hsub]; omega, len := hn }

theorem prod_le (a b c d a' b' c' d' : Nat) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) :
    a' * b' * c' * d' ≤ a * b * c * d :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd

/-- **`reduce_shape` gives a contiguous view** of the source's shape with
extent one at the reduced axis, valid over exactly its own element count:
the shape of the output buffer of a reduction. -/
theorem reduce_shape_wf (v : Strided) (n : Nat) (axis : UInt32) (fuel : Nat) (w : Strided)
    (hw : Wf v n) (h : reduce_shape v axis fuel = some (.Ok w)) :
    axis.toNat < v.rank.toNat ∧ Wf w (count w) ∧ (model w).IsContiguous ∧
      w = rowMajor v.rank (if axis == (0 : UInt32) then 1 else v.s0) (if axis == (1 : UInt32) then 1 else v.s1)
        (if axis == (2 : UInt32) then 1 else v.s2) (if axis == (3 : UInt32) then 1 else v.s3) := by
  simp only [reduce_shape, bind, Option.bind, pure, row_major_eq] at h
  split at h
  · simp at h
  · rename_i hax
    have hax' : axis.toNat < v.rank.toNat := not_ge_toNat _ _ (by simpa using hax)
    simp only [Option.some.injEq, Result_Strided_Error.Ok.injEq] at h
    subst h
    obtain ⟨p0, p1, p2, p3⟩ := hw.valid.1
    simp only [model] at p0 p1 p2 p3
    have one : (1 : UInt32).toNat = 1 := rfl
    have hf := hw.fits
    simp only [count] at hf
    have hwf := row_major_wf v.rank (if axis == (0 : UInt32) then 1 else v.s0)
      (if axis == (1 : UInt32) then 1 else v.s1) (if axis == (2 : UInt32) then 1 else v.s2)
      (if axis == (3 : UInt32) then 1 else v.s3) hw.rank_pos hw.rank_le
      (fun c => by rw [(hw.pad1 c).1]; split <;> rfl) (fun c => by rw [(hw.pad2 c).1]; split <;> rfl)
      (fun c => by rw [(hw.pad3 c).1]; split <;> rfl)
      (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega)
      (Nat.lt_of_le_of_lt (prod_le _ _ _ _ _ _ _ _ (by split <;> omega) (by split <;> omega)
        (by split <;> omega) (by split <;> omega)) hf)
    exact ⟨hax', hwf.1, hwf.2, rfl⟩

/-- **`contiguous_like` gives the row-major view of the same shape**, valid
over exactly the source's element count. -/
theorem contiguous_like_wf (v : Strided) (n : Nat) (fuel : Nat) (hw : Wf v n) :
    contiguous_like v fuel = some (rowMajor v.rank v.s0 v.s1 v.s2 v.s3) ∧
      Wf (rowMajor v.rank v.s0 v.s1 v.s2 v.s3) (count v) ∧
      (model (rowMajor v.rank v.s0 v.s1 v.s2 v.s3)).IsContiguous := by
  obtain ⟨p0, p1, p2, p3⟩ := hw.valid.1
  have hwf := row_major_wf v.rank v.s0 v.s1 v.s2 v.s3 hw.rank_pos hw.rank_le
    (fun c => (hw.pad1 c).1) (fun c => (hw.pad2 c).1) (fun c => (hw.pad3 c).1) p0 p1 p2 p3 hw.fits
  exact ⟨rfl, hwf.1, hwf.2⟩

/-- What `settle` returns when it accepts the regrouped strides. -/
abbrev settled (v : Strided) (rank e0 e1 e2 e3 : UInt32) (x : Strided) : Strided :=
  { rank := rank, s0 := e0, s1 := e1, s2 := e2, s3 := e3, t0 := x.t0
    t1 := if decide (rank > (1 : UInt32)) then x.t1 else 0
    t2 := if decide (rank > (2 : UInt32)) then x.t2 else 0
    t3 := if decide (rank > (3 : UInt32)) then x.t3 else 0
    offset := v.offset }

/-- `settle` admits a regrouping only with the source's last position, so
whatever the walk produced, an accepted result satisfies the invariant. -/
theorem settle_wf (v : Strided) (n : Nat) (rank e0 e1 e2 e3 : UInt32) (made : Result_Strided_Error)
    (fuel : Nat) (w : Strided) (hw : Wf v n) (hr1 : 1 ≤ rank.toNat) (hr4 : rank.toNat ≤ 4)
    (q1 : rank.toNat ≤ 1 → e1 = 1) (q2 : rank.toNat ≤ 2 → e2 = 1) (q3 : rank.toNat ≤ 3 → e3 = 1)
    (p0 : 0 < e0.toNat) (p1 : 0 < e1.toNat) (p2 : 0 < e2.toNat) (p3 : 0 < e3.toNat)
    (hc : e0.toNat * e1.toNat * e2.toNat * e3.toNat = count v)
    (h : settle v rank e0 e1 e2 e3 made fuel = some (.Ok w)) :
    Wf w n ∧ w.rank = rank ∧ w.s0 = e0 ∧ w.s1 = e1 ∧ w.s2 = e2 ∧ w.s3 = e3 ∧ w.offset = v.offset ∧
      (model w).last = (model v).last := by
  cases made with
  | Err reason => simp [settle] at h
  | Ok x =>
    have hpos : (model (settled v rank e0 e1 e2 e3 x)).Pos := ⟨p0, p1, p2, p3⟩
    obtain ⟨l1, hl1, el1⟩ := last4_spec (settled v rank e0 e1 e2 e3 x) fuel hpos
    obtain ⟨l2, hl2, el2⟩ := last4_spec v fuel hw.valid.1
    simp only [settle, bind, Option.bind, pure, hl1, hl2] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq, Result_Strided_Error.Ok.injEq] at h
      subst h
      have hl : l1 = l2 := by simpa using heq
      have hn := hw.len
      have hv := hw.valid.2
      have s2 : sat (model v).last = (model v).last := sat_of_le _ (by omega)
      have s1 : sat (model (settled v rank e0 e1 e2 e3 x)).last = (model (settled v rank e0 e1 e2 e3 x)).last :=
        sat_small _ (by rw [← el1, hl, el2, s2]; omega)
      have hlast : (model (settled v rank e0 e1 e2 e3 x)).last = (model v).last := by
        rw [← s1, ← el1, hl, el2, s2]
      have hfit : count (settled v rank e0 e1 e2 e3 x) < 2 ^ 32 := by
        show e0.toNat * e1.toNat * e2.toNat * e3.toNat < 2 ^ 32
        rw [hc]
        exact hw.fits
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, hlast⟩
      refine
        { rank_pos := hr1, rank_le := hr4, pad1 := ?_, pad2 := ?_, pad3 := ?_,
          valid := ⟨hpos, by rw [hlast]; exact hv⟩, fits := hfit, len := hn }
      · intro c
        have c' : rank.toNat ≤ 1 := c
        have : ¬ rank > 1 := fun g => by have := UInt32.lt_iff_toNat_lt.mp g; simp at this; omega
        exact ⟨q1 c', by simp [this]⟩
      · intro c
        have c' : rank.toNat ≤ 2 := c
        have : ¬ rank > 2 := fun g => by have := UInt32.lt_iff_toNat_lt.mp g; simp at this; omega
        exact ⟨q2 c', by simp [this]⟩
      · intro c
        have c' : rank.toNat ≤ 3 := c
        have : ¬ rank > 3 := fun g => by have := UInt32.lt_iff_toNat_lt.mp g; simp at this; omega
        exact ⟨q3 c', by simp [this]⟩
    · simp at h

/-- **`reshape` keeps the invariant.** Whatever the regrouping walk did, an
accepted reshape has the requested rank and extents, the source's element
count, offset and last position, and is valid over the same buffer: every
index within the new shape addresses inside the buffer. (That it addresses
the same elements in the same order is proved only for the pairwise steps
of the model, `Oak.Views.View.reshape_merge_correct` and
`reshape_split_correct`, and tested for the walk.) -/
theorem reshape_wf (v : Strided) (n : Nat) (rank d0 d1 d2 d3 : UInt32) (fuel : Nat) (w : Strided)
    (hw : Wf v n) (h : reshape v rank d0 d1 d2 d3 fuel = some (.Ok w)) :
    Wf w n ∧ w.rank = rank ∧ w.s0 = d0 ∧ w.s1 = padExt rank 1 d1 ∧ w.s2 = padExt rank 2 d2 ∧
      w.s3 = padExt rank 3 d3 ∧ w.offset = v.offset ∧ (model w).last = (model v).last ∧
      count w = count v := by
  simp only [reshape, bind, Option.bind, pure] at h
  rw [show (if decide (rank > (1 : UInt32)) then d1 else (1 : UInt32)) = padExt rank 1 d1 from rfl,
    show (if decide (rank > (2 : UInt32)) then d2 else (1 : UInt32)) = padExt rank 2 d2 from rfl,
    show (if decide (rank > (3 : UInt32)) then d3 else (1 : UInt32)) = padExt rank 3 d3 from rfl] at h
  split at h
  · simp at h
  · rename_i hrank
    obtain ⟨hr1, hr4⟩ := rank_range rank hrank
    split at h
    · simp at h
    · rename_i hz
      obtain ⟨p0, p1, p2, p3⟩ := nonzero_of_test _ _ _ _ hz
      obtain ⟨r, hr, er⟩ := count4_spec d0 (padExt rank 1 d1) (padExt rank 2 d2) (padExt rank 3 d3) fuel
      obtain ⟨c, hcn, ec⟩ := numel_spec v n fuel hw
      rw [hr, hcn] at h
      simp only at h
      split at h
      · simp at h
      · rename_i hne
        have hrc : r = c.toUInt64 := by simpa using hne
        have hf := hw.fits
        have hcount : d0.toNat * (padExt rank 1 d1).toNat * (padExt rank 2 d2).toNat * (padExt rank 3 d3).toNat =
            count v := by
          have e1 : r.toNat = count v := by rw [hrc, UInt32.toNat_toUInt64, ec]
          have := sat_small (d0.toNat * (padExt rank 1 d1).toNat * (padExt rank 2 d2).toNat *
            (padExt rank 3 d3).toNat) (by rw [← er, e1]; omega)
          omega
        split at h
        · simp at h
        · rename_i made hmade
          obtain ⟨a, b0, b1, b2, b3, b4, b5, b6⟩ := settle_wf v n rank d0 (padExt rank 1 d1) (padExt rank 2 d2)
            (padExt rank 3 d3) made fuel w hw hr1 hr4 (fun c => padExt_of_le _ _ _ c)
            (fun c => padExt_of_le _ _ _ c) (fun c => padExt_of_le _ _ _ c) p0 p1 p2 p3 hcount h
          refine ⟨a, b0, b1, b2, b3, b4, b5, b6, ?_⟩
          simp only [count, b1, b2, b3, b4]
          exact hcount

/-! ## Contiguity -/

/-- `is_contiguous` computes the model's predicate. -/
theorem is_contiguous_model (v : Strided) (n : Nat) (fuel : Nat) (hw : Wf v n) :
    is_contiguous v fuel = some true ↔ (model v).IsContiguous := by
  obtain ⟨p0, p1, p2, p3⟩ := hw.valid.1
  simp only [model] at p0 p1 p2 p3
  have hf := hw.fits
  simp only [count] at hf
  rcases tail_le v.s0.toNat v.s1.toNat v.s2.toNat v.s3.toNat p0 p1 p2 with hb | hb
  case inr => omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have m23 : (v.s2 * v.s3).toNat = v.s2.toNat * v.s3.toNat := mul_toNat _ _ (by omega)
  have m12 : (v.s1 * v.s2).toNat = v.s1.toNat * v.s2.toNat := mul_toNat _ _ (by
    have : v.s1.toNat * v.s2.toNat ≤ v.s1.toNat * v.s2.toNat * v.s3.toNat := Nat.le_mul_of_pos_right _ p3
    omega)
  have m123 : (v.s1 * v.s2 * v.s3).toNat = v.s1.toNat * v.s2.toNat * v.s3.toNat := by
    rw [mul_toNat _ _ (by rw [m12]; omega), m12]
  have lit : ∀ (a c : UInt32), a = c ↔ a.toNat = c.toNat :=
    fun a c => ⟨fun e => by rw [e], fun e => UInt32.toNat_inj.mp e⟩
  have a0 : v.offset = 0 ↔ v.offset.toNat = 0 := lit _ _
  have a1 : ∀ a : UInt32, a = 1 ↔ a.toNat = 1 := fun a => lit _ _
  have c0 : v.t0 = v.s1 * v.s2 * v.s3 ↔ v.t0.toNat = v.s1.toNat * v.s2.toNat * v.s3.toNat := by
    rw [lit, m123]
  have c1 : v.t1 = v.s2 * v.s3 ↔ v.t1.toNat = v.s2.toNat * v.s3.toNat := by rw [lit, m23]
  have c2 : v.t2 = v.s3 ↔ v.t2.toNat = v.s3.toNat := lit _ _
  simp only [is_contiguous, pure, Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    View.IsContiguous, model, a0, a1, c0, c1, c2, and_assoc]

/-- **`is_contiguous` is exactly "addresses row-major".** For a view
satisfying the invariant, `is_contiguous` returns true if and only if every
index within the shape addresses the row-major position of that index:
the predicate neither admits a view that would need a copy nor refuses one
that would not. -/
theorem is_contiguous_iff (v : Strided) (n : Nat) (fuel : Nat) (hw : Wf v n) :
    is_contiguous v fuel = some true ↔
      ∀ i : Index, (model v).InBounds i →
        (model v).index i = View.ravel v.s1.toNat v.s2.toNat v.s3.toNat i :=
  (is_contiguous_model v n fuel hw).trans (View.contiguous_iff_ravel (model v) hw.valid.1)

/-! ## Evaluated instances of the regrouping walk

The general walk of `reshape` is not proved to address the same elements;
these are the kernel's evaluation of the extracted function on the shapes
the pairwise model theorems are about, each compared element by element
with the source over every index. -/

/-- The elements a view addresses, in row-major order of its shape. -/
def elements (v : Strided) : List Nat :=
  (View.allIndices v.s0.toNat v.s1.toNat v.s2.toNat v.s3.toNat).map (model v).index

/-- `reshape` of the result of `make`, as an option. -/
def reshaped (make : Option Result_Strided_Error) (rank d0 d1 d2 d3 : UInt32) : Option Strided :=
  match make with
  | some (.Ok v) =>
    match reshape v rank d0 d1 d2 d3 64 with
    | some (.Ok w) => some w
    | _ => none
  | _ => none

/-- Merge: a contiguous (4, 2, 3) becomes (4, 6) and addresses 0 .. 23. -/
example : (reshaped (contiguous 3 4 2 3 1 8) 2 4 6 1 1).map elements = some (List.range 24) := by decide

/-- Split: a contiguous (2, 6) becomes (2, 2, 3) and addresses 0 .. 11. -/
example : (reshaped (contiguous 2 2 6 1 1 8) 3 2 2 3 1).map elements = some (List.range 12) := by decide

/-- Unit axes: (2, 3) becomes (1, 2, 1, 3) and addresses 0 .. 5. -/
example : (reshaped (contiguous 2 2 3 1 1 8) 4 1 2 1 3).map elements = some (List.range 6) := by decide

end Oak.Stdlib.Strided
