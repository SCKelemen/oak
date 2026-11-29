import Oak.Reduce
import Oak.FloatOps
import Oak.Stdlib.CanonExtracted
import Oak.Stdlib.CanonBitsExtracted

/-!
# Oak.Stdlib.CanonLaws — the canonical order's rules, over the extraction

`stdlib/canon.oak` is the policy of the canonical order: how many lanes a
reduction gets, when a matmul runs tiled, how many ways its inner axis is
split. `Oak.Stdlib.CanonExtracted` is that file as the compiler extracts
it; the two measured constants `TILE_GROUPS` and `SPLIT_THREADS` are opaque
there, so every theorem below holds for every value a load may admit
(`Oak.Measured.load_in_range`).

Provenance. The theorems of the first section are `spec/lean/Ml/Canonical.lean`
of the ml tensor compiler (github.com/SCKelemen/ml, RFC 0006 item 3),
re-proved against this repository's extraction, in which the products
saturate instead of wrapping: `lanes_rule_total`, `lanes_rule_cases`,
`reduce_lanes_cases`, `matvec_lanes_cases`, `reduce_lanes_pow2`,
`matmul_splits_cases`, `matmul_tiled_total`, `matmul_tiled_split_total`,
`matmul_lanes_total`, `matmul_lanes_tiled`, `matmul_lanes_cases`,
`matmul_split_lanes_cases`, `lane_of_lt`; and `plus_is_add32` is
`Ml/CanonicalBits.lean`. New with the lift:

* `lanes_rule_admissible` and its corollaries: every lane count a rule
  returns passes the assertion `reduce.lanes` makes of its count, so
  `canonical_sum` at a rule's count never traps on the count;
* `matmul_splits_divides`, `matmul_splits_chunk`: the split count divides
  the inner axis, and a real split leaves chunks of at least 32 elements;
* `sum_grouping_immaterial`: the algebraic contract, next to the rules.

## The algebraic contract (after Futhark)

Futhark's `reduce` requires an associative operator with a neutral element
and `reduce_comm` additionally a commutative one, and in exchange the
compiler may evaluate in any order (Futhark language reference, "Array
operations": `reduce`, `reduce_comm`; Henriksen et al., "Futhark: purely
functional GPU-programming with nested parallelism and in-place array
updates", PLDI 2017, section 2). Oak states the same three properties as
`laws { associative, commutative, identity(z) }` on the operator
(`docs/spec/10-syntax.md` section 14a), with the difference that the
grouping a call names is always the grouping computed: the laws are the
permission a block needs to regroup, never a license taken silently. The
lane rule needs all three, like `reduce_comm`: it reorders elements across
lanes (commutativity), regroups them (associativity), and starts every
lane from `zero` (identity). `sum_grouping_immaterial` is the theorem that
under those laws the lane count and the run are immaterial: every choice
the rules in this file can make computes the sequential fold. For `f32`
addition the laws hold only up to rounding, which is why `canon.plus`
*declares* them and the kernels are held to one grouping bit for bit;
`Oak.FloatBounds.lift_bound` bounds how far any grouping of the same depth
can be from the exact sum.
-/

namespace Oak.Stdlib.Canon

/-! ## Ported from ml -/

/-- The lane rule (with or without wide rows) is total: it never runs out
of fuel or fails. -/
theorem lanes_rule_total (extent outputs : UInt32) (contiguous wide : Bool) (fuel : Nat) :
    ∃ r, lanes_rule extent outputs contiguous wide fuel = some r := by
  unfold lanes_rule
  exact ⟨_, rfl⟩

theorem reduce_lanes_total (extent outputs : UInt32) (contiguous : Bool) (fuel : Nat) :
    ∃ r, reduce_lanes extent outputs contiguous fuel = some r := by
  unfold reduce_lanes
  exact lanes_rule_total extent outputs contiguous true fuel

theorem matvec_lanes_total (extent outputs : UInt32) (contiguous : Bool) (fuel : Nat) :
    ∃ r, matvec_lanes extent outputs contiguous fuel = some r := by
  unfold matvec_lanes
  exact lanes_rule_total extent outputs contiguous false fuel

/-- The lane rule yields 1, 4, 8, 32, or 256 lanes and nothing else, with or
without wide rows. -/
theorem lanes_rule_cases (extent outputs : UInt32) (contiguous wide : Bool) (fuel : Nat) (r : UInt32)
    (h : lanes_rule extent outputs contiguous wide fuel = some r) :
    r = 1 ∨ r = 4 ∨ r = 8 ∨ r = 32 ∨ r = 256 := by
  unfold lanes_rule WIDE_LANES MID_LANES at h
  simp only [Pure.pure, Option.some.injEq] at h
  subst h
  repeat' split
  all_goals simp

theorem reduce_lanes_cases (extent outputs : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : reduce_lanes extent outputs contiguous fuel = some r) :
    r = 1 ∨ r = 4 ∨ r = 8 ∨ r = 32 ∨ r = 256 := by
  unfold reduce_lanes at h
  exact lanes_rule_cases extent outputs contiguous true fuel r h

theorem matvec_lanes_cases (extent outputs : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : matvec_lanes extent outputs contiguous fuel = some r) :
    r = 1 ∨ r = 4 ∨ r = 8 ∨ r = 32 ∨ r = 256 := by
  unfold matvec_lanes at h
  exact lanes_rule_cases extent outputs contiguous false fuel r h

/-- Every lane count the rule yields is a power of two, so the butterfly's
halving offsets reach every lane. -/
theorem reduce_lanes_pow2 (extent outputs : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : reduce_lanes extent outputs contiguous fuel = some r) :
    ∃ k : Nat, r.toNat = 2 ^ k := by
  rcases reduce_lanes_cases extent outputs contiguous fuel r h with h1 | h4 | h8 | h32 | h256
  · exact ⟨0, by subst h1; rfl⟩
  · exact ⟨2, by subst h4; rfl⟩
  · exact ⟨3, by subst h8; rfl⟩
  · exact ⟨5, by subst h32; rfl⟩
  · exact ⟨8, by subst h256; rfl⟩

theorem product_total (a b : UInt32) (fuel : Nat) : ∃ p, product a b fuel = some p := by
  unfold product
  exact ⟨_, rfl⟩

theorem tile_able_total (rows inner cols : UInt32) (fuel : Nat) :
    ∃ b, tile_able rows inner cols fuel = some b := by
  unfold tile_able product
  exact ⟨_, rfl⟩

theorem matmul_tiles_total (rows cols : UInt32) (fuel : Nat) :
    ∃ t, matmul_tiles rows cols fuel = some t := by
  unfold matmul_tiles tile_rows product ceil_div
  exact ⟨_, rfl⟩

/-- The tiling predicate is total. -/
theorem matmul_tiled_total (rows inner cols : UInt32) (fuel : Nat) :
    ∃ t, matmul_tiled rows inner cols fuel = some t := by
  obtain ⟨b, hb⟩ := tile_able_total rows inner cols fuel
  obtain ⟨n, hn⟩ := matmul_tiles_total rows cols fuel
  unfold matmul_tiled
  cases b <;> simp [hb, hn]

/-- The split form's tiling predicate is total. -/
theorem matmul_tiled_split_total (rows chunk cols splits : UInt32) (fuel : Nat) :
    ∃ t, matmul_tiled_split rows chunk cols splits fuel = some t := by
  obtain ⟨b, hb⟩ := tile_able_total rows chunk cols fuel
  obtain ⟨n, hn⟩ := matmul_tiles_total rows cols fuel
  obtain ⟨p, hp⟩ := product_total n splits fuel
  unfold matmul_tiled_split
  cases b <;> simp [hb, hn, hp]

/-- The matmul lane rule is total. -/
theorem matmul_lanes_total (rows inner cols : UInt32) (contiguous : Bool) (fuel : Nat) :
    ∃ r, matmul_lanes rows inner cols contiguous fuel = some r := by
  obtain ⟨t, ht⟩ := matmul_tiled_total rows inner cols fuel
  obtain ⟨p, hp⟩ := product_total rows cols fuel
  obtain ⟨l, hl⟩ := matvec_lanes_total inner p contiguous fuel
  unfold matmul_lanes
  cases t
  · exact ⟨l, by simp [ht, hp, hl]⟩
  · exact ⟨1, by simp [ht]⟩

/-- The matmul lane rule yields one lane whenever the shape is tiled, so the
tiled kernel's sequential accumulation is the canonical order. -/
theorem matmul_lanes_tiled (rows inner cols : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (ht : matmul_tiled rows inner cols fuel = some true)
    (h : matmul_lanes rows inner cols contiguous fuel = some r) : r = 1 := by
  unfold matmul_lanes at h
  simp [ht] at h
  exact h.symm

/-- Whatever the shape, the matmul lane rule yields one of the lane counts
of the plain rule. -/
theorem matmul_lanes_cases (rows inner cols : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : matmul_lanes rows inner cols contiguous fuel = some r) :
    r = 1 ∨ r = 4 ∨ r = 8 ∨ r = 32 ∨ r = 256 := by
  obtain ⟨t, ht⟩ := matmul_tiled_total rows inner cols fuel
  obtain ⟨p, hp⟩ := product_total rows cols fuel
  unfold matmul_lanes at h
  cases t
  · simp [ht, hp] at h
    exact matvec_lanes_cases inner p contiguous fuel r h
  · simp [ht] at h
    exact Or.inl h.symm

/-- The split form's lane rule yields one of the plain rule's lane counts
too. -/
theorem matmul_split_lanes_cases (rows chunk cols splits : UInt32) (contiguous : Bool) (fuel : Nat)
    (r : UInt32) (h : matmul_split_lanes rows chunk cols splits contiguous fuel = some r) :
    r = 1 ∨ r = 4 ∨ r = 8 ∨ r = 32 ∨ r = 256 := by
  obtain ⟨t, ht⟩ := matmul_tiled_split_total rows chunk cols splits fuel
  obtain ⟨p, hp⟩ := product_total rows cols fuel
  obtain ⟨q, hq⟩ := product_total p splits fuel
  unfold matmul_split_lanes at h
  cases t
  · simp [ht, hp, hq] at h
    exact matvec_lanes_cases chunk q contiguous fuel r h
  · simp [ht] at h
    exact Or.inl h.symm

/-- The lane an element lands in is a lane: below the count whenever there
is at least one. (`lane_of` here is `reduce.lane_of`, extracted as a callee
of `canonical_sum`.) -/
theorem lane_of_lt (i run count : UInt32) (fuel : Nat) (l : UInt32)
    (hl : 0 < count) (h : lane_of i run count fuel = some l) : l < count := by
  unfold lane_of at h
  simp only [Pure.pure, Option.some.injEq] at h
  subst h
  exact UInt32.mod_lt _ hl

/-! ## The split rule -/

/-- One rung of the split cascade: a wanted split that fits leaves whole
chunks of at least 32 elements, whichever chunk floor applied. -/
theorem fit_spec (inner s fl want k : UInt32) (hfl : fl = 64 ∨ fl = 32)
    (h : ((decide (want >= k)) && (((inner % s) == (0 : UInt32)) && (decide ((inner / s) >= fl)))) = true) :
    inner % s = 0 ∧ 32 ≤ inner / s := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.2.1, ?_⟩
  rcases hfl with e | e <;> subst e
  · exact UInt32.le_trans (by decide) h.2.2
  · exact h.2.2

/-- The cascade itself, for any target `want` and either chunk floor: one,
or a power of two up to 64 that fits. -/
theorem cascade_shape (inner want fl r : UInt32) (hfl : fl = 64 ∨ fl = 32)
    (h : (if ((decide (want >= (64 : UInt32))) && (((inner % (64 : UInt32)) == (0 : UInt32)) && (decide ((inner / (64 : UInt32)) >= fl)))) = true then some (64 : UInt32)
      else if ((decide (want >= (32 : UInt32))) && (((inner % (32 : UInt32)) == (0 : UInt32)) && (decide ((inner / (32 : UInt32)) >= fl)))) = true then some (32 : UInt32)
      else if ((decide (want >= (16 : UInt32))) && (((inner % (16 : UInt32)) == (0 : UInt32)) && (decide ((inner / (16 : UInt32)) >= fl)))) = true then some (16 : UInt32)
      else if ((decide (want >= (8 : UInt32))) && (((inner % (8 : UInt32)) == (0 : UInt32)) && (decide ((inner / (8 : UInt32)) >= fl)))) = true then some (8 : UInt32)
      else if ((decide (want >= (4 : UInt32))) && (((inner % (4 : UInt32)) == (0 : UInt32)) && (decide ((inner / (4 : UInt32)) >= fl)))) = true then some (4 : UInt32)
      else some (if ((decide (want >= (2 : UInt32))) && (((inner % (2 : UInt32)) == (0 : UInt32)) && (decide ((inner / (2 : UInt32)) >= fl)))) = true then (2 : UInt32) else 1)) = some r) :
    r = 1 ∨ ((r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 ∨ r = 32 ∨ r = 64) ∧ inner % r = 0 ∧ 32 ≤ inner / r) := by
  by_cases c64 : ((decide (want >= (64 : UInt32))) && (((inner % (64 : UInt32)) == (0 : UInt32)) && (decide ((inner / (64 : UInt32)) >= fl)))) = true
  · rw [if_pos c64] at h
    cases h
    exact Or.inr ⟨by simp, fit_spec _ _ _ _ _ hfl c64⟩
  rw [if_neg c64] at h
  by_cases c32 : ((decide (want >= (32 : UInt32))) && (((inner % (32 : UInt32)) == (0 : UInt32)) && (decide ((inner / (32 : UInt32)) >= fl)))) = true
  · rw [if_pos c32] at h
    cases h
    exact Or.inr ⟨by simp, fit_spec _ _ _ _ _ hfl c32⟩
  rw [if_neg c32] at h
  by_cases c16 : ((decide (want >= (16 : UInt32))) && (((inner % (16 : UInt32)) == (0 : UInt32)) && (decide ((inner / (16 : UInt32)) >= fl)))) = true
  · rw [if_pos c16] at h
    cases h
    exact Or.inr ⟨by simp, fit_spec _ _ _ _ _ hfl c16⟩
  rw [if_neg c16] at h
  by_cases c8 : ((decide (want >= (8 : UInt32))) && (((inner % (8 : UInt32)) == (0 : UInt32)) && (decide ((inner / (8 : UInt32)) >= fl)))) = true
  · rw [if_pos c8] at h
    cases h
    exact Or.inr ⟨by simp, fit_spec _ _ _ _ _ hfl c8⟩
  rw [if_neg c8] at h
  by_cases c4 : ((decide (want >= (4 : UInt32))) && (((inner % (4 : UInt32)) == (0 : UInt32)) && (decide ((inner / (4 : UInt32)) >= fl)))) = true
  · rw [if_pos c4] at h
    cases h
    exact Or.inr ⟨by simp, fit_spec _ _ _ _ _ hfl c4⟩
  rw [if_neg c4] at h
  by_cases c2 : ((decide (want >= (2 : UInt32))) && (((inner % (2 : UInt32)) == (0 : UInt32)) && (decide ((inner / (2 : UInt32)) >= fl)))) = true
  · rw [if_pos c2] at h
    cases h
    exact Or.inr ⟨by simp, fit_spec _ _ _ _ _ hfl c2⟩
  · rw [if_neg c2] at h
    cases h
    exact Or.inl rfl

/-- What the split rule returns: one, or a power of two up to 64 that
divides the inner axis into chunks of at least 32. -/
theorem matmul_splits_shape (rows inner cols : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : matmul_splits rows inner cols contiguous fuel = some r) :
    r = 1 ∨ ((r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 ∨ r = 32 ∨ r = 64) ∧ inner % r = 0 ∧ 32 ≤ inner / r) := by
  obtain ⟨o, ho⟩ := product_total rows cols fuel
  have htiles : ∃ t, matmul_tiles rows cols fuel = some t := by
    unfold matmul_tiles tile_rows product ceil_div
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := htiles
  have hable : ∃ b, tile_able rows inner cols fuel = some b := by
    unfold tile_able product
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hable
  unfold matmul_splits split_fits ceil_div at h
  simp only [Bind.bind, Pure.pure, Option.bind, ho, ht, hb] at h
  cases b
  all_goals
    split at h
  all_goals
    first
      | (simp only [Bool.false_eq_true, ↓reduceIte] at h
         first
           | exact cascade_shape _ _ _ _ (Or.inl rfl) h
           | exact cascade_shape _ _ _ _ (Or.inr rfl) h)
      | (simp at h)

/-- The split rule yields a power of two between one and sixty-four, for
every value of the measured targets `TILE_GROUPS` and `SPLIT_THREADS` the
load may admit: the constants are opaque in the extraction, so this is one
theorem over the whole range. (Ported from ml.) -/
theorem matmul_splits_cases (rows inner cols : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : matmul_splits rows inner cols contiguous fuel = some r) :
    r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 ∨ r = 32 ∨ r = 64 := by
  rcases matmul_splits_shape rows inner cols contiguous fuel r h with e | ⟨e, -, -⟩
  · exact Or.inl e
  · exact Or.inr e

/-- **The split count divides the inner axis**: the chunks are whole. -/
theorem matmul_splits_divides (rows inner cols : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : matmul_splits rows inner cols contiguous fuel = some r) : inner % r = 0 := by
  rcases matmul_splits_shape rows inner cols contiguous fuel r h with e | ⟨-, e, -⟩
  · subst e
    exact UInt32.toNat_inj.mp (by rw [UInt32.toNat_mod]; exact Nat.mod_one _)
  · exact e

/-- **A real split leaves chunks of at least 32 elements**, the floor below
which a second launch costs more than it buys. -/
theorem matmul_splits_chunk (rows inner cols : UInt32) (contiguous : Bool) (fuel : Nat) (r : UInt32)
    (h : matmul_splits rows inner cols contiguous fuel = some r) (hr : r ≠ 1) : 32 ≤ inner / r := by
  rcases matmul_splits_shape rows inner cols contiguous fuel r h with e | ⟨-, -, e⟩
  · exact absurd e hr
  · exact e

/-! ## The rules' counts are counts `reduce.lanes` accepts -/

/-- The assertion `reduce.lanes` makes of its lane count and run, as the
extraction of `canonical_sum` evaluates it. -/
def admissible (count run : UInt32) : Bool :=
  (((decide (count >= (1 : UInt32))) && (decide (count <= (256 : UInt32)))) &&
    ((count &&& (count - (1 : UInt32))) == (0 : UInt32))) && (decide (run >= (1 : UInt32)))

/-- **Every lane count the lane rule returns is admissible**: at least one,
at most 256, a power of two. With a run of at least one, `canonical_sum` at
that count passes `reduce.lanes`' assertion. -/
theorem lanes_rule_admissible (extent outputs : UInt32) (contiguous wide : Bool) (fuel : Nat)
    (r run : UInt32) (h : lanes_rule extent outputs contiguous wide fuel = some r) (hrun : 1 ≤ run) :
    admissible r run = true := by
  have hr : decide (run >= (1 : UInt32)) = true := decide_eq_true hrun
  rcases lanes_rule_cases extent outputs contiguous wide fuel r h with e | e | e | e | e <;> subst e <;>
    simp only [admissible, hr] <;> decide

theorem reduce_lanes_admissible (extent outputs : UInt32) (contiguous : Bool) (fuel : Nat) (r run : UInt32)
    (h : reduce_lanes extent outputs contiguous fuel = some r) (hrun : 1 ≤ run) :
    admissible r run = true := by
  unfold reduce_lanes at h
  exact lanes_rule_admissible extent outputs contiguous true fuel r run h hrun

theorem matvec_lanes_admissible (extent outputs : UInt32) (contiguous : Bool) (fuel : Nat) (r run : UInt32)
    (h : matvec_lanes extent outputs contiguous fuel = some r) (hrun : 1 ≤ run) :
    admissible r run = true := by
  unfold matvec_lanes at h
  exact lanes_rule_admissible extent outputs contiguous false fuel r run h hrun

/-! ## The algebraic contract -/

/-- **Under the declared laws the grouping is immaterial.** For an operator
that is associative and commutative with `z` its identity — the laws
`canon.plus` declares, Futhark's `reduce_comm` contract — the lane rule at
any lane count `2^k` and any run computes the sequential left fold. So the
choices the rules above make (1, 4, 8, 32 or 256 lanes) are choices of
schedule, not of value, for any operator that really has the laws; for
`f32` addition, which has them only up to rounding, they are choices among
groupings `Oak.FloatBounds.lift_bound` bounds. This is
`Oak.Reduce.lanes_eq_left`, restated beside the rules it licenses. -/
theorem sum_grouping_immaterial {α : Type} (f : α → α → α) (z : α) (hf : Oak.Reduce.Assoc f)
    (hc : Oak.Reduce.Comm f) (hz : Oak.Reduce.LeftId f z) (run k : Nat) (xs : List α) :
    Oak.Reduce.lanes f z run k xs = Oak.Reduce.left f z xs :=
  Oak.Reduce.lanes_eq_left f z hf hc hz run k xs

end Oak.Stdlib.Canon

namespace Oak.Stdlib.CanonBits

/-- `plus`, the addition every canonical sum is of, is binary32 addition at
the bit level, for any fuel: in the bit-level extraction `canonical_sum` is
a grouping of `Oak.FloatOps.add32` over its inputs and nothing else, which
is the form `Oak.FloatBounds` bounds. (Ported from ml.) -/
theorem plus_is_add32 (a b : Float32) (fuel : Nat) :
    plus a b fuel = some (Oak.FloatOps.add32 a b) := rfl

end Oak.Stdlib.CanonBits
