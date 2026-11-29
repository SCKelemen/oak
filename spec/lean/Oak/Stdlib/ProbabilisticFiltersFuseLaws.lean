import Oak.Stdlib.ProbabilisticFiltersExtracted
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.ProbabilisticFiltersFuseLaws — laws of the extracted binary fuse filters

`ProbabilisticFiltersExtracted.lean` is generated from
`stdlib/probabilistic/filters.oak` and `filters_fuse.oak` (fuse8/fuse16 binary
fuse filters, Graf and Lemire 2022, https://arxiv.org/abs/2201.01174). Every
theorem here is universally quantified and is about the extracted
definitions; nothing is a hand model and nothing is decided on test vectors.
The extractor and compiler correspondence of `docs/spec/95-extraction.md`
remains trusted.

The loop-free helpers are restated once in closed form (`fuseMix`,
`fuseIndex0/1/2`, `fuseFingerprint`), each tied to its extracted function by a
`rfl` equation (`fuse_mix64_eq`, `fuse_index0_eq`, ...). `FuseValid cfg` is
exactly the guard `fuse_valid` computes (`fuse_valid_iff`): a segment length
in `4 ..= 262144` with `L &&& (L - 1) = 0`, and `1 ..= 16381` segments.

What is proved:

* `fuse_index_bounds`: for a valid configuration `fuse_cells cfg` is
  `(segment_count + 2) * segment_length` without `u32` wrap,
  `fuse_index0 < segment_count * segment_length`, the three probe indices lie
  in three consecutive segments (`index1 / L = index0 / L + 1`,
  `index2 / L = index0 / L + 2`), hence are pairwise distinct, and all three
  are below `fuse_cells cfg`.
* `fuse_verify_sound`: `fuse_verify` returns the solution span unchanged, and
  returns `true` only if every key's three cells xor to its fingerprint
  (`FuseSolves`), for `keys.size < 2 ^ 32`.
* `fuse_solve_sound`: `fuse_solve` returns `true` only with a scratch span
  that passed `fuse_verify`. Nothing is proved about the peeling loops
  themselves.
* `fuse8_build_sound` / `fuse16_build_sound` (no false negatives): a build
  that returns `Ok n` has `n = keys.size.toUInt32`, and every built key is
  then reported present by `fuse8_contains` / `fuse16_contains`, for every
  fuel.
* `fuse8_build_failure_frame` / `fuse16_build_failure_frame`: a build that
  returns `Err` (any of the four error paths) returns the storage unchanged.
* `fuse8_build_retry_sound` / `fuse16_build_retry_sound` and
  `fuse8_build_retry_failure_frame` / `fuse16_build_retry_failure_frame`: the
  same two facts for the reseeding retry loop, under the configuration it
  returns.

What is not proved: termination or fuel adequacy of any loop (all results are
conditional on the call returning `some`), that peeling succeeds or how often
(construction is certified by `fuse_verify`, not shown complete), that a
successful build leaves cells outside `[0, fuse_cells cfg)` untouched,
anything about the scratch span contents, anything about `fuse_sized` (in
particular that it returns a `FuseValid` configuration), that `fuse_index0`
equals the exact 128-bit high multiply, and any false-positive rate.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-! ## Closed forms of the loop-free helpers -/

/-- The SplitMix64 finalizer computed by the extracted `mix64`. -/
def fuseMix (x : UInt64) : UInt64 :=
  let z : UInt64 := (x ^^^ (x >>> 30)) * 13787848793156543929
  let z : UInt64 := (z ^^^ (z >>> 27)) * 10723151780598845931
  z ^^^ (z >>> 31)

/-- `mix64` is total and fuel-independent. -/
theorem fuse_mix64_eq (x : UInt64) (fuel : Nat) : mix64 x fuel = some (fuseMix x) := rfl

/-- The segment-window start computed by the extracted `fuse_index0`: the
two-halves high multiply of `h` by `segment_count * segment_length`. -/
def fuseIndex0 (cfg : Fuse) (h : UInt64) : UInt32 :=
  (((h >>> 32) * (cfg.segment_count * cfg.segment_length).toUInt64 +
    (((h &&& 4294967295) * (cfg.segment_count * cfg.segment_length).toUInt64) >>> 32)) >>>
      32).toUInt32

def fuseIndex1 (cfg : Fuse) (h : UInt64) : UInt32 :=
  (fuseIndex0 cfg h + cfg.segment_length) ^^^
    ((h >>> 18).toUInt32 &&& (cfg.segment_length - 1))

def fuseIndex2 (cfg : Fuse) (h : UInt64) : UInt32 :=
  (fuseIndex0 cfg h + cfg.segment_length + cfg.segment_length) ^^^
    (h.toUInt32 &&& (cfg.segment_length - 1))

def fuseFingerprint (h : UInt64) : UInt64 := h ^^^ (h >>> 32)

theorem fuse_index0_eq (cfg : Fuse) (h : UInt64) (fuel : Nat) :
    fuse_index0 cfg h fuel = some (fuseIndex0 cfg h) := rfl

theorem fuse_index1_eq (cfg : Fuse) (h : UInt64) (fuel : Nat) :
    fuse_index1 cfg h fuel = some (fuseIndex1 cfg h) := rfl

theorem fuse_index2_eq (cfg : Fuse) (h : UInt64) (fuel : Nat) :
    fuse_index2 cfg h fuel = some (fuseIndex2 cfg h) := rfl

theorem fuse_fingerprint_eq (h : UInt64) (fuel : Nat) :
    fuse_fingerprint h fuel = some (fuseFingerprint h) := rfl

theorem fuse_cells_eq (cfg : Fuse) (fuel : Nat) :
    fuse_cells cfg fuel = some ((cfg.segment_count + 2) * cfg.segment_length) := rfl

/-- A valid fuse configuration: a power-of-two segment length in
`4 ..= FUSE_MAX_SEGMENT` (`262144`) and `1 ..= FUSE_MAX_SEGMENTS` (`16381`)
segments, so that `(segment_count + 2) * segment_length` fits `u32`. -/
def FuseValid (cfg : Fuse) : Prop :=
  4 ≤ cfg.segment_length ∧ cfg.segment_length ≤ FUSE_MAX_SEGMENT ∧
    cfg.segment_length &&& (cfg.segment_length - 1) = 0 ∧
    1 ≤ cfg.segment_count ∧ cfg.segment_count ≤ FUSE_MAX_SEGMENTS

instance (cfg : Fuse) : Decidable (FuseValid cfg) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem fuse_valid_eq (cfg : Fuse) (fuel : Nat) :
    fuse_valid cfg fuel = some (decide (FuseValid cfg)) := by
  show some _ = some _
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff (p := FuseValid cfg)]
  simp [FuseValid, and_assoc]

theorem fuse_valid_iff (cfg : Fuse) (fuel : Nat) :
    fuse_valid cfg fuel = some true ↔ FuseValid cfg := by
  simp [fuse_valid_eq]

/-- A positive natural whose `and` with its predecessor is zero is a power of
two. -/
private theorem pow2_of_and_pred (n : Nat) (hn : 0 < n) (h : n &&& (n - 1) = 0) :
    n = 2 ^ n.log2 := by
  have h1 := Nat.log2_self_le (Nat.ne_of_gt hn)
  have h2 := Nat.lt_log2_self (n := n)
  rw [Nat.pow_succ] at h2
  by_cases hne : n = 2 ^ n.log2
  · exact hne
  · exfalso
    have ha : n.testBit n.log2 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
      rfl
    have hb : (n - 1).testBit n.log2 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
      rfl
    have hc := congrArg (fun m => m.testBit n.log2) h
    simp [Nat.testBit_and, ha, hb] at hc

/-- Xor with a value masked below a power of two stays in the same
power-of-two-sized segment. -/
private theorem xor_mask_div (x y k : Nat) :
    (x ^^^ (y &&& (2 ^ k - 1))) / 2 ^ k = x / 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)), Nat.xor_zero]

private theorem fuse_sub_one_toNat (l : UInt32) (h : 1 ≤ l.toNat) :
    (l - 1).toNat = l.toNat - 1 :=
  UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h)

theorem FuseValid.toNat {cfg : Fuse} (hv : FuseValid cfg) :
    4 ≤ cfg.segment_length.toNat ∧ cfg.segment_length.toNat ≤ 262144 ∧
      1 ≤ cfg.segment_count.toNat ∧ cfg.segment_count.toNat ≤ 16381 ∧
      cfg.segment_count.toNat * cfg.segment_length.toNat ≤ 16381 * 262144 ∧
      ∃ k, cfg.segment_length.toNat = 2 ^ k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hv
  have h0' : 4 ≤ cfg.segment_length.toNat := UInt32.le_iff_toNat_le.mp h0
  have h1' : cfg.segment_length.toNat ≤ 262144 := UInt32.le_iff_toNat_le.mp h1
  have h3' : 1 ≤ cfg.segment_count.toNat := UInt32.le_iff_toNat_le.mp h3
  have h4' : cfg.segment_count.toNat ≤ 16381 := UInt32.le_iff_toNat_le.mp h4
  refine ⟨h0', h1', h3', h4', Nat.mul_le_mul h4' h1', _, pow2_of_and_pred _ (by omega) ?_⟩
  have h2' := congrArg UInt32.toNat h2
  rw [UInt32.toNat_and, fuse_sub_one_toNat _ (by omega)] at h2'
  exact h2'

/-! ## Index bounds -/

theorem fuseSpan_toNat {cfg : Fuse} (hv : FuseValid cfg) :
    (cfg.segment_count * cfg.segment_length).toNat =
      cfg.segment_count.toNat * cfg.segment_length.toNat := by
  have := hv.toNat
  rw [UInt32.toNat_mul]
  exact Nat.mod_eq_of_lt (by omega)

theorem fuseCells_toNat {cfg : Fuse} (hv : FuseValid cfg) :
    ((cfg.segment_count + 2) * cfg.segment_length).toNat =
      (cfg.segment_count.toNat + 2) * cfg.segment_length.toNat := by
  have hn := hv.toNat
  have hc : (cfg.segment_count + 2).toNat = cfg.segment_count.toNat + 2 := by
    rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_mul, hc]
  have := Nat.add_mul cfg.segment_count.toNat 2 cfg.segment_length.toNat
  exact Nat.mod_eq_of_lt (by omega)

/-- The two-halves high multiply lands strictly below the span
`segment_count * segment_length`. -/
theorem fuseIndex0_lt {cfg : Fuse} (hv : FuseValid cfg) (h : UInt64) :
    (fuseIndex0 cfg h).toNat < cfg.segment_count.toNat * cfg.segment_length.toNat := by
  obtain ⟨_, _, hc, _, hnb, _⟩ := hv.toNat
  have hpos : 0 < cfg.segment_count.toNat * cfg.segment_length.toNat :=
    Nat.mul_pos (by omega) (by omega)
  have hspan := fuseSpan_toNat hv
  unfold fuseIndex0
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.toNat_and, UInt32.toNat_toUInt64, hspan]
  rw [show (32 : UInt64).toNat % 64 = 32 by decide,
    show (4294967295 : UInt64).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_eq_div_pow]
  clear hspan hc
  generalize cfg.segment_count.toNat * cfg.segment_length.toNat = n at hnb hpos ⊢
  have hh := h.toNat_lt
  have ha : h.toNat / 2 ^ 32 ≤ 4294967295 := by omega
  have hb : h.toNat % 2 ^ 32 ≤ 4294967295 := by omega
  have ha' := Nat.mul_le_mul_right n ha
  have hb' := Nat.mul_le_mul_right n hb
  rw [Nat.mod_eq_of_lt (a := h.toNat / 2 ^ 32 * n) (by omega),
    Nat.mod_eq_of_lt (a := h.toNat % 2 ^ 32 * n) (by omega)]
  have hlow : h.toNat % 2 ^ 32 * n / 2 ^ 32 < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  rw [Nat.mod_eq_of_lt (a := _ + _) (by omega)]
  have hq : (h.toNat / 2 ^ 32 * n + h.toNat % 2 ^ 32 * n / 2 ^ 32) / 2 ^ 32 < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq

/-- The second probe lies in the segment after the first one's. -/
theorem fuseIndex1_div {cfg : Fuse} (hv : FuseValid cfg) (h : UInt64) :
    (fuseIndex1 cfg h).toNat / cfg.segment_length.toNat =
      (fuseIndex0 cfg h).toNat / cfg.segment_length.toNat + 1 := by
  obtain ⟨_, _, _, _, hmul, k, hk⟩ := hv.toNat
  have h0 := fuseIndex0_lt hv h
  unfold fuseIndex1
  rw [UInt32.toNat_xor, UInt32.toNat_and, fuse_sub_one_toNat _ (by omega), UInt32.toNat_add,
    Nat.mod_eq_of_lt (by omega), hk, xor_mask_div, Nat.add_div_right _ (Nat.two_pow_pos k)]

/-- The third probe lies two segments after the first one's. -/
theorem fuseIndex2_div {cfg : Fuse} (hv : FuseValid cfg) (h : UInt64) :
    (fuseIndex2 cfg h).toNat / cfg.segment_length.toNat =
      (fuseIndex0 cfg h).toNat / cfg.segment_length.toNat + 2 := by
  obtain ⟨_, _, _, _, hmul, k, hk⟩ := hv.toNat
  have h0 := fuseIndex0_lt hv h
  have hin : (fuseIndex0 cfg h + cfg.segment_length).toNat =
      (fuseIndex0 cfg h).toNat + cfg.segment_length.toNat := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  unfold fuseIndex2
  rw [UInt32.toNat_xor, UInt32.toNat_and, fuse_sub_one_toNat _ (by omega), UInt32.toNat_add,
    hin, Nat.mod_eq_of_lt (by omega), hk, xor_mask_div,
    Nat.add_div_right _ (Nat.two_pow_pos k), Nat.add_div_right _ (Nat.two_pow_pos k)]

/-- All three probes are below the cell count. -/
theorem fuseIndex_lt {cfg : Fuse} (hv : FuseValid cfg) (h : UInt64) :
    (fuseIndex0 cfg h).toNat < ((cfg.segment_count + 2) * cfg.segment_length).toNat ∧
      (fuseIndex1 cfg h).toNat < ((cfg.segment_count + 2) * cfg.segment_length).toNat ∧
      (fuseIndex2 cfg h).toNat < ((cfg.segment_count + 2) * cfg.segment_length).toNat := by
  have hn := hv.toNat
  have hL : 0 < cfg.segment_length.toNat := by omega
  have h0 := fuseIndex0_lt hv h
  have hq : (fuseIndex0 cfg h).toNat / cfg.segment_length.toNat < cfg.segment_count.toNat :=
    (Nat.div_lt_iff_lt_mul hL).mpr h0
  have h1 := fuseIndex1_div hv h
  have h2 := fuseIndex2_div hv h
  rw [fuseCells_toNat hv]
  have hadd := Nat.add_mul cfg.segment_count.toNat 2 cfg.segment_length.toNat
  refine ⟨by omega, ?_, ?_⟩ <;>
  · rw [← Nat.div_lt_iff_lt_mul hL]; omega

/-- Item 1, stated on the extracted functions: for a valid configuration
`fuse_cells cfg` is `(segment_count + 2) * segment_length` without `u32`
wrap, the first probe is below `segment_count * segment_length`, the three
probes lie in three consecutive segments (hence are pairwise distinct), and
all three are below `fuse_cells cfg`. -/
theorem fuse_index_bounds (cfg : Fuse) (h : UInt64) (fuel : Nat) (hv : FuseValid cfg) :
    ∃ i0 i1 i2 cells,
      fuse_index0 cfg h fuel = some i0 ∧ fuse_index1 cfg h fuel = some i1 ∧
      fuse_index2 cfg h fuel = some i2 ∧ fuse_cells cfg fuel = some cells ∧
      cells.toNat = (cfg.segment_count.toNat + 2) * cfg.segment_length.toNat ∧
      i0.toNat < cfg.segment_count.toNat * cfg.segment_length.toNat ∧
      i1.toNat / cfg.segment_length.toNat = i0.toNat / cfg.segment_length.toNat + 1 ∧
      i2.toNat / cfg.segment_length.toNat = i0.toNat / cfg.segment_length.toNat + 2 ∧
      i0 < cells ∧ i1 < cells ∧ i2 < cells ∧ i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 := by
  have h0 := fuseIndex0_lt hv h
  have h1 := fuseIndex1_div hv h
  have h2 := fuseIndex2_div hv h
  obtain ⟨hl0, hl1, hl2⟩ := fuseIndex_lt hv h
  refine ⟨_, _, _, _, fuse_index0_eq cfg h fuel, fuse_index1_eq cfg h fuel,
    fuse_index2_eq cfg h fuel, fuse_cells_eq cfg fuel, fuseCells_toNat hv, h0, h1, h2,
    UInt32.lt_iff_toNat_lt.mpr hl0, UInt32.lt_iff_toNat_lt.mpr hl1,
    UInt32.lt_iff_toNat_lt.mpr hl2, ?_, ?_, ?_⟩ <;>
  · intro heq
    have he := congrArg (fun i : UInt32 => i.toNat / cfg.segment_length.toNat) heq
    omega

/-! ## `fuse_verify` soundness -/

/-- The xor of the three solution cells of `key` equals its fingerprint, all
at full 64-bit width (the form `fuse_verify` checks on the scratch solution). -/
def FuseSolves (solution : Array UInt64) (cfg : Fuse) (key : UInt64) : Prop :=
  solution.getD (fuseIndex0 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ^^^
      solution.getD (fuseIndex1 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ^^^
      solution.getD (fuseIndex2 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 =
    fuseFingerprint (fuseMix (key ^^^ cfg.seed))

private theorem toUInt32_toNat_of_lt (n : Nat) (h : n < 2 ^ 32) :
    n.toUInt32.toNat = n := by
  show (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem succ_toNat_of_lt {i n : UInt32} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := UInt32.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
  exact Nat.mod_eq_of_lt (by omega)

/-- The verification loop can only finish with `good = true` if it started
with `good = true` and every key from `i` on passed the check. -/
private theorem fuse_verify_loop_sound (solution : Array UInt64) (cfg : Fuse)
    (keys : Array UInt64) (hk : keys.size < 2 ^ 32) (fuel : Nat) :
    ∀ (good : Bool) (i j : UInt32),
      fuse_verify.loop1 solution cfg keys good i fuel = some (true, j) →
      good = true ∧
        ∀ k, i.toNat ≤ k → k < keys.size → FuseSolves solution cfg (keys.getD k 0) := by
  have hsz : keys.size.toUInt32.toNat = keys.size := toUInt32_toNat_of_lt _ hk
  induction fuel with
  | zero => intro good i j h; simp [fuse_verify.loop1] at h
  | succ fuel ih =>
    intro good i j h
    unfold fuse_verify.loop1 at h
    by_cases hc : (decide (i < keys.size.toUInt32) && good) = true
    · simp only [hc, ↓reduceIte, fuse_mix64_eq, fuse_index0_eq, fuse_index1_eq, fuse_index2_eq,
        fuse_fingerprint_eq, Option.bind_eq_bind, Option.bind_some] at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hgood, hrest⟩ := ih _ _ _ h
      refine ⟨hc.2, ?_⟩
      intro k hik hks
      have hi1 := succ_toNat_of_lt hc.1
      by_cases heq : k = i.toNat
      · subst heq
        exact eq_of_beq hgood
      · exact hrest k (by omega) hks
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      refine ⟨h.1, ?_⟩
      intro k hik hks
      rw [h.1, Bool.and_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, hsz] at hc
      omega

/-- Item 2: `fuse_verify` returns its solution unchanged, and answers `true`
only when every key's three cells xor to its fingerprint. -/
theorem fuse_verify_sound (solution : Array UInt64) (cfg : Fuse) (keys : Array UInt64)
    (fuel : Nat) (solution' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : fuse_verify solution cfg keys fuel = some (true, solution')) :
    solution' = solution ∧ ∀ key ∈ keys, FuseSolves solution cfg key := by
  unfold fuse_verify at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨good, j⟩, hloop, hgood, hsol⟩ := h
  simp only at hgood
  subst hgood
  refine ⟨hsol.symm, ?_⟩
  intro key hmem
  obtain ⟨k, hks, rfl⟩ := Array.mem_iff_getElem.mp hmem
  have := (fuse_verify_loop_sound solution cfg keys hk fuel _ _ _ hloop).2 k (Nat.zero_le _) hks
  simpa [hks] using this

/-- `fuse_solve` answers `true` only through `fuse_verify`: whatever the peeling
loops left in the scratch span, the returned span passed verification. -/
theorem fuse_solve_sound (scratch : Array UInt64) (cfg : Fuse) (keys : Array UInt64)
    (fuel : Nat) (scratch' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : fuse_solve scratch cfg keys fuel = some (true, scratch')) :
    ∀ key ∈ keys, FuseSolves scratch' cfg key := by
  unfold fuse_solve at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, _, _, _, _, _, _, _, a4, _, a5, hbranch, hout⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at hout
  split at hbranch
  · simp only [Option.some.injEq] at hbranch
    rw [← hbranch] at hout
    simp at hout
  · simp only [Option.bind_eq_some_iff] at hbranch
    obtain ⟨_, _, w, _, v, hver, hv⟩ := hbranch
    simp only [Option.some.injEq] at hv
    rw [← hv] at hout
    simp only at hout
    obtain ⟨hv1, hv2⟩ := hout
    have hver' : fuse_verify w.fst cfg keys fuel = some (true, scratch') := by
      rw [hver, ← hv1, ← hv2]
    obtain ⟨heq, hall⟩ := fuse_verify_sound _ cfg keys fuel scratch' hk hver'
    rw [heq]
    exact hall

/-! ## Build soundness -/

private theorem fuse_ready_eq (available : UInt32) (cfg : Fuse) (keys : Array UInt64)
    (scratch_available : UInt32) (fuel : Nat) :
    fuse_ready available cfg keys scratch_available fuel =
      some (if ¬ FuseValid cfg then 1
        else if available < (cfg.segment_count + 2) * cfg.segment_length then 2
        else if scratch_available.toUInt64 <
            (cfg.segment_count.toUInt64 + 2) * cfg.segment_length.toUInt64 * 3 + keys.size.toUInt32.toUInt64 * 2 then 6
        else 0) := by
  by_cases hv : FuseValid cfg <;> by_cases hc : available < (cfg.segment_count + 2) * cfg.segment_length <;>
    by_cases hw : scratch_available.toUInt64 <
      (cfg.segment_count.toUInt64 + 2) * cfg.segment_length.toUInt64 * 3 + keys.size.toUInt32.toUInt64 * 2 <;>
    simp [fuse_ready, fuse_valid_eq, fuse_cells_eq, fuse_scratch_words, hv, hc, hw]

/-! ### fuse8 -/

theorem fuse8_build_inv (storage : Array UInt8) (cfg : Fuse) (keys scratch : Array UInt64)
    (fuel : Nat) (r : Result_u32_Error) (storage' : Array UInt8) (scratch' : Array UInt64)
    (h : fuse8_build storage cfg keys scratch fuel = some (r, storage', scratch')) :
    (∃ e, r = .Err e ∧ storage' = storage) ∨
      (r = .Ok keys.size.toUInt32 ∧ FuseValid cfg ∧ ¬ storage.size.toUInt32 < (cfg.segment_count + 2) * cfg.segment_length ∧
        fuse_solve scratch cfg keys fuel = some (true, scratch') ∧
        ∃ j, fuse8_build.loop1 storage scratch' ((cfg.segment_count + 2) * cfg.segment_length) 0 fuel = some (storage', j)) := by
  unfold fuse8_build at h
  rw [fuse_ready_eq] at h
  by_cases hv : FuseValid cfg
  · by_cases hc : storage.size.toUInt32 < (cfg.segment_count + 2) * cfg.segment_length
    · simp [hv, hc] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨_, rfl, rfl⟩
    · by_cases hw : scratch.size.toUInt32.toUInt64 <
          (cfg.segment_count.toUInt64 + 2) * cfg.segment_length.toUInt64 * 3 + keys.size.toUInt32.toUInt64 * 2
      · simp [hv, hc, hw] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inl ⟨_, rfl, rfl⟩
      · simp only [hv, hc, hw, not_true_eq_false, ↓reduceIte] at h
        cases hsolve : fuse_solve scratch cfg keys fuel with
        | none => simp [hsolve] at h
        | some p =>
          obtain ⟨b, sc1⟩ := p
          cases b
          · simp [hsolve] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .inl ⟨_, rfl, rfl⟩
          · simp only [hsolve, fuse_cells_eq, Option.bind_eq_bind, Option.bind_some,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def] at h
            cases hloop : fuse8_build.loop1 storage sc1 ((cfg.segment_count + 2) * cfg.segment_length) 0 fuel with
            | none => simp [hloop] at h
            | some q =>
              simp only [hloop, Option.bind_some] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .inr ⟨rfl, hv, hc, rfl, _, hloop⟩
  · simp [hv] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl ⟨_, rfl, rfl⟩

/-- The copy loop writes the low byte of every scratch cell in `[i, cells)`
that the storage holds, and nothing else. -/
private theorem fuse8_copy_loop (scratch : Array UInt64) (cells : UInt32) (fuel : Nat) :
    ∀ (storage : Array UInt8) (i : UInt32) (storage' : Array UInt8) (j : UInt32),
      fuse8_build.loop1 storage scratch cells i fuel = some (storage', j) →
      storage'.size = storage.size ∧
        ∀ k, k < storage.size → storage'.getD k 0 =
          if i.toNat ≤ k ∧ k < cells.toNat then (scratch.getD k 0 &&& 255).toUInt8
          else storage.getD k 0 := by
  induction fuel with
  | zero => intro storage i storage' j h; simp [fuse8_build.loop1] at h
  | succ fuel ih =>
    intro storage i storage' j h
    unfold fuse8_build.loop1 at h
    by_cases hlt : i < cells
    · simp only [hlt, decide_true, ↓reduceIte] at h
      obtain ⟨hsize, hget⟩ := ih _ _ _ _ h
      have hi1 := succ_toNat_of_lt hlt
      have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      rw [Array.size_setIfInBounds] at hsize hget
      refine ⟨hsize, ?_⟩
      intro k hk
      rw [hget k hk]
      by_cases hk1 : (i + 1).toNat ≤ k ∧ k < cells.toNat
      · rw [if_pos hk1, if_pos ⟨by omega, hk1.2⟩]
      · rw [if_neg hk1, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        by_cases hki : i.toNat = k
        · rw [if_pos hki, if_pos (by omega), Option.getD_some, if_pos ⟨by omega, by omega⟩, hki]
        · rw [if_neg hki, ← Array.getD_eq_getD_getElem?, if_neg (by omega)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      intro k _
      rw [UInt32.lt_iff_toNat_lt] at hlt
      rw [if_neg (by omega)]

private theorem trunc8_fuse (a b c : UInt64) :
    (a &&& 255).toUInt8 ^^^ (b &&& 255).toUInt8 ^^^ (c &&& 255).toUInt8 =
      ((a ^^^ b ^^^ c) &&& 255).toUInt8 := by
  bv_decide (config := { timeout := 120 })

/-- `fuse8_contains` on a valid configuration and a large enough storage is
the three-cell comparison, for every fuel. -/
theorem fuse8_contains_eq (storage : Array UInt8) (cfg : Fuse) (key : UInt64) (fuel : Nat)
    (hv : FuseValid cfg) (hs : ¬ storage.size.toUInt32 < (cfg.segment_count + 2) * cfg.segment_length) :
    fuse8_contains storage cfg key fuel = some (.Ok
      (storage.getD (fuseIndex0 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (fuseIndex1 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (fuseIndex2 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ==
        (fuseFingerprint (fuseMix (key ^^^ cfg.seed)) &&& 255).toUInt8)) := by
  simp [fuse8_contains, fuse_valid_eq, hv, fuse_cells_eq, hs, fuse_mix64_eq, fuse_index0_eq,
    fuse_index1_eq, fuse_index2_eq, fuse_fingerprint_eq]

/-- Item 3 (fuse8): a successful build reports the key count and leaves a
storage in which every built key is found, for every query fuel. -/
theorem fuse8_build_sound (storage : Array UInt8) (cfg : Fuse) (keys scratch : Array UInt64)
    (fuel : Nat) (n : UInt32) (storage' : Array UInt8) (scratch' : Array UInt64)
    (hk : keys.size < 2 ^ 32)
    (h : fuse8_build storage cfg keys scratch fuel = some (.Ok n, storage', scratch')) :
    n = keys.size.toUInt32 ∧
      ∀ key ∈ keys, ∀ fuel', fuse8_contains storage' cfg key fuel' = some (.Ok true) := by
  rcases fuse8_build_inv _ _ _ _ _ _ _ _ h with ⟨e, he, _⟩ | ⟨hn, hv, hs, hsolve, j, hloop⟩
  · cases he
  · refine ⟨by injection hn, ?_⟩
    intro key hmem fuel'
    obtain ⟨hsize, hget⟩ := fuse8_copy_loop _ _ _ _ _ _ _ hloop
    have hsolves := fuse_solve_sound _ _ _ _ _ hk hsolve key hmem
    rw [fuse8_contains_eq storage' cfg key fuel' hv (by rw [hsize]; exact hs)]
    have hfit : ((cfg.segment_count + 2) * cfg.segment_length).toNat ≤ storage.size := by
      have h1 : ¬ storage.size.toUInt32.toNat < ((cfg.segment_count + 2) * cfg.segment_length).toNat := by
        rw [← UInt32.lt_iff_toNat_lt]; exact hs
      have h2 : storage.size.toUInt32.toNat ≤ storage.size := by
        show (UInt32.ofNat _).toNat ≤ _
        rw [UInt32.toNat_ofNat']
        exact Nat.mod_le _ _
      omega
    obtain ⟨h0, h1, h2⟩ := fuseIndex_lt hv (fuseMix (key ^^^ cfg.seed))
    rw [hget _ (by omega), hget _ (by omega), hget _ (by omega),
      if_pos ⟨Nat.zero_le _, by omega⟩, if_pos ⟨Nat.zero_le _, by omega⟩,
      if_pos ⟨Nat.zero_le _, by omega⟩, trunc8_fuse]
    unfold FuseSolves at hsolves
    rw [hsolves]
    simp

/-- Item 4 (fuse8): every failing build (invalid configuration, storage too
small, scratch too small, construction failed) returns the storage unchanged. -/
theorem fuse8_build_failure_frame (storage : Array UInt8) (cfg : Fuse)
    (keys scratch : Array UInt64) (fuel : Nat) (e : Error) (storage' : Array UInt8)
    (scratch' : Array UInt64)
    (h : fuse8_build storage cfg keys scratch fuel = some (.Err e, storage', scratch')) :
    storage' = storage := by
  rcases fuse8_build_inv _ _ _ _ _ _ _ _ h with ⟨_, _, hst⟩ | ⟨hn, _⟩
  · exact hst
  · cases hn

/-! ### Retry (fuse8) -/

private theorem fuse8_retry_loop_idle (storage : Array UInt8) (keys scratch : Array UInt64)
    (trial : Fuse) (outcome : Result_u32_Error) (left : UInt32) (fuel : Nat)
    (out : Array UInt8 × Array UInt64 × Fuse × Result_u32_Error × UInt32 × Bool)
    (h : fuse8_build_retry.loop1 storage keys scratch trial outcome left false fuel = some out) :
    out = (storage, scratch, trial, outcome, left, false) := by
  cases fuel with
  | zero => simp [fuse8_build_retry.loop1] at h
  | succ fuel => simpa [fuse8_build_retry.loop1] using h.symm

/-- The retry loop, started from a failed outcome: a final `Ok` outcome
comes from a successful build of the final trial configuration (abstracted
as `P`), and a final `Err` outcome leaves the storage as it was. -/
private theorem fuse8_retry_loop_sound (keys : Array UInt64) (P : Array UInt8 → Fuse → Prop)
    (hP : ∀ st trial sc fuel n st1 sc1,
      fuse8_build st trial keys sc fuel = some (.Ok n, st1, sc1) → P st1 trial)
    (fuel : Nat) :
    ∀ (storage : Array UInt8) (scratch : Array UInt64) (trial : Fuse) (e0 : Error)
      (left : UInt32) (searching : Bool) (storage' : Array UInt8) (scratch' : Array UInt64)
      (trial' : Fuse) (outcome' : Result_u32_Error) (left' : UInt32) (searching' : Bool),
      fuse8_build_retry.loop1 storage keys scratch trial (.Err e0) left searching fuel =
        some (storage', scratch', trial', outcome', left', searching') →
      (∀ n, outcome' = .Ok n → P storage' trial') ∧
        (∀ e, outcome' = .Err e → storage' = storage) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [fuse8_build_retry.loop1] at h
  | succ fuel ih =>
    intro storage scratch trial e0 left searching storage' scratch' trial' outcome' left'
      searching' h
    unfold fuse8_build_retry.loop1 at h
    by_cases hc : (decide (left > 0) && searching) = true
    · simp only [hc, ↓reduceIte, Option.bind_eq_bind] at h
      cases hb : fuse8_build storage trial keys scratch fuel with
      | none => simp [hb] at h
      | some b =>
        obtain ⟨r1, st1, sc1⟩ := b
        cases r1 with
        | Ok n =>
          simp only [hb, Option.bind_some, count_failure, Option.pure_def,
            show ((0 : UInt32) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at h
          have hout := fuse8_retry_loop_idle _ _ _ _ _ _ _ _ h
          simp only [Prod.mk.injEq] at hout
          obtain ⟨rfl, _, rfl, rfl, _, _⟩ := hout
          exact ⟨fun _ _ => hP _ _ _ _ _ _ _ hb, fun e he => by cases he⟩
        | Err e =>
          have hst : st1 = storage := fuse8_build_failure_frame _ _ _ _ _ _ _ _ hb
          subst hst
          obtain ⟨c, hcode⟩ : ∃ c, count_failure (.Err e) fuel = some c := ⟨_, rfl⟩
          simp only [hb, Option.bind_some, hcode, fuse_next_seed, fuse_mix64_eq,
            Option.pure_def] at h
          by_cases hs : (c == 7) = true
          · simp only [hs, ↓reduceIte, Option.bind_some] at h
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ h
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at h
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, _, _, rfl, _, _⟩ := h
      exact ⟨fun n hn => (by cases hn), fun _ _ => rfl⟩

/-- Item 5 (fuse8), success: the configuration `fuse8_build_retry` returns
finds every built key in the returned storage. -/
theorem fuse8_build_retry_sound (storage : Array UInt8) (cfg : Fuse)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (cfg' : Fuse)
    (storage' : Array UInt8) (scratch' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : fuse8_build_retry storage cfg keys scratch attempts fuel =
      some (.Ok cfg', storage', scratch')) :
    ∀ key ∈ keys, ∀ fuel', fuse8_contains storage' cfg' key fuel' = some (.Ok true) := by
  unfold fuse8_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hsound := (fuse8_retry_loop_sound keys
    (fun st trial => ∀ key ∈ keys, ∀ fuel', fuse8_contains st trial key fuel' = some (.Ok true))
    (fun _ _ _ _ _ _ _ hb => (fuse8_build_sound _ _ _ _ _ _ _ _ hk hb).2)
    fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).1
  cases outcome with
  | Ok n =>
    simp only [Result_Fuse_Error.Ok.injEq] at hres
    subst hres
    exact hsound n rfl
  | Err e => simp at hres

/-- Item 5 (fuse8), failure: a failing retry returns the storage unchanged. -/
theorem fuse8_build_retry_failure_frame (storage : Array UInt8) (cfg : Fuse)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (e : Error)
    (storage' : Array UInt8) (scratch' : Array UInt64)
    (h : fuse8_build_retry storage cfg keys scratch attempts fuel =
      some (.Err e, storage', scratch')) :
    storage' = storage := by
  unfold fuse8_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hframe := (fuse8_retry_loop_sound keys (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).2
  cases outcome with
  | Ok n => simp at hres
  | Err e' => exact hframe e' rfl

/-! ### fuse16

The same development for the 16-bit fingerprint width. -/

theorem fuse16_build_inv (storage : Array UInt16) (cfg : Fuse) (keys scratch : Array UInt64)
    (fuel : Nat) (r : Result_u32_Error) (storage' : Array UInt16) (scratch' : Array UInt64)
    (h : fuse16_build storage cfg keys scratch fuel = some (r, storage', scratch')) :
    (∃ e, r = .Err e ∧ storage' = storage) ∨
      (r = .Ok keys.size.toUInt32 ∧ FuseValid cfg ∧ ¬ storage.size.toUInt32 < (cfg.segment_count + 2) * cfg.segment_length ∧
        fuse_solve scratch cfg keys fuel = some (true, scratch') ∧
        ∃ j, fuse16_build.loop1 storage scratch' ((cfg.segment_count + 2) * cfg.segment_length) 0 fuel = some (storage', j)) := by
  unfold fuse16_build at h
  rw [fuse_ready_eq] at h
  by_cases hv : FuseValid cfg
  · by_cases hc : storage.size.toUInt32 < (cfg.segment_count + 2) * cfg.segment_length
    · simp [hv, hc] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨_, rfl, rfl⟩
    · by_cases hw : scratch.size.toUInt32.toUInt64 <
          (cfg.segment_count.toUInt64 + 2) * cfg.segment_length.toUInt64 * 3 + keys.size.toUInt32.toUInt64 * 2
      · simp [hv, hc, hw] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inl ⟨_, rfl, rfl⟩
      · simp only [hv, hc, hw, not_true_eq_false, ↓reduceIte] at h
        cases hsolve : fuse_solve scratch cfg keys fuel with
        | none => simp [hsolve] at h
        | some p =>
          obtain ⟨b, sc1⟩ := p
          cases b
          · simp [hsolve] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .inl ⟨_, rfl, rfl⟩
          · simp only [hsolve, fuse_cells_eq, Option.bind_eq_bind, Option.bind_some,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def] at h
            cases hloop : fuse16_build.loop1 storage sc1 ((cfg.segment_count + 2) * cfg.segment_length) 0 fuel with
            | none => simp [hloop] at h
            | some q =>
              simp only [hloop, Option.bind_some] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .inr ⟨rfl, hv, hc, rfl, _, hloop⟩
  · simp [hv] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl ⟨_, rfl, rfl⟩

/-- The copy loop writes the low 16 bits of every scratch cell in `[i, cells)`
that the storage holds, and nothing else. -/
private theorem fuse16_copy_loop (scratch : Array UInt64) (cells : UInt32) (fuel : Nat) :
    ∀ (storage : Array UInt16) (i : UInt32) (storage' : Array UInt16) (j : UInt32),
      fuse16_build.loop1 storage scratch cells i fuel = some (storage', j) →
      storage'.size = storage.size ∧
        ∀ k, k < storage.size → storage'.getD k 0 =
          if i.toNat ≤ k ∧ k < cells.toNat then (scratch.getD k 0 &&& 65535).toUInt16
          else storage.getD k 0 := by
  induction fuel with
  | zero => intro storage i storage' j h; simp [fuse16_build.loop1] at h
  | succ fuel ih =>
    intro storage i storage' j h
    unfold fuse16_build.loop1 at h
    by_cases hlt : i < cells
    · simp only [hlt, decide_true, ↓reduceIte] at h
      obtain ⟨hsize, hget⟩ := ih _ _ _ _ h
      have hi1 := succ_toNat_of_lt hlt
      have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      rw [Array.size_setIfInBounds] at hsize hget
      refine ⟨hsize, ?_⟩
      intro k hk
      rw [hget k hk]
      by_cases hk1 : (i + 1).toNat ≤ k ∧ k < cells.toNat
      · rw [if_pos hk1, if_pos ⟨by omega, hk1.2⟩]
      · rw [if_neg hk1, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        by_cases hki : i.toNat = k
        · rw [if_pos hki, if_pos (by omega), Option.getD_some, if_pos ⟨by omega, by omega⟩, hki]
        · rw [if_neg hki, ← Array.getD_eq_getD_getElem?, if_neg (by omega)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      intro k _
      rw [UInt32.lt_iff_toNat_lt] at hlt
      rw [if_neg (by omega)]

private theorem trunc16_fuse (a b c : UInt64) :
    (a &&& 65535).toUInt16 ^^^ (b &&& 65535).toUInt16 ^^^ (c &&& 65535).toUInt16 =
      ((a ^^^ b ^^^ c) &&& 65535).toUInt16 := by
  bv_decide (config := { timeout := 120 })

/-- `fuse16_contains` on a valid configuration and a large enough storage is
the three-cell comparison, for every fuel. -/
theorem fuse16_contains_eq (storage : Array UInt16) (cfg : Fuse) (key : UInt64) (fuel : Nat)
    (hv : FuseValid cfg) (hs : ¬ storage.size.toUInt32 < (cfg.segment_count + 2) * cfg.segment_length) :
    fuse16_contains storage cfg key fuel = some (.Ok
      (storage.getD (fuseIndex0 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (fuseIndex1 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (fuseIndex2 cfg (fuseMix (key ^^^ cfg.seed))).toNat 0 ==
        (fuseFingerprint (fuseMix (key ^^^ cfg.seed)) &&& 65535).toUInt16)) := by
  simp [fuse16_contains, fuse_valid_eq, hv, fuse_cells_eq, hs, fuse_mix64_eq, fuse_index0_eq,
    fuse_index1_eq, fuse_index2_eq, fuse_fingerprint_eq]

/-- Item 3 (fuse16): a successful build reports the key count and leaves a
storage in which every built key is found, for every query fuel. -/
theorem fuse16_build_sound (storage : Array UInt16) (cfg : Fuse) (keys scratch : Array UInt64)
    (fuel : Nat) (n : UInt32) (storage' : Array UInt16) (scratch' : Array UInt64)
    (hk : keys.size < 2 ^ 32)
    (h : fuse16_build storage cfg keys scratch fuel = some (.Ok n, storage', scratch')) :
    n = keys.size.toUInt32 ∧
      ∀ key ∈ keys, ∀ fuel', fuse16_contains storage' cfg key fuel' = some (.Ok true) := by
  rcases fuse16_build_inv _ _ _ _ _ _ _ _ h with ⟨e, he, _⟩ | ⟨hn, hv, hs, hsolve, j, hloop⟩
  · cases he
  · refine ⟨by injection hn, ?_⟩
    intro key hmem fuel'
    obtain ⟨hsize, hget⟩ := fuse16_copy_loop _ _ _ _ _ _ _ hloop
    have hsolves := fuse_solve_sound _ _ _ _ _ hk hsolve key hmem
    rw [fuse16_contains_eq storage' cfg key fuel' hv (by rw [hsize]; exact hs)]
    have hfit : ((cfg.segment_count + 2) * cfg.segment_length).toNat ≤ storage.size := by
      have h1 : ¬ storage.size.toUInt32.toNat < ((cfg.segment_count + 2) * cfg.segment_length).toNat := by
        rw [← UInt32.lt_iff_toNat_lt]; exact hs
      have h2 : storage.size.toUInt32.toNat ≤ storage.size := by
        show (UInt32.ofNat _).toNat ≤ _
        rw [UInt32.toNat_ofNat']
        exact Nat.mod_le _ _
      omega
    obtain ⟨h0, h1, h2⟩ := fuseIndex_lt hv (fuseMix (key ^^^ cfg.seed))
    rw [hget _ (by omega), hget _ (by omega), hget _ (by omega),
      if_pos ⟨Nat.zero_le _, by omega⟩, if_pos ⟨Nat.zero_le _, by omega⟩,
      if_pos ⟨Nat.zero_le _, by omega⟩, trunc16_fuse]
    unfold FuseSolves at hsolves
    rw [hsolves]
    simp

/-- Item 4 (fuse16): every failing build (invalid configuration, storage too
small, scratch too small, construction failed) returns the storage unchanged. -/
theorem fuse16_build_failure_frame (storage : Array UInt16) (cfg : Fuse)
    (keys scratch : Array UInt64) (fuel : Nat) (e : Error) (storage' : Array UInt16)
    (scratch' : Array UInt64)
    (h : fuse16_build storage cfg keys scratch fuel = some (.Err e, storage', scratch')) :
    storage' = storage := by
  rcases fuse16_build_inv _ _ _ _ _ _ _ _ h with ⟨_, _, hst⟩ | ⟨hn, _⟩
  · exact hst
  · cases hn

/-! ### Retry (fuse16) -/

private theorem fuse16_retry_loop_idle (storage : Array UInt16) (keys scratch : Array UInt64)
    (trial : Fuse) (outcome : Result_u32_Error) (left : UInt32) (fuel : Nat)
    (out : Array UInt16 × Array UInt64 × Fuse × Result_u32_Error × UInt32 × Bool)
    (h : fuse16_build_retry.loop1 storage keys scratch trial outcome left false fuel = some out) :
    out = (storage, scratch, trial, outcome, left, false) := by
  cases fuel with
  | zero => simp [fuse16_build_retry.loop1] at h
  | succ fuel => simpa [fuse16_build_retry.loop1] using h.symm

/-- The retry loop, started from a failed outcome: a final `Ok` outcome
comes from a successful build of the final trial configuration (abstracted
as `P`), and a final `Err` outcome leaves the storage as it was. -/
private theorem fuse16_retry_loop_sound (keys : Array UInt64) (P : Array UInt16 → Fuse → Prop)
    (hP : ∀ st trial sc fuel n st1 sc1,
      fuse16_build st trial keys sc fuel = some (.Ok n, st1, sc1) → P st1 trial)
    (fuel : Nat) :
    ∀ (storage : Array UInt16) (scratch : Array UInt64) (trial : Fuse) (e0 : Error)
      (left : UInt32) (searching : Bool) (storage' : Array UInt16) (scratch' : Array UInt64)
      (trial' : Fuse) (outcome' : Result_u32_Error) (left' : UInt32) (searching' : Bool),
      fuse16_build_retry.loop1 storage keys scratch trial (.Err e0) left searching fuel =
        some (storage', scratch', trial', outcome', left', searching') →
      (∀ n, outcome' = .Ok n → P storage' trial') ∧
        (∀ e, outcome' = .Err e → storage' = storage) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [fuse16_build_retry.loop1] at h
  | succ fuel ih =>
    intro storage scratch trial e0 left searching storage' scratch' trial' outcome' left'
      searching' h
    unfold fuse16_build_retry.loop1 at h
    by_cases hc : (decide (left > 0) && searching) = true
    · simp only [hc, ↓reduceIte, Option.bind_eq_bind] at h
      cases hb : fuse16_build storage trial keys scratch fuel with
      | none => simp [hb] at h
      | some b =>
        obtain ⟨r1, st1, sc1⟩ := b
        cases r1 with
        | Ok n =>
          simp only [hb, Option.bind_some, count_failure, Option.pure_def,
            show ((0 : UInt32) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at h
          have hout := fuse16_retry_loop_idle _ _ _ _ _ _ _ _ h
          simp only [Prod.mk.injEq] at hout
          obtain ⟨rfl, _, rfl, rfl, _, _⟩ := hout
          exact ⟨fun _ _ => hP _ _ _ _ _ _ _ hb, fun e he => by cases he⟩
        | Err e =>
          have hst : st1 = storage := fuse16_build_failure_frame _ _ _ _ _ _ _ _ hb
          subst hst
          obtain ⟨c, hcode⟩ : ∃ c, count_failure (.Err e) fuel = some c := ⟨_, rfl⟩
          simp only [hb, Option.bind_some, hcode, fuse_next_seed, fuse_mix64_eq,
            Option.pure_def] at h
          by_cases hs : (c == 7) = true
          · simp only [hs, ↓reduceIte, Option.bind_some] at h
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ h
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at h
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, _, _, rfl, _, _⟩ := h
      exact ⟨fun n hn => (by cases hn), fun _ _ => rfl⟩

/-- Item 5 (fuse16), success: the configuration `fuse16_build_retry` returns
finds every built key in the returned storage. -/
theorem fuse16_build_retry_sound (storage : Array UInt16) (cfg : Fuse)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (cfg' : Fuse)
    (storage' : Array UInt16) (scratch' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : fuse16_build_retry storage cfg keys scratch attempts fuel =
      some (.Ok cfg', storage', scratch')) :
    ∀ key ∈ keys, ∀ fuel', fuse16_contains storage' cfg' key fuel' = some (.Ok true) := by
  unfold fuse16_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hsound := (fuse16_retry_loop_sound keys
    (fun st trial => ∀ key ∈ keys, ∀ fuel', fuse16_contains st trial key fuel' = some (.Ok true))
    (fun _ _ _ _ _ _ _ hb => (fuse16_build_sound _ _ _ _ _ _ _ _ hk hb).2)
    fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).1
  cases outcome with
  | Ok n =>
    simp only [Result_Fuse_Error.Ok.injEq] at hres
    subst hres
    exact hsound n rfl
  | Err e => simp at hres

/-- Item 5 (fuse16), failure: a failing retry returns the storage unchanged. -/
theorem fuse16_build_retry_failure_frame (storage : Array UInt16) (cfg : Fuse)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (e : Error)
    (storage' : Array UInt16) (scratch' : Array UInt64)
    (h : fuse16_build_retry storage cfg keys scratch attempts fuel =
      some (.Err e, storage', scratch')) :
    storage' = storage := by
  unfold fuse16_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hframe := (fuse16_retry_loop_sound keys (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).2
  cases outcome with
  | Ok n => simp at hres
  | Err e' => exact hframe e' rfl

end Oak.Stdlib.ProbabilisticFilters
