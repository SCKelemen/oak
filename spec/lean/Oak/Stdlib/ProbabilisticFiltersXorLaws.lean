import Oak.Stdlib.ProbabilisticFiltersExtracted
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.ProbabilisticFiltersXorLaws — laws of the extracted xor filters

`ProbabilisticFiltersExtracted.lean` is generated from
`stdlib/probabilistic/filters.oak` and `filters_xor.oak` (xor8/xor16 filters,
Graf and Lemire 2020, https://arxiv.org/abs/1912.08258). Every theorem here
is universally quantified and is about the extracted definitions; nothing is
a hand model and nothing is decided on test vectors. The extractor and
compiler correspondence of `docs/spec/95-extraction.md` remains trusted.

The loop-free helpers are restated once in closed form (`xorMix`,
`xorReduce`, `xorIndex0/1/2`, `xorFingerprint`), each tied to its extracted
function by a `rfl` equation (`xor_mix64_eq`, `xor_reduce32_eq`, `xor_index0_eq`, ...).
`XorValid cfg` is `0 < cfg.block ∧ cfg.block ≤ XOR_MAX_BLOCK`, exactly the
guard `xor_valid` computes (`xor_valid_iff`).

What is proved:

* `xor_index_bounds`: for a valid configuration the three probe indices lie
  in `[0, block)`, `[block, 2 block)`, `[2 block, 3 block)`, and
  `xor_cells cfg = 3 * block` without `u32` wrap.
* `xor_verify_sound`: `xor_verify` returns the solution span unchanged, and
  returns `true` only if every key's three cells xor to its fingerprint
  (`XorSolves`), for `keys.size < 2 ^ 32`.
* `xor_solve_sound`: `xor_solve` returns `true` only with a scratch span that
  passed `xor_verify`. Nothing is proved about the peeling loops themselves.
* `xor8_build_sound` / `xor16_build_sound` (no false negatives): a build that
  returns `Ok n` has `n = keys.size.toUInt32`, and every built key is then
  reported present by `xor8_contains` / `xor16_contains`, for every fuel.
* `xor8_build_failure_frame` / `xor16_build_failure_frame`: a build that
  returns `Err` (any of the four error paths) returns the storage unchanged.
* `xor8_build_retry_sound` / `xor16_build_retry_sound` and
  `xor8_build_retry_failure_frame` / `xor16_build_retry_failure_frame`: the
  same two facts for the reseeding retry loop, under the configuration it
  returns.

What is not proved: termination or fuel adequacy of any loop (all results are
conditional on the call returning `some`), that peeling succeeds or how often
(construction is certified by `xor_verify`, not shown complete), that a
successful build leaves cells outside `[0, 3 block)` untouched, anything about
the scratch span contents, and any false-positive rate.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-! ## Closed forms of the loop-free helpers -/

/-- The SplitMix64 finalizer computed by the extracted `mix64`. -/
def xorMix (x : UInt64) : UInt64 :=
  let z : UInt64 := (x ^^^ (x >>> 30)) * 13787848793156543929
  let z : UInt64 := (z ^^^ (z >>> 27)) * 10723151780598845931
  z ^^^ (z >>> 31)

/-- `mix64` is total and fuel-independent. -/
theorem xor_mix64_eq (x : UInt64) (fuel : Nat) : mix64 x fuel = some (xorMix x) := rfl

/-- The multiply-shift range reduction computed by the extracted `reduce32`. -/
def xorReduce (x n : UInt32) : UInt32 := ((x.toUInt64 * n.toUInt64) >>> 32).toUInt32

theorem xor_reduce32_eq (x n : UInt32) (fuel : Nat) : reduce32 x n fuel = some (xorReduce x n) := rfl

/-- The three cell indices and the fingerprint of a mixed hash, as the
extracted `xor_index0`/`xor_index1`/`xor_index2`/`xor_fingerprint` compute
them. -/
def xorIndex0 (cfg : Xor) (h : UInt64) : UInt32 := xorReduce h.toUInt32 cfg.block

def xorIndex1 (cfg : Xor) (h : UInt64) : UInt32 :=
  xorReduce ((h <<< 21) ||| (h >>> 43)).toUInt32 cfg.block + cfg.block

def xorIndex2 (cfg : Xor) (h : UInt64) : UInt32 :=
  xorReduce ((h <<< 42) ||| (h >>> 22)).toUInt32 cfg.block + cfg.block + cfg.block

def xorFingerprint (h : UInt64) : UInt64 := h ^^^ (h >>> 32)

theorem xor_index0_eq (cfg : Xor) (h : UInt64) (fuel : Nat) :
    xor_index0 cfg h fuel = some (xorIndex0 cfg h) := rfl

theorem xor_index1_eq (cfg : Xor) (h : UInt64) (fuel : Nat) :
    xor_index1 cfg h fuel = some (xorIndex1 cfg h) := rfl

theorem xor_index2_eq (cfg : Xor) (h : UInt64) (fuel : Nat) :
    xor_index2 cfg h fuel = some (xorIndex2 cfg h) := rfl

theorem xor_fingerprint_eq (h : UInt64) (fuel : Nat) :
    xor_fingerprint h fuel = some (xorFingerprint h) := rfl

theorem xor_cells_eq (cfg : Xor) (fuel : Nat) : xor_cells cfg fuel = some (cfg.block * 3) := rfl

/-- A valid xor configuration: a nonzero block of at most `XOR_MAX_BLOCK`
(`0x55555555`) cells, so that `3 * block` fits `u32`. -/
def XorValid (cfg : Xor) : Prop := 0 < cfg.block ∧ cfg.block ≤ XOR_MAX_BLOCK

instance (cfg : Xor) : Decidable (XorValid cfg) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem xor_valid_eq (cfg : Xor) (fuel : Nat) :
    xor_valid cfg fuel = some (decide (XorValid cfg)) := by
  have hb : (decide (cfg.block > 0) && decide (cfg.block ≤ XOR_MAX_BLOCK)) =
      decide (XorValid cfg) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff (p := XorValid cfg), Bool.and_eq_true,
      decide_eq_true_iff, decide_eq_true_iff]
    exact Iff.rfl
  unfold xor_valid
  rw [hb]
  rfl

theorem xor_valid_iff (cfg : Xor) (fuel : Nat) :
    xor_valid cfg fuel = some true ↔ XorValid cfg := by
  simp [xor_valid_eq]

theorem XorValid.toNat {cfg : Xor} (hv : XorValid cfg) :
    0 < cfg.block.toNat ∧ cfg.block.toNat ≤ 1431655765 := by
  obtain ⟨h0, h1⟩ := hv
  exact ⟨UInt32.lt_iff_toNat_lt.mp h0, UInt32.le_iff_toNat_le.mp h1⟩

/-! ## Index bounds -/

/-- Multiply-shift reduction lands strictly below a nonzero bound. -/
theorem xorReduce_lt (x n : UInt32) (hn : 0 < n.toNat) : (xorReduce x n).toNat < n.toNat := by
  unfold xorReduce
  have hx := x.toNat_lt
  have hnn := n.toNat_lt
  have hmul : x.toNat * n.toNat < 4294967296 * n.toNat :=
    Nat.mul_lt_mul_of_pos_right (by omega) hn
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul,
    UInt32.toNat_toUInt64]
  rw [show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
  have hfit : x.toNat * n.toNat < 2 ^ 64 := by
    have : 4294967296 * n.toNat ≤ 4294967296 * 4294967296 := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt hfit]
  have h2 : x.toNat * n.toNat / 2 ^ 32 < n.toNat := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  have : x.toNat * n.toNat / 2 ^ 32 % 2 ^ 32 ≤ x.toNat * n.toNat / 2 ^ 32 := Nat.mod_le _ _
  omega

theorem xorCells_toNat {cfg : Xor} (hv : XorValid cfg) :
    (cfg.block * 3).toNat = 3 * cfg.block.toNat := by
  have := hv.toNat
  rw [UInt32.toNat_mul, show (3 : UInt32).toNat = 3 by decide]
  omega

theorem xorIndex0_lt {cfg : Xor} (hv : XorValid cfg) (h : UInt64) :
    (xorIndex0 cfg h).toNat < cfg.block.toNat :=
  xorReduce_lt _ _ hv.toNat.1

theorem xorIndex1_bounds {cfg : Xor} (hv : XorValid cfg) (h : UInt64) :
    cfg.block.toNat ≤ (xorIndex1 cfg h).toNat ∧
      (xorIndex1 cfg h).toNat < 2 * cfg.block.toNat := by
  have hb := hv.toNat
  have hr := xorReduce_lt ((h <<< 21) ||| (h >>> 43)).toUInt32 cfg.block hb.1
  unfold xorIndex1
  rw [UInt32.toNat_add]
  omega

theorem xorIndex2_bounds {cfg : Xor} (hv : XorValid cfg) (h : UInt64) :
    2 * cfg.block.toNat ≤ (xorIndex2 cfg h).toNat ∧
      (xorIndex2 cfg h).toNat < 3 * cfg.block.toNat := by
  have hb := hv.toNat
  have hr := xorReduce_lt ((h <<< 42) ||| (h >>> 22)).toUInt32 cfg.block hb.1
  unfold xorIndex2
  rw [UInt32.toNat_add, UInt32.toNat_add]
  omega

/-- Item 1, stated on the extracted functions: for a valid configuration the
three probes fall in three disjoint blocks, all below `xor_cells cfg`, and
`xor_cells cfg` is `3 * block` without `u32` wrap. -/
theorem xor_index_bounds (cfg : Xor) (h : UInt64) (fuel : Nat) (hv : XorValid cfg) :
    ∃ i0 i1 i2 cells,
      xor_index0 cfg h fuel = some i0 ∧ xor_index1 cfg h fuel = some i1 ∧
      xor_index2 cfg h fuel = some i2 ∧ xor_cells cfg fuel = some cells ∧
      cells.toNat = 3 * cfg.block.toNat ∧
      i0.toNat < cfg.block.toNat ∧
      cfg.block.toNat ≤ i1.toNat ∧ i1.toNat < 2 * cfg.block.toNat ∧
      2 * cfg.block.toNat ≤ i2.toNat ∧ i2.toNat < 3 * cfg.block.toNat ∧
      i0 < cells ∧ i1 < cells ∧ i2 < cells := by
  have h0 := xorIndex0_lt hv h
  have h1 := xorIndex1_bounds hv h
  have h2 := xorIndex2_bounds hv h
  have hc := xorCells_toNat hv
  refine ⟨_, _, _, _, xor_index0_eq cfg h fuel, xor_index1_eq cfg h fuel,
    xor_index2_eq cfg h fuel, xor_cells_eq cfg fuel, hc, h0, h1.1, h1.2, h2.1, h2.2, ?_, ?_, ?_⟩ <;>
  · rw [UInt32.lt_iff_toNat_lt]; omega

/-! ## `xor_verify` soundness -/

/-- The xor of the three solution cells of `key` equals its fingerprint, all
at full 64-bit width (the form `xor_verify` checks on the scratch solution). -/
def XorSolves (solution : Array UInt64) (cfg : Xor) (key : UInt64) : Prop :=
  solution.getD (xorIndex0 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ^^^
      solution.getD (xorIndex1 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ^^^
      solution.getD (xorIndex2 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 =
    xorFingerprint (xorMix (key ^^^ cfg.seed))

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
private theorem xor_verify_loop_sound (solution : Array UInt64) (cfg : Xor)
    (keys : Array UInt64) (hk : keys.size < 2 ^ 32) (fuel : Nat) :
    ∀ (good : Bool) (i j : UInt32),
      xor_verify.loop1 solution cfg keys good i fuel = some (true, j) →
      good = true ∧
        ∀ k, i.toNat ≤ k → k < keys.size → XorSolves solution cfg (keys.getD k 0) := by
  have hsz : keys.size.toUInt32.toNat = keys.size := toUInt32_toNat_of_lt _ hk
  induction fuel with
  | zero => intro good i j h; simp [xor_verify.loop1] at h
  | succ fuel ih =>
    intro good i j h
    unfold xor_verify.loop1 at h
    by_cases hc : (decide (i < keys.size.toUInt32) && good) = true
    · simp only [hc, ↓reduceIte, xor_mix64_eq, xor_index0_eq, xor_index1_eq, xor_index2_eq,
        xor_fingerprint_eq, Option.bind_eq_bind, Option.bind_some] at h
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

/-- Item 2: `xor_verify` returns its solution unchanged, and answers `true`
only when every key's three cells xor to its fingerprint. -/
theorem xor_verify_sound (solution : Array UInt64) (cfg : Xor) (keys : Array UInt64)
    (fuel : Nat) (solution' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : xor_verify solution cfg keys fuel = some (true, solution')) :
    solution' = solution ∧ ∀ key ∈ keys, XorSolves solution cfg key := by
  unfold xor_verify at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨good, j⟩, hloop, hgood, hsol⟩ := h
  simp only at hgood
  subst hgood
  refine ⟨hsol.symm, ?_⟩
  intro key hmem
  obtain ⟨k, hks, rfl⟩ := Array.mem_iff_getElem.mp hmem
  have := (xor_verify_loop_sound solution cfg keys hk fuel _ _ _ hloop).2 k (Nat.zero_le _) hks
  simpa [hks] using this

/-- `xor_solve` answers `true` only through `xor_verify`: whatever the peeling
loops left in the scratch span, the returned span passed verification. -/
theorem xor_solve_sound (scratch : Array UInt64) (cfg : Xor) (keys : Array UInt64)
    (fuel : Nat) (scratch' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : xor_solve scratch cfg keys fuel = some (true, scratch')) :
    ∀ key ∈ keys, XorSolves scratch' cfg key := by
  unfold xor_solve at h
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
    have hver' : xor_verify w.fst cfg keys fuel = some (true, scratch') := by
      rw [hver, ← hv1, ← hv2]
    obtain ⟨heq, hall⟩ := xor_verify_sound _ cfg keys fuel scratch' hk hver'
    rw [heq]
    exact hall

/-! ## Build soundness -/

private theorem xor_ready_eq (available : UInt32) (cfg : Xor) (keys : Array UInt64)
    (scratch_available : UInt32) (fuel : Nat) :
    xor_ready available cfg keys scratch_available fuel =
      some (if ¬ XorValid cfg then 1
        else if available < cfg.block * 3 then 2
        else if scratch_available.toUInt64 <
            cfg.block.toUInt64 * 9 + keys.size.toUInt32.toUInt64 * 2 then 6
        else 0) := by
  by_cases hv : XorValid cfg <;> by_cases hc : available < cfg.block * 3 <;>
    by_cases hw : scratch_available.toUInt64 <
      cfg.block.toUInt64 * 9 + keys.size.toUInt32.toUInt64 * 2 <;>
    simp [xor_ready, xor_valid_eq, xor_cells_eq, xor_scratch_words, hv, hc, hw]

/-! ### xor8 -/

theorem xor8_build_inv (storage : Array UInt8) (cfg : Xor) (keys scratch : Array UInt64)
    (fuel : Nat) (r : Result_u32_Error) (storage' : Array UInt8) (scratch' : Array UInt64)
    (h : xor8_build storage cfg keys scratch fuel = some (r, storage', scratch')) :
    (∃ e, r = .Err e ∧ storage' = storage) ∨
      (r = .Ok keys.size.toUInt32 ∧ XorValid cfg ∧ ¬ storage.size.toUInt32 < cfg.block * 3 ∧
        xor_solve scratch cfg keys fuel = some (true, scratch') ∧
        ∃ j, xor8_build.loop1 storage scratch' (cfg.block * 3) 0 fuel = some (storage', j)) := by
  unfold xor8_build at h
  rw [xor_ready_eq] at h
  by_cases hv : XorValid cfg
  · by_cases hc : storage.size.toUInt32 < cfg.block * 3
    · simp [hv, hc] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨_, rfl, rfl⟩
    · by_cases hw : scratch.size.toUInt32.toUInt64 <
          cfg.block.toUInt64 * 9 + keys.size.toUInt32.toUInt64 * 2
      · simp [hv, hc, hw] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inl ⟨_, rfl, rfl⟩
      · simp only [hv, hc, hw, not_true_eq_false, ↓reduceIte] at h
        cases hsolve : xor_solve scratch cfg keys fuel with
        | none => simp [hsolve] at h
        | some p =>
          obtain ⟨b, sc1⟩ := p
          cases b
          · simp [hsolve] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .inl ⟨_, rfl, rfl⟩
          · simp only [hsolve, xor_cells_eq, Option.bind_eq_bind, Option.bind_some,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def] at h
            cases hloop : xor8_build.loop1 storage sc1 (cfg.block * 3) 0 fuel with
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
private theorem xor8_copy_loop (scratch : Array UInt64) (cells : UInt32) (fuel : Nat) :
    ∀ (storage : Array UInt8) (i : UInt32) (storage' : Array UInt8) (j : UInt32),
      xor8_build.loop1 storage scratch cells i fuel = some (storage', j) →
      storage'.size = storage.size ∧
        ∀ k, k < storage.size → storage'.getD k 0 =
          if i.toNat ≤ k ∧ k < cells.toNat then (scratch.getD k 0 &&& 255).toUInt8
          else storage.getD k 0 := by
  induction fuel with
  | zero => intro storage i storage' j h; simp [xor8_build.loop1] at h
  | succ fuel ih =>
    intro storage i storage' j h
    unfold xor8_build.loop1 at h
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

private theorem trunc8_xor (a b c : UInt64) :
    (a &&& 255).toUInt8 ^^^ (b &&& 255).toUInt8 ^^^ (c &&& 255).toUInt8 =
      ((a ^^^ b ^^^ c) &&& 255).toUInt8 := by
  bv_decide (config := { timeout := 120 })

/-- `xor8_contains` on a valid configuration and a large enough storage is
the three-cell comparison, for every fuel. -/
theorem xor8_contains_eq (storage : Array UInt8) (cfg : Xor) (key : UInt64) (fuel : Nat)
    (hv : XorValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.block * 3) :
    xor8_contains storage cfg key fuel = some (.Ok
      (storage.getD (xorIndex0 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (xorIndex1 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (xorIndex2 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ==
        (xorFingerprint (xorMix (key ^^^ cfg.seed)) &&& 255).toUInt8)) := by
  simp [xor8_contains, xor_valid_eq, hv, xor_cells_eq, hs, xor_mix64_eq, xor_index0_eq,
    xor_index1_eq, xor_index2_eq, xor_fingerprint_eq]

/-- Item 3 (xor8): a successful build reports the key count and leaves a
storage in which every built key is found, for every query fuel. -/
theorem xor8_build_sound (storage : Array UInt8) (cfg : Xor) (keys scratch : Array UInt64)
    (fuel : Nat) (n : UInt32) (storage' : Array UInt8) (scratch' : Array UInt64)
    (hk : keys.size < 2 ^ 32)
    (h : xor8_build storage cfg keys scratch fuel = some (.Ok n, storage', scratch')) :
    n = keys.size.toUInt32 ∧
      ∀ key ∈ keys, ∀ fuel', xor8_contains storage' cfg key fuel' = some (.Ok true) := by
  rcases xor8_build_inv _ _ _ _ _ _ _ _ h with ⟨e, he, _⟩ | ⟨hn, hv, hs, hsolve, j, hloop⟩
  · cases he
  · refine ⟨by injection hn, ?_⟩
    intro key hmem fuel'
    obtain ⟨hsize, hget⟩ := xor8_copy_loop _ _ _ _ _ _ _ hloop
    have hsolves := xor_solve_sound _ _ _ _ _ hk hsolve key hmem
    rw [xor8_contains_eq storage' cfg key fuel' hv (by rw [hsize]; exact hs)]
    have hcells := xorCells_toNat hv
    have hfit : (cfg.block * 3).toNat ≤ storage.size := by
      have h1 : ¬ storage.size.toUInt32.toNat < (cfg.block * 3).toNat := by
        rw [← UInt32.lt_iff_toNat_lt]; exact hs
      have h2 : storage.size.toUInt32.toNat ≤ storage.size := by
        show (UInt32.ofNat _).toNat ≤ _
        rw [UInt32.toNat_ofNat']
        exact Nat.mod_le _ _
      omega
    have h0 := xorIndex0_lt hv (xorMix (key ^^^ cfg.seed))
    have h1 := xorIndex1_bounds hv (xorMix (key ^^^ cfg.seed))
    have h2 := xorIndex2_bounds hv (xorMix (key ^^^ cfg.seed))
    rw [hget _ (by omega), hget _ (by omega), hget _ (by omega),
      if_pos ⟨Nat.zero_le _, by omega⟩, if_pos ⟨Nat.zero_le _, by omega⟩,
      if_pos ⟨Nat.zero_le _, by omega⟩, trunc8_xor]
    unfold XorSolves at hsolves
    rw [hsolves]
    simp

/-- Item 4 (xor8): every failing build (invalid configuration, storage too
small, scratch too small, construction failed) returns the storage unchanged. -/
theorem xor8_build_failure_frame (storage : Array UInt8) (cfg : Xor)
    (keys scratch : Array UInt64) (fuel : Nat) (e : Error) (storage' : Array UInt8)
    (scratch' : Array UInt64)
    (h : xor8_build storage cfg keys scratch fuel = some (.Err e, storage', scratch')) :
    storage' = storage := by
  rcases xor8_build_inv _ _ _ _ _ _ _ _ h with ⟨_, _, hst⟩ | ⟨hn, _⟩
  · exact hst
  · cases hn

/-! ### Retry (xor8) -/

private theorem xor8_retry_loop_idle (storage : Array UInt8) (keys scratch : Array UInt64)
    (trial : Xor) (outcome : Result_u32_Error) (left : UInt32) (fuel : Nat)
    (out : Array UInt8 × Array UInt64 × Xor × Result_u32_Error × UInt32 × Bool)
    (h : xor8_build_retry.loop1 storage keys scratch trial outcome left false fuel = some out) :
    out = (storage, scratch, trial, outcome, left, false) := by
  cases fuel with
  | zero => simp [xor8_build_retry.loop1] at h
  | succ fuel => simpa [xor8_build_retry.loop1] using h.symm

/-- The retry loop, started from a failed outcome: a final `Ok` outcome
comes from a successful build of the final trial configuration (abstracted
as `P`), and a final `Err` outcome leaves the storage as it was. -/
private theorem xor8_retry_loop_sound (keys : Array UInt64) (P : Array UInt8 → Xor → Prop)
    (hP : ∀ st trial sc fuel n st1 sc1,
      xor8_build st trial keys sc fuel = some (.Ok n, st1, sc1) → P st1 trial)
    (fuel : Nat) :
    ∀ (storage : Array UInt8) (scratch : Array UInt64) (trial : Xor) (e0 : Error)
      (left : UInt32) (searching : Bool) (storage' : Array UInt8) (scratch' : Array UInt64)
      (trial' : Xor) (outcome' : Result_u32_Error) (left' : UInt32) (searching' : Bool),
      xor8_build_retry.loop1 storage keys scratch trial (.Err e0) left searching fuel =
        some (storage', scratch', trial', outcome', left', searching') →
      (∀ n, outcome' = .Ok n → P storage' trial') ∧
        (∀ e, outcome' = .Err e → storage' = storage) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [xor8_build_retry.loop1] at h
  | succ fuel ih =>
    intro storage scratch trial e0 left searching storage' scratch' trial' outcome' left'
      searching' h
    unfold xor8_build_retry.loop1 at h
    by_cases hc : (decide (left > 0) && searching) = true
    · simp only [hc, ↓reduceIte, Option.bind_eq_bind] at h
      cases hb : xor8_build storage trial keys scratch fuel with
      | none => simp [hb] at h
      | some b =>
        obtain ⟨r1, st1, sc1⟩ := b
        cases r1 with
        | Ok n =>
          simp only [hb, Option.bind_some, count_failure, Option.pure_def,
            show ((0 : UInt32) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at h
          have hout := xor8_retry_loop_idle _ _ _ _ _ _ _ _ h
          simp only [Prod.mk.injEq] at hout
          obtain ⟨rfl, _, rfl, rfl, _, _⟩ := hout
          exact ⟨fun _ _ => hP _ _ _ _ _ _ _ hb, fun e he => by cases he⟩
        | Err e =>
          have hst : st1 = storage := xor8_build_failure_frame _ _ _ _ _ _ _ _ hb
          subst hst
          obtain ⟨c, hcode⟩ : ∃ c, count_failure (.Err e) fuel = some c := ⟨_, rfl⟩
          simp only [hb, Option.bind_some, hcode, xor_next_seed, xor_mix64_eq,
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

/-- Item 5 (xor8), success: the configuration `xor8_build_retry` returns
finds every built key in the returned storage. -/
theorem xor8_build_retry_sound (storage : Array UInt8) (cfg : Xor)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (cfg' : Xor)
    (storage' : Array UInt8) (scratch' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : xor8_build_retry storage cfg keys scratch attempts fuel =
      some (.Ok cfg', storage', scratch')) :
    ∀ key ∈ keys, ∀ fuel', xor8_contains storage' cfg' key fuel' = some (.Ok true) := by
  unfold xor8_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hsound := (xor8_retry_loop_sound keys
    (fun st trial => ∀ key ∈ keys, ∀ fuel', xor8_contains st trial key fuel' = some (.Ok true))
    (fun _ _ _ _ _ _ _ hb => (xor8_build_sound _ _ _ _ _ _ _ _ hk hb).2)
    fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).1
  cases outcome with
  | Ok n =>
    simp only [Result_Xor_Error.Ok.injEq] at hres
    subst hres
    exact hsound n rfl
  | Err e => simp at hres

/-- Item 5 (xor8), failure: a failing retry returns the storage unchanged. -/
theorem xor8_build_retry_failure_frame (storage : Array UInt8) (cfg : Xor)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (e : Error)
    (storage' : Array UInt8) (scratch' : Array UInt64)
    (h : xor8_build_retry storage cfg keys scratch attempts fuel =
      some (.Err e, storage', scratch')) :
    storage' = storage := by
  unfold xor8_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hframe := (xor8_retry_loop_sound keys (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).2
  cases outcome with
  | Ok n => simp at hres
  | Err e' => exact hframe e' rfl

/-! ### xor16

The same development for the 16-bit fingerprint width. -/

theorem xor16_build_inv (storage : Array UInt16) (cfg : Xor) (keys scratch : Array UInt64)
    (fuel : Nat) (r : Result_u32_Error) (storage' : Array UInt16) (scratch' : Array UInt64)
    (h : xor16_build storage cfg keys scratch fuel = some (r, storage', scratch')) :
    (∃ e, r = .Err e ∧ storage' = storage) ∨
      (r = .Ok keys.size.toUInt32 ∧ XorValid cfg ∧ ¬ storage.size.toUInt32 < cfg.block * 3 ∧
        xor_solve scratch cfg keys fuel = some (true, scratch') ∧
        ∃ j, xor16_build.loop1 storage scratch' (cfg.block * 3) 0 fuel = some (storage', j)) := by
  unfold xor16_build at h
  rw [xor_ready_eq] at h
  by_cases hv : XorValid cfg
  · by_cases hc : storage.size.toUInt32 < cfg.block * 3
    · simp [hv, hc] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨_, rfl, rfl⟩
    · by_cases hw : scratch.size.toUInt32.toUInt64 <
          cfg.block.toUInt64 * 9 + keys.size.toUInt32.toUInt64 * 2
      · simp [hv, hc, hw] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inl ⟨_, rfl, rfl⟩
      · simp only [hv, hc, hw, not_true_eq_false, ↓reduceIte] at h
        cases hsolve : xor_solve scratch cfg keys fuel with
        | none => simp [hsolve] at h
        | some p =>
          obtain ⟨b, sc1⟩ := p
          cases b
          · simp [hsolve] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .inl ⟨_, rfl, rfl⟩
          · simp only [hsolve, xor_cells_eq, Option.bind_eq_bind, Option.bind_some,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def] at h
            cases hloop : xor16_build.loop1 storage sc1 (cfg.block * 3) 0 fuel with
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
private theorem xor16_copy_loop (scratch : Array UInt64) (cells : UInt32) (fuel : Nat) :
    ∀ (storage : Array UInt16) (i : UInt32) (storage' : Array UInt16) (j : UInt32),
      xor16_build.loop1 storage scratch cells i fuel = some (storage', j) →
      storage'.size = storage.size ∧
        ∀ k, k < storage.size → storage'.getD k 0 =
          if i.toNat ≤ k ∧ k < cells.toNat then (scratch.getD k 0 &&& 65535).toUInt16
          else storage.getD k 0 := by
  induction fuel with
  | zero => intro storage i storage' j h; simp [xor16_build.loop1] at h
  | succ fuel ih =>
    intro storage i storage' j h
    unfold xor16_build.loop1 at h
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

private theorem trunc16_xor (a b c : UInt64) :
    (a &&& 65535).toUInt16 ^^^ (b &&& 65535).toUInt16 ^^^ (c &&& 65535).toUInt16 =
      ((a ^^^ b ^^^ c) &&& 65535).toUInt16 := by
  bv_decide (config := { timeout := 120 })

/-- `xor16_contains` on a valid configuration and a large enough storage is
the three-cell comparison, for every fuel. -/
theorem xor16_contains_eq (storage : Array UInt16) (cfg : Xor) (key : UInt64) (fuel : Nat)
    (hv : XorValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.block * 3) :
    xor16_contains storage cfg key fuel = some (.Ok
      (storage.getD (xorIndex0 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (xorIndex1 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ^^^
        storage.getD (xorIndex2 cfg (xorMix (key ^^^ cfg.seed))).toNat 0 ==
        (xorFingerprint (xorMix (key ^^^ cfg.seed)) &&& 65535).toUInt16)) := by
  simp [xor16_contains, xor_valid_eq, hv, xor_cells_eq, hs, xor_mix64_eq, xor_index0_eq,
    xor_index1_eq, xor_index2_eq, xor_fingerprint_eq]

/-- Item 3 (xor16): a successful build reports the key count and leaves a
storage in which every built key is found, for every query fuel. -/
theorem xor16_build_sound (storage : Array UInt16) (cfg : Xor) (keys scratch : Array UInt64)
    (fuel : Nat) (n : UInt32) (storage' : Array UInt16) (scratch' : Array UInt64)
    (hk : keys.size < 2 ^ 32)
    (h : xor16_build storage cfg keys scratch fuel = some (.Ok n, storage', scratch')) :
    n = keys.size.toUInt32 ∧
      ∀ key ∈ keys, ∀ fuel', xor16_contains storage' cfg key fuel' = some (.Ok true) := by
  rcases xor16_build_inv _ _ _ _ _ _ _ _ h with ⟨e, he, _⟩ | ⟨hn, hv, hs, hsolve, j, hloop⟩
  · cases he
  · refine ⟨by injection hn, ?_⟩
    intro key hmem fuel'
    obtain ⟨hsize, hget⟩ := xor16_copy_loop _ _ _ _ _ _ _ hloop
    have hsolves := xor_solve_sound _ _ _ _ _ hk hsolve key hmem
    rw [xor16_contains_eq storage' cfg key fuel' hv (by rw [hsize]; exact hs)]
    have hcells := xorCells_toNat hv
    have hfit : (cfg.block * 3).toNat ≤ storage.size := by
      have h1 : ¬ storage.size.toUInt32.toNat < (cfg.block * 3).toNat := by
        rw [← UInt32.lt_iff_toNat_lt]; exact hs
      have h2 : storage.size.toUInt32.toNat ≤ storage.size := by
        show (UInt32.ofNat _).toNat ≤ _
        rw [UInt32.toNat_ofNat']
        exact Nat.mod_le _ _
      omega
    have h0 := xorIndex0_lt hv (xorMix (key ^^^ cfg.seed))
    have h1 := xorIndex1_bounds hv (xorMix (key ^^^ cfg.seed))
    have h2 := xorIndex2_bounds hv (xorMix (key ^^^ cfg.seed))
    rw [hget _ (by omega), hget _ (by omega), hget _ (by omega),
      if_pos ⟨Nat.zero_le _, by omega⟩, if_pos ⟨Nat.zero_le _, by omega⟩,
      if_pos ⟨Nat.zero_le _, by omega⟩, trunc16_xor]
    unfold XorSolves at hsolves
    rw [hsolves]
    simp

/-- Item 4 (xor16): every failing build (invalid configuration, storage too
small, scratch too small, construction failed) returns the storage unchanged. -/
theorem xor16_build_failure_frame (storage : Array UInt16) (cfg : Xor)
    (keys scratch : Array UInt64) (fuel : Nat) (e : Error) (storage' : Array UInt16)
    (scratch' : Array UInt64)
    (h : xor16_build storage cfg keys scratch fuel = some (.Err e, storage', scratch')) :
    storage' = storage := by
  rcases xor16_build_inv _ _ _ _ _ _ _ _ h with ⟨_, _, hst⟩ | ⟨hn, _⟩
  · exact hst
  · cases hn

/-! ### Retry (xor16) -/

private theorem xor16_retry_loop_idle (storage : Array UInt16) (keys scratch : Array UInt64)
    (trial : Xor) (outcome : Result_u32_Error) (left : UInt32) (fuel : Nat)
    (out : Array UInt16 × Array UInt64 × Xor × Result_u32_Error × UInt32 × Bool)
    (h : xor16_build_retry.loop1 storage keys scratch trial outcome left false fuel = some out) :
    out = (storage, scratch, trial, outcome, left, false) := by
  cases fuel with
  | zero => simp [xor16_build_retry.loop1] at h
  | succ fuel => simpa [xor16_build_retry.loop1] using h.symm

/-- The retry loop, started from a failed outcome: a final `Ok` outcome
comes from a successful build of the final trial configuration (abstracted
as `P`), and a final `Err` outcome leaves the storage as it was. -/
private theorem xor16_retry_loop_sound (keys : Array UInt64) (P : Array UInt16 → Xor → Prop)
    (hP : ∀ st trial sc fuel n st1 sc1,
      xor16_build st trial keys sc fuel = some (.Ok n, st1, sc1) → P st1 trial)
    (fuel : Nat) :
    ∀ (storage : Array UInt16) (scratch : Array UInt64) (trial : Xor) (e0 : Error)
      (left : UInt32) (searching : Bool) (storage' : Array UInt16) (scratch' : Array UInt64)
      (trial' : Xor) (outcome' : Result_u32_Error) (left' : UInt32) (searching' : Bool),
      xor16_build_retry.loop1 storage keys scratch trial (.Err e0) left searching fuel =
        some (storage', scratch', trial', outcome', left', searching') →
      (∀ n, outcome' = .Ok n → P storage' trial') ∧
        (∀ e, outcome' = .Err e → storage' = storage) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [xor16_build_retry.loop1] at h
  | succ fuel ih =>
    intro storage scratch trial e0 left searching storage' scratch' trial' outcome' left'
      searching' h
    unfold xor16_build_retry.loop1 at h
    by_cases hc : (decide (left > 0) && searching) = true
    · simp only [hc, ↓reduceIte, Option.bind_eq_bind] at h
      cases hb : xor16_build storage trial keys scratch fuel with
      | none => simp [hb] at h
      | some b =>
        obtain ⟨r1, st1, sc1⟩ := b
        cases r1 with
        | Ok n =>
          simp only [hb, Option.bind_some, count_failure, Option.pure_def,
            show ((0 : UInt32) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at h
          have hout := xor16_retry_loop_idle _ _ _ _ _ _ _ _ h
          simp only [Prod.mk.injEq] at hout
          obtain ⟨rfl, _, rfl, rfl, _, _⟩ := hout
          exact ⟨fun _ _ => hP _ _ _ _ _ _ _ hb, fun e he => by cases he⟩
        | Err e =>
          have hst : st1 = storage := xor16_build_failure_frame _ _ _ _ _ _ _ _ hb
          subst hst
          obtain ⟨c, hcode⟩ : ∃ c, count_failure (.Err e) fuel = some c := ⟨_, rfl⟩
          simp only [hb, Option.bind_some, hcode, xor_next_seed, xor_mix64_eq,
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

/-- Item 5 (xor16), success: the configuration `xor16_build_retry` returns
finds every built key in the returned storage. -/
theorem xor16_build_retry_sound (storage : Array UInt16) (cfg : Xor)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (cfg' : Xor)
    (storage' : Array UInt16) (scratch' : Array UInt64) (hk : keys.size < 2 ^ 32)
    (h : xor16_build_retry storage cfg keys scratch attempts fuel =
      some (.Ok cfg', storage', scratch')) :
    ∀ key ∈ keys, ∀ fuel', xor16_contains storage' cfg' key fuel' = some (.Ok true) := by
  unfold xor16_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hsound := (xor16_retry_loop_sound keys
    (fun st trial => ∀ key ∈ keys, ∀ fuel', xor16_contains st trial key fuel' = some (.Ok true))
    (fun _ _ _ _ _ _ _ hb => (xor16_build_sound _ _ _ _ _ _ _ _ hk hb).2)
    fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).1
  cases outcome with
  | Ok n =>
    simp only [Result_Xor_Error.Ok.injEq] at hres
    subst hres
    exact hsound n rfl
  | Err e => simp at hres

/-- Item 5 (xor16), failure: a failing retry returns the storage unchanged. -/
theorem xor16_build_retry_failure_frame (storage : Array UInt16) (cfg : Xor)
    (keys scratch : Array UInt64) (attempts : UInt32) (fuel : Nat) (e : Error)
    (storage' : Array UInt16) (scratch' : Array UInt64)
    (h : xor16_build_retry storage cfg keys scratch attempts fuel =
      some (.Err e, storage', scratch')) :
    storage' = storage := by
  unfold xor16_build_retry at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨st, sc, trial, outcome, left, searching⟩, hloop, hres, rfl, _⟩ := h
  have hframe := (xor16_retry_loop_sound keys (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) fuel _ _ _ _ _ _ _ _ _ _ _ _ hloop).2
  cases outcome with
  | Ok n => simp at hres
  | Err e' => exact hframe e' rfl

end Oak.Stdlib.ProbabilisticFilters
