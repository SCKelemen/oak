import Oak.Stdlib.ProbabilisticFiltersExtracted
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.ProbabilisticFiltersLaws — laws of the extracted Bloom filters

`ProbabilisticFiltersExtracted.lean` is generated from
`stdlib/probabilistic/filters.oak`. Every theorem here is about those extracted
definitions, universally quantified over storage, configuration, hash and fuel,
subject to the extractor/compiler correspondence of `docs/spec/95-extraction.md`.
Nothing is a hand model and nothing is decided on test vectors. This file covers
the classic, blocked and counting Bloom filters; the cuckoo, quotient and xor
filters of the same package are not treated here.

## Standing hypotheses

Success theorems state their hypotheses explicitly:

* a valid configuration (`ProbeValid cfg.words cfg.probes` for classic and
  counting: `words ≠ 0`, `1 ≤ probes ≤ 32`; `BlockedValid cfg` for blocked:
  `1 ≤ blocks ≤ 536870911`);
* `storage.size < 2 ^ 32`, because the extracted capacity guard compares
  `storage.size.toUInt32`, which truncates;
* enough storage (`cfg.words.toNat ≤ storage.size`, or
  `cfg.blocks.toNat * 8 ≤ storage.size`);
* enough fuel for the loops: `cfg.probes.toNat < fuel` for the probe loops and
  `cfg.words.toNat < fuel` (blocked: `cfg.blocks.toNat * 8 < fuel`) for union
  and intersection. `blocked_add` and `blocked_contains` are straight-line and
  their theorems hold for every fuel.

## What is proved

1. `reduce32_lt`: for `n ≠ 0`, `reduce32 x n` succeeds with a result below `n`.

2. Classic Bloom.
   * Failure frames (`bloom_add_invalid`, `bloom_add_short`,
     `bloom_contains_invalid`, `bloom_contains_short`, `bloom_reset_invalid`,
     `bloom_reset_short`, `bloom_union_invalid`, `bloom_union_incompatible`,
     `bloom_union_short`, and the three `bloom_intersect_*`): the stated `Err`
     is returned and the storage is unchanged.
   * `bloom_add_eq`: the storage after `bloom_add` is the left fold of `orProbe`
     over `probeSeq` (the recurrence `g += d; d += p` from `g = mix64 (hash ^
     seed)`, `d = probe_stride g`), each probe OR-ing `bitMask g` into word
     `wordIdx words g`; `bloom_add_loop` is the loop lemma.
   * `bloom_add_monotone`: size preserved, every word a bitwise superset.
   * `bloom_contains_eq`, `bloom_contains_true_iff`: `bloom_contains` answers
     `Ok true` exactly when every probe finds its bit.
   * `bloom_add_contains`: no false negatives.
   * `bloom_contains_mono`, `bloom_add_persist`: membership is monotone in the
     storage and survives any further `bloom_add`.
   * `bloom_union_spec`, `bloom_intersect_spec`: the first `cfg.words` words
     become the OR (the AND) of the inputs, the rest of `dst` is unchanged;
     `bloom_union_contains`, `bloom_intersect_contains`; `bloom_union_add_comm`:
     `union (add a h) b` and `add (union a b) h` are the same storage.

3. Blocked Bloom.
   * `blocked_window_in_bounds`: `base + 8 ≤ blocked_words cfg = 8 * blocks`,
     with no `u32` wrap.
   * Failure frames for `blocked_add`, `blocked_contains`, `blocked_reset`,
     `blocked_union`, `blocked_intersect`.
   * `blocked_add_spec` (word `base + k` gets lane mask `k` OR-ed in, all other
     words unchanged), `blocked_add_monotone`, `blocked_contains_true_iff`,
     `blocked_add_contains`, `blocked_contains_mono`, `blocked_add_persist`,
     `blocked_union_spec`, `blocked_intersect_spec`, `blocked_union_contains`,
     `blocked_intersect_contains`, `blocked_union_add_comm`.

4. Counting Bloom.
   * Failure frames for `counting_add`, `counting_contains`, `counting_remove`,
     `counting_reset`.
   * `counting_add_eq` (the storage is the fold of the saturating increment
     `incProbe`), `counting_contains_eq`, `counting_contains_true_iff`.
   * `counting_add_contains`: no false negatives after `counting_add`, whether
     it reports `Ok true` or `Ok false`; `counting_add_persist`;
     `counting_add_comm`.
   * `counting_remove_eq`, `counting_remove_not_present`: a removal that
     returns `Err NotPresent` returns the storage unchanged (the rollback loop
     undoes the decrements exactly).
   * `counting_add_remove`: if after `counting_add` none of the key's counters
     stands at 15, `counting_remove` of that key returns `Ok true` and restores
     the storage from before the add. `counting_remove_other`: add `b`, add
     `a`, remove `b` (none of `b`'s counters at 15) leaves `a` present.

## What is not proved

* No probabilistic statement: false-positive rates and the sizing functions
  (`bloom_sized`, `blocked_sized`, `counting_sized`, `log2_q16`) are untouched.
* `mix64` and `probe_stride` are used only as total functions; nothing about
  their mixing quality is claimed.
* The success paths of `bloom_reset`, `blocked_reset` and `counting_reset` (the
  storage is zeroed) are not proved; only their failure frames are.
* `counting_remove_other` covers the interleaving add `b`, add `a`, remove `b`.
  The general statement over an arbitrary sequence of prior insertions and
  removals is neither stated nor proved.
* `counting_add_remove` assumes that none of the key's counters stands at 15
  after the add. Reading the source, that cannot be weakened to "the add
  returned `Ok true`": a counter raised from 14 to 15 is reported as exact by
  `counting_add` but is treated as saturated by `counting_remove` and stays at
  15. That observation is not a theorem of this file.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-! ## Array and machine-word helpers -/

theorem getD_set (s : Array UInt64) (i j : Nat) (v : UInt64) :
    (s.setIfInBounds i v).getD j 0 = if i = j ∧ i < s.size then v else s.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i < s.size
    · simp [hlt]
    · simp [hlt]
  · simp [hij]

theorem getD_of_le (s : Array UInt64) (j : Nat) (h : s.size ≤ j) : s.getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]; rfl

theorem ext_getD (a b : Array UInt64) (hs : a.size = b.size)
    (h : ∀ j, a.getD j 0 = b.getD j 0) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
  exact this

theorem two_pow_32_eq : (2 : Nat) ^ 32 = 4294967296 := by decide
theorem two_pow_64_eq : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

theorem size_toUInt32_toNat (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- The capacity guard of every operation, read as a natural-number bound. -/
theorem fit_iff (size : Nat) (words : UInt32) (h : size < 2 ^ 32) :
    (size.toUInt32 < words) ↔ size < words.toNat := by
  rw [UInt32.lt_iff_toNat_lt, size_toUInt32_toNat size h]

/-! ## `reduce32` -/

/-- The multiply-shift range reduction, as a total function. -/
def red (x n : UInt32) : UInt32 := ((x.toUInt64 * n.toUInt64) >>> (32 : UInt64)).toUInt32

theorem reduce32_eq (x n : UInt32) (fuel : Nat) : reduce32 x n fuel = some (red x n) := rfl

theorem red_toNat (x n : UInt32) : (red x n).toNat = x.toNat * n.toNat / 2 ^ 32 := by
  have hx := UInt32.toNat_lt x
  have hn := UInt32.toNat_lt n
  have hmul : x.toNat * n.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hn
  have hdiv : x.toNat * n.toNat / 2 ^ 32 < 2 ^ 32 := by
    apply Nat.div_lt_of_lt_mul; exact hmul
  unfold red
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul,
    UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
  have h64 : x.toNat * n.toNat % 2 ^ 64 = x.toNat * n.toNat :=
    Nat.mod_eq_of_lt (by rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide]; exact hmul)
  rw [h64]
  exact Nat.mod_eq_of_lt hdiv

theorem red_lt (x n : UInt32) (hn : n ≠ 0) : (red x n).toNat < n.toNat := by
  have hx := UInt32.toNat_lt x
  have hnpos : 0 < n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with hz | hpos
    · exact absurd (UInt32.toNat.inj (by simpa using hz)) hn
    · exact hpos
  rw [red_toNat]
  apply Nat.div_lt_of_lt_mul
  exact Nat.mul_lt_mul_of_pos_right hx hnpos

/-- Law 1: for a non-zero range `n`, `reduce32 x n` succeeds with a value below
`n`, for every fuel. -/
theorem reduce32_lt (x n : UInt32) (fuel : Nat) (hn : n ≠ 0) :
    ∃ r, reduce32 x n fuel = some r ∧ r < n :=
  ⟨red x n, rfl, UInt32.lt_iff_toNat_lt.mpr (red_lt x n hn)⟩

/-! ## The shared probe sequence -/

/-- `mix64` as a total function. -/
def mix (x : UInt64) : UInt64 :=
  let z : UInt64 := (x ^^^ (x >>> (30 : UInt64))) * (13787848793156543929 : UInt64)
  let z := (z ^^^ (z >>> (27 : UInt64))) * (10723151780598845931 : UInt64)
  z ^^^ (z >>> (31 : UInt64))

theorem mix64_eq (x : UInt64) (fuel : Nat) : mix64 x fuel = some (mix x) := rfl

/-- `probe_stride` as a total function. -/
def stride (g : UInt64) : UInt64 :=
  (((g >>> (32 : UInt64)) ||| (g <<< (32 : UInt64))) * (11400714819323198485 : UInt64)) ||| (1 : UInt64)

theorem probe_stride_eq (g : UInt64) (fuel : Nat) : probe_stride g fuel = some (stride g) := rfl

/-- The probe states visited by `n` loop iterations starting from state
`(g, d, p)`: each iteration uses `g`, then performs `p += 1; g += d; d += p`. -/
def probeGs : Nat → UInt64 → UInt64 → UInt32 → List UInt64
  | 0, _, _, _ => []
  | n + 1, g, d, p => g :: probeGs n (g + d) (d + (p + 1).toUInt64) (p + 1)

/-- The probe sequence of a key hash under a seed: `probes` states starting at
`g = mix64 (hash ^ seed)`, `d = probe_stride g`, `p = 0`. -/
def probeSeq (probes : UInt32) (seed hash : UInt64) : List UInt64 :=
  probeGs probes.toNat (mix (hash ^^^ seed)) (stride (mix (hash ^^^ seed))) 0

/-- Word index of probe state `g` in a table of `words` words. -/
def wordIdx (words : UInt32) (g : UInt64) : Nat :=
  (red ((g >>> (32 : UInt64)).toUInt32) words).toNat

theorem wordIdx_lt (words : UInt32) (g : UInt64) (h : words ≠ 0) :
    wordIdx words g < words.toNat := red_lt _ _ h

theorem succ_toNat (p q : UInt32) (h : p < q) : (p + 1).toNat = p.toNat + 1 := by
  have h1 := UInt32.lt_iff_toNat_lt.mp h
  have h2 := UInt32.toNat_lt q
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
  apply Nat.mod_eq_of_lt
  omega

/-! ## Classic Bloom filter -/

/-- Bit mask of probe state `g` inside its word. -/
def bitMask (g : UInt64) : UInt64 := (1 : UInt64) <<< (g &&& (63 : UInt64))

/-- One insertion probe: OR the probe's mask into the probe's word. -/
def orProbe (words : UInt32) (s : Array UInt64) (g : UInt64) : Array UInt64 :=
  s.setIfInBounds (wordIdx words g) (s.getD (wordIdx words g) 0 ||| bitMask g)

/-- Whether the bit of probe state `g` is set in `s`. -/
def hit (words : UInt32) (s : Array UInt64) (g : UInt64) : Bool :=
  s.getD (wordIdx words g) 0 &&& bitMask g == bitMask g

/-- Validity shared by the classic and counting configurations: a non-empty
table and between 1 and `BLOOM_MAX_PROBES = 32` probes. -/
def ProbeValid (words probes : UInt32) : Prop :=
  words ≠ 0 ∧ probes ≠ 0 ∧ probes.toNat ≤ 32

theorem bloom_valid_true (cfg : Bloom) (fuel : Nat) (h : ProbeValid cfg.words cfg.probes) :
    bloom_valid cfg fuel = some true := by
  obtain ⟨h1, h2, h3⟩ := h
  have a : (0 : UInt32) < cfg.words := UInt32.pos_iff_ne_zero.mpr h1
  have b : (0 : UInt32) < cfg.probes := UInt32.pos_iff_ne_zero.mpr h2
  have c : cfg.probes ≤ 32 := UInt32.le_iff_toNat_le.mpr h3
  simp [bloom_valid, BLOOM_MAX_PROBES, a, b, c]

theorem bloom_valid_false (cfg : Bloom) (fuel : Nat) (h : ¬ ProbeValid cfg.words cfg.probes) :
    bloom_valid cfg fuel = some false := by
  cases hb : (((decide (cfg.words > (0 : UInt32))) && (decide (cfg.probes > (0 : UInt32)))) &&
      (decide (cfg.probes <= BLOOM_MAX_PROBES)))
  · unfold bloom_valid; rw [hb]; rfl
  · exfalso; apply h
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, BLOOM_MAX_PROBES] at hb
    have h3 : cfg.probes.toNat ≤ (32 : UInt32).toNat :=
      UInt32.le_iff_toNat_le.mp (of_decide_eq_true hb.2)
    exact ⟨UInt32.pos_iff_ne_zero.mp hb.1.1, UInt32.pos_iff_ne_zero.mp hb.1.2, h3⟩

/-! ### 2a. Failure frames -/

/-- An invalid configuration fails `bloom_add` and leaves the storage unchanged. -/
theorem bloom_add_invalid (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (h : ¬ ProbeValid cfg.words cfg.probes) :
    bloom_add storage cfg hash fuel = some (.Err .InvalidConfig, storage) := by
  simp [bloom_add, bloom_valid_false cfg fuel h]

/-- A storage shorter than `cfg.words` fails `bloom_add` and is left unchanged. -/
theorem bloom_add_short (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (h : storage.size.toUInt32 < cfg.words) :
    bloom_add storage cfg hash fuel = some (.Err .StorageTooSmall, storage) := by
  simp [bloom_add, bloom_valid_true cfg fuel hv, h]

theorem bloom_contains_invalid (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (h : ¬ ProbeValid cfg.words cfg.probes) :
    bloom_contains storage cfg hash fuel = some (.Err .InvalidConfig) := by
  simp [bloom_contains, bloom_valid_false cfg fuel h]

theorem bloom_contains_short (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (h : storage.size.toUInt32 < cfg.words) :
    bloom_contains storage cfg hash fuel = some (.Err .StorageTooSmall) := by
  simp [bloom_contains, bloom_valid_true cfg fuel hv, h]

theorem bloom_reset_invalid (storage : Array UInt64) (cfg : Bloom) (fuel : Nat)
    (h : ¬ ProbeValid cfg.words cfg.probes) :
    bloom_reset storage cfg fuel = some (.Err .InvalidConfig, storage) := by
  simp [bloom_reset, bloom_valid_false cfg fuel h]

theorem bloom_reset_short (storage : Array UInt64) (cfg : Bloom) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (h : storage.size.toUInt32 < cfg.words) :
    bloom_reset storage cfg fuel = some (.Err .StorageTooSmall, storage) := by
  simp [bloom_reset, bloom_valid_true cfg fuel hv, h]

/-- If either configuration is invalid, `bloom_union` fails and leaves `dst` unchanged. -/
theorem bloom_union_invalid (dst src : Array UInt64) (dc sc : Bloom) (fuel : Nat)
    (h : ¬ ProbeValid dc.words dc.probes ∨ ¬ ProbeValid sc.words sc.probes) :
    bloom_union dst dc src sc fuel = some (.Err .InvalidConfig, dst) := by
  by_cases hd : ProbeValid dc.words dc.probes
  · have hs : ¬ ProbeValid sc.words sc.probes := h.resolve_left (fun x => x hd)
    simp [bloom_union, bloom_valid_true dc fuel hd, bloom_valid_false sc fuel hs]
  · by_cases hs : ProbeValid sc.words sc.probes
    · simp [bloom_union, bloom_valid_false dc fuel hd, bloom_valid_true sc fuel hs]
    · simp [bloom_union, bloom_valid_false dc fuel hd, bloom_valid_false sc fuel hs]

theorem bloom_same_ne (dc sc : Bloom) (hne : dc ≠ sc) :
    (((dc.words == sc.words) && (dc.probes == sc.probes)) && (dc.seed == sc.seed)) = false := by
  cases hb : (((dc.words == sc.words) && (dc.probes == sc.probes)) && (dc.seed == sc.seed))
  · rfl
  · exfalso; apply hne
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    cases dc; cases sc; simp_all

/-- Two valid but different configurations: `bloom_union` reports `Incompatible`
and leaves `dst` unchanged. -/
theorem bloom_union_incompatible (dst src : Array UInt64) (dc sc : Bloom) (fuel : Nat)
    (hd : ProbeValid dc.words dc.probes) (hs : ProbeValid sc.words sc.probes) (hne : dc ≠ sc) :
    bloom_union dst dc src sc fuel = some (.Err .Incompatible, dst) := by
  simp [bloom_union, bloom_valid_true dc fuel hd, bloom_valid_true sc fuel hs, bloom_same,
    bloom_same_ne dc sc hne]

/-- Same valid configuration but one storage too short: `bloom_union` fails and
leaves `dst` unchanged. -/
theorem bloom_union_short (dst src : Array UInt64) (cfg : Bloom) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes)
    (h : dst.size.toUInt32 < cfg.words ∨ src.size.toUInt32 < cfg.words) :
    bloom_union dst cfg src cfg fuel = some (.Err .StorageTooSmall, dst) := by
  simp [bloom_union, bloom_valid_true cfg fuel hv, bloom_same, h]

theorem bloom_intersect_invalid (dst src : Array UInt64) (dc sc : Bloom) (fuel : Nat)
    (h : ¬ ProbeValid dc.words dc.probes ∨ ¬ ProbeValid sc.words sc.probes) :
    bloom_intersect dst dc src sc fuel = some (.Err .InvalidConfig, dst) := by
  by_cases hd : ProbeValid dc.words dc.probes
  · have hs : ¬ ProbeValid sc.words sc.probes := h.resolve_left (fun x => x hd)
    simp [bloom_intersect, bloom_valid_true dc fuel hd, bloom_valid_false sc fuel hs]
  · by_cases hs : ProbeValid sc.words sc.probes
    · simp [bloom_intersect, bloom_valid_false dc fuel hd, bloom_valid_true sc fuel hs]
    · simp [bloom_intersect, bloom_valid_false dc fuel hd, bloom_valid_false sc fuel hs]

theorem bloom_intersect_incompatible (dst src : Array UInt64) (dc sc : Bloom) (fuel : Nat)
    (hd : ProbeValid dc.words dc.probes) (hs : ProbeValid sc.words sc.probes) (hne : dc ≠ sc) :
    bloom_intersect dst dc src sc fuel = some (.Err .Incompatible, dst) := by
  simp [bloom_intersect, bloom_valid_true dc fuel hd, bloom_valid_true sc fuel hs, bloom_same,
    bloom_same_ne dc sc hne]

theorem bloom_intersect_short (dst src : Array UInt64) (cfg : Bloom) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes)
    (h : dst.size.toUInt32 < cfg.words ∨ src.size.toUInt32 < cfg.words) :
    bloom_intersect dst cfg src cfg fuel = some (.Err .StorageTooSmall, dst) := by
  simp [bloom_intersect, bloom_valid_true cfg fuel hv, bloom_same, h]

/-! ### 2b. The add loop ORs exactly the probe masks -/

theorem bloom_add_loop (cfg : Bloom) : ∀ (n fuel : Nat) (s : Array UInt64) (g d : UInt64) (p : UInt32),
    p.toNat + n = cfg.probes.toNat → n < fuel →
    ∃ g' d' p', bloom_add.loop1 s cfg g d p fuel =
      some ((probeGs n g d p).foldl (orProbe cfg.words) s, g', d', p') := by
  intro n
  induction n with
  | zero =>
    intro fuel s g d p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨g, d, p, by simp [bloom_add.loop1, hlt, probeGs]⟩
  | succ n ih =>
    intro fuel s g d p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat p cfg.probes hlt
    obtain ⟨g', d', p', h⟩ := ih f (orProbe cfg.words s g) (g + d) (d + (p + 1).toUInt64) (p + 1)
      (by omega) (by omega)
    refine ⟨g', d', p', ?_⟩
    rw [bloom_add.loop1]
    simp only [hlt, decide_true, ↓reduceIte, reduce32_eq, Option.bind_eq_bind, Option.bind_some]
    exact h

/-- Law 2b: on a valid configuration with enough storage and fuel, `bloom_add`
succeeds with `Ok true` and its storage is the left fold of `orProbe` over the
key's probe sequence: probe `i` ORs `bitMask gᵢ` into word `wordIdx words gᵢ`. -/
theorem bloom_add_eq (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    bloom_add storage cfg hash fuel =
      some (.Ok true, (probeSeq cfg.probes cfg.seed hash).foldl (orProbe cfg.words) storage) := by
  have hnot : ¬ storage.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz]; omega
  obtain ⟨g', d', p', h⟩ := bloom_add_loop cfg cfg.probes.toNat fuel storage
    (mix (hash ^^^ cfg.seed)) (stride (mix (hash ^^^ cfg.seed))) 0 (by simp) hfuel
  simp [bloom_add, bloom_valid_true cfg fuel hv, hnot, mix64_eq, probe_stride_eq, h, probeSeq]

/-! ### 2c. Insert monotonicity -/

theorem orProbe_size (words : UInt32) (s : Array UInt64) (g : UInt64) :
    (orProbe words s g).size = s.size := by
  simp [orProbe]

theorem or_superset (x m : UInt64) : (x ||| m) &&& x = x := by bv_decide (config := { timeout := 120 })

theorem orProbe_superset (words : UInt32) (s : Array UInt64) (g : UInt64) (i : Nat) :
    (orProbe words s g).getD i 0 &&& s.getD i 0 = s.getD i 0 := by
  unfold orProbe
  rw [getD_set]
  split
  · rename_i h; rw [← h.1]; exact or_superset _ _
  · exact UInt64.and_self

theorem superset_trans (a b c : UInt64) (h1 : b &&& a = a) (h2 : c &&& b = b) : c &&& a = a := by
  bv_decide (config := { timeout := 120 })

theorem foldl_orProbe_size (words : UInt32) : ∀ (gs : List UInt64) (s : Array UInt64),
    (gs.foldl (orProbe words) s).size = s.size := by
  intro gs
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih => intro s; rw [List.foldl_cons, ih, orProbe_size]

theorem foldl_orProbe_superset (words : UInt32) : ∀ (gs : List UInt64) (s : Array UInt64) (i : Nat),
    (gs.foldl (orProbe words) s).getD i 0 &&& s.getD i 0 = s.getD i 0 := by
  intro gs
  induction gs with
  | nil => intro s i; exact UInt64.and_self
  | cons g gs ih =>
    intro s i
    rw [List.foldl_cons]
    exact superset_trans _ _ _ (orProbe_superset words s g i) (ih _ i)

/-- Law 2c: a successful `bloom_add` preserves the storage size and every word of
the result is a bitwise superset of the input word. -/
theorem bloom_add_monotone (storage storage' : Array UInt64) (cfg : Bloom) (hash : UInt64)
    (fuel : Nat) (r : Result_Bool_Error)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel)
    (h : bloom_add storage cfg hash fuel = some (r, storage')) :
    storage'.size = storage.size ∧
      ∀ i, storage'.getD i 0 &&& storage.getD i 0 = storage.getD i 0 := by
  rw [bloom_add_eq storage cfg hash fuel hv hsz hfit hfuel] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact ⟨foldl_orProbe_size _ _ _, foldl_orProbe_superset _ _ _⟩

/-! ### 2d, 2e. Membership -/

/-- One membership probe as the extraction computes it. -/
def andProbe (words : UInt32) (s : Array UInt64) (a : UInt64) (g : UInt64) : UInt64 :=
  a &&& (s.getD (wordIdx words g) 0 >>> (g &&& (63 : UInt64)))

theorem bloom_contains_loop (cfg : Bloom) (s : Array UInt64) :
    ∀ (n fuel : Nat) (g d all : UInt64) (p : UInt32),
    p.toNat + n = cfg.probes.toNat → n < fuel →
    ∃ g' d' p', bloom_contains.loop1 s cfg g d all p fuel =
      some (g', d', (probeGs n g d p).foldl (andProbe cfg.words s) all, p') := by
  intro n
  induction n with
  | zero =>
    intro fuel g d all p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨g, d, p, by simp [bloom_contains.loop1, hlt, probeGs]⟩
  | succ n ih =>
    intro fuel g d all p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat p cfg.probes hlt
    obtain ⟨g', d', p', h⟩ := ih f (g + d) (d + (p + 1).toUInt64) (andProbe cfg.words s all g) (p + 1)
      (by omega) (by omega)
    refine ⟨g', d', p', ?_⟩
    rw [bloom_contains.loop1]
    simp only [hlt, decide_true, ↓reduceIte, reduce32_eq, Option.bind_eq_bind, Option.bind_some]
    exact h

theorem and_bit_zero_one (a y : UInt64) (h : a = 0 ∨ a = 1) : a &&& y = 0 ∨ a &&& y = 1 := by
  rcases h with rfl | rfl
  · left; bv_decide (config := { timeout := 120 })
  · bv_decide (config := { timeout := 120 })

theorem and_bit_test (a x g : UInt64) (h : a = 0 ∨ a = 1) :
    ((a &&& (x >>> (g &&& 63))) != 0) =
      ((a != 0) && (x &&& ((1 : UInt64) <<< (g &&& 63)) == (1 : UInt64) <<< (g &&& 63))) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq]
  rcases h with rfl | rfl
  · simp
  · constructor
    · intro h; refine ⟨by decide, ?_⟩; bv_decide (config := { timeout := 120 })
    · intro h; bv_decide (config := { timeout := 120 })

theorem foldl_andProbe (words : UInt32) (s : Array UInt64) : ∀ (gs : List UInt64) (a : UInt64),
    (a = 0 ∨ a = 1) →
    ((gs.foldl (andProbe words s) a != 0) = ((a != 0) && gs.all (hit words s))) := by
  intro gs
  induction gs with
  | nil => intro a _; simp
  | cons g gs ih =>
    intro a ha
    have h01 : andProbe words s a g = 0 ∨ andProbe words s a g = 1 :=
      and_bit_zero_one a _ ha
    have ht : (andProbe words s a g != 0) = ((a != 0) && hit words s g) :=
      and_bit_test a _ g ha
    rw [List.foldl_cons, ih _ h01, List.all_cons, ht, Bool.and_assoc]

/-- Characterization of `bloom_contains`: on a valid configuration with enough
storage and fuel it returns `Ok b`, where `b` says that every probe of the key
finds its bit set. -/
theorem bloom_contains_eq (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    bloom_contains storage cfg hash fuel =
      some (.Ok ((probeSeq cfg.probes cfg.seed hash).all (hit cfg.words storage))) := by
  have hnot : ¬ storage.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz]; omega
  obtain ⟨g', d', p', h⟩ := bloom_contains_loop cfg storage cfg.probes.toNat fuel
    (mix (hash ^^^ cfg.seed)) (stride (mix (hash ^^^ cfg.seed))) 1 0 (by simp) hfuel
  have hf := foldl_andProbe cfg.words storage (probeSeq cfg.probes cfg.seed hash) 1 (Or.inr rfl)
  simp [bloom_contains, bloom_valid_true cfg fuel hv, hnot, mix64_eq, probe_stride_eq, h]
  simpa [probeSeq] using hf

theorem bloom_contains_true_iff (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    bloom_contains storage cfg hash fuel = some (.Ok true) ↔
      ∀ g ∈ probeSeq cfg.probes cfg.seed hash, hit cfg.words storage g = true := by
  rw [bloom_contains_eq storage cfg hash fuel hv hsz hfit hfuel]
  simp [List.all_eq_true]

theorem mask_superset (a b m : UInt64) (h : b &&& a = a) (hm : a &&& m = m) : b &&& m = m := by
  bv_decide (config := { timeout := 120 })

theorem or_mask (x m : UInt64) : (x ||| m) &&& m = m := by bv_decide (config := { timeout := 120 })

/-- A probe that hits in `a` hits in any `b` whose probed word is a superset. -/
theorem hit_mono (words : UInt32) (a b : Array UInt64) (g : UInt64)
    (h : b.getD (wordIdx words g) 0 &&& a.getD (wordIdx words g) 0 = a.getD (wordIdx words g) 0)
    (ha : hit words a g = true) : hit words b g = true := by
  unfold hit at ha ⊢
  rw [beq_iff_eq] at ha ⊢
  exact mask_superset _ _ _ h ha

theorem hit_orProbe_self (words : UInt32) (s : Array UInt64) (g : UInt64)
    (h : wordIdx words g < s.size) : hit words (orProbe words s g) g = true := by
  unfold hit orProbe
  rw [getD_set, if_pos ⟨rfl, h⟩, beq_iff_eq]
  exact or_mask _ _

theorem foldl_orProbe_hits (words : UInt32) : ∀ (gs : List UInt64) (s : Array UInt64),
    (∀ g ∈ gs, wordIdx words g < s.size) →
    ∀ g ∈ gs, hit words (gs.foldl (orProbe words) s) g = true := by
  intro gs
  induction gs with
  | nil => intro s _ g hg; cases hg
  | cons g0 gs ih =>
    intro s hin g hg
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact hit_mono words _ _ g (foldl_orProbe_superset words gs _ _)
        (hit_orProbe_self words s g (hin g List.mem_cons_self))
    · apply ih _ _ g hg'
      intro g1 hg1
      rw [orProbe_size]
      exact hin g1 (List.mem_cons_of_mem _ hg1)

/-- Law 2d (no false negatives): after a successful `bloom_add` of a key,
`bloom_contains` of the same key on the resulting storage is `Ok true`. -/
theorem bloom_add_contains (storage storage' : Array UInt64) (cfg : Bloom) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel)
    (h : bloom_add storage cfg hash fuel = some (.Ok true, storage')) :
    bloom_contains storage' cfg hash fuel = some (.Ok true) := by
  rw [bloom_add_eq storage cfg hash fuel hv hsz hfit hfuel] at h
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
  subst h
  have hsize := foldl_orProbe_size cfg.words (probeSeq cfg.probes cfg.seed hash) storage
  rw [bloom_contains_true_iff _ cfg hash fuel hv (by rw [hsize]; exact hsz)
    (by rw [hsize]; exact hfit) hfuel]
  apply foldl_orProbe_hits
  intro g _
  exact Nat.lt_of_lt_of_le (wordIdx_lt cfg.words g hv.1) hfit

/-- Law 2e (monotone membership): if the first `cfg.words` words of `s2` are
bitwise supersets of those of `s1` and the key is present in `s1`, it is present
in `s2`. -/
theorem bloom_contains_mono (s1 s2 : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes)
    (hsz1 : s1.size < 2 ^ 32) (hfit1 : cfg.words.toNat ≤ s1.size)
    (hsz2 : s2.size < 2 ^ 32) (hfit2 : cfg.words.toNat ≤ s2.size)
    (hfuel : cfg.probes.toNat < fuel)
    (hsub : ∀ i, i < cfg.words.toNat → s2.getD i 0 &&& s1.getD i 0 = s1.getD i 0)
    (h : bloom_contains s1 cfg hash fuel = some (.Ok true)) :
    bloom_contains s2 cfg hash fuel = some (.Ok true) := by
  rw [bloom_contains_true_iff _ cfg hash fuel hv hsz1 hfit1 hfuel] at h
  rw [bloom_contains_true_iff _ cfg hash fuel hv hsz2 hfit2 hfuel]
  intro g hg
  exact hit_mono cfg.words s1 s2 g (hsub _ (wordIdx_lt cfg.words g hv.1)) (h g hg)

/-- Law 2e (persistence): a key that is present stays present after any further
`bloom_add` of any key. -/
theorem bloom_add_persist (storage storage' : Array UInt64) (cfg : Bloom) (key other : UInt64)
    (fuel : Nat) (r : Result_Bool_Error)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel)
    (hc : bloom_contains storage cfg key fuel = some (.Ok true))
    (h : bloom_add storage cfg other fuel = some (r, storage')) :
    bloom_contains storage' cfg key fuel = some (.Ok true) := by
  obtain ⟨hsize, hsup⟩ := bloom_add_monotone storage storage' cfg other fuel r hv hsz hfit hfuel h
  exact bloom_contains_mono storage storage' cfg key fuel hv hsz hfit (by rw [hsize]; exact hsz)
    (by rw [hsize]; exact hfit) hfuel (fun i _ => hsup i) hc

/-! ### 2f. Union and intersection -/

/-- `r` is `a` with its first `n` words OR-ed with those of `b`. -/
def UnionOf (n : Nat) (a b r : Array UInt64) : Prop :=
  r.size = a.size ∧
    ∀ j, r.getD j 0 = if j < n then a.getD j 0 ||| b.getD j 0 else a.getD j 0

/-- `r` is `a` with its first `n` words AND-ed with those of `b`. -/
def InterOf (n : Nat) (a b r : Array UInt64) : Prop :=
  r.size = a.size ∧
    ∀ j, r.getD j 0 = if j < n then a.getD j 0 &&& b.getD j 0 else a.getD j 0

theorem words_union_loop (src : Array UInt64) (words : UInt32) :
    ∀ (n fuel : Nat) (dst : Array UInt64) (i : UInt32),
    i.toNat + n = words.toNat → n < fuel → words.toNat ≤ dst.size →
    ∃ r i', words_union.loop1 dst src words i fuel = some (r, i') ∧ r.size = dst.size ∧
      ∀ j, r.getD j 0 = if i.toNat ≤ j ∧ j < words.toNat
        then dst.getD j 0 ||| src.getD j 0 else dst.getD j 0 := by
  intro n
  induction n with
  | zero =>
    intro fuel dst i hi hf _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ i < words := by rw [UInt32.lt_iff_toNat_lt]; omega
    refine ⟨dst, i, by simp [words_union.loop1, hlt], rfl, ?_⟩
    intro j
    rw [if_neg (by omega)]
  | succ n ih =>
    intro fuel dst i hi hf hfit
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : i < words := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat i words hlt
    obtain ⟨r, i', h, hsize, hget⟩ := ih f
      (dst.setIfInBounds i.toNat (dst.getD i.toNat 0 ||| src.getD i.toNat 0)) (i + 1)
      (by omega) (by omega) (by simpa using hfit)
    refine ⟨r, i', ?_, by simpa using hsize, ?_⟩
    · rw [words_union.loop1]
      simp only [hlt, decide_true, ↓reduceIte]
      exact h
    · intro j
      rw [hget j, hs, getD_set]
      by_cases hj : i.toNat = j
      · subst hj
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos (by omega)]
      · have hne : ¬ (i.toNat = j ∧ i.toNat < dst.size) := fun hc => hj hc.1
        simp only [hne, ↓reduceIte]
        by_cases hin : i.toNat + 1 ≤ j ∧ j < words.toNat
        · rw [if_pos hin, if_pos (by omega)]
        · rw [if_neg hin, if_neg (by omega)]

theorem words_union_spec (dst src : Array UInt64) (words : UInt32) (fuel : Nat)
    (hfuel : words.toNat < fuel) (hfit : words.toNat ≤ dst.size) :
    ∃ r, words_union dst src words fuel = some ((), r) ∧ UnionOf words.toNat dst src r := by
  obtain ⟨r, i', h, hsize, hget⟩ := words_union_loop src words words.toNat fuel dst 0
    (by simp) hfuel hfit
  refine ⟨r, by simp [words_union, h], hsize, ?_⟩
  intro j
  rw [hget j]
  simp

theorem words_intersect_loop (src : Array UInt64) (words : UInt32) :
    ∀ (n fuel : Nat) (dst : Array UInt64) (i : UInt32),
    i.toNat + n = words.toNat → n < fuel → words.toNat ≤ dst.size →
    ∃ r i', words_intersect.loop1 dst src words i fuel = some (r, i') ∧ r.size = dst.size ∧
      ∀ j, r.getD j 0 = if i.toNat ≤ j ∧ j < words.toNat
        then dst.getD j 0 &&& src.getD j 0 else dst.getD j 0 := by
  intro n
  induction n with
  | zero =>
    intro fuel dst i hi hf _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ i < words := by rw [UInt32.lt_iff_toNat_lt]; omega
    refine ⟨dst, i, by simp [words_intersect.loop1, hlt], rfl, ?_⟩
    intro j
    rw [if_neg (by omega)]
  | succ n ih =>
    intro fuel dst i hi hf hfit
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : i < words := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat i words hlt
    obtain ⟨r, i', h, hsize, hget⟩ := ih f
      (dst.setIfInBounds i.toNat (dst.getD i.toNat 0 &&& src.getD i.toNat 0)) (i + 1)
      (by omega) (by omega) (by simpa using hfit)
    refine ⟨r, i', ?_, by simpa using hsize, ?_⟩
    · rw [words_intersect.loop1]
      simp only [hlt, decide_true, ↓reduceIte]
      exact h
    · intro j
      rw [hget j, hs, getD_set]
      by_cases hj : i.toNat = j
      · subst hj
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos (by omega)]
      · have hne : ¬ (i.toNat = j ∧ i.toNat < dst.size) := fun hc => hj hc.1
        simp only [hne, ↓reduceIte]
        by_cases hin : i.toNat + 1 ≤ j ∧ j < words.toNat
        · rw [if_pos hin, if_pos (by omega)]
        · rw [if_neg hin, if_neg (by omega)]

theorem words_intersect_spec (dst src : Array UInt64) (words : UInt32) (fuel : Nat)
    (hfuel : words.toNat < fuel) (hfit : words.toNat ≤ dst.size) :
    ∃ r, words_intersect dst src words fuel = some ((), r) ∧ InterOf words.toNat dst src r := by
  obtain ⟨r, i', h, hsize, hget⟩ := words_intersect_loop src words words.toNat fuel dst 0
    (by simp) hfuel hfit
  refine ⟨r, by simp [words_intersect, h], hsize, ?_⟩
  intro j
  rw [hget j]
  simp

/-- Law 2f: on matching valid configurations with enough storage and fuel,
`bloom_union` succeeds, each of the first `cfg.words` words of the result is the
OR of the two inputs, and the remaining words of `dst` are unchanged. -/
theorem bloom_union_spec (dst src : Array UInt64) (cfg : Bloom) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.words.toNat ≤ src.size)
    (hfuel : cfg.words.toNat < fuel) :
    ∃ r, bloom_union dst cfg src cfg fuel = some (.Ok cfg.words, r) ∧
      UnionOf cfg.words.toNat dst src r := by
  have hnot : ¬ dst.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz]; omega
  have hnot' : ¬ src.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz']; omega
  obtain ⟨r, h, hu⟩ := words_union_spec dst src cfg.words fuel hfuel hfit
  exact ⟨r, by simp [bloom_union, bloom_valid_true cfg fuel hv, bloom_same, hnot, hnot', h], hu⟩

/-- Law 2f: `bloom_intersect` makes each of the first `cfg.words` words the AND
of the two inputs and leaves the remaining words of `dst` unchanged. -/
theorem bloom_intersect_spec (dst src : Array UInt64) (cfg : Bloom) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.words.toNat ≤ src.size)
    (hfuel : cfg.words.toNat < fuel) :
    ∃ r, bloom_intersect dst cfg src cfg fuel = some (.Ok cfg.words, r) ∧
      InterOf cfg.words.toNat dst src r := by
  have hnot : ¬ dst.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz]; omega
  have hnot' : ¬ src.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz']; omega
  obtain ⟨r, h, hu⟩ := words_intersect_spec dst src cfg.words fuel hfuel hfit
  exact ⟨r, by simp [bloom_intersect, bloom_valid_true cfg fuel hv, bloom_same, hnot, hnot', h], hu⟩

theorem or_superset_right (x y : UInt64) : (x ||| y) &&& y = y := by bv_decide (config := { timeout := 120 })

theorem UnionOf.left {n : Nat} {a b r : Array UInt64} (h : UnionOf n a b r) :
    ∀ i, i < n → r.getD i 0 &&& a.getD i 0 = a.getD i 0 := by
  intro i hi
  rw [h.2 i, if_pos hi]
  exact or_superset _ _

theorem UnionOf.right {n : Nat} {a b r : Array UInt64} (h : UnionOf n a b r) :
    ∀ i, i < n → r.getD i 0 &&& b.getD i 0 = b.getD i 0 := by
  intro i hi
  rw [h.2 i, if_pos hi]
  exact or_superset_right _ _

theorem UnionOf.unique {n : Nat} {a b r r' : Array UInt64} (h : UnionOf n a b r)
    (h' : UnionOf n a b r') : r = r' := by
  apply ext_getD _ _ (by rw [h.1, h'.1])
  intro j
  rw [h.2 j, h'.2 j]

/-- Law 2f: a key present in either input of a union is present in the result. -/
theorem bloom_union_contains (dst src r : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.words.toNat ≤ src.size)
    (hfuel : cfg.words.toNat < fuel) (hfuel' : cfg.probes.toNat < fuel)
    (hu : bloom_union dst cfg src cfg fuel = some (.Ok cfg.words, r))
    (hc : bloom_contains dst cfg hash fuel = some (.Ok true) ∨
      bloom_contains src cfg hash fuel = some (.Ok true)) :
    bloom_contains r cfg hash fuel = some (.Ok true) := by
  obtain ⟨r', h, hun⟩ := bloom_union_spec dst src cfg fuel hv hsz hfit hsz' hfit' hfuel
  rw [h] at hu
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hu
  subst hu
  have hrs : r'.size < 2 ^ 32 := by rw [hun.1]; exact hsz
  have hrf : cfg.words.toNat ≤ r'.size := by rw [hun.1]; exact hfit
  rcases hc with hc | hc
  · exact bloom_contains_mono dst r' cfg hash fuel hv hsz hfit hrs hrf hfuel' hun.left hc
  · exact bloom_contains_mono src r' cfg hash fuel hv hsz' hfit' hrs hrf hfuel' hun.right hc

theorem and_mask (x y m : UInt64) (hx : x &&& m = m) (hy : y &&& m = m) :
    (x &&& y) &&& m = m := by bv_decide (config := { timeout := 120 })

/-- Law 2f: a key present in both inputs of an intersection is present in the
result. -/
theorem bloom_intersect_contains (dst src r : Array UInt64) (cfg : Bloom) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.words.toNat ≤ src.size)
    (hfuel : cfg.words.toNat < fuel) (hfuel' : cfg.probes.toNat < fuel)
    (hu : bloom_intersect dst cfg src cfg fuel = some (.Ok cfg.words, r))
    (hc : bloom_contains dst cfg hash fuel = some (.Ok true))
    (hc' : bloom_contains src cfg hash fuel = some (.Ok true)) :
    bloom_contains r cfg hash fuel = some (.Ok true) := by
  obtain ⟨r', h, hun⟩ := bloom_intersect_spec dst src cfg fuel hv hsz hfit hsz' hfit' hfuel
  rw [h] at hu
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hu
  subst hu
  have hrs : r'.size < 2 ^ 32 := by rw [hun.1]; exact hsz
  have hrf : cfg.words.toNat ≤ r'.size := by rw [hun.1]; exact hfit
  rw [bloom_contains_true_iff _ cfg hash fuel hv hsz hfit hfuel'] at hc
  rw [bloom_contains_true_iff _ cfg hash fuel hv hsz' hfit' hfuel'] at hc'
  rw [bloom_contains_true_iff _ cfg hash fuel hv hrs hrf hfuel']
  intro g hg
  have h1 := hc g hg
  have h2 := hc' g hg
  unfold hit at h1 h2 ⊢
  rw [beq_iff_eq] at h1 h2 ⊢
  rw [hun.2 _, if_pos (wordIdx_lt cfg.words g hv.1)]
  exact and_mask _ _ _ h1 h2

theorem or_right_comm' (x y m : UInt64) : (x ||| y) ||| m = (x ||| m) ||| y := by bv_decide (config := { timeout := 120 })

theorem UnionOf.orProbe {n : Nat} {a b r : Array UInt64} (words : UInt32) (g : UInt64)
    (h : UnionOf n a b r) (hw : wordIdx words g < n) :
    UnionOf n (orProbe words a g) b (orProbe words r g) := by
  refine ⟨by rw [orProbe_size, orProbe_size, h.1], ?_⟩
  intro j
  unfold Oak.Stdlib.ProbabilisticFilters.orProbe
  rw [getD_set, getD_set, h.1]
  by_cases hj : wordIdx words g = j ∧ wordIdx words g < a.size
  · rw [if_pos hj, if_pos hj, h.2 _, if_pos hw, ← hj.1, if_pos hw]
    exact or_right_comm' _ _ _
  · rw [if_neg hj, if_neg hj, h.2 j]

theorem UnionOf.foldl {n : Nat} {b : Array UInt64} (words : UInt32) :
    ∀ (gs : List UInt64) (a r : Array UInt64), UnionOf n a b r →
    (∀ g ∈ gs, wordIdx words g < n) →
    UnionOf n (gs.foldl (Oak.Stdlib.ProbabilisticFilters.orProbe words) a) b
      (gs.foldl (Oak.Stdlib.ProbabilisticFilters.orProbe words) r) := by
  intro gs
  induction gs with
  | nil => intro a r h _; exact h
  | cons g gs ih =>
    intro a r h hin
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (h.orProbe words g (hin g List.mem_cons_self))
      (fun g1 hg1 => hin g1 (List.mem_cons_of_mem _ hg1))

/-- Law 2f (the union is the filter of the union of the key sets): adding a key
commutes with union. With `a1 = add(a, h)` and `u = union(a, b)`, the storage of
`union(a1, b)` equals the storage of `add(u, h)`. -/
theorem bloom_union_add_comm (a b : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes)
    (hsz : a.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ a.size)
    (hsz' : b.size < 2 ^ 32) (hfit' : cfg.words.toNat ≤ b.size)
    (hfuel : cfg.words.toNat < fuel) (hfuel' : cfg.probes.toNat < fuel) :
    ∃ a1 u r, bloom_add a cfg hash fuel = some (.Ok true, a1) ∧
      bloom_union a cfg b cfg fuel = some (.Ok cfg.words, u) ∧
      bloom_union a1 cfg b cfg fuel = some (.Ok cfg.words, r) ∧
      bloom_add u cfg hash fuel = some (.Ok true, r) := by
  obtain ⟨u, hu, hun⟩ := bloom_union_spec a b cfg fuel hv hsz hfit hsz' hfit' hfuel
  have ha := bloom_add_eq a cfg hash fuel hv hsz hfit hfuel'
  have hus : u.size < 2 ^ 32 := by rw [hun.1]; exact hsz
  have huf : cfg.words.toNat ≤ u.size := by rw [hun.1]; exact hfit
  have hau := bloom_add_eq u cfg hash fuel hv hus huf hfuel'
  have has := foldl_orProbe_size cfg.words (probeSeq cfg.probes cfg.seed hash) a
  obtain ⟨r, hr, hrn⟩ := bloom_union_spec _ b cfg fuel hv (by rw [has]; exact hsz)
    (by rw [has]; exact hfit) hsz' hfit' hfuel
  refine ⟨_, u, r, ha, hu, hr, ?_⟩
  rw [hau]
  have := UnionOf.foldl (b := b) cfg.words (probeSeq cfg.probes cfg.seed hash) a u hun
    (fun g _ => wordIdx_lt cfg.words g hv.1)
  rw [hrn.unique this]

/-! ## Blocked Bloom filter -/

/-- Validity of a blocked configuration: between 1 and `BLOCKED_MAX_BLOCKS`
blocks of eight words. -/
def BlockedValid (cfg : Blocked) : Prop :=
  cfg.blocks ≠ 0 ∧ cfg.blocks.toNat ≤ 536870911

theorem blocked_valid_true (cfg : Blocked) (fuel : Nat) (h : BlockedValid cfg) :
    blocked_valid cfg fuel = some true := by
  have a : (0 : UInt32) < cfg.blocks := UInt32.pos_iff_ne_zero.mpr h.1
  have c : cfg.blocks ≤ 536870911 := UInt32.le_iff_toNat_le.mpr h.2
  simp [blocked_valid, BLOCKED_MAX_BLOCKS, a, c]

theorem blocked_valid_false (cfg : Blocked) (fuel : Nat) (h : ¬ BlockedValid cfg) :
    blocked_valid cfg fuel = some false := by
  cases hb : ((decide (cfg.blocks > (0 : UInt32))) && (decide (cfg.blocks <= BLOCKED_MAX_BLOCKS)))
  · unfold blocked_valid; rw [hb]; rfl
  · exfalso; apply h
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, BLOCKED_MAX_BLOCKS] at hb
    have h3 : cfg.blocks.toNat ≤ (536870911 : UInt32).toNat :=
      UInt32.le_iff_toNat_le.mp (of_decide_eq_true hb.2)
    exact ⟨UInt32.pos_iff_ne_zero.mp hb.1, h3⟩

theorem blocked_words_eq (cfg : Blocked) (fuel : Nat) :
    blocked_words cfg fuel = some (cfg.blocks <<< (3 : UInt32)) := rfl

theorem shl3_toNat (x : UInt32) (h : x.toNat ≤ 536870911) :
    (x <<< (3 : UInt32)).toNat = x.toNat * 8 := by
  rw [UInt32.toNat_shiftLeft, show (3 : UInt32).toNat % 32 = 3 by decide, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  omega

/-- First word of the block selected by mixed hash `h`. -/
def blockBase (cfg : Blocked) (h : UInt64) : UInt32 :=
  red ((h >>> (32 : UInt64)).toUInt32) cfg.blocks <<< (3 : UInt32)

theorem blocked_base_eq (cfg : Blocked) (h : UInt64) (fuel : Nat) :
    blocked_base cfg h fuel = some (blockBase cfg h) := rfl

theorem blockBase_bound (cfg : Blocked) (h : UInt64) (hv : BlockedValid cfg) :
    (blockBase cfg h).toNat + 8 ≤ cfg.blocks.toNat * 8 := by
  have hr := red_lt ((h >>> (32 : UInt64)).toUInt32) cfg.blocks hv.1
  have hb := hv.2
  unfold blockBase
  rw [shl3_toNat _ (by omega)]
  omega

theorem blockBase_add8 (cfg : Blocked) (h : UInt64) (hv : BlockedValid cfg) :
    (blockBase cfg h + 8).toNat = (blockBase cfg h).toNat + 8 := by
  have hb := blockBase_bound cfg h hv
  have hv2 := hv.2
  rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 by decide]
  apply Nat.mod_eq_of_lt
  omega

/-- Law 3 (the block window is in bounds): for every valid configuration and
every hash, `blocked_base` and `blocked_words` succeed, the eight-word window
`[base, base + 8)` ends at or before `blocked_words cfg = 8 * cfg.blocks`, and
`base + 8` does not wrap in `u32`. -/
theorem blocked_window_in_bounds (cfg : Blocked) (h : UInt64) (fuel : Nat) (hv : BlockedValid cfg) :
    ∃ base words, blocked_base cfg h fuel = some base ∧ blocked_words cfg fuel = some words ∧
      words.toNat = 8 * cfg.blocks.toNat ∧ base.toNat + 8 ≤ words.toNat ∧
      (base + 8).toNat = base.toNat + 8 := by
  have hb := blockBase_bound cfg h hv
  refine ⟨_, _, rfl, rfl, ?_, ?_, blockBase_add8 cfg h hv⟩
  · rw [shl3_toNat _ hv.2]; omega
  · rw [shl3_toNat _ hv.2]; exact hb

/-- Mask of lane `lane` (0 to 7) derived from the lane-field word `f`. -/
def laneBit (f : UInt64) (lane : UInt64) : UInt64 :=
  (1 : UInt64) <<< ((f >>> ((16 : UInt64) + ((6 : UInt64) * lane))) &&& (63 : UInt64))

theorem blocked_bit_eq (f lane : UInt64) (fuel : Nat) :
    blocked_bit f lane fuel = some (laneBit f lane) := rfl

theorem blocked_fields_eq (h : UInt64) (fuel : Nat) :
    blocked_fields h fuel = some (h * (11400714819323198485 : UInt64)) := rfl

/-- The window write-back of the extraction: `s` with `blk` spliced in at `lo`. -/
def wb (s : Array UInt64) (lo : Nat) (blk : Array UInt64) : Array UInt64 :=
  (s.extract 0 lo) ++ blk ++ (s.extract (lo + blk.size) s.size)

theorem getD_extract (s : Array UInt64) (a b j : Nat) (h : a + j < b) (hb : b ≤ s.size) :
    (s.extract a b).getD j 0 = s.getD (a + j) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
    if_pos (by omega)]

theorem getD_append_left (a b : Array UInt64) (j : Nat) (h : j < a.size) :
    (a ++ b).getD j 0 = a.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_left h]

theorem getD_append_right (a b : Array UInt64) (j : Nat) (h : a.size ≤ j) :
    (a ++ b).getD j 0 = b.getD (j - a.size) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_right h]

theorem wb_size (s : Array UInt64) (lo : Nat) (blk : Array UInt64) (h : lo + blk.size ≤ s.size) :
    (wb s lo blk).size = s.size := by
  unfold wb
  simp only [Array.size_append, Array.size_extract]
  omega

theorem wb_getD (s : Array UInt64) (lo : Nat) (blk : Array UInt64) (h : lo + blk.size ≤ s.size)
    (j : Nat) :
    (wb s lo blk).getD j 0 =
      if lo ≤ j ∧ j < lo + blk.size then blk.getD (j - lo) 0 else s.getD j 0 := by
  unfold wb
  have hA : (s.extract 0 lo).size = lo := by rw [Array.size_extract]; omega
  have hAB : (s.extract 0 lo ++ blk).size = lo + blk.size := by rw [Array.size_append, hA]
  by_cases h1 : j < lo
  · rw [if_neg (by omega), getD_append_left _ _ _ (by omega), getD_append_left _ _ _ (by omega),
      getD_extract _ _ _ _ (by omega) (by omega), Nat.zero_add]
  · by_cases h2 : j < lo + blk.size
    · rw [if_pos ⟨by omega, h2⟩, getD_append_left _ _ _ (by omega),
        getD_append_right _ _ _ (by omega), hA]
    · rw [if_neg (by omega), getD_append_right _ _ _ (by omega), hAB]
      by_cases h3 : j < s.size
      · rw [getD_extract _ _ _ _ (by omega) (Nat.le_refl _)]
        congr 1
        omega
      · rw [getD_of_le _ _ (by rw [Array.size_extract]; omega), getD_of_le _ _ (by omega)]

/-- The straight-line body of `blocked_add`, lane by lane, as the extraction
writes it. -/
def blockedStore (storage : Array UInt64) (block_lo hi : Nat) (f : UInt64) : Array UInt64 :=
  let block : Array UInt64 := storage.extract block_lo hi
  let block := block.setIfInBounds 0 ((block.getD 0 (0 : UInt64)) ||| laneBit f 0)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  let block := block.setIfInBounds 1 ((block.getD 1 (0 : UInt64)) ||| laneBit f 1)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  let block := block.setIfInBounds 2 ((block.getD 2 (0 : UInt64)) ||| laneBit f 2)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  let block := block.setIfInBounds 3 ((block.getD 3 (0 : UInt64)) ||| laneBit f 3)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  let block := block.setIfInBounds 4 ((block.getD 4 (0 : UInt64)) ||| laneBit f 4)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  let block := block.setIfInBounds 5 ((block.getD 5 (0 : UInt64)) ||| laneBit f 5)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  let block := block.setIfInBounds 6 ((block.getD 6 (0 : UInt64)) ||| laneBit f 6)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  let block := block.setIfInBounds 7 ((block.getD 7 (0 : UInt64)) ||| laneBit f 7)
  let storage := ((storage.extract 0 block_lo) ++ block ++ (storage.extract (block_lo + block.size) storage.size))
  storage

theorem blocked_add_eq_store (storage : Array UInt64) (cfg : Blocked) (hash : UInt64) (fuel : Nat)
    (hv : BlockedValid cfg) (hnot : ¬ storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32)) :
    blocked_add storage cfg hash fuel = some (.Ok true,
      blockedStore storage (blockBase cfg (mix (hash ^^^ cfg.seed))).toNat
        (blockBase cfg (mix (hash ^^^ cfg.seed)) + 8).toNat
        (mix (hash ^^^ cfg.seed) * (11400714819323198485 : UInt64))) := by
  unfold blocked_add
  simp only [blocked_valid_true cfg fuel hv, blocked_words_eq, mix64_eq, blocked_base_eq,
    blocked_fields_eq, blocked_bit_eq, hnot, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceIte]
  rfl

/-- One lane of `blocked_add` on the pair (storage, block window). -/
def laneStep (lo : Nat) (f : UInt64) (k : Nat) (lane : UInt64)
    (st : Array UInt64 × Array UInt64) : Array UInt64 × Array UInt64 :=
  (wb st.1 lo (st.2.setIfInBounds k (st.2.getD k 0 ||| laneBit f lane)),
    st.2.setIfInBounds k (st.2.getD k 0 ||| laneBit f lane))

/-- `n` consecutive lanes starting at lane `k`. -/
def lanes (lo : Nat) (f : UInt64) : Nat → Nat → Array UInt64 → Array UInt64 → Array UInt64
  | 0, _, storage, _ => storage
  | n + 1, k, storage, block =>
    lanes lo f n (k + 1)
      (wb storage lo (block.setIfInBounds k (block.getD k 0 ||| laneBit f (UInt64.ofNat k))))
      (block.setIfInBounds k (block.getD k 0 ||| laneBit f (UInt64.ofNat k)))

theorem blockedStore_eq_lanes (s : Array UInt64) (lo hi : Nat) (f : UInt64) :
    blockedStore s lo hi f = lanes lo f 8 0 s (s.extract lo hi) := by
  unfold blockedStore
  simp only [lanes, wb, Nat.reduceAdd]
  rfl

theorem lanes_succ (lo : Nat) (f : UInt64) (n k : Nat) (storage block : Array UInt64) :
    lanes lo f (n + 1) k storage block =
      lanes lo f n (k + 1) (laneStep lo f k (UInt64.ofNat k) (storage, block)).1
        (laneStep lo f k (UInt64.ofNat k) (storage, block)).2 := rfl

/-- Invariant after the first `k` lanes: the window copy has the first `k` lane
masks OR-ed in, the storage agrees with the window copy inside the window and
with the original storage outside it. -/
def LaneInv (s : Array UInt64) (lo : Nat) (f : UInt64) (k : Nat)
    (st : Array UInt64 × Array UInt64) : Prop :=
  st.2.size = 8 ∧ st.1.size = s.size ∧
    (∀ j, st.1.getD j 0 = if lo ≤ j ∧ j < lo + 8 then st.2.getD (j - lo) 0 else s.getD j 0) ∧
    (∀ i, i < 8 → st.2.getD i 0 =
      if i < k then s.getD (lo + i) 0 ||| laneBit f (UInt64.ofNat i) else s.getD (lo + i) 0)

theorem laneInv_init (s : Array UInt64) (lo : Nat) (f : UInt64) (h : lo + 8 ≤ s.size) :
    LaneInv s lo f 0 (s, s.extract lo (lo + 8)) := by
  refine ⟨by rw [Array.size_extract]; omega, rfl, ?_, ?_⟩
  · intro j
    by_cases hw : lo ≤ j ∧ j < lo + 8
    · rw [if_pos hw, getD_extract _ _ _ _ (by omega) h]
      congr 1
      omega
    · rw [if_neg hw]
  · intro i hi
    rw [if_neg (by omega), getD_extract _ _ _ _ (by omega) h]

theorem laneInv_step (s : Array UInt64) (lo : Nat) (f : UInt64) (k : Nat) (lane : UInt64)
    (st : Array UInt64 × Array UInt64) (hk : k < 8) (hl : lane = UInt64.ofNat k)
    (hfit : lo + 8 ≤ s.size) (h : LaneInv s lo f k st) :
    LaneInv s lo f (k + 1) (laneStep lo f k lane st) := by
  obtain ⟨hb, hs, hout, hblk⟩ := h
  have hb' : (st.2.setIfInBounds k (st.2.getD k 0 ||| laneBit f lane)).size = 8 := by
    rw [Array.size_setIfInBounds, hb]
  unfold laneStep
  refine ⟨hb', ?_, ?_, ?_⟩
  · show (wb _ _ _).size = _
    rw [wb_size _ _ _ (by rw [hb', hs]; exact hfit), hs]
  · intro j
    show (wb _ _ _).getD j 0 = _
    rw [wb_getD _ _ _ (by rw [hb', hs]; exact hfit), hb']
    by_cases hw : lo ≤ j ∧ j < lo + 8
    · rw [if_pos hw, if_pos hw]
    · rw [if_neg hw, if_neg hw, hout j, if_neg hw]
  · intro i hi
    show (st.2.setIfInBounds k _).getD i 0 = _
    rw [getD_set, hb]
    by_cases hki : k = i
    · subst hki
      rw [if_pos ⟨rfl, hk⟩, if_pos (by omega), hblk k hk, if_neg (by omega), hl]
    · have hne : ¬ (k = i ∧ k < 8) := fun hc => hki hc.1
      rw [if_neg hne, hblk i hi]
      by_cases hik : i < k
      · rw [if_pos hik, if_pos (by omega)]
      · rw [if_neg hik, if_neg (by omega)]

theorem lanes_spec (s : Array UInt64) (lo : Nat) (f : UInt64) (h : lo + 8 ≤ s.size) :
    ∀ (n k : Nat) (storage block : Array UInt64), k + n = 8 →
    LaneInv s lo f k (storage, block) →
    (lanes lo f n k storage block).size = s.size ∧
      ∀ j, (lanes lo f n k storage block).getD j 0 =
        if lo ≤ j ∧ j < lo + 8 then s.getD j 0 ||| laneBit f (UInt64.ofNat (j - lo))
        else s.getD j 0 := by
  intro n
  induction n with
  | zero =>
    intro k storage block hk hinv
    obtain ⟨_, hs, hout, hblk⟩ := hinv
    refine ⟨hs, ?_⟩
    intro j
    show storage.getD j 0 = _
    rw [hout j]
    by_cases hw : lo ≤ j ∧ j < lo + 8
    · rw [if_pos hw, if_pos hw, hblk (j - lo) (by omega), if_pos (by omega),
        show lo + (j - lo) = j by omega]
    · rw [if_neg hw, if_neg hw]
  | succ n ih =>
    intro k storage block hk hinv
    rw [lanes_succ]
    exact ih (k + 1) _ _ (by omega)
      (laneInv_step s lo f k _ (storage, block) (by omega) rfl h hinv)

theorem blockedStore_spec (s : Array UInt64) (lo : Nat) (f : UInt64) (h : lo + 8 ≤ s.size) :
    (blockedStore s lo (lo + 8) f).size = s.size ∧
      ∀ j, (blockedStore s lo (lo + 8) f).getD j 0 =
        if lo ≤ j ∧ j < lo + 8 then s.getD j 0 ||| laneBit f (UInt64.ofNat (j - lo))
        else s.getD j 0 := by
  rw [blockedStore_eq_lanes]
  exact lanes_spec s lo f h 8 0 s _ rfl (laneInv_init s lo f h)

/-- Window base (as a word index) of a key hash under a blocked configuration. -/
def blkBase (cfg : Blocked) (hash : UInt64) : Nat :=
  (blockBase cfg (mix (hash ^^^ cfg.seed))).toNat

/-- Lane-field word of a key hash under a blocked configuration. -/
def blkField (cfg : Blocked) (hash : UInt64) : UInt64 :=
  mix (hash ^^^ cfg.seed) * (11400714819323198485 : UInt64)

theorem blkBase_bound (cfg : Blocked) (hash : UInt64) (hv : BlockedValid cfg) :
    blkBase cfg hash + 8 ≤ cfg.blocks.toNat * 8 := blockBase_bound cfg _ hv

theorem blocked_fit (storage : Array UInt64) (cfg : Blocked) (hv : BlockedValid cfg)
    (hsz : storage.size < 2 ^ 32) (hfit : cfg.blocks.toNat * 8 ≤ storage.size) :
    ¬ storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32) := by
  rw [fit_iff _ _ hsz, shl3_toNat _ hv.2]; omega

/-- Law 3 (specification of `blocked_add`): on a valid configuration with enough
storage, for every fuel, `blocked_add` succeeds with `Ok true`, preserves the
size, ORs lane mask `k` into word `base + k` for `k < 8`, and leaves every word
outside the window unchanged. -/
theorem blocked_add_spec (storage : Array UInt64) (cfg : Blocked) (hash : UInt64) (fuel : Nat)
    (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size) :
    ∃ s', blocked_add storage cfg hash fuel = some (.Ok true, s') ∧ s'.size = storage.size ∧
      ∀ j, s'.getD j 0 =
        if blkBase cfg hash ≤ j ∧ j < blkBase cfg hash + 8
        then storage.getD j 0 ||| laneBit (blkField cfg hash) (UInt64.ofNat (j - blkBase cfg hash))
        else storage.getD j 0 := by
  have hb := blkBase_bound cfg hash hv
  have h := blocked_add_eq_store storage cfg hash fuel hv (blocked_fit storage cfg hv hsz hfit)
  rw [blockBase_add8 cfg _ hv] at h
  exact ⟨_, h, blockedStore_spec storage (blkBase cfg hash) (blkField cfg hash) (by omega)⟩

/-- Law 3 (monotonicity): a successful `blocked_add` preserves the size and every
word of the result is a bitwise superset of the input word. -/
theorem blocked_add_monotone (storage storage' : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (r : Result_Bool_Error) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size)
    (h : blocked_add storage cfg hash fuel = some (r, storage')) :
    storage'.size = storage.size ∧
      ∀ i, storage'.getD i 0 &&& storage.getD i 0 = storage.getD i 0 := by
  obtain ⟨s', hs', hsize, hget⟩ := blocked_add_spec storage cfg hash fuel hv hsz hfit
  rw [hs'] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  refine ⟨hsize, ?_⟩
  intro i
  rw [hget i]
  split
  · exact or_superset _ _
  · exact UInt64.and_self

/-- The straight-line `missing` word of `blocked_contains`. -/
def blockedMissing (block : Array UInt64) (f : UInt64) : UInt64 :=
  ((((((((laneBit f 0 &&& ((block.getD 0 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64))) ||| (laneBit f 1 &&& ((block.getD 1 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64)))) ||| (laneBit f 2 &&& ((block.getD 2 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64)))) ||| (laneBit f 3 &&& ((block.getD 3 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64)))) ||| (laneBit f 4 &&& ((block.getD 4 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64)))) ||| (laneBit f 5 &&& ((block.getD 5 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64)))) ||| (laneBit f 6 &&& ((block.getD 6 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64)))) ||| (laneBit f 7 &&& ((block.getD 7 (0 : UInt64)) ^^^ (18446744073709551615 : UInt64))))

theorem blocked_contains_eq_missing (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg)
    (hnot : ¬ storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32)) :
    blocked_contains storage cfg hash fuel = some (.Ok
      (blockedMissing (storage.extract (blockBase cfg (mix (hash ^^^ cfg.seed))).toNat
        (blockBase cfg (mix (hash ^^^ cfg.seed)) + 8).toNat) (blkField cfg hash) == 0)) := by
  unfold blocked_contains
  simp only [blocked_valid_true cfg fuel hv, blocked_words_eq, mix64_eq, blocked_base_eq,
    blocked_fields_eq, blocked_bit_eq, hnot, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceIte]
  rfl

/-- Every lane bit of the key is set in the window starting at word `lo`. -/
def BlockHit (s : Array UInt64) (lo : Nat) (f : UInt64) : Prop :=
  ∀ k, k < 8 → s.getD (lo + k) 0 &&& laneBit f (UInt64.ofNat k) = laneBit f (UInt64.ofNat k)

theorem missing_zero_iff (x0 x1 x2 x3 x4 x5 x6 x7 m0 m1 m2 m3 m4 m5 m6 m7 : UInt64) :
    ((((((((m0 &&& (x0 ^^^ 18446744073709551615)) ||| (m1 &&& (x1 ^^^ 18446744073709551615))) |||
      (m2 &&& (x2 ^^^ 18446744073709551615))) ||| (m3 &&& (x3 ^^^ 18446744073709551615))) |||
      (m4 &&& (x4 ^^^ 18446744073709551615))) ||| (m5 &&& (x5 ^^^ 18446744073709551615))) |||
      (m6 &&& (x6 ^^^ 18446744073709551615))) ||| (m7 &&& (x7 ^^^ 18446744073709551615))) = 0 ↔
    (x0 &&& m0 = m0 ∧ x1 &&& m1 = m1 ∧ x2 &&& m2 = m2 ∧ x3 &&& m3 = m3 ∧
      x4 &&& m4 = m4 ∧ x5 &&& m5 = m5 ∧ x6 &&& m6 = m6 ∧ x7 &&& m7 = m7) := by
  constructor
  · intro h; bv_decide (config := { timeout := 120 })
  · intro h; bv_decide (config := { timeout := 120 })

theorem blockHit_iff (s : Array UInt64) (lo : Nat) (f : UInt64) :
    BlockHit s lo f ↔
      (s.getD (lo + 0) 0 &&& laneBit f 0 = laneBit f 0 ∧
       s.getD (lo + 1) 0 &&& laneBit f 1 = laneBit f 1 ∧
       s.getD (lo + 2) 0 &&& laneBit f 2 = laneBit f 2 ∧
       s.getD (lo + 3) 0 &&& laneBit f 3 = laneBit f 3 ∧
       s.getD (lo + 4) 0 &&& laneBit f 4 = laneBit f 4 ∧
       s.getD (lo + 5) 0 &&& laneBit f 5 = laneBit f 5 ∧
       s.getD (lo + 6) 0 &&& laneBit f 6 = laneBit f 6 ∧
       s.getD (lo + 7) 0 &&& laneBit f 7 = laneBit f 7) := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega)⟩
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ k hk
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | 6, _ => exact h6
    | 7, _ => exact h7
    | k + 8, hk => omega

theorem blockedMissing_zero_iff (s : Array UInt64) (lo : Nat) (f : UInt64) (h : lo + 8 ≤ s.size) :
    (blockedMissing (s.extract lo (lo + 8)) f == 0) = true ↔ BlockHit s lo f := by
  unfold blockedMissing
  rw [getD_extract s lo (lo + 8) 0 (by omega) h, getD_extract s lo (lo + 8) 1 (by omega) h,
    getD_extract s lo (lo + 8) 2 (by omega) h, getD_extract s lo (lo + 8) 3 (by omega) h,
    getD_extract s lo (lo + 8) 4 (by omega) h, getD_extract s lo (lo + 8) 5 (by omega) h,
    getD_extract s lo (lo + 8) 6 (by omega) h, getD_extract s lo (lo + 8) 7 (by omega) h,
    beq_iff_eq, blockHit_iff]
  exact missing_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Characterization of `blocked_contains`: on a valid configuration with enough
storage, for every fuel, it returns `Ok true` exactly when all eight lane bits
of the key are set in the key's block. -/
theorem blocked_contains_true_iff (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size) :
    blocked_contains storage cfg hash fuel = some (.Ok true) ↔
      BlockHit storage (blkBase cfg hash) (blkField cfg hash) := by
  have hb := blkBase_bound cfg hash hv
  rw [blocked_contains_eq_missing storage cfg hash fuel hv (blocked_fit storage cfg hv hsz hfit),
    blockBase_add8 cfg _ hv]
  simp only [Option.some.injEq, Result_Bool_Error.Ok.injEq]
  exact blockedMissing_zero_iff storage (blkBase cfg hash) (blkField cfg hash) (by omega)

/-- `blocked_contains` always answers `Ok` on a valid configuration with enough
storage. -/
theorem blocked_contains_ok (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size) :
    ∃ b, blocked_contains storage cfg hash fuel = some (.Ok b) :=
  ⟨_, blocked_contains_eq_missing storage cfg hash fuel hv (blocked_fit storage cfg hv hsz hfit)⟩

/-- Law 3 (no false negatives): after a successful `blocked_add` of a key,
`blocked_contains` of the same key on the resulting storage is `Ok true`. -/
theorem blocked_add_contains (storage storage' : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size)
    (h : blocked_add storage cfg hash fuel = some (.Ok true, storage')) :
    blocked_contains storage' cfg hash fuel = some (.Ok true) := by
  obtain ⟨s', hs', hsize, hget⟩ := blocked_add_spec storage cfg hash fuel hv hsz hfit
  rw [hs'] at h
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
  subst h
  rw [blocked_contains_true_iff s' cfg hash fuel hv (by rw [hsize]; exact hsz)
    (by rw [hsize]; exact hfit)]
  intro k hk
  rw [hget _, if_pos (by omega), Nat.add_sub_cancel_left]
  exact or_mask _ _

/-- Law 3 (monotone membership): if the first `8 * cfg.blocks` words of `s2` are
bitwise supersets of those of `s1` and the key is present in `s1`, it is present
in `s2`. -/
theorem blocked_contains_mono (s1 s2 : Array UInt64) (cfg : Blocked) (hash : UInt64) (fuel : Nat)
    (hv : BlockedValid cfg)
    (hsz1 : s1.size < 2 ^ 32) (hfit1 : cfg.blocks.toNat * 8 ≤ s1.size)
    (hsz2 : s2.size < 2 ^ 32) (hfit2 : cfg.blocks.toNat * 8 ≤ s2.size)
    (hsub : ∀ i, i < cfg.blocks.toNat * 8 → s2.getD i 0 &&& s1.getD i 0 = s1.getD i 0)
    (h : blocked_contains s1 cfg hash fuel = some (.Ok true)) :
    blocked_contains s2 cfg hash fuel = some (.Ok true) := by
  have hb := blkBase_bound cfg hash hv
  rw [blocked_contains_true_iff _ cfg hash fuel hv hsz1 hfit1] at h
  rw [blocked_contains_true_iff _ cfg hash fuel hv hsz2 hfit2]
  intro k hk
  exact mask_superset _ _ _ (hsub _ (by omega)) (h k hk)

/-- Law 3 (persistence): a key that is present stays present after any further
`blocked_add` of any key. -/
theorem blocked_add_persist (storage storage' : Array UInt64) (cfg : Blocked)
    (key other : UInt64) (fuel : Nat) (r : Result_Bool_Error)
    (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size)
    (hc : blocked_contains storage cfg key fuel = some (.Ok true))
    (h : blocked_add storage cfg other fuel = some (r, storage')) :
    blocked_contains storage' cfg key fuel = some (.Ok true) := by
  obtain ⟨hsize, hsup⟩ := blocked_add_monotone storage storage' cfg other fuel r hv hsz hfit h
  exact blocked_contains_mono storage storage' cfg key fuel hv hsz hfit (by rw [hsize]; exact hsz)
    (by rw [hsize]; exact hfit) (fun i _ => hsup i) hc

/-! ### Blocked failure frames -/

theorem blocked_add_invalid (storage : Array UInt64) (cfg : Blocked) (hash : UInt64) (fuel : Nat)
    (h : ¬ BlockedValid cfg) :
    blocked_add storage cfg hash fuel = some (.Err .InvalidConfig, storage) := by
  unfold blocked_add
  simp only [blocked_valid_false cfg fuel h, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Bool.not_false, ↓reduceIte]

theorem blocked_add_short (storage : Array UInt64) (cfg : Blocked) (hash : UInt64) (fuel : Nat)
    (hv : BlockedValid cfg) (h : storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32)) :
    blocked_add storage cfg hash fuel = some (.Err .StorageTooSmall, storage) := by
  unfold blocked_add
  simp only [blocked_valid_true cfg fuel hv, blocked_words_eq, h, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_eq_true, decide_true,
    ↓reduceIte]

theorem blocked_contains_invalid (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (h : ¬ BlockedValid cfg) :
    blocked_contains storage cfg hash fuel = some (.Err .InvalidConfig) := by
  simp [blocked_contains, blocked_valid_false cfg fuel h]

theorem blocked_contains_short (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg)
    (h : storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32)) :
    blocked_contains storage cfg hash fuel = some (.Err .StorageTooSmall) := by
  simp [blocked_contains, blocked_valid_true cfg fuel hv, blocked_words_eq, h]

theorem blocked_reset_invalid (storage : Array UInt64) (cfg : Blocked) (fuel : Nat)
    (h : ¬ BlockedValid cfg) :
    blocked_reset storage cfg fuel = some (.Err .InvalidConfig, storage) := by
  simp [blocked_reset, blocked_valid_false cfg fuel h]

theorem blocked_reset_short (storage : Array UInt64) (cfg : Blocked) (fuel : Nat)
    (hv : BlockedValid cfg) (h : storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32)) :
    blocked_reset storage cfg fuel = some (.Err .StorageTooSmall, storage) := by
  simp [blocked_reset, blocked_valid_true cfg fuel hv, blocked_words_eq, h]

theorem blocked_same_ne (dc sc : Blocked) (hne : dc ≠ sc) :
    ((dc.blocks == sc.blocks) && (dc.seed == sc.seed)) = false := by
  cases hb : ((dc.blocks == sc.blocks) && (dc.seed == sc.seed))
  · rfl
  · exfalso; apply hne
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    cases dc; cases sc; simp_all

theorem blocked_union_invalid (dst src : Array UInt64) (dc sc : Blocked) (fuel : Nat)
    (h : ¬ BlockedValid dc ∨ ¬ BlockedValid sc) :
    blocked_union dst dc src sc fuel = some (.Err .InvalidConfig, dst) := by
  by_cases hd : BlockedValid dc
  · have hs : ¬ BlockedValid sc := h.resolve_left (fun x => x hd)
    simp [blocked_union, blocked_valid_true dc fuel hd, blocked_valid_false sc fuel hs]
  · by_cases hs : BlockedValid sc
    · simp [blocked_union, blocked_valid_false dc fuel hd, blocked_valid_true sc fuel hs]
    · simp [blocked_union, blocked_valid_false dc fuel hd, blocked_valid_false sc fuel hs]

theorem blocked_union_incompatible (dst src : Array UInt64) (dc sc : Blocked) (fuel : Nat)
    (hd : BlockedValid dc) (hs : BlockedValid sc) (hne : dc ≠ sc) :
    blocked_union dst dc src sc fuel = some (.Err .Incompatible, dst) := by
  simp [blocked_union, blocked_valid_true dc fuel hd, blocked_valid_true sc fuel hs, blocked_same,
    blocked_same_ne dc sc hne]

theorem blocked_union_short (dst src : Array UInt64) (cfg : Blocked) (fuel : Nat)
    (hv : BlockedValid cfg)
    (h : dst.size.toUInt32 < cfg.blocks <<< (3 : UInt32) ∨
      src.size.toUInt32 < cfg.blocks <<< (3 : UInt32)) :
    blocked_union dst cfg src cfg fuel = some (.Err .StorageTooSmall, dst) := by
  simp [blocked_union, blocked_valid_true cfg fuel hv, blocked_same, blocked_words_eq, h]

theorem blocked_intersect_invalid (dst src : Array UInt64) (dc sc : Blocked) (fuel : Nat)
    (h : ¬ BlockedValid dc ∨ ¬ BlockedValid sc) :
    blocked_intersect dst dc src sc fuel = some (.Err .InvalidConfig, dst) := by
  by_cases hd : BlockedValid dc
  · have hs : ¬ BlockedValid sc := h.resolve_left (fun x => x hd)
    simp [blocked_intersect, blocked_valid_true dc fuel hd, blocked_valid_false sc fuel hs]
  · by_cases hs : BlockedValid sc
    · simp [blocked_intersect, blocked_valid_false dc fuel hd, blocked_valid_true sc fuel hs]
    · simp [blocked_intersect, blocked_valid_false dc fuel hd, blocked_valid_false sc fuel hs]

theorem blocked_intersect_incompatible (dst src : Array UInt64) (dc sc : Blocked) (fuel : Nat)
    (hd : BlockedValid dc) (hs : BlockedValid sc) (hne : dc ≠ sc) :
    blocked_intersect dst dc src sc fuel = some (.Err .Incompatible, dst) := by
  simp [blocked_intersect, blocked_valid_true dc fuel hd, blocked_valid_true sc fuel hs,
    blocked_same, blocked_same_ne dc sc hne]

theorem blocked_intersect_short (dst src : Array UInt64) (cfg : Blocked) (fuel : Nat)
    (hv : BlockedValid cfg)
    (h : dst.size.toUInt32 < cfg.blocks <<< (3 : UInt32) ∨
      src.size.toUInt32 < cfg.blocks <<< (3 : UInt32)) :
    blocked_intersect dst cfg src cfg fuel = some (.Err .StorageTooSmall, dst) := by
  simp [blocked_intersect, blocked_valid_true cfg fuel hv, blocked_same, blocked_words_eq, h]

/-! ### Blocked union and intersection -/

/-- Law 3 (union): `blocked_union` makes each of the first `8 * cfg.blocks` words
the OR of the two inputs and leaves the rest of `dst` unchanged. -/
theorem blocked_union_spec (dst src : Array UInt64) (cfg : Blocked) (fuel : Nat)
    (hv : BlockedValid cfg)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.blocks.toNat * 8 ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.blocks.toNat * 8 ≤ src.size)
    (hfuel : cfg.blocks.toNat * 8 < fuel) :
    ∃ r, blocked_union dst cfg src cfg fuel = some (.Ok (cfg.blocks <<< (3 : UInt32)), r) ∧
      UnionOf (cfg.blocks.toNat * 8) dst src r := by
  have hnot := blocked_fit dst cfg hv hsz hfit
  have hnot' := blocked_fit src cfg hv hsz' hfit'
  have h8 := shl3_toNat cfg.blocks hv.2
  obtain ⟨r, h, hu⟩ := words_union_spec dst src (cfg.blocks <<< (3 : UInt32)) fuel
    (by rw [h8]; exact hfuel) (by rw [h8]; exact hfit)
  rw [h8] at hu
  exact ⟨r, by simp [blocked_union, blocked_valid_true cfg fuel hv, blocked_same,
    blocked_words_eq, hnot, hnot', h], hu⟩

theorem blocked_intersect_spec (dst src : Array UInt64) (cfg : Blocked) (fuel : Nat)
    (hv : BlockedValid cfg)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.blocks.toNat * 8 ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.blocks.toNat * 8 ≤ src.size)
    (hfuel : cfg.blocks.toNat * 8 < fuel) :
    ∃ r, blocked_intersect dst cfg src cfg fuel = some (.Ok (cfg.blocks <<< (3 : UInt32)), r) ∧
      InterOf (cfg.blocks.toNat * 8) dst src r := by
  have hnot := blocked_fit dst cfg hv hsz hfit
  have hnot' := blocked_fit src cfg hv hsz' hfit'
  have h8 := shl3_toNat cfg.blocks hv.2
  obtain ⟨r, h, hu⟩ := words_intersect_spec dst src (cfg.blocks <<< (3 : UInt32)) fuel
    (by rw [h8]; exact hfuel) (by rw [h8]; exact hfit)
  rw [h8] at hu
  exact ⟨r, by simp [blocked_intersect, blocked_valid_true cfg fuel hv, blocked_same,
    blocked_words_eq, hnot, hnot', h], hu⟩

/-- Law 3 (union): a key present in either input is present in the union. -/
theorem blocked_union_contains (dst src r : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.blocks.toNat * 8 ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.blocks.toNat * 8 ≤ src.size)
    (hfuel : cfg.blocks.toNat * 8 < fuel) (res : Result_u32_Error)
    (hu : blocked_union dst cfg src cfg fuel = some (res, r))
    (hc : blocked_contains dst cfg hash fuel = some (.Ok true) ∨
      blocked_contains src cfg hash fuel = some (.Ok true)) :
    blocked_contains r cfg hash fuel = some (.Ok true) := by
  obtain ⟨r', h, hun⟩ := blocked_union_spec dst src cfg fuel hv hsz hfit hsz' hfit' hfuel
  rw [h] at hu
  simp only [Option.some.injEq, Prod.mk.injEq] at hu
  obtain ⟨_, rfl⟩ := hu
  have hrs : r'.size < 2 ^ 32 := by rw [hun.1]; exact hsz
  have hrf : cfg.blocks.toNat * 8 ≤ r'.size := by rw [hun.1]; exact hfit
  rcases hc with hc | hc
  · exact blocked_contains_mono dst r' cfg hash fuel hv hsz hfit hrs hrf hun.left hc
  · exact blocked_contains_mono src r' cfg hash fuel hv hsz' hfit' hrs hrf hun.right hc

/-- Law 3 (intersection): a key present in both inputs is present in the
intersection. -/
theorem blocked_intersect_contains (dst src r : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg)
    (hsz : dst.size < 2 ^ 32) (hfit : cfg.blocks.toNat * 8 ≤ dst.size)
    (hsz' : src.size < 2 ^ 32) (hfit' : cfg.blocks.toNat * 8 ≤ src.size)
    (hfuel : cfg.blocks.toNat * 8 < fuel) (res : Result_u32_Error)
    (hu : blocked_intersect dst cfg src cfg fuel = some (res, r))
    (hc : blocked_contains dst cfg hash fuel = some (.Ok true))
    (hc' : blocked_contains src cfg hash fuel = some (.Ok true)) :
    blocked_contains r cfg hash fuel = some (.Ok true) := by
  obtain ⟨r', h, hun⟩ := blocked_intersect_spec dst src cfg fuel hv hsz hfit hsz' hfit' hfuel
  rw [h] at hu
  simp only [Option.some.injEq, Prod.mk.injEq] at hu
  obtain ⟨_, rfl⟩ := hu
  have hb := blkBase_bound cfg hash hv
  have hrs : r'.size < 2 ^ 32 := by rw [hun.1]; exact hsz
  have hrf : cfg.blocks.toNat * 8 ≤ r'.size := by rw [hun.1]; exact hfit
  rw [blocked_contains_true_iff _ cfg hash fuel hv hsz hfit] at hc
  rw [blocked_contains_true_iff _ cfg hash fuel hv hsz' hfit'] at hc'
  rw [blocked_contains_true_iff _ cfg hash fuel hv hrs hrf]
  intro k hk
  rw [hun.2 _, if_pos (by omega)]
  exact and_mask _ _ _ (hc k hk) (hc' k hk)

/-- Law 3 (union of key sets): adding a key commutes with `blocked_union`. -/
theorem blocked_union_add_comm (a b : Array UInt64) (cfg : Blocked) (hash : UInt64) (fuel : Nat)
    (hv : BlockedValid cfg)
    (hsz : a.size < 2 ^ 32) (hfit : cfg.blocks.toNat * 8 ≤ a.size)
    (hsz' : b.size < 2 ^ 32) (hfit' : cfg.blocks.toNat * 8 ≤ b.size)
    (hfuel : cfg.blocks.toNat * 8 < fuel) :
    ∃ a1 u r, blocked_add a cfg hash fuel = some (.Ok true, a1) ∧
      blocked_union a cfg b cfg fuel = some (.Ok (cfg.blocks <<< (3 : UInt32)), u) ∧
      blocked_union a1 cfg b cfg fuel = some (.Ok (cfg.blocks <<< (3 : UInt32)), r) ∧
      blocked_add u cfg hash fuel = some (.Ok true, r) := by
  have hb := blkBase_bound cfg hash hv
  obtain ⟨a1, ha1, hs1, hg1⟩ := blocked_add_spec a cfg hash fuel hv hsz hfit
  obtain ⟨u, hu, hun⟩ := blocked_union_spec a b cfg fuel hv hsz hfit hsz' hfit' hfuel
  obtain ⟨r, hr, hrn⟩ := blocked_union_spec a1 b cfg fuel hv (by rw [hs1]; exact hsz)
    (by rw [hs1]; exact hfit) hsz' hfit' hfuel
  obtain ⟨r2, hr2, hs2, hg2⟩ := blocked_add_spec u cfg hash fuel hv (by rw [hun.1]; exact hsz)
    (by rw [hun.1]; exact hfit)
  refine ⟨a1, u, r, ha1, hu, hr, ?_⟩
  have hun2 : UnionOf (cfg.blocks.toNat * 8) a1 b r2 := by
    refine ⟨by rw [hs2, hun.1, hs1], ?_⟩
    intro j
    rw [hg2 j, hun.2 j, hg1 j]
    by_cases hw : blkBase cfg hash ≤ j ∧ j < blkBase cfg hash + 8
    · have hj : j < cfg.blocks.toNat * 8 := by omega
      rw [if_pos hw, if_pos hj, if_pos hj, if_pos hw]
      exact or_right_comm' _ _ _
    · rw [if_neg hw, if_neg hw]
  rw [hr2, hrn.unique hun2]

/-! ## Counting Bloom filter -/

theorem counting_valid_true (cfg : Counting) (fuel : Nat) (h : ProbeValid cfg.words cfg.probes) :
    counting_valid cfg fuel = some true := by
  obtain ⟨h1, h2, h3⟩ := h
  have a : (0 : UInt32) < cfg.words := UInt32.pos_iff_ne_zero.mpr h1
  have b : (0 : UInt32) < cfg.probes := UInt32.pos_iff_ne_zero.mpr h2
  have c : cfg.probes ≤ 32 := UInt32.le_iff_toNat_le.mpr h3
  simp [counting_valid, BLOOM_MAX_PROBES, a, b, c]

theorem counting_valid_false (cfg : Counting) (fuel : Nat)
    (h : ¬ ProbeValid cfg.words cfg.probes) : counting_valid cfg fuel = some false := by
  cases hb : (((decide (cfg.words > (0 : UInt32))) && (decide (cfg.probes > (0 : UInt32)))) &&
      (decide (cfg.probes <= BLOOM_MAX_PROBES)))
  · unfold counting_valid; rw [hb]; rfl
  · exfalso; apply h
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, BLOOM_MAX_PROBES] at hb
    have h3 : cfg.probes.toNat ≤ (32 : UInt32).toNat :=
      UInt32.le_iff_toNat_le.mp (of_decide_eq_true hb.2)
    exact ⟨UInt32.pos_iff_ne_zero.mp hb.1.1, UInt32.pos_iff_ne_zero.mp hb.1.2, h3⟩

/-! ### Counting failure frames -/

theorem counting_add_invalid (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (h : ¬ ProbeValid cfg.words cfg.probes) :
    counting_add storage cfg hash fuel = some (.Err .InvalidConfig, storage) := by
  simp [counting_add, counting_valid_false cfg fuel h]

theorem counting_add_short (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (h : storage.size.toUInt32 < cfg.words) :
    counting_add storage cfg hash fuel = some (.Err .StorageTooSmall, storage) := by
  simp [counting_add, counting_valid_true cfg fuel hv, h]

theorem counting_contains_invalid (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (h : ¬ ProbeValid cfg.words cfg.probes) :
    counting_contains storage cfg hash fuel = some (.Err .InvalidConfig) := by
  simp [counting_contains, counting_valid_false cfg fuel h]

theorem counting_contains_short (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (h : storage.size.toUInt32 < cfg.words) :
    counting_contains storage cfg hash fuel = some (.Err .StorageTooSmall) := by
  simp [counting_contains, counting_valid_true cfg fuel hv, h]

theorem counting_remove_invalid (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (h : ¬ ProbeValid cfg.words cfg.probes) :
    counting_remove storage cfg hash fuel = some (.Err .InvalidConfig, storage) := by
  simp [counting_remove, counting_valid_false cfg fuel h]

theorem counting_remove_short (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (h : storage.size.toUInt32 < cfg.words) :
    counting_remove storage cfg hash fuel = some (.Err .StorageTooSmall, storage) := by
  simp [counting_remove, counting_valid_true cfg fuel hv, h]

theorem counting_reset_invalid (storage : Array UInt64) (cfg : Counting) (fuel : Nat)
    (h : ¬ ProbeValid cfg.words cfg.probes) :
    counting_reset storage cfg fuel = some (.Err .InvalidConfig, storage) := by
  simp [counting_reset, counting_valid_false cfg fuel h]

theorem counting_reset_short (storage : Array UInt64) (cfg : Counting) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (h : storage.size.toUInt32 < cfg.words) :
    counting_reset storage cfg fuel = some (.Err .StorageTooSmall, storage) := by
  simp [counting_reset, counting_valid_true cfg fuel hv, h]

/-! ### Counting insertion and membership -/

/-- Bit offset of the 4-bit counter selected by probe state `g` inside its word. -/
def cshift (g : UInt64) : UInt64 := (g &&& (15 : UInt64)) <<< (2 : UInt64)

/-- The 4-bit counter selected by probe state `g`. -/
def counter (words : UInt32) (s : Array UInt64) (g : UInt64) : UInt64 :=
  (s.getD (wordIdx words g) 0 >>> cshift g) &&& (15 : UInt64)

/-- One insertion probe: increment the counter unless it is saturated at 15. -/
def incProbe (words : UInt32) (s : Array UInt64) (g : UInt64) : Array UInt64 :=
  if counter words s g == 15 then s
  else s.setIfInBounds (wordIdx words g) (s.getD (wordIdx words g) 0 + ((1 : UInt64) <<< cshift g))

theorem incProbe_size (words : UInt32) (s : Array UInt64) (g : UInt64) :
    (incProbe words s g).size = s.size := by
  unfold incProbe
  split
  · rfl
  · simp

theorem foldl_incProbe_size (words : UInt32) : ∀ (gs : List UInt64) (s : Array UInt64),
    (gs.foldl (incProbe words) s).size = s.size := by
  intro gs
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih => intro s; rw [List.foldl_cons, ih, incProbe_size]

theorem counting_add_loop (cfg : Counting) :
    ∀ (n fuel : Nat) (s : Array UInt64) (g d : UInt64) (e : Bool) (p : UInt32),
    p.toNat + n = cfg.probes.toNat → n < fuel →
    ∃ g' d' e' p', counting_add.loop1 s cfg g d e p fuel =
      some ((probeGs n g d p).foldl (incProbe cfg.words) s, g', d', e', p') := by
  intro n
  induction n with
  | zero =>
    intro fuel s g d e p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨g, d, e, p, by simp [counting_add.loop1, hlt, probeGs]⟩
  | succ n ih =>
    intro fuel s g d e p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat p cfg.probes hlt
    rw [counting_add.loop1]
    simp only [hlt, decide_true, ↓reduceIte, reduce32_eq, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, probeGs, List.foldl_cons]
    by_cases hc : counter cfg.words s g == 15
    · have hc' := hc
      unfold counter wordIdx cshift at hc'
      obtain ⟨g', d', e', p', h⟩ := ih f s (g + d) (d + (p + 1).toUInt64) false (p + 1)
        (by omega) (by omega)
      refine ⟨g', d', e', p', ?_⟩
      simp only [hc', ↓reduceIte, Option.bind_some]
      rw [show incProbe cfg.words s g = s by unfold incProbe; rw [if_pos hc]]
      exact h
    · have hc' := hc
      unfold counter wordIdx cshift at hc'
      obtain ⟨g', d', e', p', h⟩ := ih f (incProbe cfg.words s g) (g + d)
        (d + (p + 1).toUInt64) e (p + 1) (by omega) (by omega)
      refine ⟨g', d', e', p', ?_⟩
      simp only [hc', Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      rw [show incProbe cfg.words s g = s.setIfInBounds (wordIdx cfg.words g)
        (s.getD (wordIdx cfg.words g) 0 + ((1 : UInt64) <<< cshift g)) by
          unfold incProbe; rw [if_neg hc]] at h ⊢
      exact h

/-- Specification of `counting_add`: on a valid configuration with enough storage
and fuel it returns `Ok exact` for some flag and the storage is the left fold of
the saturating increment `incProbe` over the key's probe sequence. -/
theorem counting_add_eq (storage : Array UInt64) (cfg : Counting) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    ∃ e, counting_add storage cfg hash fuel =
      some (.Ok e, (probeSeq cfg.probes cfg.seed hash).foldl (incProbe cfg.words) storage) := by
  have hnot : ¬ storage.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz]; omega
  obtain ⟨g', d', e', p', h⟩ := counting_add_loop cfg cfg.probes.toNat fuel storage
    (mix (hash ^^^ cfg.seed)) (stride (mix (hash ^^^ cfg.seed))) true 0 (by simp) hfuel
  exact ⟨e', by simp [counting_add, counting_valid_true cfg fuel hv, hnot, mix64_eq,
    probe_stride_eq, h, probeSeq]⟩

/-- One membership probe as the extraction computes it: the counter minus one
has its top bit set exactly when the counter is zero. -/
def borrowProbe (words : UInt32) (s : Array UInt64) (b : UInt64) (g : UInt64) : UInt64 :=
  b ||| (counter words s g - (1 : UInt64))

theorem counting_contains_loop (cfg : Counting) (s : Array UInt64) :
    ∀ (n fuel : Nat) (g d b : UInt64) (p : UInt32),
    p.toNat + n = cfg.probes.toNat → n < fuel →
    ∃ g' d' p', counting_contains.loop1 s cfg g d b p fuel =
      some (g', d', (probeGs n g d p).foldl (borrowProbe cfg.words s) b, p') := by
  intro n
  induction n with
  | zero =>
    intro fuel g d b p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨g, d, p, by simp [counting_contains.loop1, hlt, probeGs]⟩
  | succ n ih =>
    intro fuel g d b p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat p cfg.probes hlt
    obtain ⟨g', d', p', h⟩ := ih f (g + d) (d + (p + 1).toUInt64) (borrowProbe cfg.words s b g)
      (p + 1) (by omega) (by omega)
    refine ⟨g', d', p', ?_⟩
    rw [counting_contains.loop1]
    simp only [hlt, decide_true, ↓reduceIte, reduce32_eq, Option.bind_eq_bind, Option.bind_some]
    exact h

theorem borrow_test (b c : UInt64) :
    (((b ||| ((c &&& 15) - 1)) >>> 63) == 0) = (((b >>> 63) == 0) && ((c &&& 15) != 0)) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; constructor <;> bv_decide (config := { timeout := 120 })
  · intro h; obtain ⟨h1, h2⟩ := h; bv_decide (config := { timeout := 120 })

theorem foldl_borrowProbe (words : UInt32) (s : Array UInt64) :
    ∀ (gs : List UInt64) (b : UInt64),
    (((gs.foldl (borrowProbe words s) b) >>> 63) == 0) =
      (((b >>> 63) == 0) && gs.all (fun g => counter words s g != 0)) := by
  intro gs
  induction gs with
  | nil => intro b; simp
  | cons g gs ih =>
    intro b
    have ht : ((borrowProbe words s b g >>> 63) == 0) =
        (((b >>> 63) == 0) && (counter words s g != 0)) := borrow_test b _
    rw [List.foldl_cons, ih, List.all_cons, ht, Bool.and_assoc]

/-- Characterization of `counting_contains`: it returns `Ok b`, where `b` says
that every counter probed by the key is non-zero. -/
theorem counting_contains_eq (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    counting_contains storage cfg hash fuel =
      some (.Ok ((probeSeq cfg.probes cfg.seed hash).all
        (fun g => counter cfg.words storage g != 0))) := by
  have hnot : ¬ storage.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz]; omega
  obtain ⟨g', d', p', h⟩ := counting_contains_loop cfg storage cfg.probes.toNat fuel
    (mix (hash ^^^ cfg.seed)) (stride (mix (hash ^^^ cfg.seed))) 0 0 (by simp) hfuel
  have hf := foldl_borrowProbe cfg.words storage (probeSeq cfg.probes cfg.seed hash) 0
  simp [counting_contains, counting_valid_true cfg fuel hv, hnot, mix64_eq, probe_stride_eq, h]
  simpa [probeSeq] using hf

theorem counting_contains_true_iff (storage : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    counting_contains storage cfg hash fuel = some (.Ok true) ↔
      ∀ g ∈ probeSeq cfg.probes cfg.seed hash, counter cfg.words storage g ≠ 0 := by
  rw [counting_contains_eq storage cfg hash fuel hv hsz hfit hfuel]
  simp [List.all_eq_true]

theorem inc_self_nonzero (x g : UInt64)
    (h : (x >>> ((g &&& 15) <<< 2)) &&& 15 ≠ 15) :
    ((x + ((1 : UInt64) <<< ((g &&& 15) <<< 2))) >>> ((g &&& 15) <<< 2)) &&& 15 ≠ 0 := by
  bv_decide (config := { timeout := 120 })

theorem inc_other_nonzero (x g g' : UInt64)
    (h : (x >>> ((g &&& 15) <<< 2)) &&& 15 ≠ 15)
    (h' : (x >>> ((g' &&& 15) <<< 2)) &&& 15 ≠ 0) :
    ((x + ((1 : UInt64) <<< ((g &&& 15) <<< 2))) >>> ((g' &&& 15) <<< 2)) &&& 15 ≠ 0 := by
  bv_decide (config := { timeout := 120 })

theorem fifteen_ne_zero (c : UInt64) (h : c = 15) : c ≠ 0 := by
  subst h; decide

theorem counter_incProbe_self (words : UInt32) (s : Array UInt64) (g : UInt64)
    (h : wordIdx words g < s.size) : counter words (incProbe words s g) g ≠ 0 := by
  unfold incProbe
  by_cases hc : counter words s g == 15
  · rw [if_pos hc]
    exact fifteen_ne_zero _ (beq_iff_eq.mp hc)
  · rw [if_neg hc]
    unfold counter cshift at hc ⊢
    rw [getD_set, if_pos ⟨rfl, h⟩]
    exact inc_self_nonzero _ g (fun hx => hc (beq_iff_eq.mpr hx))

theorem counter_incProbe_other (words : UInt32) (s : Array UInt64) (g g' : UInt64)
    (h : counter words s g' ≠ 0) : counter words (incProbe words s g) g' ≠ 0 := by
  unfold incProbe
  by_cases hc : counter words s g == 15
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]
    unfold counter cshift at hc h ⊢
    rw [getD_set]
    split
    · rename_i hw
      rw [← hw.1] at h
      exact inc_other_nonzero _ g g' (fun hx => hc (beq_iff_eq.mpr hx)) h
    · exact h

theorem foldl_incProbe_other (words : UInt32) (g' : UInt64) :
    ∀ (gs : List UInt64) (s : Array UInt64), counter words s g' ≠ 0 →
    counter words (gs.foldl (incProbe words) s) g' ≠ 0 := by
  intro gs
  induction gs with
  | nil => intro s h; exact h
  | cons g gs ih =>
    intro s h
    rw [List.foldl_cons]
    exact ih _ (counter_incProbe_other words s g g' h)

theorem foldl_incProbe_hits (words : UInt32) : ∀ (gs : List UInt64) (s : Array UInt64),
    (∀ g ∈ gs, wordIdx words g < s.size) →
    ∀ g ∈ gs, counter words (gs.foldl (incProbe words) s) g ≠ 0 := by
  intro gs
  induction gs with
  | nil => intro s _ g hg; cases hg
  | cons g0 gs ih =>
    intro s hin g hg
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact foldl_incProbe_other words g gs _
        (counter_incProbe_self words s g (hin g List.mem_cons_self))
    · apply ih _ _ g hg'
      intro g1 hg1
      rw [incProbe_size]
      exact hin g1 (List.mem_cons_of_mem _ hg1)

/-- Law 4 (no false negatives, unconditionally): after `counting_add` of a key
returns `Ok` with either flag (exact or saturated), `counting_contains` of the
same key on the resulting storage is `Ok true`. Saturation is sticky: a counter
at 15 stays 15, any other counter is incremented from below 15. -/
theorem counting_add_contains (storage storage' : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (e : Bool) (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel)
    (h : counting_add storage cfg hash fuel = some (.Ok e, storage')) :
    counting_contains storage' cfg hash fuel = some (.Ok true) := by
  obtain ⟨e', he⟩ := counting_add_eq storage cfg hash fuel hv hsz hfit hfuel
  rw [he] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  have hsize := foldl_incProbe_size cfg.words (probeSeq cfg.probes cfg.seed hash) storage
  rw [counting_contains_true_iff _ cfg hash fuel hv (by rw [hsize]; exact hsz)
    (by rw [hsize]; exact hfit) hfuel]
  apply foldl_incProbe_hits
  intro g _
  exact Nat.lt_of_lt_of_le (wordIdx_lt cfg.words g hv.1) hfit

/-- Persistence for the counting filter under further insertions: a key that is
present stays present after `counting_add` of any key. -/
theorem counting_add_persist (storage storage' : Array UInt64) (cfg : Counting)
    (key other : UInt64) (fuel : Nat) (r : Result_Bool_Error)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel)
    (hc : counting_contains storage cfg key fuel = some (.Ok true))
    (h : counting_add storage cfg other fuel = some (r, storage')) :
    counting_contains storage' cfg key fuel = some (.Ok true) := by
  obtain ⟨e', he⟩ := counting_add_eq storage cfg other fuel hv hsz hfit hfuel
  rw [he] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  have hsize := foldl_incProbe_size cfg.words (probeSeq cfg.probes cfg.seed other) storage
  rw [counting_contains_true_iff _ cfg key fuel hv hsz hfit hfuel] at hc
  rw [counting_contains_true_iff _ cfg key fuel hv (by rw [hsize]; exact hsz)
    (by rw [hsize]; exact hfit) hfuel]
  intro g hg
  exact foldl_incProbe_other cfg.words g _ storage (hc g hg)

/-! ### Counting removal: a failed removal restores the storage -/

/-- Saturating increment of the counter at bit offset `sh` of word `x`. -/
def incW (x sh : UInt64) : UInt64 :=
  if (x >>> sh) &&& (15 : UInt64) = 15 then x else x + ((1 : UInt64) <<< sh)

/-- Decrement of the counter at bit offset `sh` of word `x`, unless saturated. -/
def decW (x sh : UInt64) : UInt64 :=
  if (x >>> sh) &&& (15 : UInt64) = 15 then x else x - ((1 : UInt64) <<< sh)

/-- One removal probe on a non-zero counter: decrement unless saturated at 15. -/
def decProbe (words : UInt32) (s : Array UInt64) (g : UInt64) : Array UInt64 :=
  if counter words s g != 15
  then s.setIfInBounds (wordIdx words g) (s.getD (wordIdx words g) 0 - ((1 : UInt64) <<< cshift g))
  else s

theorem decProbe_size (words : UInt32) (s : Array UInt64) (g : UInt64) :
    (decProbe words s g).size = s.size := by
  unfold decProbe
  split
  · simp
  · rfl

theorem getD_incProbe (words : UInt32) (s : Array UInt64) (g : UInt64) (j : Nat) :
    (incProbe words s g).getD j 0 =
      if wordIdx words g = j ∧ wordIdx words g < s.size
      then incW (s.getD j 0) (cshift g) else s.getD j 0 := by
  unfold incProbe incW counter
  by_cases hc : (s.getD (wordIdx words g) 0 >>> cshift g &&& 15 == 15) = true
  · rw [if_pos hc]
    by_cases hw : wordIdx words g = j ∧ wordIdx words g < s.size
    · rw [if_pos hw]
      obtain ⟨rfl, _⟩ := hw
      rw [if_pos (beq_iff_eq.mp hc)]
    · rw [if_neg hw]
  · rw [if_neg hc, getD_set]
    by_cases hw : wordIdx words g = j ∧ wordIdx words g < s.size
    · rw [if_pos hw, if_pos hw]
      obtain ⟨rfl, _⟩ := hw
      rw [if_neg (fun hx => hc (beq_iff_eq.mpr hx))]
    · rw [if_neg hw, if_neg hw]

theorem getD_decProbe (words : UInt32) (s : Array UInt64) (g : UInt64) (j : Nat) :
    (decProbe words s g).getD j 0 =
      if wordIdx words g = j ∧ wordIdx words g < s.size
      then decW (s.getD j 0) (cshift g) else s.getD j 0 := by
  unfold decProbe decW counter
  by_cases hc : (s.getD (wordIdx words g) 0 >>> cshift g &&& 15) = 15
  · rw [if_neg (by rw [hc]; decide)]
    by_cases hw : wordIdx words g = j ∧ wordIdx words g < s.size
    · rw [if_pos hw]
      obtain ⟨rfl, _⟩ := hw
      rw [if_pos hc]
    · rw [if_neg hw]
  · rw [if_pos (bne_iff_ne.mpr hc), getD_set]
    by_cases hw : wordIdx words g = j ∧ wordIdx words g < s.size
    · rw [if_pos hw, if_pos hw]
      obtain ⟨rfl, _⟩ := hw
      rw [if_neg hc]
    · rw [if_neg hw, if_neg hw]

theorem incW_comm (x g1 g2 : UInt64) :
    incW (incW x ((g1 &&& 15) <<< 2)) ((g2 &&& 15) <<< 2) =
      incW (incW x ((g2 &&& 15) <<< 2)) ((g1 &&& 15) <<< 2) := by
  unfold incW
  bv_decide (config := { timeout := 120 })

theorem incW_decW (x g : UInt64) (h : (x >>> ((g &&& 15) <<< 2)) &&& 15 ≠ 0) :
    incW (decW x ((g &&& 15) <<< 2)) ((g &&& 15) <<< 2) = x := by
  unfold incW decW
  bv_decide (config := { timeout := 120 })

/-- Saturating increments of any two probes commute. -/
theorem incProbe_comm (words : UInt32) (s : Array UInt64) (g1 g2 : UInt64) :
    incProbe words (incProbe words s g1) g2 = incProbe words (incProbe words s g2) g1 := by
  apply ext_getD
  · rw [incProbe_size, incProbe_size, incProbe_size, incProbe_size]
  · intro j
    rw [getD_incProbe, getD_incProbe, getD_incProbe, getD_incProbe, incProbe_size, incProbe_size]
    by_cases h1 : wordIdx words g1 = j ∧ wordIdx words g1 < s.size
    · by_cases h2 : wordIdx words g2 = j ∧ wordIdx words g2 < s.size
      · simp only [if_pos h1, if_pos h2]
        exact incW_comm _ g1 g2
      · simp only [if_pos h1, if_neg h2]
    · by_cases h2 : wordIdx words g2 = j ∧ wordIdx words g2 < s.size
      · simp only [if_neg h1, if_pos h2]
      · simp only [if_neg h1, if_neg h2]

/-- Incrementing after decrementing a non-zero counter restores the storage. -/
theorem incProbe_decProbe (words : UInt32) (s : Array UInt64) (g : UInt64)
    (h : counter words s g ≠ 0) : incProbe words (decProbe words s g) g = s := by
  apply ext_getD
  · rw [incProbe_size, decProbe_size]
  · intro j
    rw [getD_incProbe, getD_decProbe, decProbe_size]
    by_cases hw : wordIdx words g = j ∧ wordIdx words g < s.size
    · rw [if_pos hw, if_pos hw]
      obtain ⟨rfl, _⟩ := hw
      exact incW_decW _ g h
    · rw [if_neg hw, if_neg hw]

theorem foldl_incProbe_comm (words : UInt32) (g0 : UInt64) :
    ∀ (gs : List UInt64) (s : Array UInt64),
    gs.foldl (incProbe words) (incProbe words s g0) =
      incProbe words (gs.foldl (incProbe words) s) g0 := by
  intro gs
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih =>
    intro s
    rw [List.foldl_cons, List.foldl_cons, incProbe_comm, ih]

/-- The forward scan of `counting_remove` over `n` probes from state `(g, d, p)`:
the storage after the scan, the number of probes passed before a zero counter
was met, and whether a zero counter was met. -/
def remScan (words : UInt32) : Nat → Array UInt64 → UInt64 → UInt64 → UInt32 →
    Array UInt64 × Nat × Bool
  | 0, s, _, _, _ => (s, 0, false)
  | n + 1, s, g, d, p =>
    if counter words s g == 0 then (s, 0, true)
    else ((remScan words n (decProbe words s g) (g + d) (d + (p + 1).toUInt64) (p + 1)).1,
      (remScan words n (decProbe words s g) (g + d) (d + (p + 1).toUInt64) (p + 1)).2.1 + 1,
      (remScan words n (decProbe words s g) (g + d) (d + (p + 1).toUInt64) (p + 1)).2.2)

theorem remScan_count_lt (words : UInt32) :
    ∀ (n : Nat) (s : Array UInt64) (g d : UInt64) (p : UInt32),
    (remScan words n s g d p).2.2 = true → (remScan words n s g d p).2.1 < n := by
  intro n
  induction n with
  | zero => intro s g d p h; simp [remScan] at h
  | succ n ih =>
    intro s g d p h
    unfold remScan at h ⊢
    by_cases hz : (counter words s g == 0) = true
    · rw [if_pos hz]; exact Nat.succ_pos n
    · rw [if_neg hz] at h ⊢
      exact Nat.succ_lt_succ (ih _ _ _ _ h)

/-- The pure heart of the rollback: replaying saturating increments over the
probes that the forward scan passed restores the original storage. -/
theorem remScan_rollback (words : UInt32) :
    ∀ (n : Nat) (s : Array UInt64) (g d : UInt64) (p : UInt32),
    (remScan words n s g d p).2.2 = true →
    (probeGs (remScan words n s g d p).2.1 g d p).foldl (incProbe words)
      (remScan words n s g d p).1 = s := by
  intro n
  induction n with
  | zero => intro s g d p h; simp [remScan] at h
  | succ n ih =>
    intro s g d p h
    unfold remScan at h ⊢
    by_cases hz : (counter words s g == 0) = true
    · rw [if_pos hz]; rfl
    · rw [if_neg hz] at h ⊢
      show ((probeGs (_ + 1) g d p).foldl (incProbe words) _) = s
      rw [probeGs, List.foldl_cons, foldl_incProbe_comm, ih _ _ _ _ h]
      exact incProbe_decProbe words s g (fun hx => hz (beq_iff_eq.mpr hx))

theorem counting_remove_loop1 (cfg : Counting) :
    ∀ (n fuel : Nat) (s : Array UInt64) (g d : UInt64) (p : UInt32),
    p.toNat + n = cfg.probes.toNat → n < fuel →
    ∃ g' d' p', counting_remove.loop1 s cfg g d false p fuel =
        some ((remScan cfg.words n s g d p).1, g', d', (remScan cfg.words n s g d p).2.2, p') ∧
      ((remScan cfg.words n s g d p).2.2 = true →
        p'.toNat = p.toNat + (remScan cfg.words n s g d p).2.1 + 1) := by
  intro n
  induction n with
  | zero =>
    intro fuel s g d p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨g, d, p, by simp [counting_remove.loop1, hlt, remScan], by simp [remScan]⟩
  | succ n ih =>
    intro fuel s g d p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : p < cfg.probes := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat p cfg.probes hlt
    rw [counting_remove.loop1]
    simp only [hlt, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, reduce32_eq,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    unfold remScan
    by_cases hz : (counter cfg.words s g == 0) = true
    · have hz' := hz
      unfold counter wordIdx cshift at hz'
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      refine ⟨g + d, d + (p + 1).toUInt64, p + 1, ?_, ?_⟩
      · rw [if_pos hz]
        simp only [hz', ↓reduceIte, Option.bind_some]
        rw [counting_remove.loop1]
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      · intro _
        rw [if_pos hz, hs]
        rfl
    · have hz' := hz
      unfold counter wordIdx cshift at hz'
      obtain ⟨g', d', p', h, hp'⟩ := ih f (decProbe cfg.words s g) (g + d)
        (d + (p + 1).toUInt64) (p + 1) (by omega) (by omega)
      refine ⟨g', d', p', ?_, ?_⟩
      · rw [if_neg hz]
        simp only [hz', Bool.false_eq_true, ↓reduceIte]
        by_cases h15 : (counter cfg.words s g != 15) = true
        · have h15' := h15
          unfold counter wordIdx cshift at h15'
          simp only [h15', ↓reduceIte, Option.bind_some]
          rw [show decProbe cfg.words s g = s.setIfInBounds (wordIdx cfg.words g)
            (s.getD (wordIdx cfg.words g) 0 - ((1 : UInt64) <<< cshift g)) by
              unfold decProbe; rw [if_pos h15]] at h ⊢
          exact h
        · have h15' := h15
          unfold counter wordIdx cshift at h15'
          simp only [h15', Bool.false_eq_true, ↓reduceIte, Option.bind_some]
          rw [show decProbe cfg.words s g = s by unfold decProbe; rw [if_neg h15]] at h ⊢
          exact h
      · intro hm
        rw [if_neg hz] at hm ⊢
        rw [hp' hm, hs]
        show p.toNat + 1 + _ + 1 = p.toNat + (_ + 1) + 1
        omega

theorem counting_remove_loop2 (cfg : Counting) (done : UInt32) :
    ∀ (n fuel : Nat) (s : Array UInt64) (g d : UInt64) (p : UInt32),
    p.toNat + n = done.toNat → n < fuel →
    ∃ g' d' p', counting_remove.loop2 s cfg g d p done fuel =
      some ((probeGs n g d p).foldl (incProbe cfg.words) s, g', d', p') := by
  intro n
  induction n with
  | zero =>
    intro fuel s g d p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ p < done := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨g, d, p, by simp [counting_remove.loop2, hlt, probeGs]⟩
  | succ n ih =>
    intro fuel s g d p hp hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : p < done := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := succ_toNat p done hlt
    obtain ⟨g', d', p', h⟩ := ih f (incProbe cfg.words s g) (g + d) (d + (p + 1).toUInt64) (p + 1)
      (by omega) (by omega)
    refine ⟨g', d', p', ?_⟩
    rw [counting_remove.loop2]
    simp only [hlt, decide_true, ↓reduceIte, reduce32_eq, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, probeGs, List.foldl_cons]
    by_cases hc : (counter cfg.words s g == 15) = true
    · have hc' : (counter cfg.words s g != 15) = false := by simp [beq_iff_eq.mp hc]
      unfold counter wordIdx cshift at hc'
      simp only [hc', Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      rw [show incProbe cfg.words s g = s by unfold incProbe; rw [if_pos hc]] at h ⊢
      exact h
    · have hc' : (counter cfg.words s g != 15) = true := by
        simp only [bne_iff_ne, ne_eq]; exact fun hx => hc (beq_iff_eq.mpr hx)
      unfold counter wordIdx cshift at hc'
      simp only [hc', ↓reduceIte, Option.bind_some]
      rw [show incProbe cfg.words s g = s.setIfInBounds (wordIdx cfg.words g)
        (s.getD (wordIdx cfg.words g) 0 + ((1 : UInt64) <<< cshift g)) by
          unfold incProbe; rw [if_neg hc]] at h ⊢
      exact h

/-- Specification of `counting_remove` on a valid configuration with enough
storage and fuel. If the forward scan meets a zero counter the result is
`Err NotPresent` with the storage exactly as it was (the rollback loop undoes
every decrement); otherwise it is `Ok true` with every probed counter
decremented once per probe, saturated counters left at 15. -/
theorem counting_remove_eq (storage : Array UInt64) (cfg : Counting) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    counting_remove storage cfg hash fuel = some (
      if (remScan cfg.words cfg.probes.toNat storage (mix (hash ^^^ cfg.seed))
        (stride (mix (hash ^^^ cfg.seed))) 0).2.2 = true
      then (.Err .NotPresent, storage)
      else (.Ok true, (remScan cfg.words cfg.probes.toNat storage (mix (hash ^^^ cfg.seed))
        (stride (mix (hash ^^^ cfg.seed))) 0).1)) := by
  have hnot : ¬ storage.size.toUInt32 < cfg.words := by rw [fit_iff _ _ hsz]; omega
  obtain ⟨g', d', p', h, hp'⟩ := counting_remove_loop1 cfg cfg.probes.toNat fuel storage
    (mix (hash ^^^ cfg.seed)) (stride (mix (hash ^^^ cfg.seed))) 0 (by simp) hfuel
  unfold counting_remove
  simp only [counting_valid_true cfg fuel hv, hnot, mix64_eq, probe_stride_eq, h,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_eq_true,
    decide_false, ↓reduceIte]
  by_cases hm : (remScan cfg.words cfg.probes.toNat storage (mix (hash ^^^ cfg.seed))
      (stride (mix (hash ^^^ cfg.seed))) 0).2.2 = true
  · have hk := remScan_count_lt cfg.words _ _ _ _ _ hm
    have hpn := hp' hm
    have hdone : (0 : UInt32).toNat + (remScan cfg.words cfg.probes.toNat storage
        (mix (hash ^^^ cfg.seed)) (stride (mix (hash ^^^ cfg.seed))) 0).2.1 =
        (p' - 1).toNat := by
      have hlt := UInt32.toNat_lt p'
      rw [UInt32.toNat_sub, show (1 : UInt32).toNat = 1 by decide, hpn,
        show (0 : UInt32).toNat = 0 by decide]
      omega
    obtain ⟨g2, d2, p2, h2⟩ := counting_remove_loop2 cfg (p' - 1) _ fuel
      (remScan cfg.words cfg.probes.toNat storage (mix (hash ^^^ cfg.seed))
        (stride (mix (hash ^^^ cfg.seed))) 0).1
      (mix (hash ^^^ cfg.seed)) (stride (mix (hash ^^^ cfg.seed))) 0 hdone (by omega)
    rw [remScan_rollback cfg.words _ _ _ _ _ hm] at h2
    simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, Option.bind_some]
  · simp only [hm, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some]

/-- Law 4 (stretch): when `counting_remove` returns `Err NotPresent`, the storage
is returned unchanged: the rollback loop exactly undoes the decrements. -/
theorem counting_remove_not_present (storage storage' : Array UInt64) (cfg : Counting)
    (hash : UInt64) (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes)
    (hsz : storage.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ storage.size)
    (hfuel : cfg.probes.toNat < fuel)
    (h : counting_remove storage cfg hash fuel = some (.Err .NotPresent, storage')) :
    storage' = storage := by
  rw [counting_remove_eq storage cfg hash fuel hv hsz hfit hfuel] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact h.symm
  · simp at h

/-! ### Counting removal: removing an added key, absent saturation -/

theorem incW_sticky (x g g' : UInt64) (h : (x >>> ((g' &&& 15) <<< 2)) &&& 15 = 15) :
    (incW x ((g &&& 15) <<< 2) >>> ((g' &&& 15) <<< 2)) &&& 15 = 15 := by
  unfold incW
  bv_decide (config := { timeout := 120 })

theorem decW_incW (x g : UInt64)
    (h : (incW x ((g &&& 15) <<< 2) >>> ((g &&& 15) <<< 2)) &&& 15 ≠ 15) :
    decW (incW x ((g &&& 15) <<< 2)) ((g &&& 15) <<< 2) = x := by
  unfold incW decW at *
  bv_decide (config := { timeout := 120 })

/-- Saturation is sticky: a counter at 15 stays at 15 under any increment. -/
theorem counter_incProbe_sticky (words : UInt32) (s : Array UInt64) (g g' : UInt64)
    (h : counter words s g' = 15) : counter words (incProbe words s g) g' = 15 := by
  unfold counter cshift at h ⊢
  rw [getD_incProbe]
  split
  · exact incW_sticky _ g g' h
  · exact h

/-- Decrementing undoes an increment whose result is below 15. -/
theorem decProbe_incProbe (words : UInt32) (s : Array UInt64) (g : UInt64)
    (h : counter words (incProbe words s g) g ≠ 15) :
    decProbe words (incProbe words s g) g = s := by
  apply ext_getD
  · rw [decProbe_size, incProbe_size]
  · intro j
    rw [getD_decProbe, getD_incProbe, incProbe_size]
    by_cases hw : wordIdx words g = j ∧ wordIdx words g < s.size
    · rw [if_pos hw, if_pos hw]
      unfold counter at h
      rw [getD_incProbe, if_pos ⟨rfl, hw.2⟩] at h
      obtain ⟨rfl, _⟩ := hw
      unfold cshift at h ⊢
      exact decW_incW _ g h
    · rw [if_neg hw, if_neg hw]

theorem foldl_incProbe_swap (words : UInt32) : ∀ (xs ys : List UInt64) (s : Array UInt64),
    ys.foldl (incProbe words) (xs.foldl (incProbe words) s) =
      xs.foldl (incProbe words) (ys.foldl (incProbe words) s) := by
  intro xs
  induction xs with
  | nil => intro ys s; rfl
  | cons x xs ih =>
    intro ys s
    rw [List.foldl_cons, List.foldl_cons, ih, foldl_incProbe_comm]

/-- The forward scan of a removal, run on a storage obtained by inserting the
same probes, passes every probe and returns the storage before the insertion,
provided no probed counter stands at 15 after the insertion. -/
theorem remScan_after_inc (words : UInt32) :
    ∀ (n : Nat) (s : Array UInt64) (g d : UInt64) (p : UInt32),
    (∀ x ∈ probeGs n g d p, wordIdx words x < s.size) →
    (∀ x ∈ probeGs n g d p,
      counter words ((probeGs n g d p).foldl (incProbe words) s) x ≠ 15) →
    remScan words n ((probeGs n g d p).foldl (incProbe words) s) g d p = (s, n, false) := by
  intro n
  induction n with
  | zero => intro s g d p _ _; rfl
  | succ n ih =>
    intro s g d p hin h15
    rw [probeGs] at hin h15 ⊢
    rw [List.foldl_cons, foldl_incProbe_comm] at h15 ⊢
    have hsz := foldl_incProbe_size words (probeGs n (g + d) (d + (p + 1).toUInt64) (p + 1)) s
    have hself := h15 g List.mem_cons_self
    have hnz := counter_incProbe_self words _ g (by rw [hsz]; exact hin g List.mem_cons_self)
    unfold remScan
    rw [if_neg (fun hx => hnz (beq_iff_eq.mp hx)), decProbe_incProbe words _ g hself,
      ih s _ _ _ (fun x hx => hin x (List.mem_cons_of_mem _ hx))
        (fun x hx hc => h15 x (List.mem_cons_of_mem _ hx)
          (counter_incProbe_sticky words _ g x hc))]

/-- Law 4 (stretch, on the extraction): add then remove is the identity. If
`counting_add` of a key returns `Ok` and afterwards none of the key's counters
stands at 15, then `counting_remove` of that key returns `Ok true` and restores
the storage exactly as it was before the add. -/
theorem counting_add_remove (storage storage' : Array UInt64) (cfg : Counting) (hash : UInt64)
    (fuel : Nat) (e : Bool) (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel)
    (h : counting_add storage cfg hash fuel = some (.Ok e, storage'))
    (hsat : ∀ g ∈ probeSeq cfg.probes cfg.seed hash, counter cfg.words storage' g ≠ 15) :
    counting_remove storage' cfg hash fuel = some (.Ok true, storage) := by
  obtain ⟨e', he⟩ := counting_add_eq storage cfg hash fuel hv hsz hfit hfuel
  rw [he] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  have hsize := foldl_incProbe_size cfg.words (probeSeq cfg.probes cfg.seed hash) storage
  rw [counting_remove_eq _ cfg hash fuel hv (by rw [hsize]; exact hsz)
    (by rw [hsize]; exact hfit) hfuel]
  unfold probeSeq at hsat ⊢
  rw [remScan_after_inc cfg.words cfg.probes.toNat storage _ _ 0
    (fun x _ => Nat.lt_of_lt_of_le (wordIdx_lt cfg.words x hv.1) hfit) hsat]
  rfl

/-- Insertions commute: adding two keys in either order gives the same storage. -/
theorem counting_add_comm (storage : Array UInt64) (cfg : Counting) (a b : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    ∃ ea eb ea' eb' s1 s2 r,
      counting_add storage cfg a fuel = some (.Ok ea, s1) ∧
      counting_add s1 cfg b fuel = some (.Ok eb, r) ∧
      counting_add storage cfg b fuel = some (.Ok eb', s2) ∧
      counting_add s2 cfg a fuel = some (.Ok ea', r) := by
  obtain ⟨ea, ha⟩ := counting_add_eq storage cfg a fuel hv hsz hfit hfuel
  obtain ⟨eb', hb⟩ := counting_add_eq storage cfg b fuel hv hsz hfit hfuel
  have hsa := foldl_incProbe_size cfg.words (probeSeq cfg.probes cfg.seed a) storage
  have hsb := foldl_incProbe_size cfg.words (probeSeq cfg.probes cfg.seed b) storage
  obtain ⟨eb, hab⟩ := counting_add_eq _ cfg b fuel hv (by rw [hsa]; exact hsz)
    (by rw [hsa]; exact hfit) hfuel
  obtain ⟨ea', hba⟩ := counting_add_eq _ cfg a fuel hv (by rw [hsb]; exact hsz)
    (by rw [hsb]; exact hfit) hfuel
  refine ⟨ea, eb, ea', eb', _, _, _, ha, hab, hb, ?_⟩
  rw [hba, foldl_incProbe_swap]

/-- Law 4 (stretch, on the extraction): removing an added key does not create a
false negative for another added key, absent saturation. Add `b`, then add `a`;
if none of `b`'s counters stands at 15 afterwards, `counting_remove` of `b`
succeeds and `a` is still present in the result. -/
theorem counting_remove_other (s s1 s2 : Array UInt64) (cfg : Counting) (a b : UInt64)
    (fuel : Nat) (e1 e2 : Bool) (hv : ProbeValid cfg.words cfg.probes) (hsz : s.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ s.size) (hfuel : cfg.probes.toNat < fuel)
    (h1 : counting_add s cfg b fuel = some (.Ok e1, s1))
    (h2 : counting_add s1 cfg a fuel = some (.Ok e2, s2))
    (hsat : ∀ g ∈ probeSeq cfg.probes cfg.seed b, counter cfg.words s2 g ≠ 15) :
    ∃ s3, counting_remove s2 cfg b fuel = some (.Ok true, s3) ∧
      counting_contains s3 cfg a fuel = some (.Ok true) := by
  obtain ⟨ea, eb, ea', eb', t1, t2, r, ha, hab, hb, hba⟩ :=
    counting_add_comm s cfg a b fuel hv hsz hfit hfuel
  rw [hb] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨_, rfl⟩ := h1
  rw [hba] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨_, rfl⟩ := h2
  obtain ⟨et, het⟩ := counting_add_eq s cfg a fuel hv hsz hfit hfuel
  have hsa := foldl_incProbe_size cfg.words (probeSeq cfg.probes cfg.seed a) s
  rw [het] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨_, rfl⟩ := ha
  refine ⟨_, counting_add_remove _ r cfg b fuel eb hv (by rw [hsa]; exact hsz)
    (by rw [hsa]; exact hfit) hfuel hab hsat, ?_⟩
  exact counting_add_contains s _ cfg a fuel et hv hsz hfit hfuel het

end Oak.Stdlib.ProbabilisticFilters
