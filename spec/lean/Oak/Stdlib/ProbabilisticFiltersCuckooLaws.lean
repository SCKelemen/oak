import Oak.Stdlib.ProbabilisticFiltersExtracted
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.ProbabilisticFiltersCuckooLaws — laws of the extracted cuckoo filter

`ProbabilisticFiltersExtracted.lean` is generated from
`stdlib/probabilistic/filters.oak` and `filters_cuckoo.oak` (Fan, Andersen,
Kaminsky and Mitzenmacher, "Cuckoo Filter: Practically Better Than Bloom",
CoNEXT 2014, https://doi.org/10.1145/2674005.2674994: four 16-bit lanes per
`u64` bucket word, partial-key cuckoo hashing of section 3.1, and one stash
word at index `buckets`). Every theorem here is universally quantified and is
about the extracted definitions; nothing is a hand model and nothing is
decided on test vectors. The extractor and compiler correspondence of
`docs/spec/95-extraction.md` remains trusted.

The loop-free helpers are restated once in closed form (`cuckooMix`,
`cuckooFingerprint`, `cuckooHome`, `cuckooAlt`, `cuckooMatch`, `cuckooLane`),
each tied to its extracted function by a `rfl` equation (`cuckoo_mix64_eq`,
`cuckoo_alt_eq`, ...). `CuckooValid cfg` is exactly the guard `cuckoo_valid`
computes (`cuckoo_valid_iff`). `CuckooHasLane w fp` says one of the four
lanes of `w` equals `fp`. `CuckooHolds st cfg fp i` is the membership
predicate: `fp` is a lane of bucket `i` or of its alternate, or the stash
holds `fp` tagged with one of the two; `cuckoo_contains_true_iff` shows that
`cuckoo_contains` answers `Ok true` exactly when it holds.

What is proved:

* Item 1, `cuckoo_alt_involution`, `cuckoo_alt_involution_of_lt`,
  `cuckoo_alt_lt`: `cuckoo_alt` is an involution on masked indices (for a
  valid configuration, on every index below `buckets`) and its result is
  below a nonzero `buckets`. The involution uses only
  `index &&& (buckets - 1) = index`, not the power-of-two shape.
* Item 2, `cuckoo_fingerprint_range`, `cuckoo_home_lt`: a fingerprint is
  nonzero and below 65536; the home bucket is below a nonzero `buckets`.
* Item 3, `cuckoo_match_ne_zero_iff`: for `fp < 65536`, `cuckoo_match` is
  nonzero exactly when a lane equals `fp`.
* Item 4, `cuckoo_lane_spec`: the result is 0, 16, 32, 48 or 64; below 64 the
  lane at that shift equals `fp`; it is 64 exactly when no lane equals `fp`.
* Item 5, `cuckoo_add_invalid`, `cuckoo_add_short`, `cuckoo_add_full`,
  `cuckoo_add_failure_frame`, `cuckoo_contains_invalid`,
  `cuckoo_contains_short`, `cuckoo_remove_invalid`, `cuckoo_remove_short`,
  `cuckoo_remove_failure_frame`: every error path returns the stated error
  and the storage unchanged.
* Item 6, `cuckoo_add_then_contains` (through `cuckoo_place_holds` and a
  kick-loop invariant): after any successful `cuckoo_add`, `cuckoo_contains`
  reports the key present, for every query fuel, whether it was placed
  directly, after any number of kicks, or in the stash.
* Item 7, membership form only: `cuckoo_add_preserves_contains` (a successful
  insertion keeps every previously present key present, through kicks and the
  stash) and `cuckoo_remove_preserves_contains` (a successful removal keeps
  every other present key present when its entry differs from the removed one
  in fingerprint or bucket pair, assuming the stash tag is in range).

What is not proved: the multiset statement of item 7 (that a kick step
preserves the multiset of (fingerprint, bucket pair) entries, with
multiplicities), hence nothing about two entries with the same fingerprint
and bucket pair, nor that `cuckoo_remove` removes exactly one entry; that
reachable storages keep the stash tag in range (it is a hypothesis of
`cuckoo_remove_preserves_contains`); termination or fuel adequacy of the
kick loop (all results are conditional on the call returning `some`);
`cuckoo_reset`; and any false-positive rate or load bound. That
`cuckoo_remove` answers `.Ok true` on a stored key whenever it returns is in
`ProbabilisticFiltersCuckooRemoveLaws.lean` (`cuckoo_remove_stored`);
`cuckoo_sized` is in `ProbabilisticFiltersSizingLaws.lean`.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-- `simp` with explicit proofs for `rfl` lemmas. The default turns a rewrite
by `Option.bind_some` into a definitional cast between two whole program
terms, and checking that cast evaluates 64-bit arithmetic on open terms. -/
declare_simp_like_tactic cuckooSimp "cuckoo_simp " (implicitDefEqProofs := false)

/-! ## Closed forms of the loop-free helpers -/

/-- The SplitMix64 finalizer computed by the extracted `mix64`. -/
def cuckooMix (x : UInt64) : UInt64 :=
  let z : UInt64 := (x ^^^ (x >>> 30)) * 13787848793156543929
  let z : UInt64 := (z ^^^ (z >>> 27)) * 10723151780598845931
  z ^^^ (z >>> 31)

theorem cuckoo_mix64_eq (x : UInt64) (fuel : Nat) : mix64 x fuel = some (cuckooMix x) := rfl

def cuckooFingerprint (h : UInt64) : UInt64 := (((h &&& 65535) * 65535) >>> 16) + 1

def cuckooHome (cfg : Cuckoo) (h : UInt64) : UInt32 :=
  (h >>> 32).toUInt32 &&& (cfg.buckets - 1)

def cuckooAlt (cfg : Cuckoo) (index : UInt32) (fp : UInt64) : UInt32 :=
  (index ^^^ ((fp * 6616326155283851669) >>> 32).toUInt32) &&& (cfg.buckets - 1)

def cuckooMatch (bucket fp : UInt64) : UInt64 :=
  (((bucket ^^^ (fp * CUCKOO_LANES)) - CUCKOO_LANES) &&&
    ((bucket ^^^ (fp * CUCKOO_LANES)) ^^^ 18446744073709551615)) &&& CUCKOO_HIGHS

def cuckooLane (bucket fp : UInt64) : UInt64 :=
  if (bucket &&& 65535) == fp then 0
  else if ((bucket >>> 16) &&& 65535) == fp then 16
  else if ((bucket >>> 32) &&& 65535) == fp then 32
  else if (bucket >>> 48) == fp then 48
  else 64

theorem cuckoo_fingerprint_eq (h : UInt64) (fuel : Nat) :
    cuckoo_fingerprint h fuel = some (cuckooFingerprint h) := rfl

theorem cuckoo_home_eq (cfg : Cuckoo) (h : UInt64) (fuel : Nat) :
    cuckoo_home cfg h fuel = some (cuckooHome cfg h) := rfl

theorem cuckoo_alt_eq (cfg : Cuckoo) (index : UInt32) (fp : UInt64) (fuel : Nat) :
    cuckoo_alt cfg index fp fuel = some (cuckooAlt cfg index fp) := rfl

theorem cuckoo_match_eq (bucket fp : UInt64) (fuel : Nat) :
    cuckoo_match bucket fp fuel = some (cuckooMatch bucket fp) := rfl

theorem cuckoo_lane_eq (bucket fp : UInt64) (fuel : Nat) :
    cuckoo_lane bucket fp fuel = some (cuckooLane bucket fp) := rfl

theorem cuckoo_words_eq (cfg : Cuckoo) (fuel : Nat) :
    cuckoo_words cfg fuel = some (cfg.buckets + 1) := rfl

/-- A valid cuckoo configuration, exactly the guard `cuckoo_valid` computes:
a nonzero power-of-two bucket count of at most `CUCKOO_MAX_BUCKETS` (`2^30`)
and at most 65535 kicks. -/
def CuckooValid (cfg : Cuckoo) : Prop :=
  ((0 < cfg.buckets ∧ cfg.buckets ≤ CUCKOO_MAX_BUCKETS) ∧
    cfg.buckets &&& (cfg.buckets - 1) = 0) ∧ cfg.kicks ≤ 65535

instance (cfg : Cuckoo) : Decidable (CuckooValid cfg) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ _))

theorem cuckoo_valid_eq (cfg : Cuckoo) (fuel : Nat) :
    cuckoo_valid cfg fuel = some (decide (CuckooValid cfg)) := by
  have hb : (((decide (cfg.buckets > 0) && decide (cfg.buckets ≤ CUCKOO_MAX_BUCKETS)) &&
        ((cfg.buckets &&& (cfg.buckets - 1)) == 0)) && decide (cfg.kicks ≤ 65535)) =
      decide (CuckooValid cfg) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff (p := CuckooValid cfg), Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff, beq_iff_eq]
    exact Iff.rfl
  unfold cuckoo_valid
  rw [hb]
  rfl

theorem cuckoo_valid_iff (cfg : Cuckoo) (fuel : Nat) :
    cuckoo_valid cfg fuel = some true ↔ CuckooValid cfg := by
  simp [cuckoo_valid_eq]

/-! ## Bit-vector facts -/

/-- One of the four 16-bit lanes of `w` equals `fp`. The top lane is written
`w >>> 48`, as `cuckoo_lane` reads it. -/
def CuckooHasLane (w fp : UInt64) : Prop :=
  w &&& 65535 = fp ∨ (w >>> 16) &&& 65535 = fp ∨ (w >>> 32) &&& 65535 = fp ∨ w >>> 48 = fp

private theorem mask_lt (x b : UInt32) (hb : 0 < b) : x &&& (b - 1) < b := by
  bv_decide (config := { timeout := 120 })

private theorem mask_idem (x mask : UInt32) : (x &&& mask) &&& mask = x &&& mask := by
  bv_decide (config := { timeout := 120 })

private theorem alt_involution_bits (i m mask : UInt32) (hi : i &&& mask = i) :
    (((i ^^^ m) &&& mask) ^^^ m) &&& mask = i := by
  bv_decide (config := { timeout := 120 })

private theorem fingerprint_bits (h : UInt64) :
    (((h &&& 65535) * 65535) >>> 16) + 1 ≠ 0 ∧ (((h &&& 65535) * 65535) >>> 16) + 1 < 65536 := by
  bv_decide (config := { timeout := 120 })

private theorem lanes_mul (fp : UInt64) (h : fp < 65536) :
    fp * (281479271743489 : UInt64) = fp ||| (fp <<< 16) ||| (fp <<< 32) ||| (fp <<< 48) := by
  bv_decide (config := { timeout := 120 })

private theorem match_bits (w fp : UInt64) (h : fp < 65536) :
    ((((w ^^^ (fp ||| (fp <<< 16) ||| (fp <<< 32) ||| (fp <<< 48))) - (281479271743489 : UInt64)) &&&
      ((w ^^^ (fp ||| (fp <<< 16) ||| (fp <<< 32) ||| (fp <<< 48))) ^^^ 18446744073709551615))
      &&& 9223512776490647552) ≠ 0 ↔
    (w &&& 65535 = fp ∨ (w >>> 16) &&& 65535 = fp ∨ (w >>> 32) &&& 65535 = fp ∨ w >>> 48 = fp) := by
  bv_decide (config := { timeout := 120 })

private theorem place_bits (w x l : UInt64) (hl : l = 0 ∨ l = 16 ∨ l = 32 ∨ l = 48)
    (hfree : (w >>> l) &&& 65535 = 0) (hx : x < 65536) :
    ((w ||| (x <<< l)) &&& 65535 = x ∨ ((w ||| (x <<< l)) >>> 16) &&& 65535 = x ∨
      ((w ||| (x <<< l)) >>> 32) &&& 65535 = x ∨ (w ||| (x <<< l)) >>> 48 = x) := by
  bv_decide (config := { timeout := 120 })

private theorem keep_bits (w x l fp : UInt64) (hl : l = 0 ∨ l = 16 ∨ l = 32 ∨ l = 48)
    (hfree : (w >>> l) &&& 65535 = 0) (hx : x < 65536) (hfp : fp ≠ 0)
    (h : w &&& 65535 = fp ∨ (w >>> 16) &&& 65535 = fp ∨ (w >>> 32) &&& 65535 = fp ∨ w >>> 48 = fp) :
    ((w ||| (x <<< l)) &&& 65535 = fp ∨ ((w ||| (x <<< l)) >>> 16) &&& 65535 = fp ∨
      ((w ||| (x <<< l)) >>> 32) &&& 65535 = fp ∨ (w ||| (x <<< l)) >>> 48 = fp) := by
  bv_decide (config := { timeout := 120 })

private theorem evict_bits (b held out fp : UInt64)
    (ho : out = 0 ∨ out = 16 ∨ out = 32 ∨ out = 48) (hh : held < 65536)
    (h : b &&& 65535 = fp ∨ (b >>> 16) &&& 65535 = fp ∨ (b >>> 32) &&& 65535 = fp ∨ b >>> 48 = fp) :
    (((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) &&& 65535 = fp ∨
      (((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) >>> 16) &&& 65535 = fp ∨
      (((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) >>> 32) &&& 65535 = fp ∨
      ((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) >>> 48 = fp) ∨
    (b >>> out) &&& 65535 = fp := by
  bv_decide (config := { timeout := 120 })

private theorem swap_bits (b held out : UInt64)
    (ho : out = 0 ∨ out = 16 ∨ out = 32 ∨ out = 48) (hh : held < 65536) :
    (((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) &&& 65535 = held ∨
      (((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) >>> 16) &&& 65535 = held ∨
      (((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) >>> 32) &&& 65535 = held ∨
      ((b ^^^ (((b >>> out) &&& 65535) <<< out)) ||| (held <<< out)) >>> 48 = held) := by
  bv_decide (config := { timeout := 120 })

private theorem out_bits (e : UInt64) :
    (e >>> 62) <<< 4 = 0 ∨ (e >>> 62) <<< 4 = 16 ∨ (e >>> 62) <<< 4 = 32 ∨ (e >>> 62) <<< 4 = 48 := by
  bv_decide (config := { timeout := 120 })

private theorem evicted_lt (b out : UInt64) : (b >>> out) &&& 65535 < 65536 := by
  bv_decide (config := { timeout := 120 })

private theorem stash_bits (held : UInt64) (at_ : UInt32) (hh : held < 65536) :
    (held ||| (at_.toUInt64 <<< 16)) &&& 65535 = held ∧
      ((held ||| (at_.toUInt64 <<< 16)) >>> 16).toUInt32 = at_ := by
  bv_decide (config := { timeout := 120 })

private theorem stash_fp_lt (stash : UInt64) : stash &&& 65535 < 65536 := by
  bv_decide (config := { timeout := 120 })

private theorem remove_keep_bits (w l fpA fpB : UInt64)
    (hl : l = 0 ∨ l = 16 ∨ l = 32 ∨ l = 48) (hlane : (w >>> l) &&& 65535 = fpA)
    (hne : fpB ≠ fpA)
    (h : w &&& 65535 = fpB ∨ (w >>> 16) &&& 65535 = fpB ∨ (w >>> 32) &&& 65535 = fpB ∨
      w >>> 48 = fpB) :
    ((w ^^^ (fpA <<< l)) &&& 65535 = fpB ∨ ((w ^^^ (fpA <<< l)) >>> 16) &&& 65535 = fpB ∨
      ((w ^^^ (fpA <<< l)) >>> 32) &&& 65535 = fpB ∨ (w ^^^ (fpA <<< l)) >>> 48 = fpB) := by
  bv_decide (config := { timeout := 120 })

private theorem or_ne_zero (a b : UInt64) : a ||| b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  bv_decide (config := { timeout := 120 })

private theorem pow2_mask (i b : UInt32) (hp : b &&& (b - 1) = 0) (hi : i < b) :
    i &&& (b - 1) = i := by
  bv_decide (config := { timeout := 120 })

private theorem lane_spec_bits (w fp : UInt64) :
    (cuckooLane w fp = 0 ∨ cuckooLane w fp = 16 ∨ cuckooLane w fp = 32 ∨ cuckooLane w fp = 48 ∨
        cuckooLane w fp = 64) ∧
      (cuckooLane w fp < 64 → (w >>> cuckooLane w fp) &&& 65535 = fp) ∧
      (cuckooLane w fp = 64 ↔
        ¬ (w &&& 65535 = fp ∨ (w >>> 16) &&& 65535 = fp ∨ (w >>> 32) &&& 65535 = fp ∨
          w >>> 48 = fp)) := by
  unfold cuckooLane
  bv_decide (config := { timeout := 120 })

/-! ## Items 1-4: the loop-free helpers -/

/-- Item 1: `cuckoo_alt` is an involution on masked indices. Only
`index &&& (buckets - 1) = index` is used; the power-of-two shape of
`buckets` is not needed for this identity. -/
theorem cuckoo_alt_involution (cfg : Cuckoo) (index : UInt32) (fp : UInt64) (fuel : Nat)
    (hidx : index &&& (cfg.buckets - 1) = index) :
    ∃ other, cuckoo_alt cfg index fp fuel = some other ∧
      cuckoo_alt cfg other fp fuel = some index := by
  refine ⟨_, cuckoo_alt_eq cfg index fp fuel, ?_⟩
  rw [cuckoo_alt_eq]
  exact congrArg some (alt_involution_bits _ _ _ hidx)

/-- Item 1, in-bounds form: for a valid configuration every bucket index
below `buckets` is a masked index, so `cuckoo_alt` is an involution on the
bucket indices. -/
theorem cuckoo_alt_involution_of_lt (cfg : Cuckoo) (index : UInt32) (fp : UInt64) (fuel : Nat)
    (hv : CuckooValid cfg) (hidx : index < cfg.buckets) :
    ∃ other, cuckoo_alt cfg index fp fuel = some other ∧
      cuckoo_alt cfg other fp fuel = some index :=
  cuckoo_alt_involution cfg index fp fuel (pow2_mask _ _ hv.1.2 hidx)

/-- Item 1: the alternate bucket is in bounds whenever `buckets` is nonzero. -/
theorem cuckoo_alt_lt (cfg : Cuckoo) (index : UInt32) (fp : UInt64) (fuel : Nat)
    (hb : 0 < cfg.buckets) :
    ∃ other, cuckoo_alt cfg index fp fuel = some other ∧ other < cfg.buckets :=
  ⟨_, cuckoo_alt_eq cfg index fp fuel, mask_lt _ _ hb⟩

/-- Item 2: a fingerprint is never the empty lane and fits 16 bits. -/
theorem cuckoo_fingerprint_range (h : UInt64) (fuel : Nat) :
    ∃ fp, cuckoo_fingerprint h fuel = some fp ∧ fp ≠ 0 ∧ fp < 65536 :=
  ⟨_, cuckoo_fingerprint_eq h fuel, fingerprint_bits h⟩

/-- Item 2: the home bucket is in bounds whenever `buckets` is nonzero. -/
theorem cuckoo_home_lt (cfg : Cuckoo) (h : UInt64) (fuel : Nat) (hb : 0 < cfg.buckets) :
    ∃ home, cuckoo_home cfg h fuel = some home ∧ home < cfg.buckets :=
  ⟨_, cuckoo_home_eq cfg h fuel, mask_lt _ _ hb⟩

theorem cuckooMatch_ne_zero_iff (bucket fp : UInt64) (hfp : fp < 65536) :
    cuckooMatch bucket fp ≠ 0 ↔ CuckooHasLane bucket fp := by
  unfold cuckooMatch CUCKOO_LANES CUCKOO_HIGHS CuckooHasLane
  rw [lanes_mul fp hfp]
  exact match_bits bucket fp hfp

/-- Item 3 (SWAR exactness): for a 16-bit `fp`, `cuckoo_match` is nonzero
exactly when one of the four lanes of the bucket word equals `fp`. -/
theorem cuckoo_match_ne_zero_iff (bucket fp : UInt64) (fuel : Nat) (hfp : fp < 65536) :
    ∃ m, cuckoo_match bucket fp fuel = some m ∧ (m ≠ 0 ↔ CuckooHasLane bucket fp) :=
  ⟨_, cuckoo_match_eq bucket fp fuel, cuckooMatch_ne_zero_iff bucket fp hfp⟩

/-- Item 4: `cuckoo_lane` returns a shift count 0, 16, 32, 48 or 64; below 64
the lane at that shift equals `fp`; it is 64 exactly when no lane equals
`fp`. -/
theorem cuckoo_lane_spec (bucket fp : UInt64) (fuel : Nat) :
    ∃ l, cuckoo_lane bucket fp fuel = some l ∧
      (l = 0 ∨ l = 16 ∨ l = 32 ∨ l = 48 ∨ l = 64) ∧
      (l < 64 → (bucket >>> l) &&& 65535 = fp) ∧
      (l = 64 ↔ ¬ CuckooHasLane bucket fp) :=
  ⟨_, cuckoo_lane_eq bucket fp fuel, lane_spec_bits bucket fp⟩

/-! ## Item 5: failure frames -/

/-- An invalid configuration is rejected and the storage returned unchanged. -/
theorem cuckoo_add_invalid (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64) (fuel : Nat)
    (hv : ¬ CuckooValid cfg) :
    cuckoo_add storage cfg hash fuel = some (.Err .InvalidConfig, storage) := by
  simp [cuckoo_add, cuckoo_valid_eq, hv]

/-- A storage shorter than `buckets + 1` words is rejected unchanged. -/
theorem cuckoo_add_short (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64) (fuel : Nat)
    (hv : CuckooValid cfg) (hs : storage.size.toUInt32 < cfg.buckets + 1) :
    cuckoo_add storage cfg hash fuel = some (.Err .StorageTooSmall, storage) := by
  simp [cuckoo_add, cuckoo_valid_eq, hv, cuckoo_words_eq, hs]

/-- An occupied stash word makes the filter full: `cuckoo_add` returns
`.Full` and the storage unchanged. -/
theorem cuckoo_add_full (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64) (fuel : Nat)
    (hv : CuckooValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1)
    (hfull : storage.getD cfg.buckets.toNat 0 ≠ 0) :
    cuckoo_add storage cfg hash fuel = some (.Err .Full, storage) := by
  have hfull' : storage[cfg.buckets.toNat]?.getD 0 ≠ 0 := by
    rwa [← Array.getD_eq_getD_getElem?]
  simp [cuckoo_add, cuckoo_valid_eq, hv, cuckoo_words_eq, hs, hfull']

/-- On a valid configuration, a long enough storage and an empty stash,
`cuckoo_add` is `cuckoo_place` on the key's fingerprint and home bucket. -/
theorem cuckoo_add_eq (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64) (fuel : Nat)
    (hv : CuckooValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1)
    (hempty : storage.getD cfg.buckets.toNat 0 = 0) :
    cuckoo_add storage cfg hash fuel =
      (cuckoo_place storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
        (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) (cuckooMix (hash ^^^ cfg.seed)) fuel).bind
        fun p => some (.Ok p.1, p.2) := by
  unfold cuckoo_add
  cuckoo_simp only [cuckoo_valid_eq, hv, cuckoo_words_eq, hs, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hempty]
  cuckoo_simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [cuckoo_mix64_eq, Option.bind_some, cuckoo_fingerprint_eq, Option.bind_some, cuckoo_home_eq,
    Option.bind_some]
  generalize cuckoo_place storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
    (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) (cuckooMix (hash ^^^ cfg.seed)) fuel = x
  cases x <;> rfl

/-- Inversion of `cuckoo_add`: an error leaves the storage unchanged; success
means the configuration is valid, the storage is long enough, the stash was
empty, and the result is that of `cuckoo_place` on the key's fingerprint and
home bucket. -/
theorem cuckoo_add_inv (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64) (fuel : Nat)
    (r : Result_Bool_Error) (storage' : Array UInt64)
    (h : cuckoo_add storage cfg hash fuel = some (r, storage')) :
    (∃ e, r = .Err e ∧ storage' = storage) ∨
      (∃ b, r = .Ok b ∧ CuckooValid cfg ∧ ¬ storage.size.toUInt32 < cfg.buckets + 1 ∧
        storage.getD cfg.buckets.toNat 0 = 0 ∧
        cuckoo_place storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
          (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) (cuckooMix (hash ^^^ cfg.seed)) fuel =
          some (b, storage')) := by
  by_cases hv : CuckooValid cfg
  · by_cases hs : storage.size.toUInt32 < cfg.buckets + 1
    · rw [cuckoo_add_short _ _ _ _ hv hs] at h
      cuckoo_simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨_, h.1.symm, h.2.symm⟩
    · by_cases hfull : storage.getD cfg.buckets.toNat 0 = 0
      · rw [cuckoo_add_eq _ _ _ _ hv hs hfull] at h
        cases hp : cuckoo_place storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
          (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) (cuckooMix (hash ^^^ cfg.seed)) fuel with
        | none => simp [hp] at h
        | some q =>
          cuckoo_simp only [hp, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .inr ⟨_, rfl, hv, hs, hfull, rfl⟩
      · rw [cuckoo_add_full _ _ _ _ hv hs hfull] at h
        cuckoo_simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact .inl ⟨_, h.1.symm, h.2.symm⟩
  · rw [cuckoo_add_invalid _ _ _ _ hv] at h
    cuckoo_simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨_, h.1.symm, h.2.symm⟩

/-- Every failing `cuckoo_add` returns the storage unchanged. -/
theorem cuckoo_add_failure_frame (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (e : Error) (storage' : Array UInt64)
    (h : cuckoo_add storage cfg hash fuel = some (.Err e, storage')) : storage' = storage := by
  rcases cuckoo_add_inv _ _ _ _ _ _ h with ⟨_, _, hst⟩ | ⟨_, hr, _⟩
  · exact hst
  · cases hr

/-- `cuckoo_contains` rejects an invalid configuration. -/
theorem cuckoo_contains_invalid (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (hv : ¬ CuckooValid cfg) :
    cuckoo_contains storage cfg hash fuel = some (.Err .InvalidConfig) := by
  simp [cuckoo_contains, cuckoo_valid_eq, hv]

/-- `cuckoo_contains` rejects a storage shorter than `buckets + 1` words. -/
theorem cuckoo_contains_short (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (hv : CuckooValid cfg) (hs : storage.size.toUInt32 < cfg.buckets + 1) :
    cuckoo_contains storage cfg hash fuel = some (.Err .StorageTooSmall) := by
  simp [cuckoo_contains, cuckoo_valid_eq, hv, cuckoo_words_eq, hs]

private theorem remove_ok_ne_err {α : Type} (x : Option α) (y : α → Option (Array UInt64))
    (e : Error) (st : Array UInt64)
    (h : ((((x.bind fun s1 => (y s1).bind fun s => some (Result_Bool_Error.Ok true, s)).bind
      fun p => some (p.fst, p.snd)).bind fun p => some (p.fst, p.snd)).bind
      fun p => some (p.fst, p.snd)) = some (Result_Bool_Error.Err e, st)) : False := by
  cases x with
  | none => simp at h
  | some a =>
    cases hy : y a with
    | none => simp [hy] at h
    | some b => simp [hy] at h

/-- `cuckoo_remove` rejects an invalid configuration, storage unchanged. -/
theorem cuckoo_remove_invalid (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (hv : ¬ CuckooValid cfg) :
    cuckoo_remove storage cfg hash fuel = some (.Err .InvalidConfig, storage) := by
  simp [cuckoo_remove, cuckoo_valid_eq, hv]

/-- `cuckoo_remove` rejects a short storage, storage unchanged. -/
theorem cuckoo_remove_short (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (hv : CuckooValid cfg) (hs : storage.size.toUInt32 < cfg.buckets + 1) :
    cuckoo_remove storage cfg hash fuel = some (.Err .StorageTooSmall, storage) := by
  simp [cuckoo_remove, cuckoo_valid_eq, hv, cuckoo_words_eq, hs]

/-- Every failing `cuckoo_remove` (invalid configuration, short storage, key
not present) returns the storage unchanged. -/
theorem cuckoo_remove_failure_frame (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (e : Error) (storage' : Array UInt64)
    (h : cuckoo_remove storage cfg hash fuel = some (.Err e, storage')) : storage' = storage := by
  by_cases hv : CuckooValid cfg
  · by_cases hs : storage.size.toUInt32 < cfg.buckets + 1
    · rw [cuckoo_remove_short _ _ _ _ hv hs] at h
      cuckoo_simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    · unfold cuckoo_remove at h
      cuckoo_simp only [cuckoo_valid_eq, hv, cuckoo_words_eq, hs, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, decide_true, decide_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at h
      rw [cuckoo_mix64_eq, Option.bind_some, cuckoo_fingerprint_eq, Option.bind_some,
        cuckoo_home_eq, Option.bind_some, cuckoo_alt_eq, Option.bind_some, cuckoo_lane_eq,
        Option.bind_some, cuckoo_lane_eq, Option.bind_some] at h
      split at h
      · exact (remove_ok_ne_err _ _ _ _ h).elim
      · split at h
        · cuckoo_simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          cases h.1
        · cuckoo_simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm
  · rw [cuckoo_remove_invalid _ _ _ _ hv] at h
    cuckoo_simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm

/-! ## Item 6: no false negatives after insert -/

/-- The membership predicate `cuckoo_contains` evaluates for fingerprint `fp`
with home bucket `i`: `fp` is a lane of bucket `i` or of its alternate, or
the stash word holds `fp` tagged with one of the two buckets. -/
def CuckooHolds (st : Array UInt64) (cfg : Cuckoo) (fp : UInt64) (i : UInt32) : Prop :=
  CuckooHasLane (st.getD i.toNat 0) fp ∨ CuckooHasLane (st.getD (cuckooAlt cfg i fp).toNat 0) fp ∨
    (st.getD cfg.buckets.toNat 0 &&& 65535 = fp ∧
      ((st.getD cfg.buckets.toNat 0 >>> 16).toUInt32 = i ∨
        (st.getD cfg.buckets.toNat 0 >>> 16).toUInt32 = cuckooAlt cfg i fp))

/-- On a valid configuration and a long enough storage, `cuckoo_contains` is
the two-bucket SWAR match or the stash comparison, for every fuel. -/
theorem cuckoo_contains_eq (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64) (fuel : Nat)
    (hv : CuckooValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1) :
    cuckoo_contains storage cfg hash fuel = some (.Ok
      (((cuckooMatch (storage.getD (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))).toNat 0)
            (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))) |||
          cuckooMatch (storage.getD (cuckooAlt cfg (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)))
            (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))).toNat 0)
            (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))) != 0) ||
        ((storage.getD cfg.buckets.toNat 0 &&& 65535) ==
            cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)) &&
          (((storage.getD cfg.buckets.toNat 0 >>> 16).toUInt32 ==
              cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) ||
            ((storage.getD cfg.buckets.toNat 0 >>> 16).toUInt32 ==
              cuckooAlt cfg (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)))
                (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))))))) := by
  unfold cuckoo_contains
  cuckoo_simp only [cuckoo_valid_eq, hv, cuckoo_words_eq, hs, cuckoo_mix64_eq, cuckoo_fingerprint_eq,
    cuckoo_home_eq, cuckoo_alt_eq, cuckoo_match_eq, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- For a valid configuration and a long enough storage, `cuckoo_contains`
answers `Ok true` exactly when `CuckooHolds` for the key's fingerprint and
home bucket. -/
theorem cuckoo_contains_true_iff (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (hv : CuckooValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1) :
    cuckoo_contains storage cfg hash fuel = some (.Ok true) ↔
      CuckooHolds storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
        (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) := by
  have hfp : cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)) < 65536 :=
    (fingerprint_bits _).2
  rw [cuckoo_contains_eq _ _ _ _ hv hs, Option.some.injEq, Result_Bool_Error.Ok.injEq,
    Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq,
    beq_iff_eq, or_ne_zero, cuckooMatch_ne_zero_iff _ _ hfp, cuckooMatch_ne_zero_iff _ _ hfp]
  unfold CuckooHolds
  exact or_assoc

private theorem getD_set_eq (st : Array UInt64) (a : Nat) (v : UInt64) (h : a < st.size) :
    (st.setIfInBounds a v).getD a 0 = v := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_pos rfl, if_pos h,
    Option.getD_some]

private theorem getD_set_ne (st : Array UInt64) (a b : Nat) (v : UInt64) (h : a ≠ b) :
    (st.setIfInBounds a v).getD b 0 = st.getD b 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg h,
    ← Array.getD_eq_getD_getElem?]

/-- `fp` is a lane of bucket `i` or of bucket `j`. -/
private def InBuckets (st : Array UInt64) (fp : UInt64) (i j : UInt32) : Prop :=
  CuckooHasLane (st.getD i.toNat 0) fp ∨ CuckooHasLane (st.getD j.toNat 0) fp

/-- A write that keeps `fp` in the written word keeps it in the two buckets. -/
private theorem inBuckets_set (st : Array UInt64) (fp : UInt64) (i j a : UInt32) (v : UInt64)
    (ha : a.toNat < st.size) (hv : CuckooHasLane (st.getD a.toNat 0) fp → CuckooHasLane v fp)
    (h : InBuckets st fp i j) : InBuckets (st.setIfInBounds a.toNat v) fp i j := by
  unfold InBuckets at h ⊢
  rcases h with h | h
  · left
    by_cases e : a = i
    · subst e; rw [getD_set_eq _ _ _ ha]; exact hv h
    · rw [getD_set_ne _ _ _ _ (fun c => e (UInt32.toNat.inj c))]; exact h
  · right
    by_cases e : a = j
    · subst e; rw [getD_set_eq _ _ _ ha]; exact hv h
    · rw [getD_set_ne _ _ _ _ (fun c => e (UInt32.toNat.inj c))]; exact h

/-- Writing a word that holds `fp` into one of the two buckets. -/
private theorem inBuckets_of_set (st : Array UInt64) (fp : UInt64) (i j a : UInt32) (v : UInt64)
    (ha : a.toNat < st.size) (hv : CuckooHasLane v fp) (hij : a = i ∨ a = j) :
    InBuckets (st.setIfInBounds a.toNat v) fp i j := by
  unfold InBuckets
  rcases hij with rfl | rfl
  · left; rw [getD_set_eq _ _ _ ha]; exact hv
  · right; rw [getD_set_eq _ _ _ ha]; exact hv

/-- The eviction write of one kick: either `fp` is still in its two buckets,
or it is the evicted fingerprint and the kicked bucket is one of the two. -/
private theorem evict_step (st : Array UInt64) (fp : UInt64) (i j at_ : UInt32)
    (held out : UInt64) (ho : out = 0 ∨ out = 16 ∨ out = 32 ∨ out = 48) (hh : held < 65536)
    (hat : at_.toNat < st.size)
    (ht : InBuckets st fp i j ∨ (held = fp ∧ (at_ = i ∨ at_ = j))) :
    InBuckets (st.setIfInBounds at_.toNat
        ((st.getD at_.toNat 0 ^^^ (((st.getD at_.toNat 0 >>> out) &&& 65535) <<< out)) |||
          (held <<< out))) fp i j ∨
      ((st.getD at_.toNat 0 >>> out) &&& 65535 = fp ∧ (at_ = i ∨ at_ = j)) := by
  rcases ht with (h | h) | ⟨rfl, hij⟩
  · by_cases e : at_ = i
    · subst e
      rcases evict_bits _ held out fp ho hh h with h' | h'
      · exact .inl (.inl (by rw [getD_set_eq _ _ _ hat]; exact h'))
      · exact .inr ⟨h', .inl rfl⟩
    · exact .inl (.inl (by
        rw [getD_set_ne _ _ _ _ (fun c => e (UInt32.toNat.inj c))]; exact h))
  · by_cases e : at_ = j
    · subst e
      rcases evict_bits _ held out fp ho hh h with h' | h'
      · exact .inl (.inr (by rw [getD_set_eq _ _ _ hat]; exact h'))
      · exact .inr ⟨h', .inr rfl⟩
    · exact .inl (.inr (by
        rw [getD_set_ne _ _ _ _ (fun c => e (UInt32.toNat.inj c))]; exact h))
  · exact .inl (inBuckets_of_set _ _ _ _ _ _ hat (swap_bits _ _ _ ho hh) hij)

/-- Facts about a lane found by `cuckoo_lane`. -/
private theorem found_lane (w fp : UInt64) (h : cuckooLane w fp < 64) :
    (cuckooLane w fp = 0 ∨ cuckooLane w fp = 16 ∨ cuckooLane w fp = 32 ∨ cuckooLane w fp = 48) ∧
      (w >>> cuckooLane w fp) &&& 65535 = fp := by
  have hs := lane_spec_bits w fp
  refine ⟨?_, hs.2.1 h⟩
  rcases hs.1 with h0 | h0 | h0 | h0 | h0
  · exact .inl h0
  · exact .inr (.inl h0)
  · exact .inr (.inr (.inl h0))
  · exact .inr (.inr (.inr h0))
  · rw [h0] at h; exact absurd h (by decide)

/-- The kick loop keeps track of `fp`: it stays in its two buckets, or it is
the held fingerprint, unplaced, with the current bucket one of the two. -/
private theorem place_loop_tracks (cfg : Cuckoo) (fp : UInt64) (i j : UInt32)
    (hb : 0 < cfg.buckets) (hfp : fp ≠ 0) (hij : cuckooAlt cfg i fp = j)
    (hji : cuckooAlt cfg j fp = i) (fuel : Nat) :
    ∀ (st : Array UInt64) (at_ : UInt32) (held e : UInt64) (n : UInt32) (placed : Bool)
      (out : Array UInt64 × UInt32 × UInt64 × UInt64 × UInt32 × Bool),
      cuckoo_place.loop1 st cfg at_ held e n placed fuel = some out →
      cfg.buckets.toNat < st.size → at_ < cfg.buckets → held < 65536 →
      (InBuckets st fp i j ∨ (placed = false ∧ held = fp ∧ (at_ = i ∨ at_ = j))) →
      out.1.size = st.size ∧ out.2.2.1 < 65536 ∧
        (InBuckets out.1 fp i j ∨
          (out.2.2.2.2.2 = false ∧ out.2.2.1 = fp ∧ (out.2.1 = i ∨ out.2.1 = j))) := by
  induction fuel with
  | zero => intro st at_ held e n placed out h; simp [cuckoo_place.loop1] at h
  | succ fuel ih =>
    intro st at_ held e n placed out h hsize hat hheld ht
    unfold cuckoo_place.loop1 at h
    by_cases hc : (decide (n < cfg.kicks) && !placed) = true
    · have hp : placed = false := by
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.2
      subst hp
      cuckoo_simp only [hc, ↓reduceIte, cuckoo_alt_eq, cuckoo_lane_eq, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def] at h
      have ho := out_bits (e * 6364136223846793005 + 1442695040888963407)
      generalize e * 6364136223846793005 + 1442695040888963407 = e1 at h ho
      generalize (e1 >>> 62) <<< 4 = o at h ho
      have hat' : at_.toNat < st.size := by
        have := UInt32.lt_iff_toNat_lt.mp hat
        omega
      have hev := evict_step st fp i j at_ held o ho hheld hat' (ht.imp id (fun x => x.2))
      have hevlt := evicted_lt (st.getD at_.toNat 0) o
      have hs1 : (st.setIfInBounds at_.toNat ((st.getD at_.toNat 0 ^^^
          (((st.getD at_.toNat 0 >>> o) &&& 65535) <<< o)) ||| (held <<< o))).size = st.size :=
        Array.size_setIfInBounds
      generalize (st.getD at_.toNat 0 >>> o) &&& 65535 = ev at h hev hevlt hs1
      generalize st.setIfInBounds at_.toNat
        ((st.getD at_.toNat 0 ^^^ (ev <<< o)) ||| (held <<< o)) = st1 at h hev hs1
      have hat1 : cuckooAlt cfg at_ ev < cfg.buckets := mask_lt _ _ hb
      have hev' : InBuckets st1 fp i j ∨
          (ev = fp ∧ (cuckooAlt cfg at_ ev = i ∨ cuckooAlt cfg at_ ev = j)) := by
        rcases hev with h1 | ⟨rfl, h2⟩
        · exact .inl h1
        · refine .inr ⟨rfl, ?_⟩
          rcases h2 with rfl | rfl
          · exact .inr hij
          · exact .inl hji
      clear hev ht hat hat'
      generalize cuckooAlt cfg at_ ev = at1 at h hat1 hev'
      have hat1' : at1.toNat < st1.size := by
        have := UInt32.lt_iff_toNat_lt.mp hat1
        omega
      generalize hnext : st1.getD at1.toNat 0 = next at h
      by_cases hfree : cuckooLane next 0 < 64
      · cuckoo_simp only [hfree, decide_true, ↓reduceIte, Option.bind_some] at h
        subst hnext
        obtain ⟨hl, hz⟩ := found_lane _ _ hfree
        have key := ih _ _ _ _ _ _ _ h (by rw [Array.size_setIfInBounds, hs1]; exact hsize)
          hat1 hevlt (.inl (by
            rcases hev' with h1 | ⟨rfl, h2⟩
            · exact inBuckets_set _ _ _ _ _ _ hat1' (keep_bits _ _ _ _ hl hz hevlt hfp) h1
            · exact inBuckets_of_set _ _ _ _ _ _ hat1' (place_bits _ _ _ hl hz hevlt) h2))
        exact ⟨by rw [key.1, Array.size_setIfInBounds, hs1], key.2⟩
      · cuckoo_simp only [hfree, decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at h
        have key := ih _ _ _ _ _ _ _ h (by rw [hs1]; exact hsize) hat1 hevlt
          (hev'.imp id (fun x => ⟨rfl, x⟩))
        exact ⟨by rw [key.1, hs1], key.2⟩
    · cuckoo_simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨rfl, hheld, ht⟩

private theorem holds_of_inBuckets (st : Array UInt64) (cfg : Cuckoo) (fp : UInt64) (i : UInt32)
    (h : InBuckets st fp i (cuckooAlt cfg i fp)) : CuckooHolds st cfg fp i :=
  h.elim .inl (fun h2 => .inr (.inl h2))

/-- `cuckoo_place` of `fp` at `index`, followed for an arbitrary nonzero
fingerprint `fp2` with home bucket `i2`: if `fp2` was in its two buckets, or
is the fingerprint being placed and `index` is one of its buckets, then
afterwards `cuckoo_contains` finds it (buckets or stash). The storage length
is unchanged. -/
private theorem cuckoo_place_tracks (st : Array UInt64) (cfg : Cuckoo) (fp : UInt64)
    (index : UInt32) (chooser : UInt64) (fuel : Nat) (b : Bool) (st' : Array UInt64)
    (hb : 0 < cfg.buckets) (hsize : cfg.buckets.toNat < st.size)
    (hidx : index &&& (cfg.buckets - 1) = index) (hfp : fp < 65536)
    (fp2 : UInt64) (i2 : UInt32) (hfp2 : fp2 ≠ 0) (hi2 : i2 &&& (cfg.buckets - 1) = i2)
    (ht : InBuckets st fp2 i2 (cuckooAlt cfg i2 fp2) ∨
      (fp2 = fp ∧ (index = i2 ∨ index = cuckooAlt cfg i2 fp2)))
    (h : cuckoo_place st cfg fp index chooser fuel = some (b, st')) :
    st'.size = st.size ∧ CuckooHolds st' cfg fp2 i2 := by
  have hilt : index < cfg.buckets := by
    rw [← hidx]; exact mask_lt _ _ hb
  have hjlt : cuckooAlt cfg index fp < cfg.buckets := mask_lt _ _ hb
  have hi' : index.toNat < st.size := by
    have := UInt32.lt_iff_toNat_lt.mp hilt
    omega
  have hj' : (cuckooAlt cfg index fp).toNat < st.size := by
    have := UInt32.lt_iff_toNat_lt.mp hjlt
    omega
  have hi2lt : i2 < cfg.buckets := by
    rw [← hi2]; exact mask_lt _ _ hb
  have hj2lt : cuckooAlt cfg i2 fp2 < cfg.buckets := mask_lt _ _ hb
  have hj2 : cuckooAlt cfg (cuckooAlt cfg i2 fp2) fp2 = i2 := alt_involution_bits _ _ _ hi2
  -- The same disjunction, seen from the alternate bucket of `index`.
  have halt : InBuckets st fp2 i2 (cuckooAlt cfg i2 fp2) ∨
      (fp = fp2 ∧
        (cuckooAlt cfg index fp = i2 ∨ cuckooAlt cfg index fp = cuckooAlt cfg i2 fp2)) := by
    rcases ht with h1 | ⟨rfl, h2⟩
    · exact .inl h1
    · refine .inr ⟨rfl, ?_⟩
      rcases h2 with rfl | rfl
      · exact .inr rfl
      · exact .inl hj2
  unfold cuckoo_place at h
  cuckoo_simp only [cuckoo_lane_eq, cuckoo_alt_eq, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] at h
  generalize hfirst : st.getD index.toNat 0 = first at h
  by_cases hfree : cuckooLane first 0 < 64
  · cuckoo_simp only [hfree, decide_true, ↓reduceIte, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h
    subst hfirst
    obtain ⟨hl, hz⟩ := found_lane _ _ hfree
    obtain ⟨_, rfl⟩ := h
    refine ⟨Array.size_setIfInBounds, holds_of_inBuckets _ _ _ _ ?_⟩
    rcases ht with h1 | ⟨rfl, h2⟩
    · exact inBuckets_set _ _ _ _ _ _ hi' (keep_bits _ _ _ _ hl hz hfp hfp2) h1
    · exact inBuckets_of_set _ _ _ _ _ _ hi' (place_bits _ _ _ hl hz hfp) h2
  · cuckoo_simp only [hfree, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    clear hfree hfirst first
    generalize hsecond : st.getD (cuckooAlt cfg index fp).toNat 0 = second at h
    by_cases hfree : cuckooLane second 0 < 64
    · cuckoo_simp only [hfree, decide_true, ↓reduceIte, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq] at h
      subst hsecond
      obtain ⟨hl, hz⟩ := found_lane _ _ hfree
      obtain ⟨_, rfl⟩ := h
      refine ⟨Array.size_setIfInBounds, holds_of_inBuckets _ _ _ _ ?_⟩
      rcases halt with h1 | ⟨rfl, h2⟩
      · exact inBuckets_set _ _ _ _ _ _ hj' (keep_bits _ _ _ _ hl hz hfp hfp2) h1
      · exact inBuckets_of_set _ _ _ _ _ _ hj' (place_bits _ _ _ hl hz hfp) h2
    · cuckoo_simp only [hfree, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      clear hfree hsecond
      cases hloop : cuckoo_place.loop1 st cfg (cuckooAlt cfg index fp) fp chooser 0 false fuel with
      | none =>
        rw [hloop] at h
        simp at h
      | some out =>
        rw [hloop] at h
        cuckoo_simp only [Option.bind_some] at h
        obtain ⟨r1, r2, r3⟩ := place_loop_tracks cfg fp2 i2 (cuckooAlt cfg i2 fp2) hb hfp2 rfl
          hj2 fuel _ _ _ _ _ _ out hloop hsize hjlt hfp (halt.imp id (fun x => ⟨rfl, x⟩))
        obtain ⟨o1, oat, oheld, oe, on, oplaced⟩ := out
        dsimp only at r1 r2 r3 h
        have hbi : cfg.buckets.toNat ≠ i2.toNat := by
          have := UInt32.lt_iff_toNat_lt.mp hi2lt
          omega
        have hbj : cfg.buckets.toNat ≠ (cuckooAlt cfg i2 fp2).toNat := by
          have := UInt32.lt_iff_toNat_lt.mp hj2lt
          omega
        cases oplaced with
        | false =>
          cuckoo_simp only [Bool.not_false, ↓reduceIte, Option.bind_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          refine ⟨by rw [Array.size_setIfInBounds, r1], ?_⟩
          rcases r3 with (h1 | h1) | ⟨_, rfl, hat⟩
          · exact .inl (by rw [getD_set_ne _ _ _ _ hbi]; exact h1)
          · exact .inr (.inl (by rw [getD_set_ne _ _ _ _ hbj]; exact h1))
          · obtain ⟨s1, s2⟩ := stash_bits oheld oat r2
            refine .inr (.inr ?_)
            rw [getD_set_eq _ _ _ (by rw [r1]; exact hsize), s2]
            exact ⟨s1, hat⟩
        | true =>
          cuckoo_simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          refine ⟨r1, ?_⟩
          rcases r3 with (h1 | h1) | ⟨hc, _⟩
          · exact .inl h1
          · exact .inr (.inl h1)
          · cases hc

/-- `cuckoo_place` always stores the fingerprint where `cuckoo_contains`
looks for it: in bucket `index`, in its alternate, or in the stash tagged with
one of the two. The storage length is unchanged. -/
theorem cuckoo_place_holds (st : Array UInt64) (cfg : Cuckoo) (fp : UInt64) (index : UInt32)
    (chooser : UInt64) (fuel : Nat) (b : Bool) (st' : Array UInt64) (hb : 0 < cfg.buckets)
    (hsize : cfg.buckets.toNat < st.size) (hidx : index &&& (cfg.buckets - 1) = index)
    (hfp0 : fp ≠ 0) (hfp : fp < 65536)
    (h : cuckoo_place st cfg fp index chooser fuel = some (b, st')) :
    st'.size = st.size ∧ CuckooHolds st' cfg fp index :=
  cuckoo_place_tracks st cfg fp index chooser fuel b st' hb hsize hidx hfp fp index hfp0 hidx
    (.inr ⟨rfl, .inl rfl⟩) h

/-- A storage that passes the length guard really holds the stash word. -/
private theorem buckets_lt_size (storage : Array UInt64) (cfg : Cuckoo) (hv : CuckooValid cfg)
    (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1) : cfg.buckets.toNat < storage.size := by
  have hmax : cfg.buckets.toNat ≤ 1073741824 := UInt32.le_iff_toNat_le.mp hv.1.1.2
  have h1 : ¬ storage.size.toUInt32.toNat < (cfg.buckets + 1).toNat := by
    rw [← UInt32.lt_iff_toNat_lt]; exact hs
  have h2 : storage.size.toUInt32.toNat ≤ storage.size := by
    show (UInt32.ofNat _).toNat ≤ _
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_le _ _
  have h3 : (cfg.buckets + 1).toNat = cfg.buckets.toNat + 1 := by
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
    omega
  omega

/-- Item 6 (no false negatives after insert): if `cuckoo_add` succeeds,
whether the fingerprint went into a bucket (`Ok true`) or into the stash
(`Ok false`), then `cuckoo_contains` on the returned storage reports the key
present, for every query fuel. No hypothesis beyond the successful call is
needed: success already implies a valid configuration and a long enough
storage. -/
theorem cuckoo_add_then_contains (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (b : Bool) (storage' : Array UInt64)
    (h : cuckoo_add storage cfg hash fuel = some (.Ok b, storage')) :
    ∀ fuel', cuckoo_contains storage' cfg hash fuel' = some (.Ok true) := by
  intro fuel'
  rcases cuckoo_add_inv _ _ _ _ _ _ h with ⟨_, hr, _⟩ | ⟨b', _, hv, hs, _, hplace⟩
  · cases hr
  · obtain ⟨hsz, hholds⟩ := cuckoo_place_holds _ _ _ _ _ _ _ _ hv.1.1.1
      (buckets_lt_size _ _ hv hs) (mask_idem _ _) (fingerprint_bits _).1 (fingerprint_bits _).2
      hplace
    exact (cuckoo_contains_true_iff storage' cfg hash fuel' hv (by rw [hsz]; exact hs)).mpr hholds

/-- A successful `cuckoo_add` drops nothing (the membership form of item 7's
relocation law): every key that `cuckoo_contains` reported present before the
insertion is still reported present afterwards, through any number of kicks
and the stash fallback. -/
theorem cuckoo_add_preserves_contains (storage : Array UInt64) (cfg : Cuckoo)
    (hash other : UInt64) (fuel fuel0 : Nat) (b : Bool) (storage' : Array UInt64)
    (h : cuckoo_add storage cfg hash fuel = some (.Ok b, storage'))
    (hc : cuckoo_contains storage cfg other fuel0 = some (.Ok true)) :
    ∀ fuel', cuckoo_contains storage' cfg other fuel' = some (.Ok true) := by
  intro fuel'
  rcases cuckoo_add_inv _ _ _ _ _ _ h with ⟨_, hr, _⟩ | ⟨b', _, hv, hs, hempty, hplace⟩
  · cases hr
  · have hfp2 := fingerprint_bits (cuckooMix (other ^^^ cfg.seed))
    have hin : InBuckets storage (cuckooFingerprint (cuckooMix (other ^^^ cfg.seed)))
        (cuckooHome cfg (cuckooMix (other ^^^ cfg.seed)))
        (cuckooAlt cfg (cuckooHome cfg (cuckooMix (other ^^^ cfg.seed)))
          (cuckooFingerprint (cuckooMix (other ^^^ cfg.seed)))) := by
      rcases (cuckoo_contains_true_iff storage cfg other fuel0 hv hs).mp hc with h1 | h1 | ⟨h1, _⟩
      · exact .inl h1
      · exact .inr h1
      · rw [hempty] at h1
        exact absurd h1.symm (by
          rw [show (0 : UInt64) &&& 65535 = 0 by decide]; exact hfp2.1)
    obtain ⟨hsz, hholds⟩ := cuckoo_place_tracks _ _ _ _ _ _ _ _ hv.1.1.1
      (buckets_lt_size _ _ hv hs) (mask_idem _ _) (fingerprint_bits _).2 _ _ hfp2.1
      (mask_idem _ _) (.inl hin) hplace
    exact (cuckoo_contains_true_iff storage' cfg other fuel' hv (by rw [hsz]; exact hs)).mpr hholds

/-! ## Item 7 (part): delete does not remove another key's entry -/

/-- A write outside the two buckets leaves them alone. -/
private theorem inBuckets_set_other (st : Array UInt64) (fp : UInt64) (i j a : UInt32)
    (v : UInt64) (hi : a ≠ i) (hj : a ≠ j) (h : InBuckets st fp i j) :
    InBuckets (st.setIfInBounds a.toNat v) fp i j := by
  unfold InBuckets at h ⊢
  rw [getD_set_ne _ _ _ _ (fun c => hi (UInt32.toNat.inj c)),
    getD_set_ne _ _ _ _ (fun c => hj (UInt32.toNat.inj c))]
  exact h

/-- Clearing the stash word leaves the buckets alone. -/
private theorem inBuckets_clear_stash (st : Array UInt64) (cfg : Cuckoo) (fp : UInt64)
    (i j : UInt32) (v : UInt64) (hi : i < cfg.buckets) (hj : j < cfg.buckets)
    (h : InBuckets st fp i j) : InBuckets (st.setIfInBounds cfg.buckets.toNat v) fp i j := by
  have hi' := UInt32.lt_iff_toNat_lt.mp hi
  have hj' := UInt32.lt_iff_toNat_lt.mp hj
  unfold InBuckets at h ⊢
  rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
  exact h

/-- Two keys with the same fingerprint and different bucket pairs have
disjoint bucket pairs. -/
private theorem pairs_disjoint (cfg : Cuckoo) (fp : UInt64) (a b : UInt32)
    (ha : a &&& (cfg.buckets - 1) = a) (hb : b &&& (cfg.buckets - 1) = b)
    (h1 : b ≠ a) (h2 : b ≠ cuckooAlt cfg a fp) :
    cuckooAlt cfg b fp ≠ a ∧ cuckooAlt cfg b fp ≠ cuckooAlt cfg a fp := by
  have hja : cuckooAlt cfg (cuckooAlt cfg a fp) fp = a := alt_involution_bits _ _ _ ha
  have hjb : cuckooAlt cfg (cuckooAlt cfg b fp) fp = b := alt_involution_bits _ _ _ hb
  constructor
  · intro e
    rw [e] at hjb
    exact h2 hjb.symm
  · intro e
    rw [e, hja] at hjb
    exact h1 hjb.symm

/-- Clearing the lane that holds `fpA` in word `a` keeps every other key's
entry: a different fingerprint is in a different lane, and the same
fingerprint with a different bucket pair is in a different word. -/
private theorem remove_lane_keeps (st : Array UInt64) (fpA fpB : UInt64) (a i j : UInt32)
    (l : UInt64) (hl : l = 0 ∨ l = 16 ∨ l = 32 ∨ l = 48)
    (hlane : (st.getD a.toNat 0 >>> l) &&& 65535 = fpA) (ha : a.toNat < st.size)
    (hne : fpB ≠ fpA ∨ (a ≠ i ∧ a ≠ j)) (h : InBuckets st fpB i j) :
    InBuckets (st.setIfInBounds a.toNat (st.getD a.toNat 0 ^^^ (fpA <<< l))) fpB i j := by
  rcases hne with hne | ⟨hi, hj⟩
  · exact inBuckets_set _ _ _ _ _ _ ha (remove_keep_bits _ _ _ _ hl hlane hne) h
  · exact inBuckets_set_other _ _ _ _ _ _ hi hj h

private theorem remove_ok_inv (x : Option (Array UInt64)) (r : Bool) (st : Array UInt64)
    (h : ((((x.bind fun s => some (Result_Bool_Error.Ok true, s)).bind
      fun p => some (p.fst, p.snd)).bind fun p => some (p.fst, p.snd)).bind
      fun p => some (p.fst, p.snd)) = some (Result_Bool_Error.Ok r, st)) : x = some st := by
  cases x with
  | none => simp at h
  | some a =>
    have h2 : r = true ∧ a = st := by simpa using h
    rw [h2.2]

/-- The stash re-placement at the end of a successful bucket removal keeps a
tracked entry: one that is in its buckets, or that is the stash entry itself. -/
private theorem remove_restash (st1 : Array UInt64) (cfg : Cuckoo) (stash chooser : UInt64)
    (fuel : Nat) (st' : Array UInt64) (hv : CuckooValid cfg)
    (hsize : cfg.buckets.toNat < st1.size)
    (hstash : (stash >>> 16).toUInt32 < cfg.buckets)
    (fp2 : UInt64) (i2 : UInt32) (hfp2 : fp2 ≠ 0) (hi2 : i2 &&& (cfg.buckets - 1) = i2)
    (ht : InBuckets st1 fp2 i2 (cuckooAlt cfg i2 fp2) ∨
      (stash &&& 65535 = fp2 ∧
        ((stash >>> 16).toUInt32 = i2 ∨ (stash >>> 16).toUInt32 = cuckooAlt cfg i2 fp2)))
    (h : (if (stash != 0) = true then
        (cuckoo_place (st1.setIfInBounds cfg.buckets.toNat 0) cfg (stash &&& 65535)
          (stash >>> 16).toUInt32 chooser fuel).bind fun p => some p.snd
      else some st1) = some st') :
    st'.size = st1.size ∧ CuckooHolds st' cfg fp2 i2 := by
  have hb : 0 < cfg.buckets := hv.1.1.1
  by_cases hz : stash = 0
  · subst hz
    cuckoo_simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    rcases ht with h1 | ⟨h1, _⟩
    · exact holds_of_inBuckets _ _ _ _ h1
    · exact absurd h1.symm (by rw [show (0 : UInt64) &&& 65535 = 0 by decide]; exact hfp2)
  · have hne : (stash != 0) = true := bne_iff_ne.mpr hz
    cuckoo_simp only [hne, ↓reduceIte] at h
    cases hp : cuckoo_place (st1.setIfInBounds cfg.buckets.toNat 0) cfg (stash &&& 65535)
      (stash >>> 16).toUInt32 chooser fuel with
    | none =>
      rw [hp] at h
      simp at h
    | some q =>
      obtain ⟨b, st2⟩ := q
      rw [hp] at h
      cuckoo_simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      have hi2lt : i2 < cfg.buckets := by
        rw [← hi2]; exact mask_lt _ _ hb
      have hj2lt : cuckooAlt cfg i2 fp2 < cfg.buckets := mask_lt _ _ hb
      obtain ⟨hsz, hholds⟩ := cuckoo_place_tracks _ _ _ _ _ _ _ _ hb
        (by rw [Array.size_setIfInBounds]; exact hsize) (pow2_mask _ _ hv.1.2 hstash)
        (stash_fp_lt stash) fp2 i2 hfp2 hi2
        (ht.imp (inBuckets_clear_stash _ _ _ _ _ _ hi2lt hj2lt) (fun x => ⟨x.1.symm, x.2⟩)) hp
      exact ⟨by rw [hsz, Array.size_setIfInBounds], hholds⟩

/-- Item 7 (delete correctness, membership form): a successful
`cuckoo_remove` of one key keeps every other present key present, provided
the other key's entry is distinguishable from the removed one: a different
fingerprint, or a home bucket outside the removed key's bucket pair. (Two
keys with the same fingerprint and bucket pair share one kind of entry;
removing one of two such entries is not covered here.) The stash tag is
assumed in range, as `cuckoo_place` writes it. -/
theorem cuckoo_remove_preserves_contains (storage : Array UInt64) (cfg : Cuckoo)
    (hash other : UInt64) (fuel fuel0 : Nat) (r : Bool) (storage' : Array UInt64)
    (h : cuckoo_remove storage cfg hash fuel = some (.Ok r, storage'))
    (hc : cuckoo_contains storage cfg other fuel0 = some (.Ok true))
    (hstash : (storage.getD cfg.buckets.toNat 0 >>> 16).toUInt32 < cfg.buckets)
    (hne : cuckooFingerprint (cuckooMix (other ^^^ cfg.seed)) ≠
        cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)) ∨
      (cuckooHome cfg (cuckooMix (other ^^^ cfg.seed)) ≠
          cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)) ∧
        cuckooHome cfg (cuckooMix (other ^^^ cfg.seed)) ≠
          cuckooAlt cfg (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)))
            (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))))) :
    ∀ fuel', cuckoo_contains storage' cfg other fuel' = some (.Ok true) := by
  intro fuel'
  by_cases hv : CuckooValid cfg
  · by_cases hs : storage.size.toUInt32 < cfg.buckets + 1
    · rw [cuckoo_remove_short _ _ _ _ hv hs] at h
      cuckoo_simp only [Option.some.injEq, Prod.mk.injEq] at h
      cases h.1
    · have hb : 0 < cfg.buckets := hv.1.1.1
      have hsize := buckets_lt_size _ _ hv hs
      have hholds := (cuckoo_contains_true_iff storage cfg other fuel0 hv hs).mp hc
      have hfpB : cuckooFingerprint (cuckooMix (other ^^^ cfg.seed)) ≠ 0 :=
        (fingerprint_bits _).1
      unfold CuckooHolds at hholds
      have hmB : cuckooHome cfg (cuckooMix (other ^^^ cfg.seed)) &&& (cfg.buckets - 1) =
          cuckooHome cfg (cuckooMix (other ^^^ cfg.seed)) := mask_idem _ _
      have hmA : cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)) &&& (cfg.buckets - 1) =
          cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)) := mask_idem _ _
      unfold cuckoo_remove at h
      cuckoo_simp only [cuckoo_valid_eq, hv, cuckoo_words_eq, hs, cuckoo_mix64_eq,
        cuckoo_fingerprint_eq, cuckoo_home_eq, cuckoo_alt_eq, cuckoo_lane_eq,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, decide_true, decide_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      suffices hgoal : storage'.size = storage.size ∧
          CuckooHolds storage' cfg (cuckooFingerprint (cuckooMix (other ^^^ cfg.seed)))
            (cuckooHome cfg (cuckooMix (other ^^^ cfg.seed))) from
        (cuckoo_contains_true_iff storage' cfg other fuel' hv
          (by rw [hgoal.1]; exact hs)).mpr hgoal.2
      generalize cuckooFingerprint (cuckooMix (other ^^^ cfg.seed)) = fpB at hholds hfpB hne ⊢
      generalize cuckooHome cfg (cuckooMix (other ^^^ cfg.seed)) = homeB at hholds hmB hne ⊢
      generalize cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)) = fpA at h hne
      generalize cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)) = homeA at h hmA hne
      have hAlt : homeA < cfg.buckets := by
        rw [← hmA]; exact mask_lt _ _ hb
      have hAalt : cuckooAlt cfg homeA fpA < cfg.buckets := mask_lt _ _ hb
      have hBlt : homeB < cfg.buckets := by
        rw [← hmB]; exact mask_lt _ _ hb
      have hBalt : cuckooAlt cfg homeB fpB < cfg.buckets := mask_lt _ _ hb
      have hA' : homeA.toNat < storage.size := by
        have := UInt32.lt_iff_toNat_lt.mp hAlt
        omega
      have hAalt' : (cuckooAlt cfg homeA fpA).toNat < storage.size := by
        have := UInt32.lt_iff_toNat_lt.mp hAalt
        omega
      -- Writes into either bucket of the removed key miss the other key's entry.
      have hdis : fpB ≠ fpA ∨ ((homeA ≠ homeB ∧ homeA ≠ cuckooAlt cfg homeB fpB) ∧
          (cuckooAlt cfg homeA fpA ≠ homeB ∧
            cuckooAlt cfg homeA fpA ≠ cuckooAlt cfg homeB fpB)) := by
        by_cases e : fpB = fpA
        · subst e
          rcases hne with hne | ⟨h1, h2⟩
          · exact absurd rfl hne
          · obtain ⟨d1, d2⟩ := pairs_disjoint cfg fpB homeA homeB hmA hmB h1 h2
            exact .inr ⟨⟨fun c => h1 c.symm, fun c => d1 c.symm⟩,
              ⟨fun c => h2 c.symm, fun c => d2 c.symm⟩⟩
        · exact .inl e
      generalize storage.getD cfg.buckets.toNat 0 = stash at h hholds hstash
      by_cases h1 : cuckooLane (storage.getD homeA.toNat 0) fpA < 64
      · cuckoo_simp only [h1, decide_true, Bool.true_or, ↓reduceIte, Option.bind_some] at h
        have hX := remove_ok_inv _ _ _ h
        obtain ⟨hl, hlane⟩ := found_lane _ _ h1
        obtain ⟨hsz, hres⟩ := remove_restash _ cfg stash _ fuel storage' hv
          (by rw [Array.size_setIfInBounds]; exact hsize) hstash fpB homeB hfpB hmB
          (by
            rcases hholds with hh | hh | hh
            · exact .inl (remove_lane_keeps storage fpA fpB homeA homeB _ _ hl hlane hA'
                (hdis.imp id (fun x => x.1)) (.inl hh))
            · exact .inl (remove_lane_keeps storage fpA fpB homeA homeB _ _ hl hlane hA'
                (hdis.imp id (fun x => x.1)) (.inr hh))
            · exact .inr hh) hX
        exact ⟨by rw [hsz, Array.size_setIfInBounds], hres⟩
      · by_cases h2 : cuckooLane (storage.getD (cuckooAlt cfg homeA fpA).toNat 0) fpA < 64
        · cuckoo_simp only [h1, h2, decide_true, decide_false, Bool.or_true, Bool.false_eq_true,
            ↓reduceIte, Option.bind_some] at h
          have hX := remove_ok_inv _ _ _ h
          obtain ⟨hl, hlane⟩ := found_lane _ _ h2
          obtain ⟨hsz, hres⟩ := remove_restash _ cfg stash _ fuel storage' hv
            (by rw [Array.size_setIfInBounds]; exact hsize) hstash fpB homeB hfpB hmB
            (by
              rcases hholds with hh | hh | hh
              · exact .inl (remove_lane_keeps storage fpA fpB (cuckooAlt cfg homeA fpA) homeB _ _
                  hl hlane hAalt' (hdis.imp id (fun x => x.2)) (.inl hh))
              · exact .inl (remove_lane_keeps storage fpA fpB (cuckooAlt cfg homeA fpA) homeB _ _
                  hl hlane hAalt' (hdis.imp id (fun x => x.2)) (.inr hh))
              · exact .inr hh) hX
          exact ⟨by rw [hsz, Array.size_setIfInBounds], hres⟩
        · cuckoo_simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hcnd : ((stash &&& 65535 == fpA) &&
              ((stash >>> 16).toUInt32 == homeA ||
                (stash >>> 16).toUInt32 == cuckooAlt cfg homeA fpA)) = true
          · cuckoo_simp only [hcnd, ↓reduceIte, Option.bind_some, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hcnd
            refine ⟨Array.size_setIfInBounds, ?_⟩
            have hin : InBuckets storage fpB homeB (cuckooAlt cfg homeB fpB) := by
              rcases hholds with hh | hh | ⟨hfp, hat⟩
              · exact .inl hh
              · exact .inr hh
              · rcases hdis with hd | ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
                · exact absurd (hfp.symm.trans hcnd.1) hd
                · rcases hcnd.2 with ha | ha <;> rcases hat with hb' | hb'
                  · exact absurd (ha.symm.trans hb') a1
                  · exact absurd (ha.symm.trans hb') a2
                  · exact absurd (ha.symm.trans hb') b1
                  · exact absurd (ha.symm.trans hb') b2
            exact holds_of_inBuckets _ _ _ _
              (inBuckets_clear_stash _ _ _ _ _ _ hBlt hBalt hin)
          · cuckoo_simp only [hcnd, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
              Option.some.injEq, Prod.mk.injEq] at h
            cases h.1
  · rw [cuckoo_remove_invalid _ _ _ _ hv] at h
    cuckoo_simp only [Option.some.injEq, Prod.mk.injEq] at h
    cases h.1

end Oak.Stdlib.ProbabilisticFilters
