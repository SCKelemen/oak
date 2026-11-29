import Oak.Stdlib.ProbabilisticFiltersExtracted
import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.ProbabilisticFiltersBatchLaws — laws of the batch query and fill count

`ProbabilisticFiltersExtracted.lean` is generated from the package
`probabilistic/filters`; this file covers `stdlib/probabilistic/filters_batch.oak`
(`cuckoo_contains_batch`, `count_ones`, `popcount64`). Every theorem is about
the extracted definitions, universally quantified over storage, configuration,
keys, output and fuel, subject to the extractor/compiler correspondence of
`docs/spec/95-extraction.md`. Nothing is a hand model and nothing is decided on
test vectors. The file imports only the extraction; its helpers are private.

## What is proved

1. `cuckoo_contains_batch_spec` (the batch is the map of the single-key query).
   Hypotheses: `hashes.size < 2 ^ 32` and
   `cuckoo_contains_batch storage cfg hashes out fuel = some (.Ok n, out')`.
   Conclusions:
   * `out'.size = out.size`;
   * for every `i < hashes.size` and every fuel `fuel'`, the single-key query
     `cuckoo_contains storage cfg (hashes.getD i 0) fuel'` returns `some (.Ok b)`
     for some `b`, and `out'.getD i 0 = if b then 1 else 0`;
   * for every `i ≥ hashes.size`, `out'.getD i 0 = out.getD i 0`;
   * `n.toNat = batchSum out' hashes.size`, the sum of the first `hashes.size`
     cells as a natural number (no `u32` wrap).

   No validity, storage or fuel hypothesis is needed: a run that returned `Ok`
   passed the same guards the single-key query checks, and a loop that returned
   had enough fuel. `cuckoo_contains_batch_one` and `cuckoo_contains_batch_zero`
   are the two directions read off a given single-key answer.

2. `cuckoo_contains_batch_ok` (success). With `cuckoo_valid cfg fuel = some true`,
   `cuckoo_words cfg fuel = some w`, `storage.size < 2 ^ 32`,
   `w.toNat ≤ storage.size`, `hashes.size < 2 ^ 32`, `out.size < 2 ^ 32`,
   `hashes.size ≤ out.size` and `hashes.size + 34 ≤ fuel`, the batch returns
   `some (.Ok n, out')`. The fuel bound is sufficient, not tight (the outer loop
   runs once per chunk of 32; each inner loop needs at most 33).

3. Failure frames, each returning `out` unchanged:
   `cuckoo_contains_batch_invalid` (`cuckoo_valid cfg fuel = some false` gives
   `Err InvalidConfig`), `cuckoo_contains_batch_short_storage` (valid,
   `storage.size < 2 ^ 32`, `storage.size < w.toNat` gives `Err StorageTooSmall`),
   `cuckoo_contains_batch_short_out` (valid, `hashes.size < 2 ^ 32`,
   `out.size < hashes.size` gives `Err StorageTooSmall`).

4. `popcount64_spec`: `popcount64 x fuel = some p` with `p.toNat = popBits x 64`,
   where `popBits x k` counts the set bits among the low `k` bits of `x`
   (`Nat.testBit` on `x.toNat`). The SWAR reduction is checked by `bv_decide (config := { timeout := 120 })` in
   three pieces (each byte of the pre-multiply word is the bit count of that
   byte of `x`; the bytes are below 16; the multiply-and-shift adds the eight
   bytes) and glued in `Nat`.

5. `count_ones_spec`: for `storage.size < 2 ^ 32` and `storage.size < fuel`,
   `count_ones storage fuel = some t` with `t.toNat = popSum storage storage.size`,
   the total number of set bits in the view (no `u64` wrap).

## What is not proved

* Nothing here says what a cuckoo filter's `1` means: the no-false-negative
  theorems for `cuckoo_contains` live with the cuckoo laws and transfer to the
  batch through item 1.
* Storage reads being in bounds (`home, other < buckets`) is not stated; it is
  not needed, because the batch and the single-key query read the same cells
  with the same `getD` default.
* The success theorem assumes `out.size < 2 ^ 32`; the extracted guard compares
  `out.size.toUInt32`, which truncates, so a longer `out` is outside it.
* No statement about the fill estimates in the source comment of `count_ones`.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-! ## Helpers -/

private theorem bGetD_set {α : Type} (s : Array α) (i j : Nat) (v d : α) :
    (s.setIfInBounds i v).getD j d = if i = j ∧ i < s.size then v else s.getD j d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i < s.size
    · simp [hlt]
    · simp [hlt]
  · simp [hij]

private theorem bSucc_toNat (p q : UInt32) (h : p < q) : (p + 1).toNat = p.toNat + 1 := by
  have h1 := UInt32.lt_iff_toNat_lt.mp h
  have h2 := UInt32.toNat_lt q
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
  apply Nat.mod_eq_of_lt
  omega

private theorem bAdd_toNat (a b : UInt32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt h

private theorem bSize_toNat (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-! ## The single-key query as a pure function -/

private def bMix (x : UInt64) : UInt64 :=
  let z : UInt64 := ((x ^^^ (x >>> (30 : UInt64))) * (13787848793156543929 : UInt64))
  let z := ((z ^^^ (z >>> (27 : UInt64))) * (10723151780598845931 : UInt64))
  z ^^^ (z >>> (31 : UInt64))

private def bFp (h : UInt64) : UInt64 :=
  (((h &&& (65535 : UInt64)) * (65535 : UInt64)) >>> (16 : UInt64)) + (1 : UInt64)

private def bHome (cfg : Cuckoo) (h : UInt64) : UInt32 :=
  ((h >>> (32 : UInt64)).toUInt32) &&& (cfg.buckets - (1 : UInt32))

private def bAlt (cfg : Cuckoo) (index : UInt32) (fp : UInt64) : UInt32 :=
  (index ^^^ (((fp * (6616326155283851669 : UInt64)) >>> (32 : UInt64)).toUInt32)) &&&
    (cfg.buckets - (1 : UInt32))

private def bMatch (bucket fp : UInt64) : UInt64 :=
  let x : UInt64 := (bucket ^^^ (fp * CUCKOO_LANES))
  ((x - CUCKOO_LANES) &&& (x ^^^ (18446744073709551615 : UInt64))) &&& CUCKOO_HIGHS

private theorem bMix_eq (x : UInt64) (fuel : Nat) : mix64 x fuel = some (bMix x) := rfl
private theorem bFp_eq (h : UInt64) (fuel : Nat) : cuckoo_fingerprint h fuel = some (bFp h) := rfl
private theorem bHome_eq (cfg : Cuckoo) (h : UInt64) (fuel : Nat) :
    cuckoo_home cfg h fuel = some (bHome cfg h) := rfl
private theorem bAlt_eq (cfg : Cuckoo) (i : UInt32) (fp : UInt64) (fuel : Nat) :
    cuckoo_alt cfg i fp fuel = some (bAlt cfg i fp) := rfl
private theorem bMatch_eq (b fp : UInt64) (fuel : Nat) :
    cuckoo_match b fp fuel = some (bMatch b fp) := rfl

/-- Per-key values held in the chunk-local arrays. -/
private def kFp (cfg : Cuckoo) (x : UInt64) : UInt64 := bFp (bMix (x ^^^ cfg.seed))
private def kHome (cfg : Cuckoo) (x : UInt64) : UInt32 := bHome cfg (bMix (x ^^^ cfg.seed))
private def kOther (cfg : Cuckoo) (x : UInt64) : UInt32 := bAlt cfg (kHome cfg x) (kFp cfg x)

/-- The answer of the single-key query on a valid, fitting filter. -/
private def bPresent (storage : Array UInt64) (cfg : Cuckoo) (x : UInt64) : Bool :=
  ((bMatch (storage.getD (kHome cfg x).toNat 0) (kFp cfg x) |||
      bMatch (storage.getD (kOther cfg x).toNat 0) (kFp cfg x)) != (0 : UInt64)) ||
    ((((storage.getD cfg.buckets.toNat (0 : UInt64)) &&& (65535 : UInt64)) == kFp cfg x) &&
      (((((storage.getD cfg.buckets.toNat (0 : UInt64)) >>> (16 : UInt64)).toUInt32) ==
          kHome cfg x) ||
        ((((storage.getD cfg.buckets.toNat (0 : UInt64)) >>> (16 : UInt64)).toUInt32) ==
          kOther cfg x)))

private def bBit (storage : Array UInt64) (cfg : Cuckoo) (x : UInt64) : UInt8 :=
  if bPresent storage cfg x then 1 else 0

private theorem bContains_eq (storage : Array UInt64) (cfg : Cuckoo) (x : UInt64) (fuel : Nat)
    (hv : cuckoo_valid cfg fuel = some true)
    (hfit : ¬ (storage.size.toUInt32 < cfg.buckets + 1)) :
    cuckoo_contains storage cfg x fuel = some (.Ok (bPresent storage cfg x)) := by
  unfold cuckoo_contains
  rw [hv]
  simp only [cuckoo_words, bMix_eq, bFp_eq, bHome_eq, bAlt_eq, bMatch_eq, hfit, decide_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  rfl

/-! ## Pass one -/

/-- Chunk-local arrays have their declared length and entries below `k` hold
the values for keys `s .. s + k`. -/
private def Pass1 (storage : Array UInt64) (cfg : Cuckoo) (hashes : Array UInt64) (s k : Nat)
    (fps : Array UInt64) (homes others : Array UInt32) (firsts seconds : Array UInt64) : Prop :=
  fps.size = 32 ∧ homes.size = 32 ∧ others.size = 32 ∧ firsts.size = 32 ∧ seconds.size = 32 ∧
    ∀ j, j < k →
      fps.getD j 0 = kFp cfg (hashes.getD (s + j) 0) ∧
      homes.getD j 0 = kHome cfg (hashes.getD (s + j) 0) ∧
      others.getD j 0 = kOther cfg (hashes.getD (s + j) 0) ∧
      firsts.getD j 0 = storage.getD (kHome cfg (hashes.getD (s + j) 0)).toNat 0 ∧
      seconds.getD j 0 = storage.getD (kOther cfg (hashes.getD (s + j) 0)).toNat 0

private theorem bLoop2 (storage : Array UInt64) (cfg : Cuckoo) (hashes : Array UInt64)
    (start m : UInt32) (hm : m.toNat ≤ 32) (hsm : start.toNat + m.toNat < 2 ^ 32) :
    ∀ (fuel : Nat) (i : UInt32) (fps : Array UInt64) (homes others : Array UInt32)
      (firsts seconds : Array UInt64) (fps' : Array UInt64) (homes' others' : Array UInt32)
      (firsts' seconds' : Array UInt64) (i' : UInt32),
    i.toNat ≤ m.toNat →
    Pass1 storage cfg hashes start.toNat i.toNat fps homes others firsts seconds →
    cuckoo_contains_batch.loop2 storage cfg hashes fps homes others firsts seconds start m i fuel
      = some (fps', homes', others', firsts', seconds', i') →
    Pass1 storage cfg hashes start.toNat m.toNat fps' homes' others' firsts' seconds' := by
  intro fuel
  induction fuel with
  | zero =>
    intro i fps homes others firsts seconds fps' homes' others' firsts' seconds' i' _ _ h
    simp [cuckoo_contains_batch.loop2] at h
  | succ f ih =>
    intro i fps homes others firsts seconds fps' homes' others' firsts' seconds' i' hi hp h
    rw [cuckoo_contains_batch.loop2] at h
    by_cases hlt : i < m
    · simp only [hlt, decide_true, ↓reduceIte, bMix_eq, bFp_eq, bHome_eq, bAlt_eq, bind,
        Option.bind] at h
      have hs := bSucc_toNat i m hlt
      have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      have hsi : (start + i).toNat = start.toNat + i.toNat := bAdd_toNat _ _ (by omega)
      refine ih _ _ _ _ _ _ _ _ _ _ _ _ (by omega) ?_ h
      obtain ⟨h1, h2, h3, h4, h5, hall⟩ := hp
      refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
        by simpa using h5, ?_⟩
      intro j hj
      rw [hs] at hj
      simp only [bGetD_set, h1, h2, h3, h4, h5]
      by_cases hij : i.toNat = j
      · subst hij
        have hc : i.toNat = i.toNat ∧ i.toNat < 32 := ⟨rfl, by omega⟩
        simp only [hc, and_self, ↓reduceIte, hsi]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have hc : ¬ (i.toNat = j ∧ i.toNat < 32) := fun hc => hij hc.1
        simp only [hc, ↓reduceIte]
        exact hall j (by omega)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      have : i.toNat = m.toNat := by
        have : ¬ i.toNat < m.toNat := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
        omega
      rw [← this]; exact hp

private theorem bLoop2_some (storage : Array UInt64) (cfg : Cuckoo) (hashes : Array UInt64)
    (start m : UInt32) :
    ∀ (k fuel : Nat) (i : UInt32) (fps : Array UInt64) (homes others : Array UInt32)
      (firsts seconds : Array UInt64),
    i.toNat + k = m.toNat → k < fuel →
    ∃ r, cuckoo_contains_batch.loop2 storage cfg hashes fps homes others firsts seconds start m i
      fuel = some r := by
  intro k
  induction k with
  | zero =>
    intro fuel i fps homes others firsts seconds hi hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ i < m := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨(fps, homes, others, firsts, seconds, i), by simp [cuckoo_contains_batch.loop2, hlt]⟩
  | succ k ih =>
    intro fuel i fps homes others firsts seconds hi hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : i < m := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := bSucc_toNat i m hlt
    rw [cuckoo_contains_batch.loop2]
    simp only [hlt, decide_true, ↓reduceIte, bMix_eq, bFp_eq, bHome_eq, bAlt_eq, bind,
      Option.bind]
    exact ih f _ _ _ _ _ _ (by omega) (by omega)

/-! ## Pass two -/

/-- The number of ones among the first `k` cells of `out` (the sum of the
cells, as a natural number). -/
def batchSum (out : Array UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => batchSum out k + (out.getD k 0).toNat

private theorem batchSum_congr (a b : Array UInt8) :
    ∀ k, (∀ j, j < k → a.getD j 0 = b.getD j 0) → batchSum a k = batchSum b k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [batchSum, batchSum, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem bBit_le (storage : Array UInt64) (cfg : Cuckoo) (x : UInt64) :
    (bBit storage cfg x).toNat ≤ 1 := by
  unfold bBit
  split <;> decide

private theorem bLoop3 (storage : Array UInt64) (cfg : Cuckoo) (hashes : Array UInt64)
    (start m : UInt32) (fps : Array UInt64) (homes others : Array UInt32)
    (firsts seconds : Array UInt64)
    (hp : Pass1 storage cfg hashes start.toNat m.toNat fps homes others firsts seconds)
    (hsm : start.toNat + m.toNat < 2 ^ 32) :
    ∀ (fuel : Nat) (i : UInt32) (out : Array UInt8) (hits : UInt32) (out' : Array UInt8)
      (hits' i' : UInt32),
    i.toNat ≤ m.toNat → start.toNat + m.toNat ≤ out.size →
    hits.toNat = batchSum out (start.toNat + i.toNat) → hits.toNat ≤ start.toNat + i.toNat →
    cuckoo_contains_batch.loop3 out fps homes others firsts seconds
      ((storage.getD cfg.buckets.toNat (0 : UInt64)) &&& (65535 : UInt64))
      (((storage.getD cfg.buckets.toNat (0 : UInt64)) >>> (16 : UInt64)).toUInt32)
      hits start m i fuel = some (out', hits', i') →
    out'.size = out.size ∧
      (∀ j, out'.getD j 0 = if start.toNat + i.toNat ≤ j ∧ j < start.toNat + m.toNat
        then bBit storage cfg (hashes.getD j 0) else out.getD j 0) ∧
      hits'.toNat = batchSum out' (start.toNat + m.toNat) ∧
      hits'.toNat ≤ start.toNat + m.toNat := by
  intro fuel
  induction fuel with
  | zero =>
    intro i out hits out' hits' i' _ _ _ _ h
    simp [cuckoo_contains_batch.loop3] at h
  | succ f ih =>
    intro i out hits out' hits' i' hi hfit hsum hle h
    rw [cuckoo_contains_batch.loop3] at h
    by_cases hlt : i < m
    · have hs := bSucc_toNat i m hlt
      have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      have hsi : (start + i).toNat = start.toNat + i.toNat := bAdd_toNat _ _ (by omega)
      obtain ⟨e1, e2, e3, e4, e5⟩ := hp.2.2.2.2.2 i.toNat hlt'
      simp only [hlt, decide_true, ↓reduceIte, bMatch_eq, bind, Option.bind, e1, e2, e3, e4,
        e5, hsi] at h
      have hpres : ∀ p : UInt8, p = bBit storage cfg (hashes.getD (start.toNat + i.toNat) 0) →
          cuckoo_contains_batch.loop3 (out.setIfInBounds (start.toNat + i.toNat) p) fps homes
            others firsts seconds
            ((storage.getD cfg.buckets.toNat (0 : UInt64)) &&& (65535 : UInt64))
            (((storage.getD cfg.buckets.toNat (0 : UInt64)) >>> (16 : UInt64)).toUInt32)
            (hits + p.toUInt32) start m (i + 1) f = some (out', hits', i') →
          out'.size = out.size ∧
          (∀ j, out'.getD j 0 = if start.toNat + i.toNat ≤ j ∧ j < start.toNat + m.toNat
            then bBit storage cfg (hashes.getD j 0) else out.getD j 0) ∧
          hits'.toNat = batchSum out' (start.toNat + m.toNat) ∧
          hits'.toNat ≤ start.toNat + m.toNat := by
        intro p hpe h
        have hp1 : p.toNat ≤ 1 := by rw [hpe]; exact bBit_le _ _ _
        have hadd : (hits + p.toUInt32).toNat = hits.toNat + p.toNat := by
          rw [bAdd_toNat] <;> rw [UInt8.toNat_toUInt32]
          omega
        obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) _ _ _ _ _ (by omega) (by simpa using hfit)
          (by
            rw [hadd, hs, ← Nat.add_assoc, batchSum, bGetD_set, if_pos ⟨rfl, by omega⟩, hsum]
            congr 1
            apply batchSum_congr
            intro j hj
            rw [bGetD_set, if_neg (by omega)])
          (by omega) h
        refine ⟨by simpa using r1, ?_, r3, r4⟩
        intro j
        rw [r2 j, hs, bGetD_set]
        by_cases hij : start.toNat + i.toNat = j
        · subst hij
          rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos (by omega), hpe]
        · have hne : ¬ (start.toNat + i.toNat = j ∧ start.toNat + i.toNat < out.size) :=
            fun hc => hij hc.1
          simp only [hne, ↓reduceIte]
          by_cases hin : start.toNat + (i.toNat + 1) ≤ j ∧ j < start.toNat + m.toNat
          · rw [if_pos hin, if_pos (by omega)]
          · rw [if_neg hin, if_neg (by omega)]
      exact hpres _ rfl h
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hnl : ¬ i.toNat < m.toNat := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
      have him : i.toNat = m.toNat := by omega
      refine ⟨rfl, ?_, by rw [← him]; exact hsum, by rw [← him]; exact hle⟩
      intro j
      rw [if_neg (by omega)]

private theorem bLoop3_some (fps : Array UInt64) (homes others : Array UInt32)
    (firsts seconds : Array UInt64) (stash_fp : UInt64) (stash_at start m : UInt32) :
    ∀ (k fuel : Nat) (i : UInt32) (out : Array UInt8) (hits : UInt32),
    i.toNat + k = m.toNat → k < fuel →
    ∃ r, cuckoo_contains_batch.loop3 out fps homes others firsts seconds stash_fp stash_at hits
      start m i fuel = some r := by
  intro k
  induction k with
  | zero =>
    intro fuel i out hits hi hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ i < m := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact ⟨(out, hits, i), by simp [cuckoo_contains_batch.loop3, hlt]⟩
  | succ k ih =>
    intro fuel i out hits hi hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : i < m := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hs := bSucc_toNat i m hlt
    rw [cuckoo_contains_batch.loop3]
    simp only [hlt, decide_true, ↓reduceIte, bMatch_eq, bind, Option.bind]
    exact ih f _ _ _ (by omega) (by omega)

/-! ## The loop over chunks -/

private theorem bChunk (n start : UInt32) (h : start < n) :
    (if decide (n - start < BATCH_CHUNK) then n - start else BATCH_CHUNK).toNat ≤ 32 ∧
    (if decide (n - start < BATCH_CHUNK) then n - start else BATCH_CHUNK).toNat
      ≤ n.toNat - start.toNat ∧
    1 ≤ (if decide (n - start < BATCH_CHUNK) then n - start else BATCH_CHUNK).toNat := by
  have h1 := UInt32.lt_iff_toNat_lt.mp h
  have hsub : (n - start).toNat = n.toNat - start.toNat :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
  have h32 : BATCH_CHUNK.toNat = 32 := rfl
  by_cases hc : n - start < BATCH_CHUNK
  · have hc' := UInt32.lt_iff_toNat_lt.mp hc
    simp only [hc, decide_true, ↓reduceIte]
    omega
  · have hc' : ¬ (n - start).toNat < BATCH_CHUNK.toNat :=
      fun hx => hc (UInt32.lt_iff_toNat_lt.mpr hx)
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem bLoop1 (storage : Array UInt64) (cfg : Cuckoo) (hashes : Array UInt64)
    (n : UInt32) :
    ∀ (fuel : Nat) (start hits : UInt32) (out : Array UInt8) (fps : Array UInt64)
      (homes others : Array UInt32) (firsts seconds : Array UInt64)
      (out' : Array UInt8) (fps' : Array UInt64) (homes' others' : Array UInt32)
      (firsts' seconds' : Array UInt64) (hits' start' : UInt32),
    start.toNat ≤ n.toNat → n.toNat ≤ out.size →
    Pass1 storage cfg hashes start.toNat 0 fps homes others firsts seconds →
    hits.toNat = batchSum out start.toNat → hits.toNat ≤ start.toNat →
    cuckoo_contains_batch.loop1 storage cfg hashes out fps homes others firsts seconds
      ((storage.getD cfg.buckets.toNat (0 : UInt64)) &&& (65535 : UInt64))
      (((storage.getD cfg.buckets.toNat (0 : UInt64)) >>> (16 : UInt64)).toUInt32)
      n hits start fuel
      = some (out', fps', homes', others', firsts', seconds', hits', start') →
    out'.size = out.size ∧
      (∀ j, out'.getD j 0 = if start.toNat ≤ j ∧ j < n.toNat
        then bBit storage cfg (hashes.getD j 0) else out.getD j 0) ∧
      hits'.toNat = batchSum out' n.toNat := by
  intro fuel
  induction fuel with
  | zero =>
    intro start hits out fps homes others firsts seconds out' fps' homes' others' firsts'
      seconds' hits' start' _ _ _ _ _ h
    simp [cuckoo_contains_batch.loop1] at h
  | succ f ih =>
    intro start hits out fps homes others firsts seconds out' fps' homes' others' firsts'
      seconds' hits' start' hsn hfit hp hsum hle h
    rw [cuckoo_contains_batch.loop1] at h
    by_cases hlt : start < n
    · obtain ⟨hm32, hmn, hm1⟩ := bChunk n start hlt
      have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      have hn := UInt32.toNat_lt n
      simp only [hlt, decide_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at h
      generalize (if decide (n - start < BATCH_CHUNK) then n - start else BATCH_CHUNK) = m
        at h hm32 hmn hm1
      obtain ⟨⟨fps1, homes1, others1, firsts1, seconds1, i1⟩, h2, ⟨out1, hits1, i2⟩, h3, h⟩ := h
      have hsm : start.toNat + m.toNat < 2 ^ 32 := by omega
      have hp1 := bLoop2 storage cfg hashes start m hm32 hsm f 0 _ _ _ _ _ _ _ _ _ _ _
        (Nat.zero_le _) hp h2
      obtain ⟨r1, r2, r3, r4⟩ := bLoop3 storage cfg hashes start m _ _ _ _ _ hp1 hsm f 0 _ _ _
        _ _ (Nat.zero_le _) (by omega) hsum hle h3
      have hadd : (start + m).toNat = start.toNat + m.toNat := bAdd_toNat _ _ hsm
      obtain ⟨q1, q2, q3⟩ := ih (start + m) hits1 out1 _ _ _ _ _ _ _ _ _ _ _ _ _
        (by omega) (by omega)
        ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.1, fun j hj => absurd hj (by omega)⟩
        (by rw [hadd]; exact r3) (by rw [hadd]; exact r4) h
      refine ⟨by rw [q1, r1], ?_, q3⟩
      intro j
      rw [q2 j, hadd, r2 j]
      have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h0]
      by_cases ha : start.toNat + m.toNat ≤ j ∧ j < n.toNat
      · rw [if_pos ha, if_pos (by omega)]
      · rw [if_neg ha]
        by_cases hb : start.toNat + 0 ≤ j ∧ j < start.toNat + m.toNat
        · rw [if_pos hb, if_pos (by omega)]
        · rw [if_neg hb, if_neg (by omega)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, -, -, rfl, -⟩ := h
      have hnl : ¬ start.toNat < n.toNat := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
      have hse : start.toNat = n.toNat := by omega
      refine ⟨rfl, ?_, by rw [← hse]; exact hsum⟩
      intro j
      rw [if_neg (by omega)]

private theorem bLoop1_some (storage : Array UInt64) (cfg : Cuckoo) (hashes : Array UInt64)
    (stash_fp : UInt64) (stash_at n : UInt32) :
    ∀ (fuel : Nat) (start hits : UInt32) (out : Array UInt8) (fps : Array UInt64)
      (homes others : Array UInt32) (firsts seconds : Array UInt64),
    start.toNat ≤ n.toNat → n.toNat - start.toNat + 34 ≤ fuel →
    ∃ r, cuckoo_contains_batch.loop1 storage cfg hashes out fps homes others firsts seconds
      stash_fp stash_at n hits start fuel = some r := by
  intro fuel
  induction fuel with
  | zero => intro start hits out fps homes others firsts seconds _ hf; omega
  | succ f ih =>
    intro start hits out fps homes others firsts seconds hsn hf
    rw [cuckoo_contains_batch.loop1]
    by_cases hlt : start < n
    · obtain ⟨hm32, hmn, hm1⟩ := bChunk n start hlt
      have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      have hn := UInt32.toNat_lt n
      simp only [hlt, decide_true, ↓reduceIte, bind]
      generalize (if decide (n - start < BATCH_CHUNK) then n - start else BATCH_CHUNK) = m
        at hm32 hmn hm1
      have hadd : (start + m).toNat = start.toNat + m.toNat := bAdd_toNat _ _ (by omega)
      obtain ⟨⟨fps1, homes1, others1, firsts1, seconds1, i1⟩, h2⟩ :=
        bLoop2_some storage cfg hashes start m m.toNat f 0 fps homes others firsts seconds
          (by simp) (by omega)
      obtain ⟨⟨out1, hits1, i2⟩, h3⟩ :=
        bLoop3_some fps1 homes1 others1 firsts1 seconds1 stash_fp stash_at start m m.toNat f 0
          out hits (by simp) (by omega)
      rw [h2, Option.bind_some]
      simp only [h3, Option.bind_some]
      exact ih (start + m) hits1 out1 _ _ _ _ _ (by omega) (by omega)
    · exact ⟨(out, fps, homes, others, firsts, seconds, hits, start),
        by simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pure]⟩

/-! ## `cuckoo_contains_batch` -/

private theorem bValid_fuel (cfg : Cuckoo) (f g : Nat) : cuckoo_valid cfg f = cuckoo_valid cfg g :=
  rfl

private theorem bValid_cases (cfg : Cuckoo) (fuel : Nat) :
    cuckoo_valid cfg fuel = some true ∨ cuckoo_valid cfg fuel = some false := by
  have : ∃ b, cuckoo_valid cfg fuel = some b := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := this
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- What a successful batch run leaves behind, against the pure single-key
answer `bBit`. -/
private theorem bBatch_core (storage : Array UInt64) (cfg : Cuckoo) (hashes : Array UInt64)
    (out out' : Array UInt8) (n : UInt32) (fuel : Nat) (hn : hashes.size < 2 ^ 32)
    (h : cuckoo_contains_batch storage cfg hashes out fuel = some (.Ok n, out')) :
    cuckoo_valid cfg fuel = some true ∧ ¬ (storage.size.toUInt32 < cfg.buckets + 1) ∧
      out'.size = out.size ∧
      (∀ j, out'.getD j 0 = if j < hashes.size
        then bBit storage cfg (hashes.getD j 0) else out.getD j 0) ∧
      n.toNat = batchSum out' hashes.size := by
  unfold cuckoo_contains_batch at h
  rcases bValid_cases cfg fuel with hv | hv
  · rw [hv] at h
    simp only [cuckoo_words, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, pure,
      Option.bind_some] at h
    by_cases hg : (decide (storage.size.toUInt32 < cfg.buckets + 1) ||
        decide (out.size.toUInt32 < hashes.size.toUInt32)) = true
    · simp [hg] at h
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r2, o2⟩, ⟨⟨r4, o4⟩, ⟨⟨out1, fps1, homes1, others1, firsts1, seconds1, hits1,
        start1⟩, hl, he⟩, h4⟩, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at he h4 h
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := h4
      obtain ⟨hn', rfl⟩ := h
      injection hn' with hn'
      subst hn'
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
      have hsz := bSize_toNat hashes.size hn
      have hout : hashes.size ≤ out.size := by
        have h1 : ¬ (out.size.toUInt32).toNat < (hashes.size.toUInt32).toNat :=
          fun hc => hg.2 (UInt32.lt_iff_toNat_lt.mpr hc)
        rw [hsz, Nat.toUInt32_eq, UInt32.toNat_ofNat'] at h1
        have := Nat.mod_le out.size (2 ^ 32)
        omega
      obtain ⟨q1, q2, q3⟩ := bLoop1 storage cfg hashes hashes.size.toUInt32 fuel 0 0 out _ _ _
        _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (by rw [hsz]; exact hout)
        ⟨by simp, by simp, by simp, by simp, by simp, fun j hj => absurd hj (by omega)⟩
        rfl (Nat.le_refl _) hl
      rw [hsz] at q2 q3
      refine ⟨hv, hg.1, q1, ?_, q3⟩
      intro j
      rw [q2 j]
      have h0 : (0 : UInt32).toNat = 0 := rfl
      simp only [h0, Nat.zero_le, true_and]
  · rw [hv] at h
    simp at h

/-- **The batch is the map of the single-key query.** If
`cuckoo_contains_batch` returns `Ok n` with output `out'`, then `out'` has the
length of `out`; for every key index `i < hashes.size` the single-key query
`cuckoo_contains storage cfg hashes[i]` returns `Ok b` (at every fuel) and
`out'[i]` is `1` when `b` is true and `0` when it is false; every cell at or
past `hashes.size` is unchanged; and `n` is the number of ones written. -/
theorem cuckoo_contains_batch_spec (storage : Array UInt64) (cfg : Cuckoo)
    (hashes : Array UInt64) (out out' : Array UInt8) (n : UInt32) (fuel : Nat)
    (hn : hashes.size < 2 ^ 32)
    (h : cuckoo_contains_batch storage cfg hashes out fuel = some (.Ok n, out')) :
    out'.size = out.size ∧
      (∀ i, i < hashes.size → ∀ fuel', ∃ b,
        cuckoo_contains storage cfg (hashes.getD i 0) fuel' = some (.Ok b) ∧
        out'.getD i 0 = if b then 1 else 0) ∧
      (∀ i, hashes.size ≤ i → out'.getD i 0 = out.getD i 0) ∧
      n.toNat = batchSum out' hashes.size := by
  obtain ⟨hv, hfit, hsize, hcells, hsum⟩ := bBatch_core storage cfg hashes out out' n fuel hn h
  refine ⟨hsize, ?_, ?_, hsum⟩
  · intro i hi fuel'
    refine ⟨_, bContains_eq storage cfg _ fuel' (bValid_fuel cfg fuel fuel' ▸ hv) hfit, ?_⟩
    rw [hcells i, if_pos hi]
    rfl
  · intro i hi
    rw [hcells i, if_neg (by omega)]

/-- A key the single-key query reports as possibly present gets a `1`. -/
theorem cuckoo_contains_batch_one (storage : Array UInt64) (cfg : Cuckoo)
    (hashes : Array UInt64) (out out' : Array UInt8) (n : UInt32) (fuel fuel' : Nat) (i : Nat)
    (hn : hashes.size < 2 ^ 32) (hi : i < hashes.size)
    (h : cuckoo_contains_batch storage cfg hashes out fuel = some (.Ok n, out'))
    (hc : cuckoo_contains storage cfg (hashes.getD i 0) fuel' = some (.Ok true)) :
    out'.getD i 0 = 1 := by
  obtain ⟨b, hb, ho⟩ := (cuckoo_contains_batch_spec storage cfg hashes out out' n fuel hn h).2.1
    i hi fuel'
  rw [hb] at hc
  injection hc with hc
  injection hc with hc
  rw [ho, hc]
  rfl

/-- A key the single-key query reports as certainly absent gets a `0`. -/
theorem cuckoo_contains_batch_zero (storage : Array UInt64) (cfg : Cuckoo)
    (hashes : Array UInt64) (out out' : Array UInt8) (n : UInt32) (fuel fuel' : Nat) (i : Nat)
    (hn : hashes.size < 2 ^ 32) (hi : i < hashes.size)
    (h : cuckoo_contains_batch storage cfg hashes out fuel = some (.Ok n, out'))
    (hc : cuckoo_contains storage cfg (hashes.getD i 0) fuel' = some (.Ok false)) :
    out'.getD i 0 = 0 := by
  obtain ⟨b, hb, ho⟩ := (cuckoo_contains_batch_spec storage cfg hashes out out' n fuel hn h).2.1
    i hi fuel'
  rw [hb] at hc
  injection hc with hc
  injection hc with hc
  rw [ho, hc]
  rfl

/-- Success: a valid configuration, enough storage, an output at least as long
as the keys and fuel `hashes.size + 34` make the batch return `Ok`. -/
theorem cuckoo_contains_batch_ok (storage : Array UInt64) (cfg : Cuckoo)
    (hashes : Array UInt64) (out : Array UInt8) (w : UInt32) (fuel : Nat)
    (hv : cuckoo_valid cfg fuel = some true) (hw : cuckoo_words cfg fuel = some w)
    (hs : storage.size < 2 ^ 32) (hfit : w.toNat ≤ storage.size)
    (hn : hashes.size < 2 ^ 32) (ho : out.size < 2 ^ 32) (hout : hashes.size ≤ out.size)
    (hfuel : hashes.size + 34 ≤ fuel) :
    ∃ n out', cuckoo_contains_batch storage cfg hashes out fuel = some (.Ok n, out') := by
  have hw' : cfg.buckets + 1 = w := by
    have : cuckoo_words cfg fuel = some (cfg.buckets + 1) := rfl
    rw [this] at hw
    injection hw
  have hg1 : ¬ storage.size.toUInt32 < cfg.buckets + 1 := by
    rw [hw', UInt32.lt_iff_toNat_lt, bSize_toNat _ hs]
    omega
  have hg2 : ¬ out.size.toUInt32 < hashes.size.toUInt32 := by
    rw [UInt32.lt_iff_toNat_lt, bSize_toNat _ hn, bSize_toNat _ ho]
    omega
  obtain ⟨⟨out1, fps1, homes1, others1, firsts1, seconds1, hits1, start1⟩, hl⟩ :=
    bLoop1_some storage cfg hashes
      ((storage.getD cfg.buckets.toNat (0 : UInt64)) &&& (65535 : UInt64))
      (((storage.getD cfg.buckets.toNat (0 : UInt64)) >>> (16 : UInt64)).toUInt32)
      hashes.size.toUInt32 fuel 0 0 out (Array.replicate 32 0) (Array.replicate 32 0)
      (Array.replicate 32 0) (Array.replicate 32 0) (Array.replicate 32 0) (Nat.zero_le _)
      (by rw [bSize_toNat _ hn]; exact Nat.le_trans (by simp) hfuel)
  refine ⟨hits1, out1, ?_⟩
  unfold cuckoo_contains_batch
  rw [hv]
  simp only [cuckoo_words, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, pure,
    Option.bind_some, hg1, hg2, decide_false, Bool.or_self, hl]

/-- Failure frame: an invalid configuration is rejected and `out` is untouched. -/
theorem cuckoo_contains_batch_invalid (storage : Array UInt64) (cfg : Cuckoo)
    (hashes : Array UInt64) (out : Array UInt8) (fuel : Nat)
    (hv : cuckoo_valid cfg fuel = some false) :
    cuckoo_contains_batch storage cfg hashes out fuel = some (.Err .InvalidConfig, out) := by
  unfold cuckoo_contains_batch
  rw [hv]
  rfl

/-- Failure frame: storage shorter than `cuckoo_words cfg` is rejected and
`out` is untouched. -/
theorem cuckoo_contains_batch_short_storage (storage : Array UInt64) (cfg : Cuckoo)
    (hashes : Array UInt64) (out : Array UInt8) (w : UInt32) (fuel : Nat)
    (hv : cuckoo_valid cfg fuel = some true) (hw : cuckoo_words cfg fuel = some w)
    (hs : storage.size < 2 ^ 32) (hshort : storage.size < w.toNat) :
    cuckoo_contains_batch storage cfg hashes out fuel = some (.Err .StorageTooSmall, out) := by
  have hw' : cfg.buckets + 1 = w := by
    have : cuckoo_words cfg fuel = some (cfg.buckets + 1) := rfl
    rw [this] at hw
    injection hw
  have hg1 : storage.size.toUInt32 < cfg.buckets + 1 := by
    rw [hw', UInt32.lt_iff_toNat_lt, bSize_toNat _ hs]
    exact hshort
  unfold cuckoo_contains_batch
  rw [hv]
  simp only [cuckoo_words, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, pure,
    Option.bind_some, hg1, decide_true, Bool.true_or]

/-- Failure frame: an output shorter than the keys is rejected and `out` is
untouched. -/
theorem cuckoo_contains_batch_short_out (storage : Array UInt64) (cfg : Cuckoo)
    (hashes : Array UInt64) (out : Array UInt8) (fuel : Nat)
    (hv : cuckoo_valid cfg fuel = some true)
    (hn : hashes.size < 2 ^ 32) (hshort : out.size < hashes.size) :
    cuckoo_contains_batch storage cfg hashes out fuel = some (.Err .StorageTooSmall, out) := by
  have hg2 : out.size.toUInt32 < hashes.size.toUInt32 := by
    rw [UInt32.lt_iff_toNat_lt, bSize_toNat _ hn, bSize_toNat _ (by omega)]
    exact hshort
  unfold cuckoo_contains_batch
  rw [hv]
  simp only [cuckoo_words, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, pure,
    Option.bind_some, hg2, decide_true, Bool.or_true]

/-! ## `popcount64` and `count_ones` -/

/-- The number of set bits among the low `k` bits of `x`. -/
def popBits (x : UInt64) : Nat → Nat
  | 0 => 0
  | k + 1 => popBits x k + (x.toNat.testBit k).toNat

/-- The number of set bits in the first `k` words of `storage`. -/
def popSum (storage : Array UInt64) : Nat → Nat
  | 0 => 0
  | k + 1 => popSum storage k + popBits (storage.getD k 0) 64

theorem popBits_le (x : UInt64) : ∀ k, popBits x k ≤ k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hle : (x.toNat.testBit k).toNat ≤ 1 := Bool.toNat_le _
    rw [popBits]
    omega

theorem popSum_le (storage : Array UInt64) : ∀ k, popSum storage k ≤ 64 * k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hle := popBits_le (storage.getD k 0) 64
    rw [popSum]
    omega

/-- The byte-wise counts of the SWAR reduction, before the final multiply. -/
private def bC (x : UInt64) : UInt64 :=
  let a : UInt64 := (x - ((x >>> (1 : UInt64)) &&& (6148914691236517205 : UInt64)))
  let b : UInt64 := ((a &&& (3689348814741910323 : UInt64)) +
    ((a >>> (2 : UInt64)) &&& (3689348814741910323 : UInt64)))
  ((b + (b >>> (4 : UInt64))) &&& (1085102592571150095 : UInt64))

private def bPop (x : UInt64) : UInt64 := (bC x * (72340172838076673 : UInt64)) >>> (56 : UInt64)

private theorem bPop_eq (x : UInt64) (fuel : Nat) : popcount64 x fuel = some (bPop x) := rfl

/-- Balanced sum of the `2 ^ l` bits of `x` starting at bit `lo`. -/
private def popT (x : UInt64) : Nat → Nat → UInt64
  | 0, lo => (x >>> UInt64.ofNat lo) &&& 1
  | l + 1, lo => popT x l lo + popT x l (lo + 2 ^ l)

private theorem popT_toNat (x : UInt64) : ∀ l lo, lo + 2 ^ l ≤ 64 →
    (popT x l lo).toNat + popBits x lo = popBits x (lo + 2 ^ l) := by
  intro l
  induction l with
  | zero =>
    intro lo h
    have hb : ((x >>> UInt64.ofNat lo) &&& 1).toNat = (x.toNat.testBit lo).toNat := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (a := lo) (by omega), Nat.mod_eq_of_lt (a := lo) (by omega),
        show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
        Nat.toNat_testBit]
    rw [popT, hb, show lo + 2 ^ 0 = lo + 1 from rfl, popBits]
    omega
  | succ l ih =>
    intro lo h
    have hp : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
    have h1 := ih lo (by omega)
    have h2 := ih (lo + 2 ^ l) (by omega)
    have h3 := popBits_le x (lo + 2 ^ l + 2 ^ l)
    rw [popT, UInt64.toNat_add, hp, ← Nat.add_assoc, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem bOfNat_lit (n : Nat) : UInt64.ofNat n = OfNat.ofNat n := rfl

/-- Each byte of `bC x` is the bit count of the corresponding byte of `x`. -/
private theorem bC_bytes (x : UInt64) :
    (bC x &&& (255 : UInt64) = popT x 3 0 ∧
      (bC x >>> 8) &&& (255 : UInt64) = popT x 3 8 ∧
      (bC x >>> 16) &&& (255 : UInt64) = popT x 3 16 ∧
      (bC x >>> 24) &&& (255 : UInt64) = popT x 3 24) ∧
    ((bC x >>> 32) &&& (255 : UInt64) = popT x 3 32 ∧
      (bC x >>> 40) &&& (255 : UInt64) = popT x 3 40 ∧
      (bC x >>> 48) &&& (255 : UInt64) = popT x 3 48 ∧
      (bC x >>> 56) &&& (255 : UInt64) = popT x 3 56) := by
  simp only [bC, popT, bOfNat_lit, Nat.reducePow, Nat.reduceAdd]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

private theorem bC_mask (x : UInt64) : bC x &&& (0xF0F0F0F0F0F0F0F0 : UInt64) = 0 := by
  simp only [bC]
  bv_decide (config := { timeout := 120 })

/-- The final multiply and shift add up the eight bytes. -/
private theorem bMul_bytes (c : UInt64) (h : c &&& (0xF0F0F0F0F0F0F0F0 : UInt64) = 0) :
    (c * (72340172838076673 : UInt64)) >>> 56 =
      (c &&& (255 : UInt64)) + ((c >>> 8) &&& (255 : UInt64)) +
      ((c >>> 16) &&& (255 : UInt64)) + ((c >>> 24) &&& (255 : UInt64)) +
      ((c >>> 32) &&& (255 : UInt64)) + ((c >>> 40) &&& (255 : UInt64)) +
      ((c >>> 48) &&& (255 : UInt64)) + ((c >>> 56) &&& (255 : UInt64)) := by
  bv_decide (config := { timeout := 120 })

private theorem bPop_toNat (x : UInt64) : (bPop x).toNat = popBits x 64 := by
  obtain ⟨⟨b0, b1, b2, b3⟩, b4, b5, b6, b7⟩ := bC_bytes x
  have h0 := popT_toNat x 3 0 (by decide)
  have h1 := popT_toNat x 3 8 (by decide)
  have h2 := popT_toNat x 3 16 (by decide)
  have h3 := popT_toNat x 3 24 (by decide)
  have h4 := popT_toNat x 3 32 (by decide)
  have h5 := popT_toNat x 3 40 (by decide)
  have h6 := popT_toNat x 3 48 (by decide)
  have h7 := popT_toNat x 3 56 (by decide)
  have hle := popBits_le x 64
  have hz : popBits x 0 = 0 := rfl
  simp only [Nat.reducePow, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [bPop, bMul_bytes _ (bC_mask x), b0, b1, b2, b3, b4, b5, b6, b7]
  simp only [UInt64.toNat_add]
  omega

/-- `popcount64 x` is the number of set bits of `x`. -/
theorem popcount64_spec (x : UInt64) (fuel : Nat) :
    ∃ p, popcount64 x fuel = some p ∧ p.toNat = popBits x 64 :=
  ⟨bPop x, bPop_eq x fuel, bPop_toNat x⟩

private theorem bCount_loop (storage : Array UInt64) (hs : storage.size < 2 ^ 32) :
    ∀ (k fuel : Nat) (total : UInt64) (i : UInt32),
    i.toNat + k = storage.size → k < fuel → total.toNat = popSum storage i.toNat →
    ∃ t i', count_ones.loop1 storage total i fuel = some (t, i') ∧
      t.toNat = popSum storage storage.size := by
  intro k
  induction k with
  | zero =>
    intro fuel total i hi hf ht
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : ¬ i < storage.size.toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt, bSize_toNat _ hs]; omega
    refine ⟨total, i, by simp [count_ones.loop1, hlt], ?_⟩
    rw [ht]
    congr 1
  | succ k ih =>
    intro fuel total i hi hf ht
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : i < storage.size.toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt, bSize_toNat _ hs]; omega
    have hsucc := bSucc_toNat i _ hlt
    have h1 := popSum_le storage i.toNat
    have h2 := popBits_le (storage.getD i.toNat 0) 64
    have hadd : (total + bPop (storage.getD i.toNat 0)).toNat
        = popSum storage (i.toNat + 1) := by
      rw [UInt64.toNat_add, bPop_toNat, popSum, ht]
      apply Nat.mod_eq_of_lt
      omega
    rw [count_ones.loop1]
    simp only [hlt, decide_true, ↓reduceIte, bPop_eq, bind, Option.bind]
    exact ih f _ _ (by omega) (by omega) (by rw [hsucc]; exact hadd)

/-- `count_ones` returns the number of set bits in the view. -/
theorem count_ones_spec (storage : Array UInt64) (fuel : Nat)
    (hs : storage.size < 2 ^ 32) (hfuel : storage.size < fuel) :
    ∃ t, count_ones storage fuel = some t ∧ t.toNat = popSum storage storage.size := by
  obtain ⟨t, i', h, ht⟩ := bCount_loop storage hs storage.size fuel 0 0 (by simp) hfuel rfl
  exact ⟨t, by simp [count_ones, h], ht⟩

end Oak.Stdlib.ProbabilisticFilters
