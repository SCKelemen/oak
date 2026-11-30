import Oak.Stdlib.ProbabilisticFiltersConcurrentLaws

/-!
# Oak.Stdlib.ProbabilisticFiltersSharedSequential — the shared Bloom forms, read on one thread

`bloom_add_shared`, `bloom_contains_shared`, `blocked_add_shared` and
`blocked_contains_shared` (`stdlib/probabilistic/filters_concurrent.oak`)
read and write `Atomic[u64]` cells. The Lean extraction fails closed on
atomics (docs/spec/89-atomic.md section 8), so these four functions are not
in `ProbabilisticFiltersExtracted.lean` and **no theorem in this module is
about their extraction**.

What this module does instead. It writes the four bodies out by hand in the
extraction's own style (`bloomAddSharedSeq`, `bloomContainsSharedSeq`,
`blockedAddSharedSeq`, `blockedContainsSharedSeq`): the same validity and
length checks, the same fuel-bounded loops, and every helper call is a call
of the extracted function (`bloom_valid`, `blocked_valid`, `blocked_words`,
`mix64`, `probe_stride`, `shared_word`, `shared_bit`, `blocked_base`,
`blocked_fields`, `blocked_bit`). The one modeling step is the atomic cell:
a span of `Atomic[u64]` is an `Array UInt64`,
`atomic_fetch_or_relaxed(storage[i], m)` is `storage[i] := storage[i] ||| m`,
and `atomic_load_relaxed(storage[i])` is `storage[i]`. That is the meaning
of the two builtins when no other thread runs between the calls.

These are therefore **sequential statements, not concurrency proofs**: they
say what one call does to the words when nothing else touches them. They
say nothing about interleavings, lost updates, memory orderings or
happens-before; the no-false-negative property between threads is
model-checked (`spec/tla/filters/ConcurrentBloom.tla`) and stress-tested.
That the Oak bodies are these hand models is by reading the source (the
models are line for line) and by the compiled and interpreted test that
compares the shared words with the plain filter's words after every insert.

Proved here, for every storage, configuration, hash and fuel:

* `bloomAddSharedSeq_eq`, `bloomContainsSharedSeq_eq`: the classic shared
  models are the extracted `bloom_add` and `bloom_contains`, with no
  hypothesis at all (every outcome, every fuel).
* `blockedAddSharedSeq_eq`, `blockedContainsSharedSeq_eq`: the blocked shared
  models are the extracted `blocked_add` and `blocked_contains` on every
  storage shorter than `2 ^ 32` words with fuel above 8 (every outcome).
* `bloomAddSharedSeq_sets_bits`, `blockedAddSharedSeq_sets_bits`: after a
  shared insert every bit of the key is set, every word is a bitwise
  superset of the word before (no bit is cleared), and the length is
  unchanged.
* `bloomSharedSeq_no_false_negative`, `blockedSharedSeq_no_false_negative`:
  a shared query after a shared insert of the same key answers `.Ok true`.
* `bloomSharedSeq_persist`, `blockedSharedSeq_persist`: a key found before a
  shared insert of any other key is found after it.
* `bloomContainsSharedSeq_sound`, `blockedContainsSharedSeq_sound`: a shared
  query answers `.Ok true` only if every probed bit is set.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-! ## Hand models of the four bodies -/

/-- The loop of `bloom_add_shared`, with the fetch-or read sequentially. -/
def bloomAddSharedSeq.loop (storage : Array UInt64) (cfg : Bloom) (g : UInt64) (d : UInt64)
    (p : UInt32) : Nat → Option (Array UInt64 × UInt64 × UInt64 × UInt32)
  | 0 => none
  | fuel + 1 => do
    if (decide (p < cfg.probes)) then do
      let w ← shared_word cfg g fuel
      let b ← shared_bit g fuel
      let storage := storage.setIfInBounds w.toNat ((storage.getD w.toNat (0 : UInt64)) ||| b)
      let p := (p + (1 : UInt32))
      let g := (g + d)
      let d := (d + (p.toUInt64))
      bloomAddSharedSeq.loop storage cfg g d p fuel
    else pure (storage, g, d, p)

/-- `bloom_add_shared` on one thread (a hand model; see the module text). -/
def bloomAddSharedSeq (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat) :
    Option (Result_Bool_Error × Array UInt64) := do
  let r1 ← bloom_valid cfg fuel
  if (!r1) then pure ((Result_Bool_Error.Err Error.InvalidConfig), storage)
  else if (decide ((storage.size.toUInt32) < cfg.words)) then
    pure ((Result_Bool_Error.Err Error.StorageTooSmall), storage)
  else do
    let g ← mix64 (hash ^^^ cfg.seed) fuel
    let d ← probe_stride g fuel
    let (storage, _, _, _) ← bloomAddSharedSeq.loop storage cfg g d (0 : UInt32) fuel
    pure ((Result_Bool_Error.Ok true), storage)

/-- The loop of `bloom_contains_shared`, with the load read sequentially. -/
def bloomContainsSharedSeq.loop (storage : Array UInt64) (cfg : Bloom) (g : UInt64) (d : UInt64)
    (all : UInt64) (p : UInt32) : Nat → Option (UInt64 × UInt64 × UInt64 × UInt32)
  | 0 => none
  | fuel + 1 => do
    if (decide (p < cfg.probes)) then do
      let w ← shared_word cfg g fuel
      let all := (all &&& ((storage.getD w.toNat (0 : UInt64)) >>> (g &&& (63 : UInt64))))
      let p := (p + (1 : UInt32))
      let g := (g + d)
      let d := (d + (p.toUInt64))
      bloomContainsSharedSeq.loop storage cfg g d all p fuel
    else pure (g, d, all, p)

/-- `bloom_contains_shared` on one thread (a hand model). -/
def bloomContainsSharedSeq (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat) :
    Option Result_Bool_Error := do
  let r1 ← bloom_valid cfg fuel
  if (!r1) then pure (Result_Bool_Error.Err Error.InvalidConfig)
  else if (decide ((storage.size.toUInt32) < cfg.words)) then
    pure (Result_Bool_Error.Err Error.StorageTooSmall)
  else do
    let g ← mix64 (hash ^^^ cfg.seed) fuel
    let d ← probe_stride g fuel
    let (_, _, all, _) ← bloomContainsSharedSeq.loop storage cfg g d (1 : UInt64) (0 : UInt32) fuel
    pure (Result_Bool_Error.Ok (all != (0 : UInt64)))

/-- The loop of `blocked_add_shared`, with the fetch-or read sequentially. -/
def blockedAddSharedSeq.loop (storage : Array UInt64) (base : UInt32) (f : UInt64)
    (lane : UInt32) : Nat → Option (Array UInt64 × UInt32)
  | 0 => none
  | fuel + 1 => do
    if (decide (lane < (8 : UInt32))) then do
      let b ← blocked_bit f (lane.toUInt64) fuel
      let storage := storage.setIfInBounds (base + lane).toNat
        ((storage.getD (base + lane).toNat (0 : UInt64)) ||| b)
      let lane := (lane + (1 : UInt32))
      blockedAddSharedSeq.loop storage base f lane fuel
    else pure (storage, lane)

/-- `blocked_add_shared` on one thread (a hand model). -/
def blockedAddSharedSeq (storage : Array UInt64) (cfg : Blocked) (hash : UInt64) (fuel : Nat) :
    Option (Result_Bool_Error × Array UInt64) := do
  let r1 ← blocked_valid cfg fuel
  if (!r1) then pure ((Result_Bool_Error.Err Error.InvalidConfig), storage)
  else do
    let words ← blocked_words cfg fuel
    if (decide ((storage.size.toUInt32) < words)) then
      pure ((Result_Bool_Error.Err Error.StorageTooSmall), storage)
    else do
      let h ← mix64 (hash ^^^ cfg.seed) fuel
      let base ← blocked_base cfg h fuel
      let f ← blocked_fields h fuel
      let (storage, _) ← blockedAddSharedSeq.loop storage base f (0 : UInt32) fuel
      pure ((Result_Bool_Error.Ok true), storage)

/-- The loop of `blocked_contains_shared`, with the load read sequentially. -/
def blockedContainsSharedSeq.loop (storage : Array UInt64) (base : UInt32) (f : UInt64)
    (missing : UInt64) (lane : UInt32) : Nat → Option (UInt64 × UInt32)
  | 0 => none
  | fuel + 1 => do
    if (decide (lane < (8 : UInt32))) then do
      let b ← blocked_bit f (lane.toUInt64) fuel
      let missing := (missing ||| (b &&& ((storage.getD (base + lane).toNat (0 : UInt64)) ^^^
        (18446744073709551615 : UInt64))))
      let lane := (lane + (1 : UInt32))
      blockedContainsSharedSeq.loop storage base f missing lane fuel
    else pure (missing, lane)

/-- `blocked_contains_shared` on one thread (a hand model). -/
def blockedContainsSharedSeq (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) : Option Result_Bool_Error := do
  let r1 ← blocked_valid cfg fuel
  if (!r1) then pure (Result_Bool_Error.Err Error.InvalidConfig)
  else do
    let words ← blocked_words cfg fuel
    if (decide ((storage.size.toUInt32) < words)) then
      pure (Result_Bool_Error.Err Error.StorageTooSmall)
    else do
      let h ← mix64 (hash ^^^ cfg.seed) fuel
      let base ← blocked_base cfg h fuel
      let f ← blocked_fields h fuel
      let (missing, _) ← blockedContainsSharedSeq.loop storage base f (0 : UInt64) (0 : UInt32) fuel
      pure (Result_Bool_Error.Ok (missing == (0 : UInt64)))

/-! ## Classic form: the models are the extracted plain functions -/

theorem bloomAddSharedSeq_loop_eq (cfg : Bloom) : ∀ (fuel : Nat) (s : Array UInt64)
    (g d : UInt64) (p : UInt32),
    bloomAddSharedSeq.loop s cfg g d p fuel = bloom_add.loop1 s cfg g d p fuel := by
  intro fuel
  induction fuel with
  | zero => intro s g d p; rfl
  | succ n ih =>
    intro s g d p
    unfold bloomAddSharedSeq.loop bloom_add.loop1
    by_cases hp : p < cfg.probes
    · simp only [hp, decide_true, ↓reduceIte, shared_word, shared_bit, reduce32_eq,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, ih]
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Sequentially, `bloom_add_shared` is `bloom_add`: same outcome and same
words, for every input and every fuel. (Over the hand model.) -/
theorem bloomAddSharedSeq_eq (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat) :
    bloomAddSharedSeq storage cfg hash fuel = bloom_add storage cfg hash fuel := by
  unfold bloomAddSharedSeq bloom_add
  by_cases hv : ProbeValid cfg.words cfg.probes
  · by_cases hs : storage.size.toUInt32 < cfg.words
    · simp [bloom_valid_true cfg fuel hv, hs]
    · simp only [bloom_valid_true cfg fuel hv, hs, mix64_eq, probe_stride_eq,
        bloomAddSharedSeq_loop_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceIte]
      cases bloom_add.loop1 storage cfg (mix (hash ^^^ cfg.seed))
        (stride (mix (hash ^^^ cfg.seed))) 0 fuel <;> rfl
  · simp [bloom_valid_false cfg fuel hv]

theorem bloomContainsSharedSeq_loop_eq (cfg : Bloom) (s : Array UInt64) : ∀ (fuel : Nat)
    (g d all : UInt64) (p : UInt32),
    bloomContainsSharedSeq.loop s cfg g d all p fuel = bloom_contains.loop1 s cfg g d all p fuel := by
  intro fuel
  induction fuel with
  | zero => intro g d all p; rfl
  | succ n ih =>
    intro g d all p
    unfold bloomContainsSharedSeq.loop bloom_contains.loop1
    by_cases hp : p < cfg.probes
    · simp only [hp, decide_true, ↓reduceIte, shared_word, reduce32_eq,
        Option.bind_eq_bind, Option.bind_some, ih]
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Sequentially, `bloom_contains_shared` is `bloom_contains`, for every
input and every fuel. (Over the hand model.) -/
theorem bloomContainsSharedSeq_eq (storage : Array UInt64) (cfg : Bloom) (hash : UInt64)
    (fuel : Nat) :
    bloomContainsSharedSeq storage cfg hash fuel = bloom_contains storage cfg hash fuel := by
  unfold bloomContainsSharedSeq bloom_contains
  by_cases hv : ProbeValid cfg.words cfg.probes
  · by_cases hs : storage.size.toUInt32 < cfg.words
    · simp [bloom_valid_true cfg fuel hv, hs]
    · simp only [bloom_valid_true cfg fuel hv, hs, mix64_eq, probe_stride_eq,
        bloomContainsSharedSeq_loop_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceIte]
  · simp [bloom_valid_false cfg fuel hv]

/-- Sequential statement, not a concurrency proof. After `bloom_add_shared`
on one thread: the call answers `.Ok true`, the length is unchanged, no bit
of any word is cleared, and every bit the key probes is set. -/
theorem bloomAddSharedSeq_sets_bits (storage : Array UInt64) (cfg : Bloom) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    ∃ s', bloomAddSharedSeq storage cfg hash fuel = some (.Ok true, s') ∧
      s'.size = storage.size ∧
      (∀ i, s'.getD i 0 &&& storage.getD i 0 = storage.getD i 0) ∧
      (∀ g ∈ probeSeq cfg.probes cfg.seed hash, hit cfg.words s' g = true) := by
  have he := bloom_add_eq storage cfg hash fuel hv hsz hfit hfuel
  refine ⟨_, (bloomAddSharedSeq_eq storage cfg hash fuel).trans he, ?_⟩
  have hm := bloom_add_monotone storage _ cfg hash fuel _ hv hsz hfit hfuel he
  refine ⟨hm.1, hm.2, ?_⟩
  have hc := bloom_add_contains storage _ cfg hash fuel hv hsz hfit hfuel he
  exact (bloom_contains_true_iff _ cfg hash fuel hv (by rw [hm.1]; exact hsz)
    (by rw [hm.1]; exact hfit) hfuel).mp hc

/-- Sequential statement, not a concurrency proof. A `bloom_contains_shared`
that runs after a `bloom_add_shared` of the same key, with nothing in
between, answers `.Ok true`. -/
theorem bloomSharedSeq_no_false_negative (storage storage' : Array UInt64) (cfg : Bloom)
    (hash : UInt64) (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes)
    (hsz : storage.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ storage.size)
    (hfuel : cfg.probes.toNat < fuel)
    (h : bloomAddSharedSeq storage cfg hash fuel = some (.Ok true, storage')) :
    bloomContainsSharedSeq storage' cfg hash fuel = some (.Ok true) := by
  rw [bloomAddSharedSeq_eq] at h
  rw [bloomContainsSharedSeq_eq]
  exact bloom_add_contains storage storage' cfg hash fuel hv hsz hfit hfuel h

/-- Sequential statement. A key found before a shared insert of any other
key is found after it. -/
theorem bloomSharedSeq_persist (storage storage' : Array UInt64) (cfg : Bloom)
    (key other : UInt64) (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes)
    (hsz : storage.size < 2 ^ 32) (hfit : cfg.words.toNat ≤ storage.size)
    (hfuel : cfg.probes.toNat < fuel)
    (hadd : bloomAddSharedSeq storage cfg other fuel = some (.Ok true, storage'))
    (hin : bloomContainsSharedSeq storage cfg key fuel = some (.Ok true)) :
    bloomContainsSharedSeq storage' cfg key fuel = some (.Ok true) := by
  rw [bloomAddSharedSeq_eq] at hadd
  rw [bloomContainsSharedSeq_eq] at hin ⊢
  exact bloom_add_persist storage storage' cfg key other fuel _ hv hsz hfit hfuel hin hadd

/-- Sequential statement. `bloom_contains_shared` answers `.Ok true` only
if every bit the key probes is set in the words it read (and then it does):
a positive answer is never made up. -/
theorem bloomContainsSharedSeq_sound (storage : Array UInt64) (cfg : Bloom) (hash : UInt64)
    (fuel : Nat) (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    bloomContainsSharedSeq storage cfg hash fuel = some (.Ok true) ↔
      ∀ g ∈ probeSeq cfg.probes cfg.seed hash, hit cfg.words storage g = true := by
  rw [bloomContainsSharedSeq_eq]
  exact bloom_contains_true_iff storage cfg hash fuel hv hsz hfit hfuel

/-! ## Blocked form -/

theorem u32_toUInt64_eq_ofNat (x : UInt32) : x.toUInt64 = UInt64.ofNat x.toNat := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_ofNat']
  have := UInt32.toNat_lt x
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem lane_add_toNat (base lane : UInt32) (hb : base.toNat + 8 < 2 ^ 32) (hl : lane.toNat < 8) :
    (base + lane).toNat = base.toNat + lane.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem lane_succ_toNat (lane : UInt32) (hl : lane.toNat < 8) :
    (lane + 1).toNat = lane.toNat + 1 := by
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide]
  exact Nat.mod_eq_of_lt (by omega)

/-- The shared blocked insert loop, word by word: lanes `lane .. 7` are
or-ed into words `base + lane .. base + 7`; nothing else changes. -/
theorem blockedAddSharedSeq_loop (base : UInt32) (f : UInt64) :
    ∀ (n fuel : Nat) (s : Array UInt64) (lane : UInt32),
      lane.toNat + n = 8 → n < fuel → base.toNat + 8 ≤ s.size → s.size < 2 ^ 32 →
      ∃ s' lane', blockedAddSharedSeq.loop s base f lane fuel = some (s', lane') ∧
        s'.size = s.size ∧
        ∀ j, s'.getD j 0 =
          if base.toNat + lane.toNat ≤ j ∧ j < base.toNat + 8
          then s.getD j 0 ||| laneBit f (UInt64.ofNat (j - base.toNat))
          else s.getD j 0 := by
  intro n
  induction n with
  | zero =>
    intro fuel s lane hl hf hb hsz
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hnl : ¬ lane < (8 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt, show (8 : UInt32).toNat = 8 by decide]; omega
    refine ⟨s, lane, ?_, rfl, ?_⟩
    · unfold blockedAddSharedSeq.loop
      simp only [hnl, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    · intro j
      rw [if_neg (by omega)]
  | succ n ih =>
    intro fuel s lane hl hf hb hsz
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hlt : lane < (8 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt, show (8 : UInt32).toNat = 8 by decide]; omega
    have hidx := lane_add_toNat base lane (by omega) (by omega)
    have hsucc := lane_succ_toNat lane (by omega)
    obtain ⟨s', lane', hrun, hsize, hget⟩ := ih fuel
      (s.setIfInBounds (base + lane).toNat
        (s.getD (base + lane).toNat 0 ||| laneBit f lane.toUInt64)) (lane + 1)
      (by omega) (by omega) (by simpa using hb) (by simpa using hsz)
    refine ⟨s', lane', ?_, by simpa using hsize, ?_⟩
    · unfold blockedAddSharedSeq.loop
      simp only [hlt, decide_true, ↓reduceIte, blocked_bit_eq, Option.bind_eq_bind,
        Option.bind_some]
      exact hrun
    · intro j
      rw [hget j, getD_set, hsucc, hidx]
      by_cases h1 : j = base.toNat + lane.toNat
      · subst h1
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos ⟨by omega, by omega⟩,
          u32_toUInt64_eq_ofNat, Nat.add_sub_cancel_left]
      · by_cases h2 : base.toNat + (lane.toNat + 1) ≤ j ∧ j < base.toNat + 8
        · rw [if_pos h2, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        · rw [if_neg h2, if_neg (by omega), if_neg (by omega)]

/-- Sequentially, `blocked_add_shared` is `blocked_add`: same outcome and
same words, on every storage shorter than `2 ^ 32` words. (Over the hand
model; the fuel bound covers the eight iterations.) -/
theorem blockedAddSharedSeq_eq (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hsz : storage.size < 2 ^ 32) (hfuel : 8 < fuel) :
    blockedAddSharedSeq storage cfg hash fuel = blocked_add storage cfg hash fuel := by
  by_cases hv : BlockedValid cfg
  · by_cases hs : storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32)
    · rw [blocked_add_short storage cfg hash fuel hv hs]
      unfold blockedAddSharedSeq
      simp [blocked_valid_true cfg fuel hv, blocked_words_eq, hs]
    · have hfit : cfg.blocks.toNat * 8 ≤ storage.size := by
        rw [fit_iff _ _ hsz, shl3_toNat _ hv.2] at hs; omega
      obtain ⟨s', hs', hsize, hget⟩ := blocked_add_spec storage cfg hash fuel hv hsz hfit
      have hb := blkBase_bound cfg hash hv
      unfold blkBase at hb hget
      unfold blkField at hget
      obtain ⟨t, lane', hrun, htsize, htget⟩ := blockedAddSharedSeq_loop
        (blockBase cfg (mix (hash ^^^ cfg.seed)))
        (mix (hash ^^^ cfg.seed) * (11400714819323198485 : UInt64)) 8 fuel storage 0
        (Nat.zero_add 8) hfuel (by omega) hsz
      rw [hs']
      unfold blockedAddSharedSeq
      simp only [blocked_valid_true cfg fuel hv, blocked_words_eq, hs, mix64_eq, blocked_base_eq,
        blocked_fields_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceIte, hrun]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      apply ext_getD _ _ (by rw [htsize, hsize])
      intro j
      rw [htget j, hget j, show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero]
  · rw [blocked_add_invalid storage cfg hash fuel hv]
    unfold blockedAddSharedSeq
    simp [blocked_valid_false cfg fuel hv]

/-- The shared blocked query loop: the accumulated word after lanes
`lane .. 7`, as a fold stated lane by lane. -/
def missingFrom (s : Array UInt64) (lo : Nat) (f : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, m => m
  | n + 1, k, m =>
    missingFrom s lo f n (k + 1)
      (m ||| (laneBit f (UInt64.ofNat k) &&& (s.getD (lo + k) 0 ^^^ (18446744073709551615 : UInt64))))

theorem blockedContainsSharedSeq_loop (s : Array UInt64) (base : UInt32) (f : UInt64)
    (hb : base.toNat + 8 < 2 ^ 32) :
    ∀ (n fuel : Nat) (m : UInt64) (lane : UInt32),
      lane.toNat + n = 8 → n < fuel →
      ∃ lane', blockedContainsSharedSeq.loop s base f m lane fuel =
        some (missingFrom s base.toNat f n lane.toNat m, lane') := by
  intro n
  induction n with
  | zero =>
    intro fuel m lane hl hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hnl : ¬ lane < (8 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt, show (8 : UInt32).toNat = 8 by decide]; omega
    refine ⟨lane, ?_⟩
    unfold blockedContainsSharedSeq.loop
    simp only [hnl, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def, missingFrom]
  | succ n ih =>
    intro fuel m lane hl hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hlt : lane < (8 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt, show (8 : UInt32).toNat = 8 by decide]; omega
    have hidx := lane_add_toNat base lane hb (by omega)
    have hsucc := lane_succ_toNat lane (by omega)
    obtain ⟨lane', hrun⟩ := ih fuel
      (m ||| (laneBit f lane.toUInt64 &&& (s.getD (base + lane).toNat 0 ^^^
        (18446744073709551615 : UInt64)))) (lane + 1) (by omega) (by omega)
    refine ⟨lane', ?_⟩
    unfold blockedContainsSharedSeq.loop
    simp only [hlt, decide_true, ↓reduceIte, blocked_bit_eq, Option.bind_eq_bind,
      Option.bind_some]
    rw [hrun, hsucc, hidx, u32_toUInt64_eq_ofNat]
    rfl

theorem missingFrom_eight (s : Array UInt64) (lo : Nat) (f : UInt64) (h : lo + 8 ≤ s.size) :
    missingFrom s lo f 8 0 0 = blockedMissing (s.extract lo (lo + 8)) f := by
  unfold blockedMissing
  rw [getD_extract s lo (lo + 8) 0 (by omega) h, getD_extract s lo (lo + 8) 1 (by omega) h,
    getD_extract s lo (lo + 8) 2 (by omega) h, getD_extract s lo (lo + 8) 3 (by omega) h,
    getD_extract s lo (lo + 8) 4 (by omega) h, getD_extract s lo (lo + 8) 5 (by omega) h,
    getD_extract s lo (lo + 8) 6 (by omega) h, getD_extract s lo (lo + 8) 7 (by omega) h]
  simp only [missingFrom, UInt64.zero_or]
  rfl

/-- Sequentially, `blocked_contains_shared` is `blocked_contains`, on every
storage shorter than `2 ^ 32` words. (Over the hand model.) -/
theorem blockedContainsSharedSeq_eq (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hsz : storage.size < 2 ^ 32) (hfuel : 8 < fuel) :
    blockedContainsSharedSeq storage cfg hash fuel = blocked_contains storage cfg hash fuel := by
  by_cases hv : BlockedValid cfg
  · by_cases hs : storage.size.toUInt32 < cfg.blocks <<< (3 : UInt32)
    · rw [blocked_contains_short storage cfg hash fuel hv hs]
      unfold blockedContainsSharedSeq
      simp [blocked_valid_true cfg fuel hv, blocked_words_eq, hs]
    · have hfit : cfg.blocks.toNat * 8 ≤ storage.size := by
        rw [fit_iff _ _ hsz, shl3_toNat _ hv.2] at hs; omega
      have hb := blkBase_bound cfg hash hv
      unfold blkBase at hb
      obtain ⟨lane', hrun⟩ := blockedContainsSharedSeq_loop storage
        (blockBase cfg (mix (hash ^^^ cfg.seed)))
        (mix (hash ^^^ cfg.seed) * (11400714819323198485 : UInt64)) (by omega) 8 fuel 0 0
        (Nat.zero_add 8) hfuel
      rw [blocked_contains_eq_missing storage cfg hash fuel hv hs, blockBase_add8 cfg _ hv]
      unfold blkField
      unfold blockedContainsSharedSeq
      simp only [blocked_valid_true cfg fuel hv, blocked_words_eq, hs, mix64_eq, blocked_base_eq,
        blocked_fields_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceIte, hrun]
      rw [show (0 : UInt32).toNat = 0 from rfl, missingFrom_eight _ _ _ (by omega)]
  · rw [blocked_contains_invalid storage cfg hash fuel hv]
    unfold blockedContainsSharedSeq
    simp [blocked_valid_false cfg fuel hv]

/-- Sequential statement, not a concurrency proof. After `blocked_add_shared`
on one thread: the call answers `.Ok true`, the length is unchanged, no bit
of any word is cleared, every word outside the key's block is unchanged,
and all eight lane bits of the key are set. -/
theorem blockedAddSharedSeq_sets_bits (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size) (hfuel : 8 < fuel) :
    ∃ s', blockedAddSharedSeq storage cfg hash fuel = some (.Ok true, s') ∧
      s'.size = storage.size ∧
      (∀ i, s'.getD i 0 &&& storage.getD i 0 = storage.getD i 0) ∧
      (∀ i, ¬ (blkBase cfg hash ≤ i ∧ i < blkBase cfg hash + 8) →
        s'.getD i 0 = storage.getD i 0) ∧
      BlockHit s' (blkBase cfg hash) (blkField cfg hash) := by
  obtain ⟨s', hs', hsize, hget⟩ := blocked_add_spec storage cfg hash fuel hv hsz hfit
  refine ⟨s', (blockedAddSharedSeq_eq storage cfg hash fuel hsz hfuel).trans hs', hsize, ?_, ?_, ?_⟩
  · exact (blocked_add_monotone storage s' cfg hash fuel _ hv hsz hfit hs').2
  · intro i hi
    rw [hget i, if_neg hi]
  · have hc := blocked_add_contains storage s' cfg hash fuel hv hsz hfit hs'
    exact (blocked_contains_true_iff s' cfg hash fuel hv (by rw [hsize]; exact hsz)
      (by rw [hsize]; exact hfit)).mp hc

/-- Sequential statement, not a concurrency proof. A `blocked_contains_shared`
that runs after a `blocked_add_shared` of the same key, with nothing in
between, answers `.Ok true`. -/
theorem blockedSharedSeq_no_false_negative (storage storage' : Array UInt64) (cfg : Blocked)
    (hash : UInt64) (fuel : Nat) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size) (hfuel : 8 < fuel)
    (h : blockedAddSharedSeq storage cfg hash fuel = some (.Ok true, storage')) :
    blockedContainsSharedSeq storage' cfg hash fuel = some (.Ok true) := by
  rw [blockedAddSharedSeq_eq storage cfg hash fuel hsz hfuel] at h
  have hsize := (blocked_add_monotone storage storage' cfg hash fuel _ hv hsz hfit h).1
  rw [blockedContainsSharedSeq_eq storage' cfg hash fuel (by rw [hsize]; exact hsz) hfuel]
  exact blocked_add_contains storage storage' cfg hash fuel hv hsz hfit h

/-- Sequential statement. A key found before a shared insert of any other
key is found after it. -/
theorem blockedSharedSeq_persist (storage storage' : Array UInt64) (cfg : Blocked)
    (key other : UInt64) (fuel : Nat) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size) (hfuel : 8 < fuel)
    (hadd : blockedAddSharedSeq storage cfg other fuel = some (.Ok true, storage'))
    (hin : blockedContainsSharedSeq storage cfg key fuel = some (.Ok true)) :
    blockedContainsSharedSeq storage' cfg key fuel = some (.Ok true) := by
  rw [blockedAddSharedSeq_eq storage cfg other fuel hsz hfuel] at hadd
  have hsize := (blocked_add_monotone storage storage' cfg other fuel _ hv hsz hfit hadd).1
  rw [blockedContainsSharedSeq_eq storage cfg key fuel hsz hfuel] at hin
  rw [blockedContainsSharedSeq_eq storage' cfg key fuel (by rw [hsize]; exact hsz) hfuel]
  exact blocked_add_persist storage storage' cfg key other fuel _ hv hsz hfit hin hadd

/-- Sequential statement. `blocked_contains_shared` answers `.Ok true` only
if all eight lane bits of the key are set in the words it read (and then it
does). -/
theorem blockedContainsSharedSeq_sound (storage : Array UInt64) (cfg : Blocked) (hash : UInt64)
    (fuel : Nat) (hv : BlockedValid cfg) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.blocks.toNat * 8 ≤ storage.size) (hfuel : 8 < fuel) :
    blockedContainsSharedSeq storage cfg hash fuel = some (.Ok true) ↔
      BlockHit storage (blkBase cfg hash) (blkField cfg hash) := by
  rw [blockedContainsSharedSeq_eq storage cfg hash fuel hsz hfuel]
  exact blocked_contains_true_iff storage cfg hash fuel hv hsz hfit

end Oak.Stdlib.ProbabilisticFilters
