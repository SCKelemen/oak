import Oak.Stdlib.ProbabilisticFiltersLaws

/-!
# Oak.Stdlib.ProbabilisticFiltersConcurrentLaws — the shared Bloom insert's probes

`bloom_add_shared` and its three siblings
(`stdlib/probabilistic/filters_concurrent.oak`) read and write
`Atomic[u64]` cells, which the Lean extraction fails closed on, so they are
not in `ProbabilisticFiltersExtracted.lean` and nothing here is a theorem
about their extraction. What is proved, over the extraction: the two probe
functions the shared insert and query call, `shared_word` and `shared_bit`,
are the word index and the bit mask of `bloom_add`'s specification
(`wordIdx`, `bitMask` of `ProbabilisticFiltersLaws`), and the word index is
in bounds for every configuration with words.

Read sequentially, the body of `bloom_add_shared` is then `orProbe`
(`storage[shared_word g] |= shared_bit g`) over the same probe sequence as
`bloom_add`, whose result `bloom_add_eq` gives as the fold of `orProbe`:
`sharedFold_is_bloom_add` restates that theorem in terms of the shared
probe functions.

What is not proved: that the Oak body of `bloom_add_shared` is that fold
(it is by reading the source, and by the compiled and interpreted test
that compares the two filters word for word); anything about the blocked
form; and anything about concurrency. The no-false-negative property
between threads is model-checked (`spec/tla/filters/ConcurrentBloom.tla`)
and stress-tested, not proved.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-- `shared_word` is the word index of `bloom_add`'s specification. -/
theorem shared_word_eq (cfg : Bloom) (g : UInt64) (fuel : Nat) :
    ∃ w, shared_word cfg g fuel = some w ∧ w.toNat = wordIdx cfg.words g :=
  ⟨red ((g >>> (32 : UInt64)).toUInt32) cfg.words, rfl, rfl⟩

/-- The word index is in bounds for every configuration with words. -/
theorem shared_word_lt (cfg : Bloom) (g : UInt64) (fuel : Nat) (h : cfg.words ≠ 0) :
    ∃ w, shared_word cfg g fuel = some w ∧ w.toNat < cfg.words.toNat :=
  ⟨red ((g >>> (32 : UInt64)).toUInt32) cfg.words, rfl, wordIdx_lt cfg.words g h⟩

/-- `shared_bit` is the bit mask of `bloom_add`'s specification. -/
theorem shared_bit_eq (g : UInt64) (fuel : Nat) : shared_bit g fuel = some (bitMask g) := rfl

/-- One iteration of `bloom_add_shared` read sequentially, written with
the extracted probe functions (a hand model of the loop body). -/
def sharedStep (cfg : Bloom) (s : Array UInt64) (g : UInt64) : Array UInt64 :=
  match shared_word cfg g 0, shared_bit g 0 with
  | some w, some b => s.setIfInBounds w.toNat (s.getD w.toNat 0 ||| b)
  | _, _ => s

/-- The hand-model step is `bloom_add`'s step. -/
theorem sharedStep_eq_orProbe (cfg : Bloom) (s : Array UInt64) (g : UInt64) :
    sharedStep cfg s g = orProbe cfg.words s g := rfl

/-- Sequentially, the shared steps over the probe sequence leave the
storage `bloom_add` returns. -/
theorem sharedFold_is_bloom_add (storage : Array UInt64) (cfg : Bloom) (hash : UInt64) (fuel : Nat)
    (hv : ProbeValid cfg.words cfg.probes) (hsz : storage.size < 2 ^ 32)
    (hfit : cfg.words.toNat ≤ storage.size) (hfuel : cfg.probes.toNat < fuel) :
    bloom_add storage cfg hash fuel =
      some (.Ok true, (probeSeq cfg.probes cfg.seed hash).foldl (sharedStep cfg) storage) := by
  have hstep : sharedStep cfg = orProbe cfg.words := by
    funext s g
    exact sharedStep_eq_orProbe cfg s g
  rw [hstep]
  exact bloom_add_eq storage cfg hash fuel hv hsz hfit hfuel

end Oak.Stdlib.ProbabilisticFilters
