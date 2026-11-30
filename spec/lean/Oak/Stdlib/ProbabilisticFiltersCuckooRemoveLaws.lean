import Oak.Stdlib.ProbabilisticFiltersCuckooLaws

/-!
# Oak.Stdlib.ProbabilisticFiltersCuckooRemoveLaws — the outcome of `cuckoo_remove`

Continues `ProbabilisticFiltersCuckooLaws.lean` over the same extraction
(`ProbabilisticFiltersExtracted.lean`, from
`stdlib/probabilistic/filters_cuckoo.oak`), subject to the
extractor/compiler correspondence of `docs/spec/95-extraction.md`. Every
theorem is universally quantified and about the extracted `cuckoo_remove`.

`CuckooHolds storage cfg fp home` is the membership predicate of the laws
file: what `cuckoo_contains` decides (`cuckoo_contains_true_iff`).

* `cuckoo_remove_outcome`: for a valid configuration and long enough
  storage, whenever `cuckoo_remove` returns, it answers `.Ok true` if the
  key's fingerprint is held and `.Err .NotPresent` with the storage
  unchanged if it is not.
* `cuckoo_remove_stored` (removal of a stored key succeeds): if
  `cuckoo_contains` answers `.Ok true` for a key, a `cuckoo_remove` of that
  key that returns answers `.Ok true`. No hypothesis on the configuration
  or the storage length (a lookup that answers `.Ok true` implies both).
* `cuckoo_remove_ok_iff`: a returning `cuckoo_remove` answers `.Ok true`
  exactly when `cuckoo_contains` answers `.Ok true`.
* `cuckoo_remove_absent`: on a key that is not held the call returns
  `.Err .NotPresent` and the storage unchanged, for every fuel.
* `cuckoo_remove_stored_empty_stash`: with an empty stash word the call on
  a stored key returns `.Ok true` for every fuel.

"Whenever it returns": when the stash is non-empty a successful removal
re-places the stash entry with `cuckoo_place`, whose kick loop is bounded
by fuel here; that it returns for adequate fuel is not proved (it is the
fuel adequacy left open in the laws file). The two unconditional statements
above are the cases with no kick loop.

Not proved here: that the removal removes exactly one entry, and the
relocation law as a multiset of (fingerprint, bucket pair) entries with
multiplicities.
-/

namespace Oak.Stdlib.ProbabilisticFilters

/-- `cuckoo_lane` finds a lane exactly when one holds `fp`. -/
theorem cuckooLane_lt_iff (w fp : UInt64) : cuckooLane w fp < 64 ↔ CuckooHasLane w fp := by
  obtain ⟨l, e, hv, -, h64⟩ := cuckoo_lane_spec w fp 0
  rw [cuckoo_lane_eq] at e
  cases e
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hno
    have := h64.mpr hno
    rw [this] at hlt
    exact absurd hlt (by decide)
  · intro hh
    rcases hv with h0 | h0 | h0 | h0 | h0
    · rw [h0]; decide
    · rw [h0]; decide
    · rw [h0]; decide
    · rw [h0]; decide
    · exact absurd hh (h64.mp h0)

private theorem ok_of_chain (x : Option (Array UInt64)) (r : Result_Bool_Error)
    (st : Array UInt64)
    (h : ((((x.bind fun s => some (Result_Bool_Error.Ok true, s)).bind
      fun p => some (p.fst, p.snd)).bind fun p => some (p.fst, p.snd)).bind
      fun p => some (p.fst, p.snd)) = some (r, st)) : r = .Ok true := by
  cases x with
  | none => simp at h
  | some a =>
    have h2 : Result_Bool_Error.Ok true = r ∧ a = st := by simpa using h
    exact h2.1.symm

/-- **The outcome of `cuckoo_remove`.** For a valid configuration and long
enough storage, a call that returns answers `.Ok true` if the key's
fingerprint is held (in one of its two buckets or in the stash) and
`.Err .NotPresent`, storage unchanged, if it is not. -/
theorem cuckoo_remove_outcome (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (hv : CuckooValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1)
    (r : Result_Bool_Error) (storage' : Array UInt64)
    (h : cuckoo_remove storage cfg hash fuel = some (r, storage')) :
    (CuckooHolds storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
        (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) → r = .Ok true) ∧
      (¬ CuckooHolds storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
          (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))) →
        r = .Err .NotPresent ∧ storage' = storage) := by
  unfold cuckoo_remove at h
  cuckoo_simp only [cuckoo_valid_eq, hv, cuckoo_words_eq, hs, cuckoo_mix64_eq,
    cuckoo_fingerprint_eq, cuckoo_home_eq, cuckoo_alt_eq, cuckoo_lane_eq,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, decide_true, decide_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  unfold CuckooHolds
  generalize cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)) = fpA at h ⊢
  generalize cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)) = homeA at h ⊢
  generalize storage.getD cfg.buckets.toNat 0 = stash at h ⊢
  by_cases h1 : cuckooLane (storage.getD homeA.toNat 0) fpA < 64
  · cuckoo_simp only [h1, decide_true, Bool.true_or, ↓reduceIte, Option.bind_some] at h
    have hr := ok_of_chain _ _ _ h
    exact ⟨fun _ => hr, fun hno => absurd (.inl ((cuckooLane_lt_iff _ _).mp h1)) hno⟩
  · by_cases h2 : cuckooLane (storage.getD (cuckooAlt cfg homeA fpA).toNat 0) fpA < 64
    · cuckoo_simp only [h1, h2, decide_true, decide_false, Bool.or_true, Bool.false_eq_true,
        ↓reduceIte, Option.bind_some] at h
      have hr := ok_of_chain _ _ _ h
      exact ⟨fun _ => hr,
        fun hno => absurd (.inr (.inl ((cuckooLane_lt_iff _ _).mp h2))) hno⟩
    · cuckoo_simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcnd : ((stash &&& 65535 == fpA) &&
          ((stash >>> 16).toUInt32 == homeA ||
            (stash >>> 16).toUInt32 == cuckooAlt cfg homeA fpA)) = true
      · cuckoo_simp only [hcnd, ↓reduceIte, Option.bind_some, Option.some.injEq,
          Prod.mk.injEq] at h
        rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hcnd
        exact ⟨fun _ => h.1.symm, fun hno => absurd (.inr (.inr hcnd)) hno⟩
      · cuckoo_simp only [hcnd, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq] at h
        refine ⟨fun hh => ?_, fun _ => ⟨h.1.symm, h.2.symm⟩⟩
        exfalso
        rcases hh with hh | hh | hh
        · exact h1 ((cuckooLane_lt_iff _ _).mpr hh)
        · exact h2 ((cuckooLane_lt_iff _ _).mpr hh)
        · exact hcnd (by
            rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
            exact hh)

/-- **Removal of a stored key succeeds.** If `cuckoo_contains` answers
`.Ok true` for a key, a `cuckoo_remove` of that key that returns answers
`.Ok true`. -/
theorem cuckoo_remove_stored (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel fuel0 : Nat) (r : Result_Bool_Error) (storage' : Array UInt64)
    (hc : cuckoo_contains storage cfg hash fuel0 = some (.Ok true))
    (h : cuckoo_remove storage cfg hash fuel = some (r, storage')) : r = .Ok true := by
  by_cases hv : CuckooValid cfg
  · by_cases hs : storage.size.toUInt32 < cfg.buckets + 1
    · rw [cuckoo_contains_short _ _ _ _ hv hs] at hc
      exact absurd hc (by simp)
    · exact (cuckoo_remove_outcome storage cfg hash fuel hv hs r storage' h).1
        ((cuckoo_contains_true_iff storage cfg hash fuel0 hv hs).mp hc)
  · rw [cuckoo_contains_invalid _ _ _ _ hv] at hc
    exact absurd hc (by simp)

/-- A returning `cuckoo_remove` answers `.Ok true` exactly when the key is
found by `cuckoo_contains`. -/
theorem cuckoo_remove_ok_iff (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel fuel0 : Nat) (hv : CuckooValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1)
    (r : Result_Bool_Error) (storage' : Array UInt64)
    (h : cuckoo_remove storage cfg hash fuel = some (r, storage')) :
    r = .Ok true ↔ cuckoo_contains storage cfg hash fuel0 = some (.Ok true) := by
  obtain ⟨hyes, hno⟩ := cuckoo_remove_outcome storage cfg hash fuel hv hs r storage' h
  rw [cuckoo_contains_true_iff storage cfg hash fuel0 hv hs]
  constructor
  · intro hr
    apply Classical.byContradiction
    intro hnot
    have := (hno hnot).1
    rw [hr] at this
    exact absurd this (by simp)
  · exact hyes

/-- **Removal of an absent key.** On a key that is not held, `cuckoo_remove`
returns `.Err .NotPresent` and the storage unchanged, for every fuel. -/
theorem cuckoo_remove_absent (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel : Nat) (hv : CuckooValid cfg) (hs : ¬ storage.size.toUInt32 < cfg.buckets + 1)
    (hno : ¬ CuckooHolds storage cfg (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))
      (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)))) :
    cuckoo_remove storage cfg hash fuel = some (.Err .NotPresent, storage) := by
  unfold CuckooHolds at hno
  have h1 : ¬ cuckooLane (storage.getD (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))).toNat 0)
      (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))) < 64 :=
    fun hl => hno (.inl ((cuckooLane_lt_iff _ _).mp hl))
  have h2 : ¬ cuckooLane (storage.getD (cuckooAlt cfg (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)))
      (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))).toNat 0)
      (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))) < 64 :=
    fun hl => hno (.inr (.inl ((cuckooLane_lt_iff _ _).mp hl)))
  have hcnd : ¬ ((storage.getD cfg.buckets.toNat 0 &&& 65535 ==
        cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))) &&
      ((storage.getD cfg.buckets.toNat 0 >>> 16).toUInt32 ==
          cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)) ||
        (storage.getD cfg.buckets.toNat 0 >>> 16).toUInt32 ==
          cuckooAlt cfg (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)))
            (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))))) = true := by
    intro hc
    rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hc
    exact hno (.inr (.inr hc))
  unfold cuckoo_remove
  cuckoo_simp only [cuckoo_valid_eq, hv, cuckoo_words_eq, hs, cuckoo_mix64_eq,
    cuckoo_fingerprint_eq, cuckoo_home_eq, cuckoo_alt_eq, cuckoo_lane_eq,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, decide_true, decide_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2, hcnd, Bool.or_self]

/-- **Removal of a stored key with an empty stash.** With a zero stash word
no re-placement happens: the call on a stored key returns `.Ok true` for
every fuel. -/
theorem cuckoo_remove_stored_empty_stash (storage : Array UInt64) (cfg : Cuckoo) (hash : UInt64)
    (fuel fuel0 : Nat) (hstash : storage.getD cfg.buckets.toNat 0 = 0)
    (hc : cuckoo_contains storage cfg hash fuel0 = some (.Ok true)) :
    ∃ storage', cuckoo_remove storage cfg hash fuel = some (.Ok true, storage') := by
  by_cases hv : CuckooValid cfg
  · by_cases hs : storage.size.toUInt32 < cfg.buckets + 1
    · rw [cuckoo_contains_short _ _ _ _ hv hs] at hc
      exact absurd hc (by simp)
    · have hne : (storage.getD cfg.buckets.toNat 0 != 0) = false := by rw [hstash]; rfl
      unfold cuckoo_remove
      cuckoo_simp only [cuckoo_valid_eq, hv, cuckoo_words_eq, hs, cuckoo_mix64_eq,
        cuckoo_fingerprint_eq, cuckoo_home_eq, cuckoo_alt_eq, cuckoo_lane_eq,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, decide_true, decide_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne]
      have hholds := (cuckoo_contains_true_iff storage cfg hash fuel0 hv hs).mp hc
      unfold CuckooHolds at hholds
      by_cases h1 : cuckooLane
          (storage.getD (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed))).toNat 0)
          (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))) < 64
      · cuckoo_simp only [h1, decide_true, Bool.true_or, ↓reduceIte, Option.bind_some]
        exact ⟨_, rfl⟩
      · by_cases h2 : cuckooLane
            (storage.getD (cuckooAlt cfg (cuckooHome cfg (cuckooMix (hash ^^^ cfg.seed)))
              (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed)))).toNat 0)
            (cuckooFingerprint (cuckooMix (hash ^^^ cfg.seed))) < 64
        · cuckoo_simp only [h1, h2, decide_true, decide_false, Bool.or_true,
            Bool.false_eq_true, ↓reduceIte, Option.bind_some]
          exact ⟨_, rfl⟩
        · exfalso
          rcases hholds with hh | hh | hh
          · exact h1 ((cuckooLane_lt_iff _ _).mpr hh)
          · exact h2 ((cuckooLane_lt_iff _ _).mpr hh)
          · obtain ⟨fp, e, h0, -⟩ := cuckoo_fingerprint_range (cuckooMix (hash ^^^ cfg.seed)) 0
            rw [cuckoo_fingerprint_eq] at e
            cases e
            rw [hstash] at hh
            exact h0 hh.1.symm
  · rw [cuckoo_contains_invalid _ _ _ _ hv] at hc
    exact absurd hc (by simp)

end Oak.Stdlib.ProbabilisticFilters
