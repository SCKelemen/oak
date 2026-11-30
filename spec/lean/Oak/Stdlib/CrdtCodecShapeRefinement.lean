import Oak.Stdlib.CrdtCodecLwwSetRefinement

/-!
# Oak.Stdlib.CrdtCodecShapeRefinement — the shape of a bounded counter

The extracted `bcounter_shape` of `stdlib/crdt.oak`, which the codec's
`words_shaped` uses for the bounded counter: an array of `words` words is a
bounded counter of `n` actors exactly when `words = n * n + n` (the
`n * n` transfer matrix and the `n` decrements).

* `shape_loop_spec`: the loop returns the least `n` with
  `words ≤ n * (n + 1)`.
* `bcounter_shape_spec`: **`bcounter_shape` returns `Ok(n)` with
  `words = n * n + n` when the length has that form, and
  `Err(.ShapeMismatch)` when it has it for no `n`**, for every fuel from
  65538 on.
* `shaped_bcounter`: so `words_shaped` accepts a bounded-counter length
  exactly when it is `n * n + n` for some `n`.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.CodecRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement

theorem oblong_mono (a b : Nat) (h : a ≤ b) : a * (a + 1) ≤ b * (b + 1) :=
  Nat.mul_le_mul h (by omega)

/-- The product the loop compares, without wrapping. -/
theorem oblong_toNat (n : UInt32) (hn : n.toNat ≤ 65536) :
    (n.toUInt64 * (n.toUInt64 + 1)).toNat = n.toNat * (n.toNat + 1) := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hb : n.toNat * (n.toNat + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (oblong_mono _ _ hn) (by decide)
  rw [UInt64.toNat_mul, UInt64.toNat_add, UInt32.toNat_toUInt64, h1,
    Nat.mod_eq_of_lt (show n.toNat + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hb]

/-- **The loop of `bcounter_shape`**: from an `n` below which every
`m * (m + 1)` is short of `words`, it returns the least `r` with
`words ≤ r * (r + 1)`. -/
theorem shape_loop_spec (words : UInt32) (fuel : Nat) : ∀ (n : UInt32), n.toNat ≤ 65536 →
    65537 - n.toNat < fuel → (∀ m, m < n.toNat → m * (m + 1) < words.toNat) →
    ∃ r, bcounter_shape.loop1 words n fuel = some r ∧ r.toNat ≤ 65536 ∧
      words.toNat ≤ r.toNat * (r.toNat + 1) ∧ ∀ m, m < r.toNat → m * (m + 1) < words.toNat := by
  induction fuel with
  | zero => intro _ _ hf _; omega
  | succ fuel ih =>
    intro n hn hf hbelow
    unfold bcounter_shape.loop1
    by_cases hc : n.toUInt64 * (n.toUInt64 + 1) < words.toUInt64
    · simp only [hc, decide_true, ↓reduceIte]
      have hc' : n.toNat * (n.toNat + 1) < words.toNat := by
        rw [UInt64.lt_iff_toNat_lt, oblong_toNat n hn, UInt32.toNat_toUInt64] at hc
        exact hc
      have hlt : n.toNat < 65536 := by
        apply Nat.lt_of_le_of_ne hn
        intro heq
        rw [heq] at hc'
        have := words.toNat_lt
        omega
      have hn1 := toNat_succ n (by omega)
      refine ih (n + 1) (by omega) (by omega) (fun m hm => ?_)
      by_cases hmn : m < n.toNat
      · exact hbelow m hmn
      · have : m = n.toNat := by omega
        rw [this]; exact hc'
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨n, rfl, hn, ?_, hbelow⟩
      rw [UInt64.lt_iff_toNat_lt, oblong_toNat n hn, UInt32.toNat_toUInt64] at hc
      omega

/-- **`bcounter_shape` accepts exactly the lengths `n * n + n`.** For every
fuel from 65538 on the call returns: `Ok(n)` with `words = n * n + n`, or
`Err(.ShapeMismatch)` when `words` is `a * a + a` for no `a`. -/
theorem bcounter_shape_spec (words : UInt32) (fuel : Nat) (hf : 65538 ≤ fuel) :
    (∃ n, bcounter_shape words fuel = some (.Ok n) ∧ words.toNat = n.toNat * n.toNat + n.toNat) ∨
    (bcounter_shape words fuel = some (.Err .ShapeMismatch) ∧ ∀ a : Nat, words.toNat ≠ a * a + a) := by
  have h00 : (0 : UInt32).toNat = 0 := rfl
  obtain ⟨r, hr, hle, hge, hbelow⟩ := shape_loop_spec words fuel 0 (by decide) (by rw [h00]; omega)
    (fun m hm => by rw [h00] at hm; omega)
  unfold bcounter_shape
  simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases heq : r.toNat * (r.toNat + 1) = words.toNat
  · left
    have hb : (r.toUInt64 * (r.toUInt64 + 1) == words.toUInt64) = true := by
      rw [beq_iff_eq]
      apply UInt64.toNat.inj
      rw [oblong_toNat r hle, UInt32.toNat_toUInt64]; exact heq
    simp only [hb, ↓reduceIte]
    exact ⟨r, rfl, by rw [← heq, Nat.mul_add, Nat.mul_one]⟩
  · right
    have hb : (r.toUInt64 * (r.toUInt64 + 1) == words.toUInt64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply heq
      have := congrArg UInt64.toNat h
      rw [oblong_toNat r hle, UInt32.toNat_toUInt64] at this
      exact this
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by trivial, fun a ha => ?_⟩
    have ha' : words.toNat = a * (a + 1) := by rw [ha, Nat.mul_add, Nat.mul_one]
    by_cases har : a < r.toNat
    · have := hbelow a har
      omega
    · have := oblong_mono r.toNat a (by omega)
      omega

/-- **`words_shaped` accepts a bounded-counter length exactly when it is
`n * n + n`.** -/
theorem shaped_bcounter (n : UInt32) (fuel : Nat) (hf : 65538 ≤ fuel) :
    words_shaped ENC_BCOUNTER n fuel = some true ↔ ∃ a : Nat, n.toNat = a * a + a := by
  have h1 : (ENC_BCOUNTER == ENC_PNCOUNTER) = false := by decide
  have h2 : (ENC_BCOUNTER == ENC_BCOUNTER) = true := by decide
  unfold words_shaped
  rcases bcounter_shape_spec n fuel hf with ⟨a, hs, ha⟩ | ⟨hs, hno⟩
  · simp only [h1, h2, hs, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, true_iff]
    exact ⟨a.toNat, ha⟩
  · simp only [h1, h2, hs, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.some.injEq, false_iff]
    rintro ⟨a, ha⟩
    exact hno a ha

end Oak.Stdlib.Crdt.CodecRefinement
