namespace Batch.Equivalence

-- Intermediate transitions can change node, cache and frame data. The scheduler
-- words, poll count and latch belong to the outer scheduler.
private def fuelAfter (s f k : UInt32) := if s = 0 then f else f - k
private def ticksAfter (e : Bool) (t k : UInt32) := if e then t + k else t

local macro "word_omega" : tactic => `(tactic|
  (simp_all [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj,
    UInt32.toNat_sub, UInt32.toNat_add] <;> omega))

private theorem bounds (s f t w : UInt32) (e : Bool) (d : Nat)
    (hw : apply_batch_extra s f e t d = some w) :
    w ≤ 4095 ∧ (s ≠ 0 → w ≤ f) ∧ (e = true → w > 0 → t + w ≤ 4095 ∧ t ≤ t + w) := by
  cases e <;> by_cases hs : s = 0 <;>
    simp [apply_batch_extra, hs] at hw <;>
    (repeat' split at hw) <;> simp_all
  all_goals word_omega

private theorem one (s f p t polls k : UInt32) (e bit : Bool) (d : Nat)
    (hf : s ≠ 0 → k < f) (ht : e = true → t + k < 4095) :
    work_tick s (fuelAfter s f k) p e false (ticksAfter e t k) bit polls d =
      some (true, fuelAfter s f (k+1), p, false, ticksAfter e t (k+1), polls) := by
  have enough (hs : s ≠ 0) : 0 < f-k := by
    have lt := UInt32.lt_iff_toNat_lt.mp (hf hs)
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
    change 0 < f.toNat - k.toNat
    omega
  have beforeRead (he : e = true) : ¬4096 ≤ t + (k+1) := by
    have := ht he
    word_omega
  have sub : f-k-1 = f-(k+1) := by
    simp [UInt32.sub_eq_add_neg, UInt32.neg_add, UInt32.add_assoc]
  by_cases hs : s = 0 <;> cases e
  all_goals simp_all [work_tick, work_tick_polled, charge_quantum, cancel_tick,
    fuelAfter, ticksAfter, UInt32.add_assoc]
  all_goals rw [if_neg (UInt32.not_le.mpr beforeRead)] <;> rfl

-- A successful first tick establishes the clear latch required by replay_prefix.
theorem successful_tick (s f p t polls a b c z : UInt32) (e latch bit out : Bool) (d : Nat)
    (step : work_tick s f p e latch t bit polls d = some (true, a, b, out, c, z)) :
    out = false := by
  cases e <;> cases latch <;> cases bit <;> by_cases hs : s = 0 <;> by_cases hf : 0 < f <;>
    by_cases hr : 4096 ≤ t+1 <;>
    simp [work_tick, work_tick_polled, charge_quantum, cancel_tick, cancel_poll, hs, hf, hr] at step <;>
    simp_all

-- Replay the original scheduler once per extra transition. The external bit may
-- vary arbitrarily between steps. A failed tick makes the replay fail.
private def replay (s : UInt32) (e : Bool) (signalAt : Nat → Bool) (d : Nat)
    (f p t polls : UInt32) : Nat → Option (UInt32 × UInt32 × Bool × UInt32 × UInt32)
  | 0 => some (f, p, false, t, polls)
  | n+1 => do
    let (a, b, latch, c, z) ← replay s e signalAt d f p t polls n
    let (ok, a, b, latch, c, z) ← work_tick s a b e latch c (signalAt n) z d
    if ok then some (a, b, latch, c, z) else none

private theorem replay_prefix (s f p t polls w : UInt32) (e : Bool)
    (signalAt : Nat → Bool) (d : Nat) (hw : apply_batch_extra s f e t d = some w)
    (n : Nat) (hn : n ≤ w.toNat) :
    replay s e signalAt d f p t polls n =
      some (fuelAfter s f n.toUInt32, p, false, ticksAfter e t n.toUInt32, polls) := by
  obtain ⟨cap, fuel, ticks⟩ := bounds s f t w e d hw
  induction n with
  | zero => simp [replay, fuelAfter, ticksAfter]
  | succ n ih =>
    have small : n < UInt32.size := Nat.lt_of_lt_of_le (by omega : n < w.toNat) (Nat.le_of_lt w.toNat_lt)
    have under : n.toUInt32 < w := by
      change n % UInt32.size < w.toNat
      rw [Nat.mod_eq_of_lt small]
      omega
    have hf : s ≠ 0 → n.toUInt32 < f := by
      intro hs
      have := fuel hs
      word_omega
    have ht : e = true → t + n.toUInt32 < 4095 := by
      intro he
      have pos : w > 0 := by word_omega
      have ⟨_, _⟩ := ticks he pos
      word_omega
    simp [replay, ih (by omega), one _ _ _ _ _ _ _ _ _ hf ht, Nat.toUInt32]

/-- Every used prefix of the production window charges exactly its scalar ticks.
    It cannot pause, read the bitmap, or set the cancellation latch. -/
theorem batch_prefix (s f p t polls w : UInt32) (e : Bool) (signalAt : Nat → Bool)
    (d n : Nat) (hw : apply_batch_extra s f e t d = some w) (hn : n ≤ w.toNat) :
    (do let (_, a, c) ← apply_charge_extra n.toUInt32 s f e t d
        pure (a, p, false, c, polls)) = replay s e signalAt d f p t polls n := by
  rw [replay_prefix s f p t polls w e signalAt d hw n hn]
  cases e <;> by_cases hs : s = 0 <;> by_cases hk : n.toUInt32 = 0 <;>
    simp [apply_charge_extra, fuelAfter, ticksAfter, hs, hk]
  all_goals split <;> simp_all <;> word_omega

-- The loop starts with one paid transition and decrements its counter once
-- per nonempty frame. The first transition always runs.
theorem loop_accounting (extra : UInt32) (capped : extra ≤ 4095) (k : Nat)
    (within : k ≤ extra.toNat) :
    let start := extra + 1
    let left := start - (k+1).toUInt32
    start.toNat = extra.toNat + 1 ∧ left.toNat = extra.toNat-k ∧
      extra - left = k.toUInt32 := by
  dsimp only
  have capacity := UInt32.le_iff_toNat_le.mp capped
  change extra.toNat ≤ 4095 at capacity
  have ks : k < UInt32.size := by change k < 4294967296; omega
  have ks' : k+1 < UInt32.size := by change k+1 < 4294967296; omega
  simp [UInt32.toNat_add, UInt32.toNat_sub, ← UInt32.toNat_inj, Nat.toUInt32,
    Nat.mod_eq_of_lt ks, Nat.mod_eq_of_lt ks'] <;> omega

end Batch.Equivalence
#print axioms Batch.Equivalence.successful_tick
#print axioms Batch.Equivalence.batch_prefix
#print axioms Batch.Equivalence.loop_accounting
