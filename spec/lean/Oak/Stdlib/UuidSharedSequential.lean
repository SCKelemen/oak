import Std.Tactic.BVDecide
import Oak.Stdlib.UuidSharedLaws
import Oak.Stdlib.UuidBytesLaws

/-!
# Oak.Stdlib.UuidSharedSequential — `uuidshared_v7` read by one thread

`uuidshared_v7` (`stdlib/uuidshared.oak`) is a compare-exchange loop over an
atomic cell. The Lean extraction fails closed on atomics
(`docs/spec/89-atomic.md` section 8), so the entry point is not in
`UuidSharedExtracted.lean` and NOTHING HERE IS A THEOREM ABOUT THE
EXTRACTION OF `uuidshared_v7`.

`v7Seq` is a hand model: the body of `uuidshared_v7` transcribed line for
line, with the atomic cell replaced by one `UInt64` that only this call
touches (`atomic_load_relaxed` reads it; `casSeq` is a compare-exchange with
nobody else writing). Its three pure callees are the extracted functions
themselves (`uuidshared_exhausted`, `uuidshared_next`, `uuidshared_value`),
so the word arithmetic and the bytes are those of the extraction; what is
taken on trust is the transcription of the loop around them.

Proved, for every word in the cell, every clock reading and every random
word (the sequential step of RFC 9562 section 6.2, fixed bit-length
dedicated counter):
https://datatracker.ietf.org/doc/html/rfc9562#section-6.2

* `v7Seq_outcome`: what a call returns in each of the four cases, exactly:
  DestinationTooSmall, TimestampOutOfRange, CounterOverflow when and only
  when the cell is `2^64 - 1` (timestamp `2^48 - 1`, counter `65535`),
  otherwise the cell becomes `next word now` and the value is that word's
  UUID. A refusal leaves the cell and the destination unchanged.
* `v7Seq_increasing`: two successive successful calls, at any two clock
  readings (forward, equal or backward): the second value is strictly
  greater under `uuid_compare`.
* `seqRun_increasing`: any number of successful calls later the value is
  still strictly greater, for every sequence of clock readings.
* `seqRun_overflow`: a run stops only at a clock reading above `2^48 - 1`
  or at the cell `2^64 - 1`.

NOT proved here, and not provable from a one-thread model: distinctness and
monotonicity of the values returned by concurrent calls, and
linearizability. Those are model-checked in TLA+ (`spec/tla/uuid`, two and
three threads, a scaled-down word) and stress-tested with threads
(`compiler/e2e_stdlib_uuidshared_test.go`); neither is a proof.
-/

namespace Oak.Stdlib.UuidShared

set_option maxRecDepth 65536

open Oak.Stdlib.Uuid (words)

/-- A compare-exchange on a cell nobody else writes: the prior value, and
the cell afterwards. -/
def casSeq (cell expected desired : UInt64) : UInt64 × UInt64 :=
  (cell, if cell == expected then desired else cell)

/-- The loop of `uuidshared_v7`, line for line:

```
while !done {
  uuidshared_exhausted(seen, unix_millis) ? { full = true  done = true } | {
    prior: u64 = atomic_compare_exchange_relaxed_relaxed(cells[index], seen, uuidshared_next(seen, unix_millis))
    done = prior == seen
    seen = prior
  }
}
```
-/
def v7Seq.loop1 (unix_millis : UInt64) (cell seen : UInt64) (done full : Bool) : Nat → Option (UInt64 × UInt64 × Bool × Bool)
  | 0 => none
  | fuel + 1 => do
    if !done then do
      let r1 ← uuidshared_exhausted seen unix_millis fuel
      if r1 then
        v7Seq.loop1 unix_millis cell seen true true fuel
      else do
        let r2 ← uuidshared_next seen unix_millis fuel
        let (prior, cell) := casSeq cell seen r2
        v7Seq.loop1 unix_millis cell prior (prior == seen) full fuel
    else pure (cell, seen, done, full)

/-- `uuidshared_v7` with the cell `cells[index]` as a value: a hand model,
not an extraction. Returns the result, the cell and the destination. -/
def v7Seq (cell unix_millis rand : UInt64) (dst : Array UInt8) (fuel : Nat) :
    Option (Result_u32_UuidError × UInt64 × Array UInt8) := do
  if decide ((dst.size.toUInt32) < UUID_SIZE) then
    pure (Result_u32_UuidError.Err UuidError.DestinationTooSmall, cell, dst)
  else if decide (unix_millis > UUID_V7_MILLIS_MAX) then
    pure (Result_u32_UuidError.Err UuidError.TimestampOutOfRange, cell, dst)
  else do
    let seen : UInt64 := cell
    let (cell, seen, _, full) ← v7Seq.loop1 unix_millis cell seen false false fuel
    if full then
      pure (Result_u32_UuidError.Err UuidError.CounterOverflow, cell, dst)
    else do
      let r3 ← uuidshared_next seen unix_millis fuel
      let (r4, dst) ← uuidshared_value r3 rand dst fuel
      pure (r4, cell, dst)

/-- The UUID of a word, as `value_eq` computes it. -/
def valueOf (word rand : UInt64) : Array UInt8 := words (high word) (low word rand)

/-- Alone on the cell the loop turns once: the compare-exchange succeeds. -/
theorem loop_admitted (now cell : UInt64) (f : Nat) (hx : exhausted cell now = false) :
    v7Seq.loop1 now cell cell false false (f + 2) = some (next cell now, cell, true, false) := by
  simp [v7Seq.loop1, exhausted_eq, next_eq, hx, casSeq]

/-- At the end of the format the loop leaves the cell alone. -/
theorem loop_full (now cell : UInt64) (f : Nat) (hx : exhausted cell now = true) :
    v7Seq.loop1 now cell cell false false (f + 2) = some (cell, cell, true, true) := by
  simp [v7Seq.loop1, exhausted_eq, hx]

theorem size_lt16 (n : Nat) (h : n < 16) : UInt32.ofNat n < 16 := by
  have key : ∀ k : Fin 16, UInt32.ofNat k.val < 16 := by decide
  exact key ⟨n, h⟩

/-- A destination shorter than sixteen bytes: refused, nothing changes. -/
theorem v7Seq_short (cell now rand : UInt64) (dst : Array UInt8) (fuel : Nat) (hd : dst.size < 16) :
    v7Seq cell now rand dst fuel = some (.Err .DestinationTooSmall, cell, dst) := by
  unfold v7Seq
  simp [UUID_SIZE, size_lt16 _ hd]

/-- A clock reading that does not fit in 48 bits: refused, nothing changes. -/
theorem v7Seq_range (cell now rand : UInt64) (dst : Array UInt8) (fuel : Nat) (hd : dst.size = 16)
    (hm : 281474976710655 < now) :
    v7Seq cell now rand dst fuel = some (.Err .TimestampOutOfRange, cell, dst) := by
  unfold v7Seq
  simp [hd, hm, UUID_SIZE, UUID_V7_MILLIS_MAX]

/-- The end of the format: the cell is `2^64 - 1`. Refused, nothing changes. -/
theorem v7Seq_end (cell now rand : UInt64) (dst : Array UInt8) (f : Nat) (hd : dst.size = 16)
    (hm : now ≤ 281474976710655) (hx : cell = 18446744073709551615) :
    v7Seq cell now rand dst (f + 9) = some (.Err .CounterOverflow, cell, dst) := by
  have hrange : ¬ (281474976710655 < now) := UInt64.not_lt.mpr hm
  have hex := (exhausted_iff cell now hm).mpr hx
  unfold v7Seq
  simp [hd, hrange, UUID_SIZE, UUID_V7_MILLIS_MAX, loop_full now cell (f + 7) hex]

/-- Every other call succeeds: the cell becomes the successor word and the
value is that word's UUID. -/
theorem v7Seq_ok (cell now rand : UInt64) (dst : Array UInt8) (f : Nat) (hd : dst.size = 16)
    (hm : now ≤ 281474976710655) (hx : cell ≠ 18446744073709551615) :
    v7Seq cell now rand dst (f + 9) = some (.Ok 16, next cell now, valueOf (next cell now) rand) := by
  have hrange : ¬ (281474976710655 < now) := UInt64.not_lt.mpr hm
  have hex : exhausted cell now = false := by
    cases h : exhausted cell now with
    | false => rfl
    | true => exact absurd ((exhausted_iff cell now hm).mp h) hx
  unfold v7Seq
  simp [hd, hrange, UUID_SIZE, UUID_V7_MILLIS_MAX, loop_admitted now cell (f + 7) hex, next_eq, value_eq _ _ _ f hd,
    valueOf]

/-- The outcomes of a call on a sixteen-byte destination, exactly: which
one, and what it leaves. CounterOverflow is returned when and only when the
cell is `2^64 - 1`, whatever the clock reading. -/
theorem v7Seq_outcome (cell now rand : UInt64) (dst : Array UInt8) (f : Nat) (hd : dst.size = 16) :
    v7Seq cell now rand dst (f + 9) =
      some (if 281474976710655 < now then (.Err .TimestampOutOfRange, cell, dst)
        else if cell = 18446744073709551615 then (.Err .CounterOverflow, cell, dst)
        else (.Ok 16, next cell now, valueOf (next cell now) rand)) := by
  by_cases hm : 281474976710655 < now
  · rw [if_pos hm]; exact v7Seq_range cell now rand dst _ hd hm
  · rw [if_neg hm]
    by_cases hx : cell = 18446744073709551615
    · rw [if_pos hx]; exact v7Seq_end cell now rand dst f hd (UInt64.not_lt.mp hm) hx
    · rw [if_neg hx]; exact v7Seq_ok cell now rand dst f hd (UInt64.not_lt.mp hm) hx

/-- A call succeeds exactly when the clock reading fits and the cell is not
at the end of the format; then the cell is the successor word and the value
its UUID. -/
theorem v7Seq_ok_iff (cell now rand : UInt64) (dst : Array UInt8) (f : Nat) (hd : dst.size = 16) (n : UInt32)
    (cell' : UInt64) (out : Array UInt8) :
    v7Seq cell now rand dst (f + 9) = some (.Ok n, cell', out) ↔
      (now ≤ 281474976710655 ∧ cell ≠ 18446744073709551615 ∧ n = 16 ∧ cell' = next cell now ∧
        out = valueOf (next cell now) rand) := by
  rw [v7Seq_outcome cell now rand dst f hd]
  by_cases hm : 281474976710655 < now
  · rw [if_pos hm]
    constructor
    · intro h; simp at h
    · rintro ⟨h, _⟩; exact absurd hm (UInt64.not_lt.mpr h)
  · rw [if_neg hm]
    by_cases hx : cell = 18446744073709551615
    · rw [if_pos hx]
      constructor
      · intro h; simp at h
      · rintro ⟨_, h, _⟩; exact absurd hx h
    · rw [if_neg hx]
      constructor
      · intro h
        simp only [Option.some.injEq, Prod.mk.injEq, Result_u32_UuidError.Ok.injEq] at h
        exact ⟨UInt64.not_lt.mp hm, hx, h.1.symm, h.2.1.symm, h.2.2.symm⟩
      · rintro ⟨_, _, rfl, rfl, rfl⟩; rfl

/-- The successor word is strictly greater, stated for the cell. -/
theorem next_gt_cell (cell now : UInt64) (hm : now ≤ 281474976710655) (hx : cell ≠ 18446744073709551615) :
    cell < next cell now := by
  apply next_gt
  cases h : exhausted cell now with
  | false => rfl
  | true => exact absurd ((exhausted_iff cell now hm).mp h) hx

/-- Two successive successful calls of one thread on one cell: the second
value is strictly greater under `uuid_compare`, for every starting word,
every pair of clock readings (forward, equal or backward) and every pair of
random words. This is the sequential step only: the order of values across
threads is model-checked in TLA+ (`spec/tla/uuid`), not proved. -/
theorem v7Seq_increasing (cell now1 now2 r1 r2 : UInt64) (dst1 dst2 : Array UInt8) (f : Nat)
    (hd1 : dst1.size = 16) (hd2 : dst2.size = 16) (n1 n2 : UInt32) (cell1 cell2 : UInt64) (out1 out2 : Array UInt8)
    (h1 : v7Seq cell now1 r1 dst1 (f + 17) = some (.Ok n1, cell1, out1))
    (h2 : v7Seq cell1 now2 r2 dst2 (f + 17) = some (.Ok n2, cell2, out2)) :
    Oak.Stdlib.Uuid.uuid_compare out1 out2 (f + 17) = some (-1) := by
  obtain ⟨_, _, _, hc1, ho1⟩ := (v7Seq_ok_iff cell now1 r1 dst1 (f + 8) hd1 n1 cell1 out1).mp h1
  obtain ⟨hm2, hx2, _, _, ho2⟩ := (v7Seq_ok_iff cell1 now2 r2 dst2 (f + 8) hd2 n2 cell2 out2).mp h2
  subst ho1 ho2
  rw [← hc1]
  exact value_compare cell1 (next cell1 now2) r1 r2 f (next_gt_cell cell1 now2 hm2 hx2)

/-! ## Any number of calls -/

/-- The cell after a run of successful calls at the given clock readings;
`none` once a call is refused. -/
def seqRun (cell : UInt64) : List UInt64 → Option UInt64
  | [] => some cell
  | now :: rest =>
    if now ≤ 281474976710655 ∧ cell ≠ 18446744073709551615 then seqRun (next cell now) rest else none

/-- One step of `seqRun` is one call of `v7Seq`. -/
theorem seqRun_step (cell now rand : UInt64) (dst : Array UInt8) (f : Nat) (hd : dst.size = 16) (rest : List UInt64)
    (cell' : UInt64) (h : seqRun cell (now :: rest) = some cell') :
    v7Seq cell now rand dst (f + 9) = some (.Ok 16, next cell now, valueOf (next cell now) rand) ∧
      seqRun (next cell now) rest = some cell' := by
  simp only [seqRun] at h
  split at h
  · rename_i hok
    exact ⟨v7Seq_ok cell now rand dst f hd hok.1 hok.2, h⟩
  · exact absurd h (by simp)

theorem u64_lt_trans (a b c : UInt64) (h1 : a < b) (h2 : b < c) : a < c := by
  bv_decide (config := { timeout := 120 })

/-- The cell only moves forward, whatever the clock readings were. -/
theorem seqRun_lt (steps : List UInt64) : ∀ (cell cell' : UInt64), steps ≠ [] → seqRun cell steps = some cell' →
    cell < cell' := by
  induction steps with
  | nil => intro cell cell' h; exact absurd rfl h
  | cons now rest ih =>
    intro cell cell' _ h
    simp only [seqRun] at h
    split at h
    · rename_i hok
      have hstep := next_gt_cell cell now hok.1 hok.2
      cases rest with
      | nil =>
        simp only [seqRun, Option.some.injEq] at h
        subst h
        exact hstep
      | cons next more =>
        exact u64_lt_trans _ _ _ hstep (ih (UuidShared.next cell now) cell' (by simp) h)
    · exact absurd h (by simp)

/-- Any number of successful calls later the value is still strictly
greater under `uuid_compare`: every value one thread draws from a cell is
greater than every value it drew before, for every sequence of clock
readings. -/
theorem seqRun_increasing (cell cell' : UInt64) (steps : List UInt64) (r1 r2 : UInt64) (f : Nat) (hne : steps ≠ [])
    (h : seqRun cell steps = some cell') :
    Oak.Stdlib.Uuid.uuid_compare (valueOf cell r1) (valueOf cell' r2) (f + 17) = some (-1) :=
  value_compare cell cell' r1 r2 f (seqRun_lt steps cell cell' hne h)

/-- When a run stops: at the first clock reading above `2^48 - 1`, or at
the first call that finds the cell at `2^64 - 1`. -/
theorem seqRun_overflow (cell now : UInt64) (rest : List UInt64) :
    seqRun cell (now :: rest) = none ↔
      (281474976710655 < now ∨ cell = 18446744073709551615 ∨ seqRun (next cell now) rest = none) := by
  simp only [seqRun]
  by_cases hm : 281474976710655 < now
  · simp [hm, UInt64.not_le.mpr hm]
  · by_cases hx : cell = 18446744073709551615
    · simp [hx]
    · simp [hm, hx, UInt64.not_lt.mp hm]

theorem stale_bound (w now : UInt64) (h : now ≤ w >>> (16 : UInt64)) : now ≤ 281474976710655 := by
  bv_decide (config := { timeout := 120 })

theorem stale_keeps (w now : UInt64) (hx : w ≠ 18446744073709551615) (h : now ≤ w >>> (16 : UInt64)) :
    now ≤ (w + 1) >>> (16 : UInt64) := by
  bv_decide (config := { timeout := 120 })

theorem succ_toNat (w : UInt64) (hx : w ≠ 18446744073709551615) : (w + 1).toNat = w.toNat + 1 := by
  have hlt : w.toNat < 18446744073709551615 := by
    have h1 := UInt64.toNat_lt w
    have h2 : w.toNat ≠ 18446744073709551615 := fun h => hx (UInt64.toNat_inj.mp (by rw [h]; rfl))
    omega
  rw [UInt64.toNat_add]
  simp
  omega

/-- The overflow of a stalled or backward clock, exactly. While no reading
passes the cell's timestamp every call adds one to the word, so from the
word `w` there are exactly `2^64 - 1 - w` values left: a run of that many
calls or fewer succeeds and leaves `w` plus the number of calls, and a
longer one is refused at the call that finds `2^64 - 1`. In particular the
65,536 counter values of a millisecond carry into the timestamp instead of
failing, and the format ends only after the last counter value of the last
millisecond. -/
theorem seqRun_stale (steps : List UInt64) : ∀ (w : UInt64), (∀ now ∈ steps, now ≤ w >>> (16 : UInt64)) →
    seqRun w steps =
      if w.toNat + steps.length < 18446744073709551616 then some (UInt64.ofNat (w.toNat + steps.length)) else none := by
  induction steps with
  | nil =>
    intro w _
    have := UInt64.toNat_lt w
    simp [seqRun]
    omega
  | cons now rest ih =>
    intro w h
    have hnow := h now (by simp)
    by_cases hx : w = 18446744073709551615
    · have hw : w.toNat = 18446744073709551615 := by rw [hx]; rfl
      rw [if_neg (by rw [hw, List.length_cons]; omega)]
      simp [seqRun, hx]
    · have hm := stale_bound w now hnow
      have hrest : ∀ t ∈ rest, t ≤ (w + 1) >>> (16 : UInt64) :=
        fun t ht => stale_keeps w t hx (h t (by simp [ht]))
      have hstep : seqRun w (now :: rest) = seqRun (w + 1) rest := by
        simp only [seqRun]
        rw [if_pos ⟨hm, hx⟩, next_stale w now hm hnow]
      rw [hstep, ih (w + 1) hrest, succ_toNat w hx]
      simp only [List.length_cons]
      rw [show w.toNat + 1 + rest.length = w.toNat + (rest.length + 1) by omega]

end Oak.Stdlib.UuidShared
