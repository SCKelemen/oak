import Std.Tactic.BVDecide

/-!
# Oak.Stdlib.SyncWordLaws — the packed words of `sync`, as machine integers

NOT about an extraction. Every function of `stdlib/sync.oak` that touches a
lock word does so through an atomic operation, and the Lean extraction
fails closed on atomics (`docs/spec/89-atomic.md` section 8); the only
functions of the package without one are `waiter` (a record literal) and
`step_of` (a five-way case), so there is nothing of substance to extract.

What is here is a HAND TRANSCRIPTION of the word expressions those
functions compute inline — the desired value handed to a compare-exchange,
the addend of a fetch-add, the tests on the prior value — each named for
the Oak function it is copied from, and their field laws at the real
widths, with wraparound: the semaphore's `u64` (permits in bits 0..31,
registered waiters in bits 32..63), the reader-writer mutex's `u32` (writer
bit, two waiting bits, reader count from bit 3) and the wait group's `u32`
(waiter mark in bit 0, count from bit 1). `Oak/Sync.lean` states the same
packings over unbounded naturals; these laws add that the fixed-width
operations are those packings under exactly the bounds the code asserts.

Mutual exclusion, lost wakeups, conservation and progress are not here:
they are the hand model `Oak/Sync.lean` and the TLA+ models in
`spec/tla/sync`.
-/

namespace Oak.Stdlib.SyncWord

/-! ## Semaphore: `permits | waiters << 32` in a `u64` -/

/-- `cur & SEM_PERMITS`. -/
def permits (w : UInt64) : UInt64 := w &&& 4294967295

/-- `cur >> u64(32)`. -/
def waiters (w : UInt64) : UInt64 := w >>> 32

/-- The two fields are the whole word. -/
theorem sem_pack (w : UInt64) : (waiters w <<< 32) ||| permits w = w := by
  unfold waiters permits; bv_decide (config := { timeout := 120 })

/-- `sem_try_acquire`, `sem_acquire_step`: under the test
`(cur & SEM_PERMITS) >= n`, the desired word `cur - n` has `n` fewer
permits and the same waiters. `n` is a `u32` widened. -/
theorem sem_take (cur n : UInt64) (hn : n ≤ 4294967295) (h : n ≤ permits cur) :
    permits (cur - n) = permits cur - n ∧ waiters (cur - n) = waiters cur := by
  unfold permits waiters at *
  constructor <;> bv_decide (config := { timeout := 120 })

/-- `sem_acquire_step` for a registered waiter: `cur - want - SEM_WAITER`
takes the permits and removes one registration, provided one is counted. -/
theorem sem_take_registered (cur n : UInt64) (hn : n ≤ 4294967295) (h : n ≤ permits cur) (hw : waiters cur ≠ 0) :
    permits (cur - n - 4294967296) = permits cur - n ∧ waiters (cur - n - 4294967296) = waiters cur - 1 := by
  unfold permits waiters at *
  constructor <;> bv_decide (config := { timeout := 120 })

/-- `sem_release`: under its assertion `(prior & SEM_PERMITS) + n <=
SEM_PERMITS`, the fetch-add of `n` adds `n` permits and leaves the waiters. -/
theorem sem_give (prior n : UInt64) (hn : n ≤ 4294967295) (h : permits prior + n ≤ 4294967295) :
    permits (prior + n) = permits prior + n ∧ waiters (prior + n) = waiters prior := by
  unfold permits waiters at *
  constructor <;> bv_decide (config := { timeout := 120 })

/-- `sem_acquire_step`: under its assertion `(cur >> 32) != 4294967295`,
`cur + SEM_WAITER` registers one waiter and leaves the permits. -/
theorem sem_register (cur : UInt64) (h : waiters cur ≠ 4294967295) :
    permits (cur + 4294967296) = permits cur ∧ waiters (cur + 4294967296) = waiters cur + 1 := by
  unfold permits waiters at *
  constructor <;> bv_decide (config := { timeout := 120 })

/-! ## Reader-writer mutex: flags in bits 0..2, readers from bit 3, in a `u32` -/

/-- `cur >> u32(3)`: the reader count, phantoms included. -/
def readers (w : UInt32) : UInt32 := w >>> 3

/-- `cur & RW_FLAGS`: writer, writer waiting, reader waiting. -/
def flags (w : UInt32) : UInt32 := w &&& 7

/-- The idle word is zero: no reader counted and no flag. -/
theorem rw_idle (w : UInt32) : w = 0 ↔ (readers w = 0 ∧ flags w = 0) := by
  unfold readers flags
  constructor
  · intro h; constructor <;> bv_decide (config := { timeout := 120 })
  · rintro ⟨h1, h2⟩; bv_decide (config := { timeout := 120 })

/-- `rw_try_read`, `rw_read_enter`, `rw_read_lock_step`: under the
assertion `cur < RW_READER_LIMIT`, adding `RW_READER` counts one reader and
leaves the flags. -/
theorem rw_count (cur : UInt32) (h : cur < 4294967288) :
    readers (cur + 8) = readers cur + 1 ∧ flags (cur + 8) = flags cur := by
  unfold readers flags
  constructor <;> bv_decide (config := { timeout := 120 })

/-- `rw_read_unlock`: under the assertion `prior >= RW_READER`, the
fetch-add of `u32(0) - RW_READER` uncounts one reader and leaves the flags. -/
theorem rw_uncount (prior : UInt32) (h : 8 ≤ prior) :
    readers (prior + (0 - 8)) = readers prior - 1 ∧ flags (prior + (0 - 8)) = flags prior := by
  unfold readers flags
  constructor <;> bv_decide (config := { timeout := 120 })

/-- `rw_read_unlock`: its wake test `(prior >> 3) == 1` says the count is
now zero. -/
theorem rw_last_reader (prior : UInt32) (h : 8 ≤ prior) :
    readers prior = 1 ↔ readers (prior + (0 - 8)) = 0 := by
  unfold readers
  constructor <;> intro h1 <;> bv_decide (config := { timeout := 120 })

/-- `rw_write_unlock`: `cur & (u32(4294967295) - RW_FLAGS)` clears the
three flags and keeps every reader counted (the phantoms). -/
theorem rw_write_release (cur : UInt32) :
    readers (cur &&& (4294967295 - 7)) = readers cur ∧ flags (cur &&& (4294967295 - 7)) = 0 := by
  unfold readers flags
  constructor <;> bv_decide (config := { timeout := 120 })

/-- `rw_write_lock_step`: under its test (no writer, no reader counted),
`cur | RW_WRITER` sets the writer bit and nothing else. -/
theorem rw_write_take (cur : UInt32) (hw : cur &&& 1 = 0) (hr : readers cur = 0) :
    (cur ||| 1) &&& 1 = 1 ∧ readers (cur ||| 1) = 0 ∧ (cur ||| 1) &&& 6 = cur &&& 6 := by
  unfold readers at *
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

/-- Setting a waiting flag (`cur | RW_WRITER_WAITING`, `cur |
RW_READER_WAITING`) leaves the reader count. -/
theorem rw_mark (cur : UInt32) : readers (cur ||| 2) = readers cur ∧ readers (cur ||| 4) = readers cur := by
  unfold readers
  constructor <;> bv_decide (config := { timeout := 120 })

/-! ## Wait group: waiter mark in bit 0, count from bit 1, in a `u32` -/

/-- `cur >> u32(1)`. -/
def count (w : UInt32) : UInt32 := w >>> 1

/-- `cur & WG_WAITED`. -/
def mark (w : UInt32) : UInt32 := w &&& 1

/-- `wg_add`: under its two assertions (`n < 2^31` and
`(prior >> 1) + n < 2^31`), the fetch-add of `n * WG_ONE` raises the count
by `n` and leaves the mark. -/
theorem wg_raise (prior n : UInt32) (hn : n < 2147483648) (h : count prior + n < 2147483648) :
    count (prior + n * 2) = count prior + n ∧ mark (prior + n * 2) = mark prior := by
  unfold count mark at *
  constructor <;> bv_decide (config := { timeout := 120 })

/-- `wg_done`: under the assertion `cur >= WG_ONE`, the desired word
(`0` when the count is one, else `cur - WG_ONE`) lowers the count by one;
it keeps the mark unless the count reaches zero, where it clears it. -/
theorem wg_lower (cur : UInt32) (h : 2 ≤ cur) :
    count (if count cur = 1 then 0 else cur - 2) = count cur - 1 ∧
      (count cur ≠ 1 → mark (if count cur = 1 then 0 else cur - 2) = mark cur) ∧
      (count cur = 1 → (if count cur = 1 then 0 else cur - 2) = 0) := by
  unfold count mark at *
  refine ⟨?_, ?_, ?_⟩
  · bv_decide (config := { timeout := 120 })
  · intro h1; bv_decide (config := { timeout := 120 })
  · intro h1; rw [if_pos h1]

/-- `wg_wait_step`: `cur | WG_WAITED` marks a waiter and leaves the count. -/
theorem wg_mark (cur : UInt32) : count (cur ||| 1) = count cur ∧ mark (cur ||| 1) = 1 := by
  unfold count mark
  constructor <;> bv_decide (config := { timeout := 120 })

/-! ## The bounds are needed

Each law above carries the bound its Oak function asserts or tests. Without
it the fixed-width operation is not the packing; decided in the kernel on
one word each. In `sem_release`, `rw_read_enter` and `wg_add` the assertion
follows the fetch-add, so the word already holds the wrapped value when the
trap fires. -/

/-- `sem_release` past `2^32 - 1` permits: the carry registers a waiter. -/
example : permits ((4294967295 : UInt64) + 1) = 0 ∧ waiters ((4294967295 : UInt64) + 1) = 1 := by decide

/-- A "registered" acquire on a word with no registration borrows from the
waiter field: the count becomes `2^32 - 1`. -/
example : waiters ((5 : UInt64) - 1 - 4294967296) = 4294967295 := by decide

/-- A reader counted at `RW_READER_LIMIT` wraps the word to zero: idle. -/
example : (4294967288 : UInt32) + 8 = 0 := by decide

/-- `wg_add` of `2^31`: `n * WG_ONE` is zero and the count does not move. -/
example : count ((6 : UInt32) + 2147483648 * 2) = count 6 := by decide

end Oak.Stdlib.SyncWord
