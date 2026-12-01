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
the addend of a fetch-add, the tests on the value read — each named for
the Oak function it is copied from, and their field laws at the real
widths, with wraparound: the semaphore's `u64` (permits in bits 0..31,
registered waiters in bits 32..63), the reader-writer mutex's `u32` (writer
bit, two waiting bits, reader count from bit 3) and the wait group's `u32`
(waiter mark in bit 0, count from bit 1). `Oak/Sync.lean` states the same
packings over unbounded naturals; these laws add that the fixed-width
operations are those packings under exactly the bounds the code asserts,
and (section "No reachable word has an overflowed field") that a word
changed only by the code's transitions, misuse included, always holds the
unbounded counters: no carry ever leaves a field.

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

/-- `sem_release`: under its assertion `(cur & SEM_PERMITS) + n <=
SEM_PERMITS`, made on the value its compare-exchange replaces, the desired
word `cur + n` has `n` more permits and the same waiters. -/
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

/-- `rw_try_read`, `rw_read_enter`, `rw_read_lock_step`: adding `RW_READER`
counts one reader and leaves the flags while the count field is not full.
The code asserts the stronger `cur < RW_READER_LIMIT` (`2^31`, half the
field); `rw_read_enter` adds before it looks, and `Rw.no_overflow` shows
its additions past the limit stay under this bound. -/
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
`(cur >> 1) + n < 2^31`, the second made on the value its compare-exchange
replaces), the desired word `cur + n * WG_ONE` raises the count by `n` and
leaves the mark. -/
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

/-! ## No reachable word has an overflowed field

Each primitive's word is paired with ghost counters over the naturals, and
the transitions are the ones the code makes on the word, each under exactly
the guard the code checks on the value it replaces. Misuse is included: a
release of permits never taken, an add of any amount. A transition the code
refuses (it traps before writing) is no step. The invariant is that every
field of the word is its unbounded counter, so no sequence of operations
carries out of a field, and the word a thread reads is never a wrapped one. -/

theorem permits_le (w : UInt64) : permits w ≤ 4294967295 := by
  unfold permits; bv_decide (config := { timeout := 120 })

theorem waiters_le (w : UInt64) : waiters w ≤ 4294967295 := by
  unfold waiters; bv_decide (config := { timeout := 120 })

namespace Sem

/-- The semaphore word with its ghosts: permits returned and not taken, and
waiters registered. -/
structure State where
  word : UInt64
  permits : Nat
  waiters : Nat

/-- `sem_init(s, p)` with `p` a `u32` widened. -/
def init (p : UInt64) : State := ⟨p, p.toNat, 0⟩

inductive Step : State → State → Prop
  /-- `sem_try_acquire`, `sem_acquire_step` unregistered: `cur - n`. -/
  | take (s : State) (n : UInt64) (hn : n ≤ 4294967295) (h : n ≤ SyncWord.permits s.word) :
      Step s ⟨s.word - n, s.permits - n.toNat, s.waiters⟩
  /-- `sem_acquire_step` by a waiter whose `registered` flag is set. -/
  | takeRegistered (s : State) (n : UInt64) (hn : n ≤ 4294967295) (h : n ≤ SyncWord.permits s.word)
      (hreg : 0 < s.waiters) :
      Step s ⟨s.word - n - 4294967296, s.permits - n.toNat, s.waiters - 1⟩
  /-- `sem_release` of any `n`, held or not: the compare-exchange to
  `cur + n` under the assertion on `cur`. -/
  | give (s : State) (n : UInt64) (hn : n ≤ 4294967295) (h : SyncWord.permits s.word + n ≤ 4294967295) :
      Step s ⟨s.word + n, s.permits + n.toNat, s.waiters⟩
  /-- `sem_acquire_step` registering, under its assertion. -/
  | register (s : State) (h : SyncWord.waiters s.word ≠ 4294967295) :
      Step s ⟨s.word + 4294967296, s.permits, s.waiters + 1⟩

inductive Reachable (p : UInt64) : State → Prop
  | init : Reachable p (init p)
  | step {s t : State} (h : Reachable p s) (hstep : Step s t) : Reachable p t

def Inv (s : State) : Prop :=
  (SyncWord.permits s.word).toNat = s.permits ∧ (SyncWord.waiters s.word).toNat = s.waiters

theorem inv_init (p : UInt64) (hp : p ≤ 4294967295) : Inv (init p) := by
  have h1 : SyncWord.permits p = p := by unfold SyncWord.permits; bv_decide (config := { timeout := 120 })
  have h2 : SyncWord.waiters p = 0 := by unfold SyncWord.waiters; bv_decide (config := { timeout := 120 })
  simp [Inv, init, h1, h2]

theorem inv_step {s t : State} (hinv : Inv s) (hstep : Step s t) : Inv t := by
  obtain ⟨hp, hw⟩ := hinv
  cases hstep with
  | take n hn h =>
    obtain ⟨e1, e2⟩ := sem_take s.word n hn h
    refine ⟨?_, ?_⟩
    · show (SyncWord.permits (s.word - n)).toNat = s.permits - n.toNat
      rw [e1, UInt64.toNat_sub_of_le _ _ h, hp]
    · show (SyncWord.waiters (s.word - n)).toNat = s.waiters
      rw [e2, hw]
  | takeRegistered n hn h hreg =>
    have hne : SyncWord.waiters s.word ≠ 0 := by
      intro h0; rw [h0] at hw; simp at hw; omega
    obtain ⟨e1, e2⟩ := sem_take_registered s.word n hn h hne
    have h1 : (1 : UInt64) ≤ SyncWord.waiters s.word := by
      rw [UInt64.le_iff_toNat_le, hw]; exact hreg
    refine ⟨?_, ?_⟩
    · show (SyncWord.permits (s.word - n - 4294967296)).toNat = s.permits - n.toNat
      rw [e1, UInt64.toNat_sub_of_le _ _ h, hp]
    · show (SyncWord.waiters (s.word - n - 4294967296)).toNat = s.waiters - 1
      rw [e2, UInt64.toNat_sub_of_le _ _ h1, hw]; rfl
  | give n hn h =>
    obtain ⟨e1, e2⟩ := sem_give s.word n hn h
    have hb := permits_le s.word
    rw [UInt64.le_iff_toNat_le] at hb hn
    refine ⟨?_, ?_⟩
    · show (SyncWord.permits (s.word + n)).toNat = s.permits + n.toNat
      rw [e1, UInt64.toNat_add, hp] at *
      have : (4294967295 : UInt64).toNat = 4294967295 := rfl
      omega
    · show (SyncWord.waiters (s.word + n)).toNat = s.waiters
      rw [e2, hw]
  | register h =>
    obtain ⟨e1, e2⟩ := sem_register s.word h
    have hb := waiters_le s.word
    have hne : (SyncWord.waiters s.word).toNat ≠ 4294967295 := fun h' => h (UInt64.toNat_inj.mp h')
    rw [UInt64.le_iff_toNat_le] at hb
    refine ⟨?_, ?_⟩
    · show (SyncWord.permits (s.word + 4294967296)).toNat = s.permits
      rw [e1, hp]
    · show (SyncWord.waiters (s.word + 4294967296)).toNat = s.waiters + 1
      rw [e2, UInt64.toNat_add, hw] at *
      have : (4294967295 : UInt64).toNat = 4294967295 := rfl
      have : (1 : UInt64).toNat = 1 := rfl
      omega

/-- Whatever is released, registered or taken, the permits field is the
number of permits and the waiter field the number of registrations: a
release never carries into the waiter count, and neither count wraps. -/
theorem no_overflow {p : UInt64} (hp : p ≤ 4294967295) {s : State} (h : Reachable p s) :
    (SyncWord.permits s.word).toNat = s.permits ∧ (SyncWord.waiters s.word).toNat = s.waiters := by
  induction h with
  | init => exact inv_init p hp
  | step _ hstep ih => exact inv_step ih hstep

end Sem

theorem readers_le (w : UInt32) : readers w ≤ 536870911 := by
  unfold readers; bv_decide (config := { timeout := 120 })

/-- Below `RW_READER_LIMIT` fewer than `2^28` readers are counted. -/
theorem rw_below_limit (w : UInt32) (h : w < 2147483648) : readers w < 268435456 := by
  unfold readers; bv_decide (config := { timeout := 120 })

theorem rw_not_full (w : UInt32) (h : readers w < 536870911) : w < 4294967288 := by
  unfold readers at h; bv_decide (config := { timeout := 120 })

theorem rw_counted (w : UInt32) (h : 8 ≤ w) : 1 ≤ readers w := by
  unfold readers; bv_decide (config := { timeout := 120 })

/-- `rw_read_unlock` with no reader counted (misuse; it traps): the word the
fetch-add leaves has every count bit set and the flags it had. It is at or
past `RW_READER_LIMIT`, so no writer finds a zero count and every later
reader traps on the limit: the word admits nobody. -/
theorem rw_uncount_unheld (prior : UInt32) (h : prior < 8) :
    readers (prior + (0 - 8)) = 536870911 ∧ flags (prior + (0 - 8)) = flags prior ∧
      ¬ (prior + (0 - 8)) < 2147483648 := by
  unfold readers flags
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide (config := { timeout := 120 })

namespace Rw

/-- The reader-writer word with its ghosts: readers counted (phantoms and
the counts of trapped threads included) and threads that trapped in
`rw_read_enter`, whose count stays. -/
structure State where
  word : UInt32
  count : Nat
  dead : Nat

def init : State := ⟨0, 0, 0⟩

/-- `threads` bounds the threads of the process: each traps at most once. -/
inductive Step (threads : Nat) : State → State → Prop
  /-- A reader counted below the limit: `rw_read_enter` not trapping, and
  the compare-exchange of `rw_try_read` and `rw_read_lock_step`. -/
  | enter (s : State) (h : s.word < 2147483648) : Step threads s ⟨s.word + 8, s.count + 1, s.dead⟩
  /-- `rw_read_enter` at or past the limit: the fetch-add is made, then the
  thread traps. -/
  | enterTrap (s : State) (h : ¬ s.word < 2147483648) (ht : s.dead < threads) :
      Step threads s ⟨s.word + 8, s.count + 1, s.dead + 1⟩
  /-- `rw_read_unlock`, and the phantom's undo, with a reader counted. -/
  | leave (s : State) (h : 8 ≤ s.word) : Step threads s ⟨s.word + (0 - 8), s.count - 1, s.dead⟩
  /-- Every transition that keeps the count: a waiting flag set, a writer
  taking or releasing the lock. -/
  | flags (s : State) (w : UInt32) (h : readers w = readers s.word) : Step threads s ⟨w, s.count, s.dead⟩

inductive Reachable (threads : Nat) : State → Prop
  | init : Reachable threads init
  | step {s t : State} (h : Reachable threads s) (hstep : Step threads s t) : Reachable threads t

def Inv (threads : Nat) (s : State) : Prop :=
  (readers s.word).toNat = s.count ∧ s.count ≤ 268435456 + s.dead ∧ s.dead ≤ threads

theorem inv_step {threads : Nat} (hthreads : threads < 268435456) {s t : State}
    (hinv : Inv threads s) (hstep : Step threads s t) : Inv threads t := by
  obtain ⟨hc, hb, hd⟩ := hinv
  have hle := readers_le s.word
  rw [UInt32.le_iff_toNat_le] at hle
  have h536 : (536870911 : UInt32).toNat = 536870911 := rfl
  have h1 : (1 : UInt32).toNat = 1 := rfl
  cases hstep with
  | enter h =>
    have hlt := rw_below_limit s.word h
    rw [UInt32.lt_iff_toNat_lt] at hlt
    have h268 : (268435456 : UInt32).toNat = 268435456 := rfl
    have hfull : s.word < 4294967288 := rw_not_full s.word (by rw [UInt32.lt_iff_toNat_lt]; omega)
    obtain ⟨e1, _⟩ := rw_count s.word hfull
    refine ⟨?_, ?_, hd⟩
    · show (readers (s.word + 8)).toNat = s.count + 1
      rw [e1, UInt32.toNat_add]; omega
    · show s.count + 1 ≤ 268435456 + s.dead
      omega
  | enterTrap h ht =>
    have hfull : s.word < 4294967288 := rw_not_full s.word (by rw [UInt32.lt_iff_toNat_lt]; omega)
    obtain ⟨e1, _⟩ := rw_count s.word hfull
    refine ⟨?_, ?_, ?_⟩
    · show (readers (s.word + 8)).toNat = s.count + 1
      rw [e1, UInt32.toNat_add]; omega
    · show s.count + 1 ≤ 268435456 + (s.dead + 1)
      omega
    · show s.dead + 1 ≤ threads
      omega
  | leave h =>
    obtain ⟨e1, _⟩ := rw_uncount s.word h
    have hone := rw_counted s.word h
    refine ⟨?_, ?_, hd⟩
    · show (readers (s.word + (0 - 8))).toNat = s.count - 1
      rw [e1, UInt32.toNat_sub_of_le _ _ hone, hc]; rfl
    · show s.count - 1 ≤ 268435456 + s.dead
      omega
  | flags w h =>
    exact ⟨by show (readers w).toNat = s.count; rw [h, hc], hb, hd⟩

/-- With fewer than `2^28` threads, the count field is the number of
readers counted however many times `rw_read_enter` is called at the limit:
it never carries out of the word, so a word that reads idle is idle. -/
theorem no_overflow {threads : Nat} (hthreads : threads < 268435456) {s : State}
    (h : Reachable threads s) :
    (readers s.word).toNat = s.count ∧ s.count ≤ 268435456 + s.dead ∧ s.dead ≤ threads := by
  induction h with
  | init => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | step _ hstep ih => exact inv_step hthreads ih hstep

/-- A word with a zero reader field has no reader counted. -/
theorem idle_is_idle {threads : Nat} (hthreads : threads < 268435456) {s : State}
    (h : Reachable threads s) (hz : readers s.word = 0) : s.count = 0 := by
  have := (no_overflow hthreads h).1
  rw [hz] at this; exact this.symm

end Rw

theorem count_le (w : UInt32) : count w ≤ 2147483647 := by
  unfold count; bv_decide (config := { timeout := 120 })

theorem wg_counted (w : UInt32) (h : 2 ≤ w) : 1 ≤ count w := by
  unfold count; bv_decide (config := { timeout := 120 })

namespace Wg

/-- The wait-group word with its ghost: adds minus dones. -/
structure State where
  word : UInt32
  count : Nat

def init : State := ⟨0, 0⟩

inductive Step : State → State → Prop
  /-- `wg_add` of any `n`: the compare-exchange to `cur + n * WG_ONE` under
  both assertions. -/
  | add (s : State) (n : UInt32) (hn : n < 2147483648) (h : SyncWord.count s.word + n < 2147483648) :
      Step s ⟨s.word + n * 2, s.count + n.toNat⟩
  /-- `wg_done` under its assertion. -/
  | done (s : State) (h : 2 ≤ s.word) :
      Step s ⟨if SyncWord.count s.word = 1 then 0 else s.word - 2, s.count - 1⟩
  /-- `wg_wait_step` marking a waiter. -/
  | mark (s : State) : Step s ⟨s.word ||| 1, s.count⟩

inductive Reachable : State → Prop
  | init : Reachable init
  | step {s t : State} (h : Reachable s) (hstep : Step s t) : Reachable t

/-- Whatever is added, the count field is adds minus dones: no waiter reads
a count that wrapped to zero. -/
theorem no_overflow {s : State} (h : Reachable s) : (SyncWord.count s.word).toNat = s.count := by
  induction h with
  | init => rfl
  | step _ hstep ih =>
    rename_i s t _
    have hle := count_le s.word
    rw [UInt32.le_iff_toNat_le] at hle
    have hmax : (2147483647 : UInt32).toNat = 2147483647 := rfl
    cases hstep with
    | add n hn h =>
      obtain ⟨e1, _⟩ := wg_raise s.word n hn h
      show (SyncWord.count (s.word + n * 2)).toNat = s.count + n.toNat
      rw [UInt32.lt_iff_toNat_lt] at hn
      have h31 : (2147483648 : UInt32).toNat = 2147483648 := rfl
      rw [e1, UInt32.toNat_add]; omega
    | done h =>
      obtain ⟨e1, _, _⟩ := wg_lower s.word h
      have hone := wg_counted s.word h
      show (SyncWord.count (if SyncWord.count s.word = 1 then 0 else s.word - 2)).toNat = s.count - 1
      rw [e1, UInt32.toNat_sub_of_le _ _ hone, ih]; rfl
    | mark =>
      show (SyncWord.count (s.word ||| 1)).toNat = s.count
      rw [(wg_mark s.word).1, ih]

/-- The word reads a zero count exactly when every add has its done. -/
theorem zero_iff {s : State} (h : Reachable s) : SyncWord.count s.word = 0 ↔ s.count = 0 := by
  have := no_overflow h
  constructor
  · intro hz; rw [hz] at this; exact this.symm
  · intro hz; rw [hz] at this; exact UInt32.toNat_inj.mp this

end Wg

/-! ## The bounds are needed

Each law above carries the bound its Oak function asserts or tests. Without
it the fixed-width operation is not the packing; decided in the kernel on
one word each. This is why `sem_release` and `wg_add` check the sum on the
value a compare-exchange then replaces, where they once asserted after a
fetch-add that had already published the wrapped word, and why
`RW_READER_LIMIT` is half the reader field. -/

/-- `sem_release` past `2^32 - 1` permits: the carry registers a waiter. -/
example : permits ((4294967295 : UInt64) + 1) = 0 ∧ waiters ((4294967295 : UInt64) + 1) = 1 := by decide

/-- A "registered" acquire on a word with no registration borrows from the
waiter field: the count becomes `2^32 - 1`. -/
example : waiters ((5 : UInt64) - 1 - 4294967296) = 4294967295 := by decide

/-- A reader counted on a full count field wraps the word to zero: idle. -/
example : (4294967288 : UInt32) + 8 = 0 := by decide

/-- `wg_add` of `2^31`: `n * WG_ONE` is zero and the count does not move. -/
example : count ((6 : UInt32) + 2147483648 * 2) = count 6 := by decide

end Oak.Stdlib.SyncWord
