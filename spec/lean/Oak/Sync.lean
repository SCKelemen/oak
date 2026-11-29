import Oak.HappensBefore

/-! # Synchronization primitives (`stdlib/sync.oak`)

A hand model of the algorithms in `stdlib/sync.oak`, not of the compiled
code: the package's operations are atomic read-modify-writes, which
`oak build --lean` does not extract, so — like `Oak.Rings` — the state
machines are restated here and the theorems are about the restatement.

Each primitive is a transition system whose steps are the package's atomic
steps (one read-modify-write of the state word, or one call of the parking
port), taken in any order by any number of threads. A state does not name
threads; it counts them by program point. Threads are interchangeable, so
the counted system is the quotient of the per-thread one, for every number
of threads at once, and an invariant of every reachable counted state is an
invariant of every interleaving. Steps are atomic and totally ordered: the
model is sequentially consistent. What the weaker orderings the package
actually uses must provide is stated separately, over the happens-before
relation of `Oak.HappensBefore` (`mutex_data_race_free` and its siblings).

Proved here:

* `Mutex.mutual_exclusion` — at most one thread is in the critical section.
* `Mutex.no_lost_wakeup` — while a thread sleeps, the word says contended
  (so the holder's unlock will wake), or a wake is already owed, or a
  waiter that is awake is on its way to mark the word contended again.
* `Mutex.sleeper_has_waker` — while a thread sleeps, some thread that is
  awake is on a path that ends in that wake: sleepers are never the only
  threads left (no deadlock from the protocol).
* `Mutex.can_acquire` — a free lock that someone wants can be taken by a
  run with no spurious return. Possibility, not inevitability: this is not
  a liveness proof; nothing here assumes fairness or bounds the wait.
* `Rw.writer_excludes_all`, `Rw.readers_exclude_writers` — the reader-writer
  mutex's exclusion, with phantom readers (counted, not entered).
* `Sem.conservation`, `Sem.held_le_initial`, and the packing laws of the
  semaphore's word (`Sem.permits_field`, `Sem.waiters_field`).
* `Once.at_most_once`, `Once.returns_observe_done`.
* `Wg.counter_invariant`, `Wg.zero_means_all_done`, `Wg.count_field`.
* The publication facts under the chosen orderings: `mutex_data_race_free`,
  `rw_reader_data_race_free`, `rw_writer_data_race_free`,
  `once_init_data_race_free`, `wg_task_data_race_free`,
  `event_data_race_free`, `seq_validation_ordered`.

The same algorithms are model-checked per thread in `spec/tla/sync` (TLC for
safety and for liveness under weak fairness at two to four threads,
Apalache for inductive invariants); its README maps each Oak function to
its TLA+ action and to the transition here.

Not proved: liveness under fairness; anything about the native parking shim
(`stdlib/native/oak_sync_host.c`) beyond the port contract the mutex model
assumes of it; that the compiled Oak refines these transition systems. -/

namespace Oak.Sync

/-- Closes one conjunct of a step's invariant: linear arithmetic over the
    counters, after reducing the projections of the updated state. -/
local macro "sync_arith" : tactic =>
  `(tactic| first
    | omega
    | (simp <;> omega)
    | (intro h; first | omega | (simp at h ⊢ <;> omega)))

/-! ## Mutex: Drepper's three-state lock over the event-count port

`word` is the state cell: 0 unlocked, 1 locked, 2 locked and a waiter may be
parked. A thread is `trying` (fast path and spinning), then takes a ticket
(`prepared`), exchanges 2 into the word and either enters the critical
section or is `marked` and commits its ticket: it falls `asleep` when no
wake has advanced the epoch since the ticket (the ticket is *fresh*), and
otherwise returns at once (`woken`) to take a new ticket. A thread leaving
the critical section exchanges 0 into the word and, when the prior value
was 2, is `waking` until it calls the port's wake, which advances the epoch
— turning every outstanding ticket stale — and wakes one sleeper if there
is one. A commit may also return spuriously (`spurious`). -/

structure Mutex where
  word : Nat
  trying : Nat
  preparedFresh : Nat
  preparedStale : Nat
  markedFresh : Nat
  markedStale : Nat
  asleep : Nat
  woken : Nat
  critical : Nat
  waking : Nat

namespace Mutex

def init : Mutex :=
  { word := 0, trying := 0, preparedFresh := 0, preparedStale := 0, markedFresh := 0,
    markedStale := 0, asleep := 0, woken := 0, critical := 0, waking := 0 }

/-- The atomic steps of `mutex_lock_step`, `mutex_unlock`, and the port. -/
inductive Step : Mutex → Mutex → Prop
  /-- A thread starts to lock. -/
  | arrive (s : Mutex) : Step s { s with trying := s.trying + 1 }
  /-- pc 0: compare-exchange 0 → 1 succeeds. -/
  | fast (s : Mutex) (h : 0 < s.trying) (hw : s.word = 0) :
      Step s { s with word := 1, trying := s.trying - 1, critical := s.critical + 1 }
  /-- pc 1 → Prepare: the thread stops spinning and takes a ticket. -/
  | prepare (s : Mutex) (h : 0 < s.trying) :
      Step s { s with trying := s.trying - 1, preparedFresh := s.preparedFresh + 1 }
  /-- pc 2 with a fresh ticket: exchange 2, prior 0 — the lock is taken. -/
  | takeFresh (s : Mutex) (h : 0 < s.preparedFresh) (hw : s.word = 0) :
      Step s { s with word := 2, preparedFresh := s.preparedFresh - 1, critical := s.critical + 1 }
  /-- pc 2 with a stale ticket: exchange 2, prior 0. -/
  | takeStale (s : Mutex) (h : 0 < s.preparedStale) (hw : s.word = 0) :
      Step s { s with word := 2, preparedStale := s.preparedStale - 1, critical := s.critical + 1 }
  /-- pc 2 with a fresh ticket: exchange 2, prior nonzero — marked. -/
  | markFresh (s : Mutex) (h : 0 < s.preparedFresh) (hw : s.word ≠ 0) :
      Step s { s with word := 2, preparedFresh := s.preparedFresh - 1, markedFresh := s.markedFresh + 1 }
  /-- pc 2 with a stale ticket: exchange 2, prior nonzero — marked. -/
  | markStale (s : Mutex) (h : 0 < s.preparedStale) (hw : s.word ≠ 0) :
      Step s { s with word := 2, preparedStale := s.preparedStale - 1, markedStale := s.markedStale + 1 }
  /-- Commit with a fresh ticket: the thread sleeps. -/
  | sleep (s : Mutex) (h : 0 < s.markedFresh) :
      Step s { s with markedFresh := s.markedFresh - 1, asleep := s.asleep + 1 }
  /-- Commit with a stale ticket: the port declines; the thread goes on. -/
  | decline (s : Mutex) (h : 0 < s.markedStale) :
      Step s { s with markedStale := s.markedStale - 1, woken := s.woken + 1 }
  /-- pc 3 → Prepare: a thread back from the port takes a new ticket. -/
  | reprepare (s : Mutex) (h : 0 < s.woken) :
      Step s { s with woken := s.woken - 1, preparedFresh := s.preparedFresh + 1 }
  /-- Unlock: exchange 0, prior 1 — nobody to wake. -/
  | unlockQuiet (s : Mutex) (h : 0 < s.critical) (hw : s.word = 1) :
      Step s { s with word := 0, critical := s.critical - 1 }
  /-- Unlock: exchange 0, prior 2 — a wake is owed. -/
  | unlockWake (s : Mutex) (h : 0 < s.critical) (hw : s.word = 2) :
      Step s { s with word := 0, critical := s.critical - 1, waking := s.waking + 1 }
  /-- The owed wake finds a sleeper: the epoch advances, one sleeper wakes. -/
  | wakeOne (s : Mutex) (h : 0 < s.waking) (hs : 0 < s.asleep) :
      Step s { s with waking := s.waking - 1, asleep := s.asleep - 1, woken := s.woken + 1,
                      preparedFresh := 0, preparedStale := s.preparedStale + s.preparedFresh,
                      markedFresh := 0, markedStale := s.markedStale + s.markedFresh }
  /-- The owed wake finds nobody asleep: the epoch still advances. -/
  | wakeNone (s : Mutex) (h : 0 < s.waking) (hs : s.asleep = 0) :
      Step s { s with waking := s.waking - 1,
                      preparedFresh := 0, preparedStale := s.preparedStale + s.preparedFresh,
                      markedFresh := 0, markedStale := s.markedStale + s.markedFresh }
  /-- A sleeper returns without a wake of its own. -/
  | spurious (s : Mutex) (h : 0 < s.asleep) :
      Step s { s with asleep := s.asleep - 1, woken := s.woken + 1 }

inductive Reachable : Mutex → Prop
  | init : Reachable init
  | step {s t : Mutex} (h : Reachable s) (hstep : Step s t) : Reachable t

/-- Threads that are awake and whose next steps mark the word contended
    again or deliver a wake. -/
def rescuers (s : Mutex) : Nat :=
  s.waking + s.woken + s.preparedFresh + s.preparedStale + s.markedStale

/-- The inductive invariant: the critical section holds at most one thread,
    exactly when the word is nonzero; the word is 0, 1 or 2; and a thread
    that sleeps or is about to (marked with a fresh ticket) is covered. -/
def Inv (s : Mutex) : Prop :=
  s.critical ≤ 1 ∧ (s.critical = 1 ↔ s.word ≠ 0) ∧ s.word ≤ 2 ∧
    (0 < s.asleep + s.markedFresh → s.word = 2 ∨ 0 < s.rescuers)

theorem inv_init : Inv init := by
  simp [Inv, init, rescuers]

theorem inv_step {s t : Mutex} (hinv : Inv s) (hstep : Step s t) : Inv t := by
  unfold Inv rescuers at *
  obtain ⟨hc, hw, hb, hl⟩ := hinv
  cases hstep <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> sync_arith

theorem inv_reachable {s : Mutex} (h : Reachable s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hstep ih => exact inv_step ih hstep

/-- Mutual exclusion: over every interleaving, at most one thread is in the
    critical section. -/
theorem mutual_exclusion {s : Mutex} (h : Reachable s) : s.critical ≤ 1 :=
  (inv_reachable h).1

/-- The word is nonzero exactly while a thread holds the lock. -/
theorem held_iff_word {s : Mutex} (h : Reachable s) : s.critical = 1 ↔ s.word ≠ 0 :=
  (inv_reachable h).2.1

/-- No lost wakeup: while a thread sleeps, the word says contended — so the
    holder's unlock takes the waking branch — or a wake is already owed or a
    waiter that is awake will mark the word again. -/
theorem no_lost_wakeup {s : Mutex} (h : Reachable s) (hs : 0 < s.asleep) :
    s.word = 2 ∨ 0 < s.rescuers :=
  (inv_reachable h).2.2.2 (by omega)

/-- A sleeper is never stranded: some thread that is awake holds the lock
    (and will unlock into the waking branch) or is a rescuer. -/
theorem sleeper_has_waker {s : Mutex} (h : Reachable s) (hs : 0 < s.asleep) :
    0 < s.critical + s.rescuers := by
  have hinv := inv_reachable h
  rcases no_lost_wakeup h hs with hw | hr
  · have : s.critical = 1 := hinv.2.1.mpr (by omega)
    omega
  · omega

/-- With the word at 2 and a holder, the unlock step that owes a wake is
    enabled: the protocol itself never blocks the wake. -/
theorem contended_unlock_enabled {s : Mutex} (h : Reachable s) (hw : s.word = 2) :
    ∃ t, Step s t ∧ t.waking = s.waking + 1 := by
  have hc : s.critical = 1 := (held_iff_word h).mpr (by omega)
  exact ⟨_, Step.unlockWake s (by omega) hw, rfl⟩

/-- A run of steps none of which is a spurious return: every step that
    takes a thread out of `asleep` is a wake that some thread owed. -/
inductive Path : Mutex → Mutex → Prop
  | refl (s : Mutex) : Path s s
  | step {s t u : Mutex} (h : Step s t)
      (hwake : t.asleep + 1 = s.asleep → t.waking + 1 = s.waking)
      (rest : Path t u) : Path s u

/-- Threads that want the lock and do not hold it. -/
def waiters (s : Mutex) : Nat :=
  s.trying + s.preparedFresh + s.preparedStale + s.markedFresh + s.markedStale + s.asleep +
    s.woken

/-- A thread holding a fresh ticket takes a free lock. -/
private theorem take_fresh (s : Mutex) (hc : s.critical = 0) (hw : s.word = 0)
    (hp : 0 < s.preparedFresh) : ∃ t, Path s t ∧ t.critical = 1 :=
  ⟨_, .step (.takeFresh s hp hw) (by intro h; simp at h) (.refl _), by simp [hc]⟩

/-- A thread back from the port takes a new ticket and then a free lock. -/
private theorem take_woken (s : Mutex) (hc : s.critical = 0) (hw : s.word = 0)
    (hp : 0 < s.woken) : ∃ t, Path s t ∧ t.critical = 1 := by
  obtain ⟨t, hpath, ht⟩ :=
    take_fresh { s with woken := s.woken - 1, preparedFresh := s.preparedFresh + 1 } hc hw
      (by simp)
  exact ⟨t, .step (.reprepare s hp) (by intro h; simp at h) hpath, ht⟩

/-- A free lock that someone wants can be taken: from every reachable state
    whose word is 0 and which has a waiter, some run without spurious
    returns ends with a thread in the critical section. Whatever state the
    waiters are in — spinning, holding a ticket, marked, asleep, woken —
    the protocol has not disabled them all. This is possibility, not
    inevitability: no scheduler is assumed, so it does not say the lock
    *will* be taken, nor by which thread. -/
theorem can_acquire {s : Mutex} (h : Reachable s) (hw : s.word = 0) (hwait : 0 < s.waiters) :
    ∃ t, Path s t ∧ t.critical = 1 := by
  obtain ⟨hc1, hiff, _, hlost⟩ := inv_reachable h
  have hc : s.critical = 0 := by
    cases hcr : s.critical with
    | zero => rfl
    | succ n => exact absurd hw (hiff.mp (by omega))
  unfold waiters at hwait
  unfold rescuers at hlost
  by_cases h1 : 0 < s.trying
  · exact ⟨_, .step (.fast s h1 hw) (by intro h; simp at h) (.refl _), by simp [hc]⟩
  by_cases h2 : 0 < s.preparedFresh
  · exact take_fresh s hc hw h2
  by_cases h3 : 0 < s.preparedStale
  · exact ⟨_, .step (.takeStale s h3 hw) (by intro h; simp at h) (.refl _), by simp [hc]⟩
  by_cases h4 : 0 < s.woken
  · exact take_woken s hc hw h4
  by_cases h5 : 0 < s.markedStale
  · obtain ⟨t, hpath, ht⟩ :=
      take_woken { s with markedStale := s.markedStale - 1, woken := s.woken + 1 } hc hw
        (by simp)
    exact ⟨t, .step (.decline s h5) (by intro h; simp at h) hpath, ht⟩
  -- Every remaining waiter sleeps or is about to: a wake is owed.
  have hwaking : 0 < s.waking := by
    rcases hlost (by omega) with h2' | hr <;> omega
  by_cases h6 : 0 < s.asleep
  · obtain ⟨t, hpath, ht⟩ :=
      take_woken
        { s with waking := s.waking - 1, asleep := s.asleep - 1, woken := s.woken + 1,
                 preparedFresh := 0, preparedStale := s.preparedStale + s.preparedFresh,
                 markedFresh := 0, markedStale := s.markedStale + s.markedFresh }
        hc hw (by simp)
    exact ⟨t, .step (.wakeOne s hwaking h6) (by intro _; simp; omega) hpath, ht⟩
  · have hm : 0 < s.markedFresh := by omega
    obtain ⟨t, hpath, ht⟩ :=
      take_woken
        { s with waking := s.waking - 1,
                 preparedFresh := 0, preparedStale := s.preparedStale + s.preparedFresh,
                 markedFresh := 0, markedStale := s.markedStale + s.markedFresh - 1,
                 woken := s.woken + 1 }
        hc hw (by simp)
    refine ⟨t, .step (.wakeNone s hwaking (by omega)) (by intro h; simp at h) ?_, ht⟩
    exact .step
      (.decline
        { s with waking := s.waking - 1,
                 preparedFresh := 0, preparedStale := s.preparedStale + s.preparedFresh,
                 markedFresh := 0, markedStale := s.markedStale + s.markedFresh }
        (by simp; omega))
      (by intro h; simp at h) hpath

end Mutex

/-! ## RwMutex

The word holds the writer bit, the writer-waiting flag and the reader
count. A reader's fast path adds one to the count and then looks at the
prior word: if no writer held or waited it has entered (`readersIn`),
otherwise it is a phantom — counted, not entered — until it undoes its
count. A writer takes the lock only when the writer bit is clear and the
count is zero. -/

structure Rw where
  writer : Nat
  waiting : Bool
  count : Nat
  readersIn : Nat
  phantoms : Nat
  writersIn : Nat

namespace Rw

def init : Rw :=
  { writer := 0, waiting := false, count := 0, readersIn := 0, phantoms := 0, writersIn := 0 }

inductive Step : Rw → Rw → Prop
  /-- `rw_read_enter` (or the compare-exchange join): no writer holds or waits. -/
  | readEnter (s : Rw) (hw : s.writer = 0) (hq : s.waiting = false) :
      Step s { s with count := s.count + 1, readersIn := s.readersIn + 1 }
  /-- `rw_read_enter` while a writer holds or waits: a phantom. -/
  | readPhantom (s : Rw) (h : s.writer ≠ 0 ∨ s.waiting = true) :
      Step s { s with count := s.count + 1, phantoms := s.phantoms + 1 }
  /-- The phantom undoes its count. -/
  | phantomUndo (s : Rw) (h : 0 < s.phantoms) :
      Step s { s with count := s.count - 1, phantoms := s.phantoms - 1 }
  | readUnlock (s : Rw) (h : 0 < s.readersIn) :
      Step s { s with count := s.count - 1, readersIn := s.readersIn - 1 }
  /-- A waiting writer sets the flag. -/
  | setWaiting (s : Rw) : Step s { s with waiting := true }
  /-- A writer takes the lock: bit clear, count zero; the flag is kept or set. -/
  | writeTake (s : Rw) (hw : s.writer = 0) (hc : s.count = 0) (flag : Bool) :
      Step s { s with writer := 1, waiting := flag, writersIn := s.writersIn + 1 }
  /-- `rw_write_unlock` clears the bit and the flags and keeps the count. -/
  | writeUnlock (s : Rw) (h : 0 < s.writersIn) :
      Step s { s with writer := 0, waiting := false, writersIn := s.writersIn - 1 }

inductive Reachable : Rw → Prop
  | init : Reachable init
  | step {s t : Rw} (h : Reachable s) (hstep : Step s t) : Reachable t

def Inv (s : Rw) : Prop :=
  s.count = s.readersIn + s.phantoms ∧ s.writersIn = s.writer ∧ s.writer ≤ 1 ∧
    (s.writer = 1 → s.readersIn = 0)

theorem inv_init : Inv init := by
  simp [Inv, init]

theorem inv_step {s t : Rw} (hinv : Inv s) (hstep : Step s t) : Inv t := by
  unfold Inv at *
  obtain ⟨hc, hw, hb, hx⟩ := hinv
  cases hstep <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> sync_arith

theorem inv_reachable {s : Rw} (h : Reachable s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hstep ih => exact inv_step ih hstep

/-- A writer excludes everyone: at most one writer is inside, and while one
    is, no reader is. -/
theorem writer_excludes_all {s : Rw} (h : Reachable s) :
    s.writersIn ≤ 1 ∧ (0 < s.writersIn → s.readersIn = 0) := by
  obtain ⟨_, hw, hb, hx⟩ := inv_reachable h
  exact ⟨by omega, fun hpos => hx (by omega)⟩

/-- Readers exclude writers. -/
theorem readers_exclude_writers {s : Rw} (h : Reachable s) (hr : 0 < s.readersIn) :
    s.writersIn = 0 := by
  obtain ⟨_, hw, hb, hx⟩ := inv_reachable h
  cases hwr : s.writer with
  | zero => omega
  | succ n =>
    have : s.writer = 1 := by omega
    have := hx this
    omega

/-- The count is the readers inside plus the phantoms: an undo or an unlock
    never drives it below zero. -/
theorem count_accounts {s : Rw} (h : Reachable s) : s.count = s.readersIn + s.phantoms :=
  (inv_reachable h).1

end Rw

/-! ## Semaphore -/

structure Sem where
  initial : Nat
  permits : Nat
  held : Nat

namespace Sem

def init (n : Nat) : Sem := { initial := n, permits := n, held := 0 }

inductive Step : Sem → Sem → Prop
  /-- A successful acquisition of `k`: the compare-exchange is attempted
      only when `k` permits are there. -/
  | acquire (s : Sem) (k : Nat) (h : k ≤ s.permits) :
      Step s { s with permits := s.permits - k, held := s.held + k }
  /-- A holder returns `k` of the permits it holds. -/
  | release (s : Sem) (k : Nat) (h : k ≤ s.held) :
      Step s { s with permits := s.permits + k, held := s.held - k }

inductive Reachable (n : Nat) : Sem → Prop
  | init : Reachable n (init n)
  | step {s t : Sem} (h : Reachable n s) (hstep : Step s t) : Reachable n t

/-- Permits held plus permits available is the initial number, in every
    reachable state. -/
theorem conservation {n : Nat} {s : Sem} (h : Reachable n s) : s.held + s.permits = n := by
  induction h with
  | init => simp [init]
  | step _ hstep ih =>
    cases hstep <;> sync_arith

/-- The holders never hold more than the semaphore was given, and the
    subtraction in an acquisition never goes below zero. -/
theorem held_le_initial {n : Nat} {s : Sem} (h : Reachable n s) : s.held ≤ n := by
  have := conservation h
  omega

/-- The packed word: permits in the low 32 bits, waiter counts above. A
    release that keeps the permits below 2^32 leaves the waiter fields
    alone, and registering a waiter leaves the permits alone. -/
theorem permits_field (waiters permits : Nat) (h : permits < 2 ^ 32) :
    (waiters * 2 ^ 32 + permits) % 2 ^ 32 = permits := by
  omega

theorem waiters_field (waiters permits : Nat) (h : permits < 2 ^ 32) :
    (waiters * 2 ^ 32 + permits) / 2 ^ 32 = waiters := by
  omega

theorem release_keeps_waiters (waiters permits n : Nat) (h : permits + n < 2 ^ 32) :
    (waiters * 2 ^ 32 + permits + n) / 2 ^ 32 = waiters ∧
      (waiters * 2 ^ 32 + permits + n) % 2 ^ 32 = permits + n := by
  constructor <;> omega

end Sem

/-! ## Once -/

structure Once where
  /-- 0 new, 1 running, 2 running with a waiter marked, 3 done. -/
  word : Nat
  /-- How many times the initializer has been entered. -/
  runs : Nat
  /-- Threads inside the initializer. -/
  running : Nat
  /-- Calls that have returned to their callers. -/
  returned : Nat

namespace Once

def init : Once := { word := 0, runs := 0, running := 0, returned := 0 }

inductive Step : Once → Once → Prop
  /-- `once_try_begin` answers Run: compare-exchange 0 → 1. -/
  | begin (s : Once) (h : s.word = 0) :
      Step s { s with word := 1, runs := s.runs + 1, running := s.running + 1 }
  /-- A waiter marks the running word. -/
  | mark (s : Once) (h : s.word = 1) : Step s { s with word := 2 }
  /-- `once_complete`: the winner finishes and returns. -/
  | complete (s : Once) (h : 0 < s.running) :
      Step s { s with word := 3, running := s.running - 1, returned := s.returned + 1 }
  /-- Any other caller returns only after reading 3 (`once_is_done`, a
      Ready answer, or a wait step's Done). -/
  | ready (s : Once) (h : s.word = 3) : Step s { s with returned := s.returned + 1 }

inductive Reachable : Once → Prop
  | init : Reachable init
  | step {s t : Once} (h : Reachable s) (hstep : Step s t) : Reachable t

def Inv (s : Once) : Prop :=
  s.runs ≤ 1 ∧ s.word ≤ 3 ∧ (s.word = 0 ↔ s.runs = 0) ∧
    (s.running = 1 ↔ (s.word = 1 ∨ s.word = 2)) ∧ s.running ≤ 1 ∧
    (0 < s.returned → s.word = 3)

theorem inv_init : Inv init := by
  simp [Inv, init]

theorem inv_step {s t : Once} (hinv : Inv s) (hstep : Step s t) : Inv t := by
  unfold Inv at *
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  cases hstep <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> sync_arith

theorem inv_reachable {s : Once} (h : Reachable s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hstep ih => exact inv_step ih hstep

/-- The initializer runs at most once. -/
theorem at_most_once {s : Once} (h : Reachable s) : s.runs ≤ 1 :=
  (inv_reachable h).1

/-- Every caller that has returned observed the initializer complete: the
    word is done, it ran exactly once, and nobody is still inside it. -/
theorem returns_observe_done {s : Once} (h : Reachable s) (hr : 0 < s.returned) :
    s.word = 3 ∧ s.runs = 1 ∧ s.running = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv_reachable h
  have hw := h6 hr
  refine ⟨hw, ?_, ?_⟩ <;> omega

end Once

/-! ## WaitGroup -/

structure Wg where
  count : Nat
  added : Nat
  finished : Nat

namespace Wg

def init : Wg := { count := 0, added := 0, finished := 0 }

inductive Step : Wg → Wg → Prop
  | add (s : Wg) (n : Nat) : Step s { s with count := s.count + n, added := s.added + n }
  /-- `wg_done` traps at zero, so a step exists only above it. -/
  | done (s : Wg) (h : 0 < s.count) :
      Step s { s with count := s.count - 1, finished := s.finished + 1 }

inductive Reachable : Wg → Prop
  | init : Reachable init
  | step {s t : Wg} (h : Reachable s) (hstep : Step s t) : Reachable t

/-- The count is the tasks added less the tasks finished. -/
theorem counter_invariant {s : Wg} (h : Reachable s) : s.count + s.finished = s.added := by
  induction h with
  | init => simp [init]
  | step _ hstep ih =>
    cases hstep <;> sync_arith

/-- A wait returns only on reading a zero count, and at a zero count every
    task added has finished. -/
theorem zero_means_all_done {s : Wg} (h : Reachable s) (hz : s.count = 0) :
    s.finished = s.added := by
  have := counter_invariant h
  omega

/-- The packed word is twice the count plus the waiter mark. -/
theorem count_field (count mark : Nat) (h : mark ≤ 1) : (2 * count + mark) / 2 = count := by
  omega

end Wg

/-! ## Publication under the chosen orderings

The transition systems above order steps totally. The package's cells are
accessed with acquire and release orderings, not sequential consistency;
what keeps the data a primitive protects free of races is that each
releasing step happens-before the acquiring step that reads it. Every
modification of a state word is a read-modify-write, so a release sequence
headed by a releasing step is never cut short by a plain store. -/

section Publication

open Oak.HappensBefore

variable {Event : Type} {sb rf nextRmw : Event → Event → Prop}
  {isReleaseWrite isAcquireRead isReleaseFence isAcquireFence isAtomicWrite isAtomicRead :
    Event → Prop}
  {thread : Event → Nat} {conflict : Event → Event → Prop} {atomic : Event → Bool}

/-- The synchronizes-with relation of the events at hand. -/
local notation "SW" =>
  SynchronizesWith sb rf nextRmw isReleaseWrite isAcquireRead isReleaseFence isAcquireFence
    isAtomicWrite isAtomicRead

/-- A releasing step publishes what its thread did before it to the thread
    whose acquiring step reads from the release sequence it heads. This is
    the one shape every primitive uses. -/
theorem release_sequence_data_race_free
    {before release member acquire after : Event}
    (hBefore : sb before release)
    (hRelease : isReleaseWrite release)
    (hSequence : ReleaseSequence nextRmw release member)
    (hReads : rf member acquire)
    (hAcquire : isAcquireRead acquire)
    (hAfter : sb acquire after) :
    HappensBefore sb SW before after ∧
      ¬ DataRace (HappensBefore sb SW) thread conflict atomic before after := by
  have hb : HappensBefore sb SW before after :=
    release_sequence_publication hBefore hRelease hAcquire hSequence hReads hAfter
  exact ⟨hb, hb_excludes_data_race hb⟩

/-- Mutex: an access in one critical section is sequenced before that
    section's unlock (an `acq_rel` exchange of 0); the next section's
    locking step (the acquire compare-exchange 0 → 1, or the `acq_rel`
    exchange of 2 that returned 0) reads that 0 and is sequenced before the
    next section's accesses. -/
theorem mutex_data_race_free
    {access unlock lock nextAccess : Event}
    (hAccess : sb access unlock)
    (hUnlock : isReleaseWrite unlock)
    (hReads : rf unlock lock)
    (hLock : isAcquireRead lock)
    (hNext : sb lock nextAccess) :
    HappensBefore sb SW access nextAccess ∧
      ¬ DataRace (HappensBefore sb SW) thread conflict atomic access nextAccess :=
  release_sequence_data_race_free hAccess hUnlock .head hReads hLock hNext

/-- RwMutex, writer then reader: the writer's unlock (a release
    compare-exchange) heads a release sequence that other readers' fetch-adds
    and waiters' flag exchanges only extend; a reader's acquire fetch-add
    reads from a member of it. -/
theorem rw_reader_data_race_free
    {write writeUnlock member readEnter read : Event}
    (hWrite : sb write writeUnlock)
    (hUnlock : isReleaseWrite writeUnlock)
    (hSequence : ReleaseSequence nextRmw writeUnlock member)
    (hReads : rf member readEnter)
    (hEnter : isAcquireRead readEnter)
    (hRead : sb readEnter read) :
    HappensBefore sb SW write read ∧
      ¬ DataRace (HappensBefore sb SW) thread conflict atomic write read :=
  release_sequence_data_race_free hWrite hUnlock hSequence hReads hEnter hRead

/-- RwMutex, reader then writer: the reader's unlock is a release fetch-add;
    the writer's acquire compare-exchange reads from a member of the release
    sequence it heads (the other readers' unlocks extend it). -/
theorem rw_writer_data_race_free
    {read readUnlock member writeTake write : Event}
    (hRead : sb read readUnlock)
    (hUnlock : isReleaseWrite readUnlock)
    (hSequence : ReleaseSequence nextRmw readUnlock member)
    (hReads : rf member writeTake)
    (hTake : isAcquireRead writeTake)
    (hWrite : sb writeTake write) :
    HappensBefore sb SW read write ∧
      ¬ DataRace (HappensBefore sb SW) thread conflict atomic read write :=
  release_sequence_data_race_free hRead hUnlock hSequence hReads hTake hWrite

/-- Once: the initializer's writes are sequenced before `once_complete` (an
    `acq_rel` exchange of 3); every caller's return reads that 3 with an
    acquire load or compare-exchange. -/
theorem once_init_data_race_free
    {initWrite complete observe use : Event}
    (hInit : sb initWrite complete)
    (hComplete : isReleaseWrite complete)
    (hReads : rf complete observe)
    (hObserve : isAcquireRead observe)
    (hUse : sb observe use) :
    HappensBefore sb SW initWrite use ∧
      ¬ DataRace (HappensBefore sb SW) thread conflict atomic initWrite use :=
  release_sequence_data_race_free hInit hComplete .head hReads hObserve hUse

/-- WaitGroup: a task's writes are sequenced before its `wg_done` (a release
    compare-exchange); the waiter's acquire load reads a member of the
    release sequence it heads (later tasks' exchanges extend it). -/
theorem wg_task_data_race_free
    {taskWrite done member observe use : Event}
    (hTask : sb taskWrite done)
    (hDone : isReleaseWrite done)
    (hSequence : ReleaseSequence nextRmw done member)
    (hReads : rf member observe)
    (hObserve : isAcquireRead observe)
    (hUse : sb observe use) :
    HappensBefore sb SW taskWrite use ∧
      ¬ DataRace (HappensBefore sb SW) thread conflict atomic taskWrite use :=
  release_sequence_data_race_free hTask hDone hSequence hReads hObserve hUse

/-- Event: the setter's writes are sequenced before `event_set` (an
    `acq_rel` exchange of 1); a waiter returns on reading that 1 with an
    acquire load or compare-exchange. -/
theorem event_data_race_free
    {setterWrite set observe use : Event}
    (hSetter : sb setterWrite set)
    (hSet : isReleaseWrite set)
    (hReads : rf set observe)
    (hObserve : isAcquireRead observe)
    (hUse : sb observe use) :
    HappensBefore sb SW setterWrite use ∧
      ¬ DataRace (HappensBefore sb SW) thread conflict atomic setterWrite use :=
  release_sequence_data_race_free hSetter hSet .head hReads hObserve hUse

/-- SeqLock: the writer's store of the odd sequence is sequenced before its
    release store of a payload cell; a reader's relaxed load that reads
    that payload store is sequenced before the acquire fence in
    `seq_read_valid`, which is sequenced before the validating load. So the
    odd store happens-before the validating load, which therefore cannot
    read the sequence the reader began with: a snapshot that used any part
    of a write is rejected. -/
theorem seq_validation_ordered
    {oddStore payloadStore payloadLoad fence validate : Event}
    (hOdd : sb oddStore payloadStore)
    (hStore : isReleaseWrite payloadStore)
    (hReads : rf payloadStore payloadLoad)
    (hLoad : isAtomicRead payloadLoad)
    (hFence : isAcquireFence fence)
    (hLoadFence : sb payloadLoad fence)
    (hValidate : sb fence validate) :
    HappensBefore sb SW oddStore validate :=
  release_acquire_publication hOdd
    (SynchronizesWith.releaseAcquireFence hStore hLoad hFence .head hReads hLoadFence)
    hValidate

end Publication

end Oak.Sync
