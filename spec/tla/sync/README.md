# TLA+ models of `sync`

One module per primitive of `stdlib/sync.oak`, each the primitive's step
machine and its releases over the parking port, with `N` threads as a
constant. They are hand-written models of the algorithms. They do not
prove anything about the compiled code; what ties them to it is stated
under "Correspondence".

```sh
sh spec/tla/sync/check.sh             # TLC, Apalache, mutations
sh spec/tla/sync/check.sh tlc         # or one of: tlc, apalache, mutations
```

Requirements: a Java runtime (`OAK_JAVA`, Homebrew's keg-only openjdk, or
`java`) and Python 3 for the mutation script. TLC is the jar vendored and
pinned by `experiments/verification-poc/tools.lock.json` (v1.8.0; the
script verifies its sha256). Apalache 0.63.0 is downloaded once from the
official release into `.cache/` (ignored by git) and verified against the
sha256 in `check.sh`. Nothing is installed system-wide.

## What each tool establishes

Three kinds of evidence, not interchangeable:

- **TLC** explores every reachable state of a module at a fixed, small `N`
  and checks the invariants and — under weak fairness of each thread's own
  steps — the liveness properties. It is the only tool here that checks
  liveness. Its verdicts hold for the sizes in the table and no others.
- **Apalache** checks that `IndInv` is an inductive invariant: `Init =>
  IndInv`, `IndInv /\ Next => IndInv'` (one symbolic step from *any* state
  satisfying `IndInv`, not only reachable ones), and `IndInv => Safety`.
  For the `N` checked this establishes `Safety` in every reachable state by
  induction rather than by enumeration. `N` is fixed per run (2, 3, 4);
  Apalache does not range over an unbounded `N`.
- **Lean** (`spec/lean/Oak/Sync.lean`) proves the corresponding invariants
  for every number of threads at once, on a counted abstraction of the
  same transition systems.

| Module | Safety (TLC invariants; Apalache via `IndInv` where marked) | Liveness (TLC, weak fairness per thread) | Known not to hold (TLC prints the trace) |
| --- | --- | --- | --- |
| `SyncMutex` | `MutualExclusion`\*, `NoLostWakeup`\* | `DeadlockFree`: some thread wanting the lock leads to some thread holding it | `StarvationFree`: the lock is not fair; a releaser can retake it ahead of the waiter it woke, forever (`SyncMutex.starvation.cfg`) |
| `SyncSemaphore` | `Conservation`\* (held + available = initial, never negative), `SleepersRegistered`\*, `NoLostWakeup` (no thread sleeps beside permits it could take unless a wake is owed or a waiter is about to look again) | `DeadlockFree` | `StarvationFree` (`SyncSemaphore.starvation.cfg`) |
| `SyncRwMutex` | `WriterExcludesAll`\*, `ReadersExcludeWriters`\*, `CountAccounts`\*, `NoLostWriterWakeup`, `NoLostReaderWakeup`, and the policy `WriterPreference` (no reader enters while a writer holds or waits; an action property) | `DeadlockFree`; `WriterNotStarved` with one writer (readers cannot starve it) | `ReaderNotStarved`: the cost of the preference — a reader waits forever while writers keep arriving (`SyncRwMutex.readers.cfg`) |
| `SyncOnce` | `AtMostOnce`\*, `ReturnsAfterDone`\*, `NoLostWakeup`\* | `EveryCallReturns` (starvation freedom: done is stable) | — |
| `SyncWaitGroup` | `CountInvariant`\*, `ReturnsAfterAll`\*, `NoLostWakeup`\* | `WaitReturns` | `ReturnsAfterAll` under `Misuse = TRUE`: an add that races the wait at zero lets the wait return early — the documented contract, not a bug the code prevents (`SyncWaitGroup.misuse.cfg`) |
| `SyncEvent` | `ReturnsAfterSet`\*, `NoLostWakeup`\* | `WaitersReturn` | — |

\* implied by the module's `IndInv`, which Apalache checks inductive.
The other safety properties are checked by TLC only (bounded `N`).

There is no `Cond`: the package ships `Event` instead, and `SyncEvent`'s
`NoLostWakeup` with `WaitersReturn` is the "no signal lost between the
predicate check and the wait" property.

## The port is an event count, not a futex

The request for these models asked for futex wait with the kernel's
compare-and-block atomicity. The shipped code cannot use a futex — Oak's
FFI cannot pass the state word's address (`docs/spec/92-ffi.md` section
2.5.1) — so the modules model what is shipped: `prepare` reads a wake
epoch, the waiter re-examines the word, `commit` sleeps unless a wake came
after the prepare. `fresh[t]` is exactly "no wake since t's prepare", so
`Sleep` (fresh) and `Decline` (stale) are the port's one atomic decision,
as the kernel's compare is a futex's. Spurious returns are allowed
(`Spurious`), and are not fair.

## Correspondence

The Oak code, the TLA+ modules and the Lean model are meant to be one
algorithm. Nothing derives one from another; the table is the claim, and
the checks beside it are what keep it honest.

| Oak (`stdlib/sync.oak`) | TLA+ action | Lean (`Oak.Sync`) |
| --- | --- | --- |
| `mutex_try_lock`, `mutex_lock_step` pc 0 | `SyncMutex!Fast` | `Mutex.Step.fast` |
| `mutex_lock_step` pc 1 → `Prepare` | `Prepare` | `prepare` |
| `mutex_lock_step` pc 2, prior 0 | `Take` | `takeFresh`, `takeStale` |
| `mutex_lock_step` pc 2, prior nonzero → `Commit` | `Mark` | `markFresh`, `markStale` |
| port `commit`, ticket current | `Sleep` | `sleep` |
| port `commit`, ticket stale | `Decline` | `decline` |
| `mutex_lock_step` pc 3 → `Prepare` | `Reprepare` | `reprepare` |
| `mutex_unlock`, prior 1 / prior 2 | `UnlockQuiet` / `UnlockWake` | `unlockQuiet` / `unlockWake` |
| port `wake(key, 1)` | `WakeOne`, `WakeNone` | `wakeOne`, `wakeNone` |
| a commit returning unwoken | `Spurious` | `spurious` |
| `sem_try_acquire`, `sem_acquire_step` pc 0 | `SyncSemaphore!TryTake`, `Prepare` | `Sem.Step.acquire` |
| `sem_acquire_step` pc 1 | `CheckTake`, `Register` | `acquire` (registration is not in the Lean model) |
| `sem_release` | `Release`, then `Wake` | `Sem.Step.release` |
| `rw_read_enter` | `SyncRwMutex!REnter` | `Rw.Step.readEnter`, `readPhantom` |
| `rw_read_lock_step` pc 1 | `RUndo` | `phantomUndo` |
| `rw_read_lock_step` pc 2, pc 3 | `RJoin`, `RPrepare`, `RMark` | `readEnter` (parking is not in the Lean model) |
| `rw_read_unlock` | `RUnlock` | `readUnlock` |
| `rw_try_write`, `rw_write_lock_step` | `WTake`, `WPrepare`, `WTakeMarked`, `WMark` | `writeTake`, `setWaiting` |
| `rw_write_unlock` | `WUnlock` | `writeUnlock` |
| `once_try_begin` | `SyncOnce!Begin`, `Ready`, `Busy` | `Once.Step.begin`, `ready` |
| `once_wait_step` | `WaitDone`, `Mark` | `mark`, `ready` |
| `once_complete` | `Complete` | `complete` |
| `wg_add`, `wg_done` | `SyncWaitGroup!Add`, `Done` | `Wg.Step.add`, `done` |
| `wg_wait_step` | `WaitZero`, `Prepare`, `Mark` | (the wait is not in the Lean model) |
| `event_set`, `event_wait_step` | `SyncEvent!Set`, `SeeSet`, `Prepare`, `Mark` | (no Lean model) |

The modules and `Oak/Sync.lean` count permits, readers and tasks in
unbounded integers; none of them has a word width. That the code's words
hold those counts is `Oak/Stdlib/SyncWordLaws.lean`: `Sem.no_overflow`,
`Rw.no_overflow` and `Wg.no_overflow` pair each word with unbounded ghost
counters and show that no transition the code makes, a misuse included,
carries out of a field. Each action below that changes a count is one
atomic step in the code as it is here: a fetch-add, or a compare-exchange
whose check was made on the value it replaces (`sem_release`, `wg_add`,
`once_complete`).

What checks the correspondence, and what does not:

- The Oak step machines are executed against the same properties by the
  simulations in `examples/sync` (`oak test`): the tape picks the
  interleaving one step at a time, and the scenarios check exclusion, no
  lost wakeup and completion. Those run the Oak code; the TLA+ modules
  check the algorithm exhaustively at small `N`. The same seeded defects
  are applied to both (`examples/sync/mutate.py`,
  `check_mutations.py`) and both must notice them.
- The models found a defect the simulations and the stress tests had not:
  a semaphore release that woke only as many sleepers as it returned
  permits could strand a unit waiter beside a free permit (four threads).
  The code was changed to wake every waiter; the old rule is kept as a
  mutation.
- Not derived: the repository's protocol declarations (`112-protocols.md`)
  project a TLA+ module from an Oak declaration, which would make drift
  impossible. They were not used: a declaration has one control state and
  a fixed-size data record, its fairness is per step name rather than per
  thread, and its projection carries no Apalache type annotations, so the
  per-thread liveness properties and the inductive-invariant checks here
  are outside it. A projection of the mutex with `--conform --tlc` against
  `SyncMutex` is the natural next step and has not been attempted.
- Memory orderings are not modeled: steps are atomic and totally ordered.
  The publication theorems in `Oak.Sync` state what the orderings must
  supply, and ThreadSanitizer checks the compiled code.

## Mutations

`check_mutations.py` applies each seeded defect to a copy of a module and
requires TLC to report the named property violated: dropping the wake,
storing locked instead of contended in the slow path, a commit that
ignores its ticket, a waiter that does not register or mark, a reader
that ignores a waiting writer, and so on. The results of the last run are
in `stdlib/VERIFICATION.md`.
