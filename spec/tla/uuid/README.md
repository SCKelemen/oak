# TLA+ model of the shared version 7 UUID generator

`SharedV7.tla` models `uuidshared_v7` (`stdlib/uuidshared.oak`): threads
read the clock and the generator word, then install the word's successor
with a compare-exchange, retrying from the current word when another thread
got there first. The clock can stall, advance and go backward. It is a
hand-written model of the algorithm, not of the compiled code; its steps are
atomic and totally ordered, so memory orderings are not in it; and the word
is scaled down (a counter of two values instead of 65,536).

```sh
sh spec/tla/uuid/check.sh
```

| Configuration | Threads, calls each, clock readings | Result |
| --- | --- | --- |
| `SharedV7.N2K3` | 2, 3, 0..2 | `TypeOK`, `Distinct`, `Increasing`, `PerThread`, `NotBehind`, `LockFree` hold (230,862 states) |
| `SharedV7.N3K2` | 3, 2, 0..1 | the same (127,938 states) |
| `SharedV7.racy` | 2, 2, 0..1, `Atomic = FALSE` | `Distinct` is violated |
| `SharedV7.racy_order` | 2, 2, 0..1, `Atomic = FALSE` | `Increasing` is violated |

`Distinct`: no two calls return the same value. `Increasing`: the values
are strictly increasing in the order the compare-exchanges succeed.
`PerThread`: each thread's own values are strictly increasing. `NotBehind`:
a value's word is at or above the clock reading its call was made from,
whatever the clock did. `LockFree`: a compare-exchange that is about to fail
fails because some call returned since the thread read the word (stated as
an invariant; no liveness property is checked). The two `racy`
configurations replace the compare-exchange by a plain store of the
successor of the word read earlier; TLC finds the interleaving in which two
threads read the same word and both install its successor.

What this does not show: anything about relaxed memory (the argument that
relaxed order suffices is in the package comment: one atomic object's
modifications are totally ordered at every order); more than three threads
or three calls; the real 16-bit counter and 48-bit timestamp, whose
arithmetic is proved separately on the extraction of `uuidshared_next`
(`spec/lean/Oak/Stdlib/UuidSharedLaws.lean`); that the compiled code is this
algorithm, which the pthread stress test in
`compiler/e2e_stdlib_uuidshared_test.go` checks by running it. The script
is not wired into CI.
