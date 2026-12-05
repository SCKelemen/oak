# Native testing, generated inputs, fuzzing, and simulation

Status: initial executable host tooling and Oak helper library. `tested` is not
`proved`, `model-checked`, or a refinement witness. This document specifies the
implemented bootstrap contract and explicitly identifies its limits.

## Entry points and discovery

`oak test [flags] [path ...]` accepts `*_test.oak` files, package directories,
and `./...` patterns. For example, `oak test examples/testing/protocol_test.oak`
runs the tests declared in that file. Its siblings still compile with it, so
helpers, generators, and failure artifacts work across file and package runs.
Selecting several files in a package runs their tests once. Selecting the whole
directory, including through a recursive pattern, runs all of its tests.
The same selection applies to `--list` and its theorem entries.

Flags may precede or follow paths. An omitted path means the current directory.
Recursive discovery skips hidden directories, `vendor`, and `testdata`.
Discovery and execution order are stable. `--target os/arch`
(`90-backend.md` §2a) builds the tests for that target through its cross
toolchain and reports each test `built`, not run — a foreign binary cannot
run here — and refuses a freestanding target, whose harness would need a C
library; the modes that need a run (`--replay`, `--fuzz`, `--campaign`,
`--sanitize`) need the host target.

The test binary is compiled in the C dialect of `oak build`: the same flags
decide what the C means in both (`90-backend.md` §2b), so a test exercises
the program that ships. The harness's own flags change no meaning: `-O1`,
`-g`, `-DOAK_CHECK_DISPATCH=1` (`93-simd.md` §6.2), and the sanitizers under
`--sanitize`. A loop that does not terminate in the built program does not
terminate under test either: the case exceeds `--timeout` and fails as a
`timeout` ("Timeouts and starvation" below).

All immediate `.oak` siblings participate in the compilation. Only top-level
functions in `*_test.oak` register tests; "What a run does not register" says
what a run tells of a function with a test's name that stands anywhere else.
Names have an ASCII identifier spelling
and start with a prefix followed by an uppercase ASCII letter or underscore:

| Prefix | Signature | Ordinary `oak test` behavior |
| --- | --- | --- |
| `Test` | `(): ()` | One execution |
| `Property` | `(data: []u8): ()` | Corpus plus generated cases |
| `Fuzz` | `(data: []u8): ()` | Corpus plus four built-in seeds |
| `Sim` | `(data: []u8): ()` | Corpus plus generated simulation inputs |
| `Table` | `(row: []u8): ()` | One execution per row file under `testdata/oak/<Test>/rows`; a `max_bytes` file beside `rows` (a decimal byte count) raises that target's row limit above the run's `--max-bytes` |
| `Launch` | `(): ()` | One execution; every `test_launch` it makes is replayed on the GPU and compared |

Methods, generic tests, extern tests, variadics, and other signatures reject,
before anything runs, with the file and the line of the declaration.
All functions still undergo the normal type, borrow, and discipline checks.
The application `main` is compiled but is not used as the test entry point.
It may be absent. When it is declared without parameters its C entry wrapper
is compiled into the test binary under another name, so its result must be
one the wrapper returns (`90-backend.md` §3a).
`--run` filters all kinds; `--fuzz` selects mutation fuzz campaigns; `--sim` selects
simulation campaigns. No matching tests is an error, including empty discovery.
`--list` discovers and validates registrations without native compilation.

Bootstrap package source is concatenated in filename order with source-boundary
comments. Test registrations retain original filename and line. Compiler errors
currently refer to positions in the assembled `<oak-test-package>` source.
In that source an import of a later file follows the declarations of an
earlier one, so the rule that imports precede declarations
(`83-modules.md` §3.2), which is a file's, is not applied to it. Whether
`oak test` should hold each file of such a package to the rule is not
settled; it does not today.

A directory whose `.oak` files all open with the same package clause is a
module package (`83-modules.md`). It compiles through the module loader with
the root package's `*_test.oak` files included, so tests may use `pub` members,
imported packages resolved through the enclosing `oak.mod`, and the simulation
profile. Mixing files with and without a clause in one directory rejects. The
root package's C symbols carry the package prefix (`oak_<package>_<Name>`)
unless it is `package main`; the harness uses the same renaming as
`compiler/modules.go`. Only the root package's test files join the build:
imported packages are compiled as their clients see them.

## Theorems in test files

A `theorem` (`125-verification.md` §2) may be declared in a `*_test.oak`
file. It is part of the test build like any other declaration there, so it
names what a test names — the package's private functions, the helpers the
test files declare — and a test may call it as the `Bool` function it is.

`oak test` does not discharge theorems: `oak prove <directory>` does, over
the program `oak test` compiles (`125-verification.md` §4.2). So that a run
does not pass over a statement nobody checked, `oak test` reports the
theorems the test files declare:

- `--list` lists each one after the package's tests as `LIST
  <directory>/<name> (theorem, checked by oak prove)`; its JSON record has
  `kind` `theorem` with the declaration's file and line. `--run` narrows the
  listing by name as it does for every kind; `--fuzz` and `--sim` select
  tests only. A package whose test files declare theorems and no test is
  listed too.
- Every other run that discovers its packages ends with one line for each
  whose test files declare theorems, whatever tests were selected, naming
  how many and the command that checks them: `oak test: 18 theorems in test
  files are not checked by oak test; run: oak prove "<directory>"`. The
  line goes to standard output, and to standard error under `--json`, whose
  standard output carries only results. It follows `no matching Oak tests`
  as well.

The exit status is that of the tests: a refuted theorem fails `oak prove`,
not `oak test`. A test prefix still makes a declaration a test, so a
theorem named `TestX` or `PropertyX` rejects for its signature.

A theorem that a nested module of a test file declares
(`83-modules.md` §3.5) is one of the test files' theorems. `--list` names it
through its modules, `LIST <directory>/inner.holds (theorem, checked by oak
prove)`, after the theorems of the top level, and the closing line counts
it. The listing and the count held the top-level theorems alone, so a run
said `1 theorem` of a test file that declares three, while `oak prove
<directory>` discharged all three.

## What a run does not register

The six prefixes of "Entry points and discovery" are the whole list: the
runner has no other kind. It registers the top-level functions of the
`*_test.oak` files that one of them names, and the top-level `concurrent`
declarations of those files ("Concurrent tests"). Everything else in the
package is compiled with the tests and never run by `oak test`. There is no
benchmark kind: a function named `BenchmarkParse` is an ordinary function
of the package, and whether there is to be such a kind is not settled.

So that a run does not pass over a declaration that reads as a test, `oak
test` names each one it does not register, in a line of its own:

```text
oak test: <path>:<line>:<column>: TestRoundTrip is not run: <reason>
```

A declaration reads as a test by the runner's own rule and by nothing
wider:

- **In a `*_test.oak` file, below the top level**: a function whose name is
  a prefix followed by an uppercase ASCII letter or an underscore, whatever
  it declares, and a `concurrent` declaration. The reason says where it
  stands: `declared in the nested module inner; only top-level functions of
  *_test.oak files register tests` (`83-modules.md` §3.5), or `declared
  inside the body of TestOuter; only top-level functions of *_test.oak
  files register tests` (`10-syntax.md` §3). A `concurrent` declaration is
  spelled `Name (concurrent)`, and its reason ends `only top-level
  declarations of *_test.oak files register tests`.
- **In another `.oak` file of the package**, at any level: a function that
  the top level of a test file would register, by its name and by the
  signature of the table above, and a `concurrent` declaration. The reason
  is `<file> is not a *_test.oak file`. A function of the program that only
  begins with a prefix (`TableLookup: (i: u32): u32`) is the program's and
  gets no line.
- **At the top level of a `*_test.oak` file**: a function with a kind's
  signature whose name is the kind's prefix followed by a digit, by a
  letter outside ASCII, or by nothing (`Test1`, `TestÉcole`, `Test`). The
  reason is `a test's name is Test followed by an uppercase ASCII letter or
  an underscore`. A prefix followed by a lowercase letter is a word
  (`Testing`, `Simple`, `Tables`) and a name in lowercase (`test_parse`) is
  no test's: neither gets a line.

The lines follow the results of every run that discovers its packages, a
`--list` too, after the line about theorems, in file and position order.
They go to standard output, and to standard error under `--json`. A test
file given as the target takes the lines of the other files with their
tests; `--run`, `--fuzz` and `--sim` narrow what runs and take no line. The
lines change no status: the exit status is that of the tests, and a package
that registers nothing still ends `no matching Oak tests` with status 2,
followed by its lines.

Whether a test may stand in a nested module or inside a body is **not
settled**. The runner registers neither, and says so.

A run says nothing of three things:

- **What the command line leaves out.** The target is a selection. A run of
  one directory does not name the tests of another, imported or not. A
  recursive pattern does not name the tests under the directories it skips
  (hidden directories, `vendor`, `testdata`), each of which runs when it is
  given by its own path. A run of one test file does not name what the
  other files hold.
- **A directory without a test file, under a pattern.** A recursive pattern
  visits the directories that hold a `*_test.oak` file, and no other. A
  function with a test's name in a plain file of a directory that has no
  test file is therefore named by no run over a pattern. Given as the
  target itself, the directory is loaded: the run names the function and
  ends `no matching Oak tests`.
- **A file whose name begins with a dot.** The package loader takes no such
  file, for any command, so `.parse_test.oak` is not a file of the package:
  nothing in it is compiled, registered or named.

## Concurrent tests

A concurrent test runs thread bodies under every execution within two
bounds, on preemptions and on stale reads, and checks each execution against
the memory model (`66-memory-model.md`). It is declared in a `*_test.oak`
file:

```oak
SpscHandoff: concurrent {
  setup { rings.spsc_init(span(&cursor)) }
  thread { produce(span(&cursor), span(&storage), u32(3)) }
  thread { consume(span(&cursor), span(&storage), u32(3)) }
  check { delivered() }
}
```

The declaration has at least two `thread` clauses, and at most one `setup`
and one `check`, in any order. `concurrent` and the clause names are
contextual words, as `theorem` is.

**Checking.** Before checking, the compiler turns each block into a function
(`compiler/concurrent.go`): `setup` and each `thread` into one of type
`(): ()`, and `check` into one of type `(): Bool`. So each thread body is
typed and borrow-checked as the function it runs as: a span of shared
storage is borrowed within one thread body. The functions' names are the
compiler's, and reports spell them `setup`, `thread 0`, `thread 1` and
`check`.

**Running.** `oak test` runs a concurrent test on the checked interpreter
(package `modelcheck`), never in the native harness; a package of concurrent
tests alone builds none. Each execution:
- runs `setup` once;
- starts the threads, one at a time, switching only at atomic operations;
- lets each atomic load read any store its thread may still see, not only
  the latest;
- records every plain access to an array element, a record field or a
  scalar package global;
- runs `check` once every thread has finished.

The executions are every sequence of decisions within the bounds, explored
depth first: which thread runs at each atomic operation, and which store
each load reads. `--preemptions n` bounds how many times an execution may
switch away from a thread that could continue (default 2; 0 allows none, up
to 16). `--stale-reads n` bounds how many loads of an execution may read a
store older than the latest one (default 1; 0 reads only the latest store,
which explores the sequentially consistent interleavings alone; up to 16).
The executions run in rounds by their stale reads: every sequentially
consistent one first, then every one with one stale read, and so on. An
exploration stopped by its bound of 100000 executions says which rounds it
finished. A thread re-reading cells nothing has written since it last read
them is spinning, and runs only when no other thread can, so a spin-wait
ends.

Two orders of independent operations reach the same state, and the same
executions follow from it. So an execution stops at a state an earlier
execution reached having used up no more of either bound: everything that
can follow it within the bounds was explored from the earlier visit
(`modelcheck/states.go`). The state is each thread's history of
operations, naming the store each load read and the store each write
follows by its writer, together with the order of the seq_cst operations
and each thread's spinning state. The thread that ran last enters only
through the cost of the next decision. Pruning by state, rather than by
reordering as sleep sets do, keeps every execution within the bounds: a
reordering may need more preemptions than the bound allows. The count of
executions includes the ones stopped early.

**Weak memory.** Each atomic cell keeps its stores in modification order,
and each thread keeps a view: per cell, the oldest store it may still read.
A load may read any store from its view on. Coherence keeps a thread from
reading back past a store it has read or written, and synchronization
raises views as chapter 67 orders events: a release-like store carries its
writer's view and an acquire-like read joins it, and fences and release
sequences do the same through their witnesses. A seq_cst load reads
nothing older than what the seq_cst stores, loads and fences before it
wrote, read or saw, with the order the explorer runs them in as the global
order: C++20's rules (`[atomics.order]`). So store buffering, relaxed
message passing and independent reads of independent writes are reached,
and a program that relies on an ordering its atomics do not give fails an
assertion or its `check`.

**Verdicts.** The first execution with any of these fails the test:
- a data race: two accesses to one location, at least one of them plain,
  neither happening before the other, decided by the memory model's own
  race predicate over the execution's reads-from, modification order and
  synchronization;
- a failed assertion or runtime check in a thread;
- a `check` that returns false;
- a livelock: every unfinished thread spinning on values no thread writes
  again.

The report names the failure and the schedule that led to it, with file
positions:

```text
FAIL <dir>/Relaxed (1 execution, 2 threads, preemption bound 2, stale-read bound 1)
  data race: thread 0 write at handoff_test.oak:17:9 and thread 1 read at handoff_test.oak:22:35 ...
  schedule:
    thread 0: start thread 0
    thread 0: atomic_store_relaxed at handoff_test.oak:18:25
    thread 1: start thread 1
    thread 1: atomic_load_relaxed at handoff_test.oak:21:36
```

A load that read an older store says so in the schedule: `thread 1:
atomic_load_relaxed at handoff_test.oak:32:33 reads the initial value 0, not
the latest store`.

A passing test reads `PASS <dir>/SpscHandoff (750 executions, 2 threads,
preemption bound 2, stale-read bound 1)`; 194 of those executions are
sequentially consistent, and 544 stopped at a state an earlier one had
explored. A JSON record has `kind` `concurrent`, with
`threads` and, when present, `setup` and `check`.

**Limits.** A store takes the end of its cell's modification order, and a
read-modify-write or a compare-exchange, failed or not, reads the latest
store. So three kinds of outcome are not generated: those that need
modification order to disagree with execution order (2+2W), a failed
compare-exchange that read an older store, and load buffering, where a load
reads a store its writer makes later. Plain accesses through a view are
tracked per element of the array it views; a global that holds an
aggregate is tracked per element and field, not as a whole. A schedule in
which a spinning thread runs while another could is not explored, so a spin loop
with its own bound is explored only as far as it gives up after the others
run.

## Isolation, outcomes, and reporting

Every normal runner case runs in a fresh native child process. Assertions and
bounds traps cannot terminate the host runner. `--timeout` bounds each execution
in wall-clock time ("Timeouts and starvation" below);
`--build-timeout` bounds C compilation.

**Resident workers.** The fresh process is a fork, not an exec: the runner
starts one harness process per concurrent case slot in serve mode, sends each
case to it as a length-checked record (test index, control-report path, input
bytes), and the worker runs the case in a `fork()` of itself. Each case
starts from the worker's initial application state, while process start-up (and, under
`--sanitize`, the sanitizer runtime's initialization) is paid once per worker
rather than once per case. Process-bound native services can distinguish a
fork from a fresh exec; use `--resident=false` when a test needs the latter.
A harness that links the Go runtime (such as an Oak networking test)
automatically uses fresh processes so its runtime threads start for each case.
The worker relays the child's wait status, its
bounded output, and the processor time the child consumed (user plus system,
in microseconds: the growth of `getrusage(RUSAGE_CHILDREN)` across reaping
it). The runner sends nothing to a worker while its case runs, and the
worker waits on its own stdin beside the child's output: at the case
deadline the runner closes the worker's stdin, the worker kills its child
with `SIGKILL`, reaps it, and replies as for any other case, so the runner
learns how much processor time the killed case had used. A worker that has
not replied `min(--timeout, 1 s)` after the deadline is killed with its whole
process group (a worker that was itself not scheduled, or whose case left a
descendant holding the output pipe). Either way the execution is timed out
and the pool replaces the worker. A case does not outlive its worker: the
group is killed until nothing of it is alive, which one signal does not
ensure on a system that misses a process being forked at that moment
(`115-tooling.md` section 1, "Signals"). The workers, and the process of a
case under `--resident=false`, are programs `oak test` started in the sense
of that section: they end with the command, whether it returns, is
signaled or is killed. `--resident=false` runs one process per case, as Windows
and cross-built harnesses do. Measured on a trivial property: 62 cases a
second per process, 1,080 a second resident
(`testrunner.BenchmarkCampaign`, `BenchmarkCampaignPerProcess`). Native stdout/stderr and the control
report are independently bounded to 64 KiB. Excess user output is truncated;
control-report overflow fails the case. The control report is separate from
stdout, so ordinary test output cannot corrupt `--json` results.

**Process diagnostics.** `--trace-processes` writes one JSON record per
compiler or harness launch attempt and resident case request to stderr.
Each `oak-test-process` record includes the executable, exact argv array,
effective working directory, and full launch environment (`NAME=value`
entries). Case records also identify the package, test, registry index,
report path and input byte count. `mode: "exec"` names a new invocation;
`mode: "fork"` names a request to a resident worker, includes its PID, and
uses the worker's inherited launch argv/environment. It does not invent
per-case command-line arguments for the resident protocol. These describe
the launch context, before application code can change it.

Test harnesses inherit the runner's working directory and environment;
the C compiler runs in the temporary build directory. A fresh exec reads
case bytes from a pipe on stdin, and the runner captures stdout and stderr
through pipes, allowing at most 100 ms to drain them after process exit or
cancellation. A resident child receives case bytes in memory from the
worker protocol, has stdin connected to `/dev/null`, and writes stdout and
stderr to the worker's capture pipe. Resident workers have their own
process group so a timeout can kill the worker, its active child, and
whatever the child started.

The flag explicitly includes environment values, so its output should be
reviewed before sharing. It is separate from `-v`, which includes successful
test output. Process records stay out of stdout's `--json` results, captured
test output, and replay artifacts; concurrent records do not interleave.
To compare a service failure under the two isolation modes, run the same
selection with `--trace-processes` and then with
`--trace-processes --resident=false`.

This is process isolation for trusted development tests, not a security sandbox.
Tests may use the host permissions available to them. Sanitizers are opt-in via
`--sanitize` (`address,undefined`) or `--sanitize=list`, and require a
supporting C compiler and runtime. `115-tooling.md` §1a lists them, where each
is available, and the timeout a sanitized case gets.

`import(testing)` provides:

- `test_check(condition, id)`: fail with an author-assigned stable `u32` invariant
  ID. The explicit C reporting boundary is supplied by the host harness.
- `test_check_eq_u32/u64/i32/i64/bool(got, want, id)` and the `test_check_ne_*`
  forms: `test_check` with both values reported. The failure signature is
  still `invariant:<id>` (what shrinking, replay, and campaigns compare); the
  values travel through the host boundary (`oak_test_host_fail_values`, the
  operands widened to 64 bits plus a kind byte naming the signedness, `Bool`,
  and the not-equal form) and the runner spells them in the operand's type:
  the terminal line reads `invariant:7002 (got 1, want 0)`, and the JSON
  result gains `got`, `want`, and `want_not`. After minimization the values
  are those of the minimized input. Floats keep `test_check_ulps_*` and
  `test_check_bits_*`; the language's `assert_eq`/`assert_ne`
  (`85-discipline.md` §5) trap with the same message outside the runner.
- `test_liveness(condition, id)`: fail as a **liveness** failure with
  signature `liveness:<id>`: the scenario stopped injecting faults and
  required convergence within its budget, and it did not arrive. Nothing
  false was observed, so it is not a correctness failure; see "Failure
  classes" below.
- `test_assume(condition)`: reject an input. Rejections do not count as passing
  cases; exceeding `--max-discards` fails. A unit test cannot discard.
- `testing_classify(id)`: mark a class reached in this execution. Each accepted
  execution counts once per class, even if a loop emits it repeatedly.
- `testing_trace(id, a, b)`: record an author-defined semantic event with a
  stable `u32` ID and two `u64` payloads. Values are observations, not choices:
  the call consumes no choice-tape bytes and does not affect scheduling.
- `--cover 10:5,20:1`: require minimum accepted-case counts for these class IDs in
  each selected non-unit test. These are semantic labels, not code coverage.

Ordinary `assert` remains always enabled. A generic trap has an exit/signal
signature; `test_check` provides stronger failure identity for minimization.

**Failure classes.** Every failure carries a class beside its signature
(the JSON result's `class`; the terminal line reads `correctness:
invariant:7`), so triage and corpus routing differ by what went wrong
(TigerBeetle's crash, liveness, and correctness exit codes,
`docs/notes/tigerbeetle-2026-09.md`): **correctness** — an invariant was
violated (`invariant:<id>`), or a `dispatch` realization disagreed with its
body (`dispatch:<function>:<feature>`, `93-simd.md` §6.2): something false
was observed; **liveness** —
a liveness check failed or the case timed out (`liveness:<id>`,
`timeout`): something true never arrived; **crash** — a trap, an abnormal
exit, or a signal (`exit:…`): the program died before saying either;
**harness** — the runner's own trouble (`harness:…`). The class is derived
from the signature (`testrunner.FailureClass`), so replay, shrinking, and
artifacts are unchanged; the process exit code stays 1 for any failure and
2 for harness and configuration errors.

**Timeouts and starvation.** `--timeout` (default 2 s) is a wall-clock
limit on one execution of one case. Wall-clock time passes whether or not
the machine runs the case, so on a loaded machine a case that needs a
fraction of a millisecond of processor time can reach the limit without
having been scheduled. That is not a liveness failure of the code under
test, and the runner separates it from one as follows.

1. *Timed-out execution.* An execution that has not ended `--timeout`
   after the runner started it is ended by the runner. Whatever the case
   had flushed to its control report is kept (the trace prefix), and no
   terminal line of the report is honored.
2. *Processor time.* For a timed-out execution the runner takes the
   processor time `c`, user plus system, of the case's process: in a
   process of its own, the times the operating system reports for the
   process the runner started and waited for; under a resident worker,
   the child's time as the worker reports it (above). Descendants the case
   started and did not reap are not included. `c` is *unknown* when a
   resident worker did not reply within its grace period.
3. *Classification.* Let the threshold `u` be `--timeout / 64`, and in a
   sanitized build (`--sanitize`) at least 500 ms. If `c ≥ u`, the case was
   running and
   used up its budget: the outcome is `timeout`, at once. Otherwise — `c`
   below the threshold (31.25 ms of the default 2 s), or
   unknown — the execution is *suspected of starvation*. The threshold
   sits between the two populations it separates: a case that was not
   scheduled or that blocks has used a millisecond or less (process
   start-up), while a spinning case measured on a 16-core machine at a
   load average of 110 to 170 still received 135 to 330 ms in 2 s. Processor time cannot tell a case that was
   not scheduled from one that blocks by its own doing (a deadlock, a
   blocking read, a sleep): both use none. The classification therefore
   never decides the verdict; it only selects the executions that are run
   again.
4. *Re-execution.* A suspected execution is executed again with the
   identical test index, input bytes and test binary, under the same
   `--timeout`, alone: the runner lets the executions already in flight
   end and starts no other until the re-execution is over (`--workers`
   notwithstanding). The re-execution is judged like a first execution. If
   it ends before the limit, its outcome — pass, discard, or failure — is
   the case's outcome, with the same consequences as if the first
   execution had produced it (a failure is confirmed, minimized and saved
   as usual). If it times out with `c ≥ u`, the outcome is
   `timeout`. If it is suspected again, it is re-executed again, at most
   `--timeout-retries` times in all (default 2; 0..16); after the last one
   the outcome is `timeout`.
5. *Record.* The result of a test counts its re-executions:
   `timeout_retries` in the JSON result and `, N timeout retries` in the
   summary line (`PASS pkg/Test (100 cases, 0 discarded, seed 1, 1 timeout
   retries)`); both are absent when there were none. A reported timeout
   carries `timeout_cpu_nanos`, the processor time of the last timed-out
   execution when it is known, and the terminal report adds `timeout: <c>
   of processor time in <limit>` — next to nothing for a case that blocks,
   close to the limit for one that spins.

*What cannot be masked.* An outcome other than `timeout` is reported for a
timed-out case only when an execution of the same input by the same binary
ran to its end within `--timeout`. A hang or livelock that is a function of
the input — which is every hang in code that keeps the determinism
discipline of this chapter — times out in every execution and is reported
as `timeout`, after at most `1 + --timeout-retries` executions when it
blocks and after one when it spins. *What can be:* a hang that does not
occur on every execution of the same input (a data race, a dependence on
the environment or on timing). Such a test passes with a nonzero
`timeout_retries`, which is the signal to look at; `--timeout-retries 0`
reports every timeout at once, as before this rule, and is the setting for
hunting an intermittent hang. `--timeout` itself means what it did: no
execution, first or repeated, is given more wall-clock time.

*Scope.* The rule applies to every execution whose outcome the runner
reports or acts on: unit, table-row, corpus and generated cases, command
generators, the stability and final confirmations of minimization, and
`--replay` (a replayed `timeout` artifact reproduces only if every
execution times out). It does not apply to minimization candidates, which
are executed once: a candidate that times out is rejected, which can only
leave the failure less reduced. Simulation and fuzz targets are cases like
any other. Nothing about inputs or identity changes: a re-execution draws
nothing from the seed, consumes no attempt, and leaves choice tapes, the
corpus, the artifact format and contents (signature `timeout`, the
configured limit) and campaign state as they were; `timeout_retries`
describes one invocation and is saved in neither. The harness source is
part of the build fingerprint, so artifacts saved before the worker
protocol carried processor time need a rebuild-and-rerun, as after any
toolchain change.

*Cost.* A reported timeout takes at most `(1 + --timeout-retries) ×
(--timeout + grace)`, where the grace period is the resident worker's
`min(--timeout, 1 s)` and 100 ms of pipe draining for a process of its own.

*Platforms.* The processor time comes from the operating system's
accounting for a reaped process (`wait4`/`getrusage` on Linux, macOS and
the other Unix systems; the process times on Windows, where every case is
a process of its own). Where a system reported no time, `c` would read as
zero and every timeout would be suspected: slower to report, never
different in verdict. Under an emulator (below) the process the runner
started is the emulator, so `c` is the emulator's processor time,
translation included: a spinning guest keeps the emulator spinning and a
blocked or unscheduled one leaves it idle, so the classification holds,
with the emulator's start-up cost counted against the same threshold.

*Sanitized builds* (`--sanitize`, `115-tooling.md` §1a). The rule is the
same; three things differ in the process it watches.

- A sanitizer runtime uses processor time before the case's first
  instruction, and a resident worker's fork inherits the runtime's state.
  Measured on darwin/arm64 for a case that only blocks: 20 to 24 ms in a
  fork of an AddressSanitizer worker and 50 to 70 ms in a process of its
  own; 80 to 245 ms in a fork of a ThreadSanitizer worker and under 5 ms
  in a process of its own; under 8 ms with UndefinedBehaviorSanitizer
  alone; on Linux arm64 (gcc 14) at most 15 ms under each of address,
  undefined, thread, leak and hwaddress. That can exceed a sixty-fourth even of the default sanitized
  timeout (20 s: 312.5 ms), so a sanitized case that never ran would be
  classified as having used its budget; hence the floor of 500 ms, twice
  the largest start-up measured, which is the threshold for every
  sanitized timeout up to 32 s. A spinning sanitized case that received
  less than 500 ms — possible under a short explicit `--timeout` — is
  executed again before it is reported: slower, the same verdict.
- A sanitizer's report is the process's own output and exit status
  (`exit:…`, class crash, the report in `output`), written before the
  process ends by itself. Such an execution is not timed out and the rule
  does not touch it; when its first execution was starved, the
  re-execution produces the same report and the same signature.
- Symbolizing a report starts symbolizer processes (`atos` on macOS) whose
  processor time is not the case's, and takes seconds on a loaded machine;
  that is why a sanitized case's default timeout is at least 20 s. A case
  that reaches a shorter explicit limit while its report is being written
  has used little processor time of its own, is executed again, and is
  reported as `timeout` if the report does not finish then either
  (observed: an AddressSanitizer report under `--timeout 5s` at a load
  average above 300, five executions). The part of the report written by
  then is kept in `output` when the worker or the process's pipe delivered
  it. The remedy is a larger `--timeout`; the finding is not reported as
  anything it is not.

A resident worker's reply on the deadline carries the output the killed
case had written, so a timed-out case reports its output in both isolation
modes.
Source-specific assertion diffs, subtests, cleanup callbacks, expected-trap
annotations, and compile-fail registration are not yet part of this API.

## Choice tapes and property testing

A `TestChoices` cursor consumes a caller-supplied byte view through `test_byte`,
`test_bool`, `test_u32`, and `test_range`. Unsigned words consume four bytes in
little-endian order. Exhaustion supplies zero without advancing the cursor.
Thus every finite tape describes a complete run. There is no hidden target
allocation. Separate the host's storage needs from the effects of tested code.

Generators are ordinary composable Oak functions over the cursor and tape.
Dependent generators construct valid values from previous choices. Stateful
tests construct legal command sequences and compare execution with a separately
represented model; see `examples/testing/irq_test.oak`. Do not repair arbitrary
raw-memory encodings into unsafe values or assume every proposition admits an
efficient generator. Automatic ADT/refinement derivation is future work.

`test_range` is inclusive and handles the entire `u32` domain without overflow.
Its modulo mapping is deliberately biased; no uniform or cryptographic sampling
claim is made. Two shapes beside the uniform ones, both integer-only over the
same tape: `test_geometric(choices, data, max)` counts the consecutive set
bits at the head of the tape, least significant first, capped at `max` —
P(k) = 2^-(k+1), mean one, a heavy tail beside `test_range`'s flat one — and
`test_delay(choices, data, minimum, unit, max_units)` is a floor plus `unit`
per count, the "minimum plus heavy tail" a simulated device or network
delay wants (TigerBeetle's exponential latencies, `docs/notes/tigerbeetle-2026-09.md`
finding 8). `test_swarm_mask(choices, data, kinds)` draws the enabled subset
of `kinds` fault kinds — each kept with probability one half, one kind kept
when all fell — so a simulation's configuration comes from the seed rather
than a fixed mask (swarm testing, finding 9): the WAL scenario in
`testrunner/io_sim_test.go` draws its torn, dropped, and lost-fsync subset
this way, and a failing tape shrinks toward fewer kinds as well as fewer
faults. An exhausted tape draws a zero count and the first kind alone, so
shrinking is monotone (`Oak.ChoiceTape.leadingOnes_exhausted`,
`swarmMask_pos`, `swarmMask_lt`). The runner includes empty, zero-filled, 0xff-filled and ascending
byte seeds, then variable-length generated tapes. Root seed, target name, and
attempt independently derive a fixed SplitMix64 stream. There is no dependence
on Go's random implementation or earlier tests consuming random numbers.

Failure minimization deletes chunks and then reduces bytes. Every accepted
candidate is smaller by length or lexicographic order and must reproduce the
same failure signature. Both an execution budget and a time budget apply. One
in-flight execution may extend the shrink deadline by at most its case timeout.
A candidate is executed once; one that times out is rejected, starved or not.
An initial repeat checks failure stability. Timeouts and harness failures are
saved but not minimized. The result is budget-minimized, not globally minimal.
Stability confirmation compares recorded traces too. A final execution confirms
the minimized input and supplies its trace and output; it must match the last
accepted reduction's trace. If it diverges, retain the original input/evidence
and report instability. Initial/final confirmation executions are additional to
the reduction budget and each uses the ordinary per-case watchdog, including
its re-execution of a starved confirmation ("Timeouts and starvation"), so
that a machine that did not schedule the repeat does not turn a stable
failure into a `non-reproducible` one.
A generic signal signature cannot distinguish two unrelated traps with the same
signal; stable invariant IDs are preferred for stateful properties.

## Campaigns

Every generated attempt is a pure function of the root seed, the test name and
the attempt index, so a campaign is the prefix of one deterministic sequence.
`--workers N` (1..64) prepares and executes up to `N` attempts concurrently and
then consumes their outcomes in attempt order: counts, discards, coverage, the
failing attempt and its minimized input are identical for every worker count.
Attempts prepared beyond the stopping point are executed but never counted.
Each execution writes its own control report, so concurrent cases never share a
file. Minimization and corpus replay remain sequential. The re-execution of a
timed-out case suspected of starvation runs with no other execution beside it
and consumes no attempt ("Timeouts and starvation"), so it changes neither the
sequence nor the counts; campaign state does not record it.

`--campaign dir` makes a campaign resumable. After every batch the runner writes
`<dir>/<Test>-<package digest>.json` with the engine and build identity, seed,
input limit, sanitizer mode, next attempt, and the accepted, case, discard and
class counts. A later invocation with the same identity continues from the next
attempt with those counts, so `--runs 1000000` can be split across many jobs
over time; a satisfied campaign does no new work. State from a different build,
test, seed or configuration rejects rather than mixing sequences. Results report
`attempts`, the consumed prefix length including resumed attempts. Sharding
across machines needs no extra mechanism: give each shard a distinct `--seed`.
`--replay` never combines with a campaign.

## Corpus and replay

Failures are atomically saved in `testdata/oak/<TestName>/<digest>.json` with:

- schema and engine versions;
- test name and kind;
- native build fingerprint;
- root seed and attempt;
- maximum input size, native harness capacity (`harness_max_bytes` when a
  selected table raises it), execution timeout, and sanitizer mode (`sanitize`, and
  `sanitizers` when the set is not the default `address,undefined`);
- failure signature and concrete minimized input (JSON base64).
- optional trace schema version, recorded semantic events and truncation flag.

The build fingerprint covers generated C, the harness, native compilation flags,
C compiler version output, and any adapter manifest and object hashes. It is a useful drift check, not an attestation of
all host libraries, environment variables, CPU features, or external effects.
Exact replay still requires preserving the relevant execution environment.

`--replay artifact.json path` accepts the test file or its package directory.
It executes exactly one concrete input and checks
both the build fingerprint and failure signature. A reproduced failure exits
nonzero. Divergence is reported explicitly, including a now-passing input.
Filtering does not change the compiled registration table, so selecting one test
for replay does not itself invalidate a multi-test failure artifact.

New artifacts carry trace version 1. The first 256 events are retained in order;
an additional event sets `trace_truncated` without changing the test outcome.
Each event has `id`, `a`, and `b`; the 64-bit payloads are JSON decimal strings
to avoid precision loss in JavaScript tooling. Events are flushed immediately,
preserving an available prefix after a trap or watchdog termination. Trace
storage shares the existing bounded control report. The terminal prints the
last eight retained events; the artifact and JSON result contain the entire
retained prefix. Successful/discarded cases do not expose traces in results.

Strict replay requires the same trace prefix and truncation flag, even when the
invariant ID matches. This detects observed divergence; it does not prove that
unrecorded behavior or a truncated suffix was identical. Legacy artifacts with
no trace version retain their original input/build/signature replay contract.
A diverging replay reports the index of the first recorded event the observed
trace did not reproduce, with both events; a trace that ends early reports the
missing side. JSON results carry it as `trace_divergence`.

## Table targets

A `Table` target is data-driven conformance: the inputs are not generated,
they are the files of `testdata/oak/<TestName>/rows/`, and each file is one
row. The runner executes the rows once each in file-name order, skipping
directories and dotfiles, and counts each executed row as a case. `--runs`,
seeds, and the failure corpus do not apply to tables. A missing or empty
rows directory produces an error. Each row has the run's `--max-bytes`
limit, which defaults to 256 bytes. For a table with longer rows, set a
larger decimal byte count (up to 1 MiB) in `testdata/oak/<TestName>/max_bytes`
or pass `--max-bytes` for the whole run. The table setting applies only to
that table. An oversized row produces an error naming the row and its limit.

The row's bytes reach the test as the `[]u8` argument. The row format is the
test's own; `import(testing)` provides little-endian readers `test_row_u32`,
`test_row_u64`, `test_row_f32`, and `test_row_f64` at a byte offset, which
trap on a short row, so a row of fixed-width fields is decoded by offset
without a codec. The ordinary `test_check`, `testing_classify`, and
`testing_trace` apply; `test_assume` discards the row.

Failure identity is the row: the result names the failing row (`row` in the
JSON result, `row <file>: <signature>` in the failure text), the saved
artifact carries the row name and the row bytes as its input, and the row is
never minimized (a shrunk row is no longer the row). `--replay` of such an
artifact executes the saved row. Execution stops at the first failing row so
the reported row is the first in name order; name rows so that the order is
the one the table's author wants read first.

Floating-point fields compare by ULP distance or by exact bits, never by
`==`: `test_ulp_distance_f32`/`test_ulp_distance_f64` count the representable
values between two numbers (`+0` and `-0` are one value, two NaNs are at
distance 0, a NaN against a number is the maximum distance),
`test_check_ulps_*(got, want, ulps, id)` fails the row unless the distance
is within `ulps`, and `test_check_bits_*(got, want, id)` demands identical
bit patterns — the check for a bit-exact contract such as the `math`
package's (`20-types.md` §11.3.6). A numeric conformance table produced by
another implementation is therefore a directory of rows and a `Table`
function of a few lines, and its report says which row disagreed.

## Launch targets

A `Launch` target runs kernels (`56-kernels.md`) on both realizations and
holds them to the same bits. Inside it, `test_launch(kernel, grid,
args...)` names a kernel declaration, a `u32` grid, and the kernel's
arguments after the position — views, spans, scalars, and record
parameters as the launch descriptor flattens them:

```oak
LaunchRelu: (): () {
  x: [4]f32 = [-1.0, 2.0, -3.0, 4.0]
  y: [4]f32 = [0.0, 0.0, 0.0, 0.0]
  test_launch(relu, 4, view(&x), span(&y))
  test_check(y[0] == 0.0 && y[1] == 2.0 && y[3] == 4.0, u32(1))
}
```

The launch runs on the **host** first — the C realization, one call per
position in order — so the test's own checks read the host's result, and
the harness records the launch: the kernel and grid, every argument's
bytes before the run, and every span's bytes after, in a sidecar beside
the report. After the case passes, the runner **replays each record on
this machine's GPU** (`56-kernels.md` §9: the Metal framework compiles the
emitted kernels at run time, no Xcode toolchain) with the recorded inputs
and compares: every span must be the same bytes and the fault word zero.
A difference fails the target as `device divergence: launch 2 of axpy:
span y element 1: device 2.75, host 2.5`, the first differing element
spelled in the element's type; a fault the host did not raise fails it
too. The bytes recorded are the host's memory, and the device reads each
element at the size the host gives it (`56-kernels.md` §5), so a kernel
that takes a `Bool`, as a scalar, in a buffer or in a record, is launched
like any other, and a span of no elements is compared as no bytes. The replay covers the launches the host finished: one on which the
host traps ends the case there, with no record, and the device is not
asked whether it faults (`56-kernels.md` §3 names the test that asks). The result carries `launches`, the number recorded, and `device`,
the GPU's name — or `skipped: <reason>` where there is none (not macOS,
no C compiler, no device), in which case the host run alone decides and
the target still passes. `--device=false` records and counts without
replaying. A `Launch` target takes no input and has no corpus; it is a
unit test whose launches are checked twice.

## Trace schema

A package may describe its events in `oak-trace.json` next to its tests:

```json
{"version": 1, "events": {"401": {"name": "command",
  "a": [{"name": "kind", "shift": 32, "bits": 32, "names": {"0": "admit"}},
        {"name": "target", "shift": 16, "bits": 16}],
  "b": [{"name": "ticks"}]}}}
```

Each field selects `(payload >> shift) & mask(bits)`; omitting both takes the
whole payload, and `names` maps decimal values to labels. The schema decodes
terminal output, the `trace_text` array of JSON results, and divergence
reports. It never changes what is recorded, compared, or replayed: artifacts
keep raw events, unknown IDs print raw, and a package without a schema behaves
as before. A present schema must be valid (version 1, u32 event keys,
identifier names, fields inside 64 bits, at most 1 MiB), because decoded output
that silently fell back to raw values would mislead.

Ordinary test runs replay corpus inputs before generating new ones and do not
require the historical build fingerprint: checked-in regressions must survive
source changes. `.bin` files in the same directory are additional raw seeds.
Unknown/malformed artifact schemas, mismatched test identities, and oversized
inputs reject. Commit valuable minimized failures, not random campaign output.

## Fuzzing

`--fuzz` uses deterministic byte insertion, deletion, bit flips, replacement and
fresh-input exploration over corpus/built-in seeds. This portable engine is
mutation fuzzing, not coverage-guided fuzzing. `--runs` is a finite accepted-case
budget, making it usable in CI.

`--fuzz '^FuzzName$' --emit-fuzz-harness path.c` emits one checked translation unit
with `LLVMFuzzerTestOneInput`. Compile it with Clang, in the C dialect of
`oak build` (`90-backend.md` §2b) and with libFuzzer's instrumentation, for
coverage-guided native fuzzing:

```sh
clang -std=c99 -ffp-contract=off -O1 -g \
  -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all path.c -o fuzz
```

Under a later C standard Clang may delete a loop that never ends, and the
fuzzer cannot find the hang. Export
requires one target and refuses to overwrite an existing file. The emitted
harness preserves invariant IDs, skips oversized input, and translates rejected
inputs to a return to libFuzzer. libFuzzer owns its corpus, crash files and
minimization. Copy useful raw crash files into the runner's `.bin` corpus to
reproduce and reduce them with `oak test`.

Trace calls are no-ops in persistent libFuzzer exports. Replay a raw crash input
through the isolated runner to collect a bounded semantic history.

libFuzzer is persistent: all tested state must be constructed/reset inside the
fuzz function. Target-side state must not escape across calls. Avoid nontrivial
resource cleanup obligations around `test_assume` in this mode: rejection uses
a host `setjmp`/`longjmp` boundary. The ordinary isolated runner does not require
persistent-process reset discipline.

## Deterministic event simulation

`SimClock`, `SimQueue`, and caller-owned `SimEvent` storage implement a bounded
discrete-event queue. Scheduling in the past rejects; full capacity returns
false without altering the queue. `sim_next` advances to the earliest event and
uses a choice to select among equal-time events. Removing an event swaps in the
last slot; this deterministic storage order is part of this version's replay
contract. Queue operations are bounded linear scans. Empty dequeue rejects.

Scenario code owns production state, independent models, allowed fault actions,
and invariants. It also owns finite step budgets. The IRQ/timer pilot checks
state transitions and a recovery suffix with explicit progress assumptions.
The host additionally applies a watchdog to runaway test code: the per-case
`--timeout`, under the rule of "Timeouts and starvation".

Packages containing any registered `Sim` test compile with `WithSimulation`.
The compiler checks the complete imported syntax tree before specialization,
including unused functions, generic templates, closures and global initializers.
Unsafe blocks, `Atomic` storage/operations, machine library names, and undeclared
extern functions reject. C scalar conversions and portable SIMD remain available.
This deliberately conservative check also rejects shadowed machine names; it is
a whole-package boundary restriction, not a reachability-based effect proof.
The same profile applies when selecting another test or exporting fuzz code from
that package, preserving replay identities across filtering.

Only the actual imported testing reporter declarations are automatically
trusted. User declarations cannot obtain that trust by copying a reporter name
or symbol. Other foreign boundaries require an explicit native adapter.
No arbitrary clocks, entropy, MMIO, threads or atomics are automatically
intercepted. Integration with the OS's replay/debug event schema remains
future work; simulated storage, crashes and scheduling adapters are below.
Single-thread event interleavings are not an ARM weak-memory model and do not
replace the existing memory-model litmus tests or hardware validation.

## Simulated storage

`SimDisk` and the `sim_disk_*` functions are a deterministic block device for
simulation scenarios: pure Oak in the testing module, over caller-owned
storage, with no native adapter. A device has `blocks × words` `u64` words in
two copies — the volatile copy that reads see while the device is running and
the durable copy that survives a crash — and two provenance flag words per
block, one per copy. `sim_disk_init` sizes and zeroes it; `sim_disk_write`
writes one block from a caller span and marks it dirty; `sim_disk_fsync`
persists every dirty block; `sim_disk_read` copies one block into a caller
span and reports failure; `sim_disk_crash` drops every unpersisted write and
reverts each block to its durable copy and provenance; `sim_disk_restart`
brings the device back.

Faults are explicit actions drawn from the choice tape, never ambient. A
`faults` mask enables them per operation: torn write (a prefix of the block
persists), misdirected write (it lands in another block; the target keeps its
content), dropped write (acknowledged, never landed), lost fsync (acknowledged,
one dirty block stays undurable), bit flip on read (one bit, both copies), and
latent sector error (the read fails until the block is rewritten). One roll in
eight injects a fault, chosen among the enabled kinds that apply; the tape's
exhaustion value never injects one, so a shrunk tape is a run with fewer
faults and strict replay reproduces each one. Every fault increments its
counter on the device and marks the copies it touched: 2 torn, 4 misdirected,
8 stale (an acknowledged write never landed here), 16 corrupted, 32 latent,
with 1 for dirty. `sim_disk_trusted` and `sim_disk_durable_trusted` report a
block with no fault mark on the volatile or durable copy. A clean rewrite
heals the volatile copy; an fsync that acknowledges a stale block makes its
durable copy stale too.

The ledger is the scenario's contract. Durability obligations apply to trusted
blocks; detection obligations — checksums, sequence numbers, epochs — apply to
the rest. The bundled write-ahead-log scenario (`examples/testing`) states the
three a single-disk log can honestly keep: no phantom record unless its block
is untrusted, no record past the last append unless its block is untrusted, and
every acknowledged record on a trusted block is recovered up to the first
untrusted acknowledged block. The second is qualified like the first because
the log truncates by writing blank records over its tail and syncing them: when
the device tears, misdirects or drops such a write, or loses its fsync, the old
record can stay valid in a block the ledger marks, while a log that never
invalidates its tail leaves it in a trusted block and fails. Without faults the
device is exact against a two-copy model.

## Crashes and scheduling

A crash is an event, not a call. `sim_process_schedule_crash` enqueues a
crash and its restart with tape-chosen delay and downtime, as two events of
kinds the scenario names; it schedules nothing when the queue lacks room for
both, so a crash never lands without its restart. The scenario's event loop
dispatches the crash kind to `sim_process_crash` (and, for a device,
`sim_disk_crash`) and the restart kind to `sim_process_restart` followed by
its own recovery code, so recovery runs inside the simulated timeline like
every other action. `SimProcess` records what the scenario must honor: no
operation while down, an epoch per restart (`restarts`), and when it went
down. Overlapping crash windows are the scenario's to collapse.

`sim_schedule_delayed` schedules an event a tape-chosen 0..max delay later
than asked; with `sim_next`'s tie choice this lets the tape reorder events
that were not simultaneous. `SimSched` is a fair scheduling adapter over up
to 32 actors with caller-owned wait counters: `sim_sched_pick` draws the next
actor from the tape among the runnable ones, except that once a runnable
actor has waited `bound` consecutive picks the longest waiter is picked
(ties to the lowest index). Several actors may reach the bound together and
are served one per pick, so a runnable actor waits at most `bound + actors -
2` picks — the fairness assumption liveness invariants rely on, exposed by
`sim_sched_max_wait`. A non-runnable actor is not waiting. The bundled
event-driven log scenario (`examples/testing`) schedules two writers through
the adapter and crashes through the process helper, keeping the storage
invariants above plus fairness.

## Simulated time

Code that reads time reads it through a `time.TimeSource`
(`stdlib/time.oak`, "Time sources"), a record the consumer owns and passes
by span. Who advances it is the environment's decision: a unit test freezes
it (`time_source_fixed`), a simulation drives it (`time_source_sim`, moved
by `time_source_advance` or by the `timesim` package), and the platform
layer refreshes a native one from the operating system (`timenative`, the
only package that admits to a real clock). A source carries the classic
pair: `time_now` is the wall clock and may jump; `time_monotonic` never
decreases, and deadlines are taken against it (`time_deadline`,
`time_expired`). Consumers written this way — timeouts, leases, rate
limiters, retries — are simulation-testable and fuzzable without a test
seam of their own.

`timesim` is the environment side. `timesim_sync(sim, source, clock,
choices, data)` advances the source to the `SimClock` reading (ticks since
the last sync times `tick_nanos`), so the event timeline of the section
above and the consumer's clock agree; `timesim_advance` moves it by a
duration directly; `timesim_ticks` converts a duration back to ticks for
`sim_schedule`. Every advance injects at most one fault drawn from the tape,
one roll in eight among the kinds the mask enables, so a shrunk tape is a
run with fewer faults and strict replay reproduces them:

| bit | fault | effect |
| --- | --- | --- |
| 1 | jump back | the wall clock steps backward, up to a day |
| 2 | jump forward | the wall clock steps forward, up to a day |
| 4 | stall | neither clock advances this step |
| 8 | coarse | the wall clock is quantized to `coarse_nanos` (10 ms by default) |
| 16 | drift | the wall clock runs up to two percent fast or slow against the monotonic one |
| 32 | bound break | the wall clock is stepped beyond the attested error bound while the attestation stands, so the interval reading no longer contains the true time |
| 64 | unattest | the attestation is withdrawn for the step, so `time_interval` refuses |

The ledger (`jumps_back`, `jumps_forward`, `stalls`, `coarsened`,
`drifted`, `bound_breaks`, `unattested`, and `skew`, the wall clock's
total departure from the monotonic timeline) is there for
`testing_classify`. A source may carry an **attested error bound**
(`time_source_attest`); `time_interval` is then the clock-ordered reading
`[wall - bound, wall + bound]`, `time_interval_before` the
definitely-before comparison, and an unattested source makes the reading
refuse (`Err(Unattested)`) so a clock-ordered class never guesses. The
environment alone knows the true time (`timesim_true_now`, the skew-free
wall), and `timesim_interval_honest` says whether a reading contained it:
false exactly after a bound break, which is the fault a clock-ordered
scenario needs to exist. `Oak.TimeInterval` proves the reading honest iff
the departure is within the bound, that definitely-ordered honest
intervals order their true times, and that refusal claims nothing. The law every fault respects is
asserted inside `timesim_advance`: **the monotonic clock never decreases**.
A consumer whose deadlines are monotonic is therefore unaffected by every
fault but the stall, and the stall only delays — which is exactly the claim
its properties should state (a timer never fires early and fires once due;
a lease is never held by two parties; a wall step moves no deadline), as
`examples/timesim` does under every mask, through the event simulator with
crashing clients, and as typed command histories.

The generators bias toward the values that break time code:
`timesim_instant` (the epoch, the range ends, second and day boundaries plus
or minus a nanosecond), `timesim_duration`, `timesim_step`,
`timesim_offset_minutes`, `timesim_civil` (always valid: years 0 and
negative, the century rules, the instant range ends, month ends, February
29) and `timesim_rfc3339`, which writes text for a generated instant and
damages it one time in four so a parser meets the near-valid inputs.
`Instant` and `Duration` are records of one `i64`; a typed command carries
one through a carrier scalar (the example's `Advance: u16` is whole
milliseconds).

## Native code in tests

A module's tests link the native inputs its manifest declares
(`83-modules.md` section 4.6): `oak test` compiles the test binary with the
`link` objects and `framework` names of the module and of every dependency
the package reaches, in the same link order and through the same argument
vector `oak build` uses, so a package whose production code binds externs
against `runtime/libmlrt.a` tests against that archive with ordinary `Test`,
`Property`, and `Table` targets. The objects' bytes join the build
fingerprint, so a replay records which archive the failure was found
against and refuses a different one. Nothing else changes: the Oak program
passes every gate, and the native code is trusted as the module's own source
is, with no determinism claim — a test that depends on native state has to
reset it, or route it through the choice tape, itself.

## Trusted native adapters

`--adapter manifest.json` links a prebuilt native adapter. Where a manifest
`link` line is the module's own statement that an archive belongs to its
build, an adapter manifest is a **separate, pinned assertion of trust** for
`Sim` targets: digests, scalar bindings, and a determinism contract, supplied
per invocation. The two compose — the runner links the module's inputs and
then the adapter's pinned objects — and an adapter whose objects a module
also lists under `link` needs no change; the adapter manifest keeps carrying
the bindings and the identity the replay fingerprint records. The version-1 manifest
requires a name, `deterministic: true`, exact Oak binding names/C symbols, scalar
ABI signatures, and 1..32 `.a`/`.o` objects with SHA-256 digests. Parameters and
results are fixed-width signed/unsigned `c.Int8` through `c.UInt64`; `()` is also
allowed as a result. Pointer/variadic interfaces are intentionally excluded.
`oak_` symbols are reserved for generated code and the testing harness.

```json
{
  "version": 1,
  "name": "my-device-v1",
  "deterministic": true,
  "bindings": [
    {"name": "device_step", "symbol": "device_step_native",
     "parameters": ["c.UInt32"], "return": "c.UInt32"}
  ],
  "objects": [{"path": "build/device.a", "sha256": "<64 lowercase hex digits>"}]
}
```

Object paths resolve relative to the manifest. The runner verifies and snapshots
their bytes before linking. Thin archives, shared libraries and linker scripts
reject; accepted inputs are self-contained archives or ELF relocatable objects,
at most 64 MiB each. Manifest/object identities enter the replay fingerprint;
locator paths do not. Supply `--adapter` again for replay and preserve the original
objects. Replay artifacts never cause automatic native-code loading.

The manifest is an explicit assertion of trust, **not proof of native code's
determinism**. Adapter code must route time/entropy/scheduling through explicit
inputs, reset state for each scenario, and avoid unmodeled host effects. Normal
type/borrow/discipline checks still apply to the Oak program. This is not a
security sandbox or runtime syscall filter.

Fuzz export validates the adapter and records its manifest identity in the C
file; link the pinned objects explicitly when compiling that export. The external
link command and any instrumentation of the adapter are the caller's responsibility.

## Validation

Go tests execute compiled Oak programs for registration, native unit/property/
fuzz/simulation modes, rejection budgets, coverage labels, crash and timeout
isolation, minimization, strict replay, source drift, and corpus reuse. A mutation
test deliberately drops edges arriving while active in the IRQ
pilot and requires the model to detect invariant 2011 with the four-command
counterexample `enable, inject, acknowledge, inject`. Go fuzz targets exercise
reducer invariants and mutation bounds. The dedicated workflow
runs the native Oak examples and a coverage-guided libFuzzer smoke campaign.
`testrunner/theorems_test.go` pins the loader shared with `oak prove`, the
listing of a test file's theorems, and the line a run ends with.
`testrunner/notrun_test.go` holds each line of "What a run does not
register", each name and each selection that gets none, and the refusals
of a declaration with their words; `test_theorem_count_cli_test.go` holds
the theorems a run lists and counts to the ones `oak prove` of the same
directory discharges.

## Stateful command properties

A `GeneratePropertyName(data: []u8): ()` companion in a `*_test.oak` file
opts `PropertyName` into concrete command histories. `GenerateSimName` works the
same way for `SimName`. Companions are not separately registered tests. Unit and
fuzz targets cannot have companions in this version. A companion without a
registered target, one of a target that is neither a `Property` nor a
`Sim`, and one with another signature reject with the file, the line and
the companion's name.

Use `TestChoices` to select legal operations against an independent model, then
emit each operation with `testing_command(TestCommand { kind: ..., target: ...,
value: ... })`. Emit at most `testing_command_limit()` commands, which is
`min(256, --max-bytes / 12)`. Exceeding the limit or emitting during execution is
a harness error. Generation runs in its own isolated process; target execution
starts in a fresh process. Generator discards consume the discard budget.

The target receives concrete commands, not the generator's random tape.
`test_command_count(data)` validates alignment; `test_command_at(data, index)`
decodes a command. Validate the **entire** history against model preconditions
with `test_assume` before exercising the implementation. Reject unknown kinds,
invalid identifiers and missing prerequisites. Then reset the model and compare
each real operation with its model transition. Domain structs/enums can be
mapped to this fixed three-word carrier; arbitrary type derivation is not yet
provided. Share one legality predicate between the generator and the target so
the generator never emits a history the target would reject.

Shrinking deletes whole commands and reduces unsigned target/value fields,
repeating both passes until a round makes no progress or the budget ends, so a
command made redundant by a smaller field is removed too. Kinds remain fixed. A candidate is retained only when execution reports the
same invariant. Model preconditions therefore preserve dependencies: deleting
a create operation must invalidate a later use of that object. The reducer does
not infer references or rewrite IDs. Its bounded greedy search does not promise
a globally minimal history.

Artifacts record `input_format: "commands-v1-u32x3le"` and the concrete input as
three little-endian u32 words per command. JSON results include decoded commands;
terminal failures print them. Corpus runs, shrinking and strict replay bypass
generation entirely. Raw `.bin` corpus entries must already have this encoding;
JSON corpus entries must match the input format. Trace replay retains the same
build and semantic-trace checks as byte properties. A generator failure is a
harness error, not a minimized target counterexample.

### Typed commands

A command sum type derives its generator, carrier encoding, and decoder
(`83-modules.md` section 6.6): each variant carries Unit, one carrier scalar
(`u8`, `u16`, `u32`, `Bool`), or a closed record of at most two carrier
scalars. The type's own package declares:

A command scalar may be a refinement of `u8` or `u16` (`Slot: type = u8
where value < u8(4)`, `20-types.md` §12), alone or as a record field: the
generator draws the base from the tape and scans forward, wrapping, to the
first value the predicate admits (deterministic; a zero tape lands on the
smallest admitted value; a refinement that admits nothing traps at the
construction), the encoder packs the base word, and the decoder refuses a
word the predicate rejects with `None` before constructing `Slot(v)`. A
`u32` base is refused, since the scan would be unbounded in practice. This
is the same domain a protocol's refined payload carries (`112-protocols.md`
§1).

A protocol declaration's step type (`112-protocols.md`) satisfies this shape, so
a generated history can be a sequence of protocol steps with the projected
`name_legal` as the generator's legality predicate and `name_next` as the model.

```oak
SleepArg: type = struct { task: u8, ticks: u8 }
Cmd: type = Admit: u8 | Sleep: SleepArg | Tick
cmd_generate: (choices: [*]TestChoices, data: []u8): Cmd = derive.test_generate
cmd_encode: (v: Cmd): TestCommand = derive.test_encode
cmd_decode: (command: TestCommand): Option[Cmd] = derive.test_decode
```

`test_generate` draws the variant with `test_range` and each scalar from its
full range; `test_encode` packs the variant index as `kind`, the first scalar
as `target`, the second as `value`, with unused words zero; `test_decode`
accepts exactly the encodings `test_encode` produces (range-checked, unused
words zero) and returns `None` otherwise. The encoding is injective and
canonical, so the command reducer moves through decodable commands toward the
smallest payloads, and a target that rejects `None` with `test_assume` never
executes an undecodable history. `Option` requires `import(std)`. Any other
payload shape rejects (`OAK-M0203`); a wrong signature rejects (`OAK-M0202`).
Model preconditions and legality remain the author's: derivation supplies the
plumbing, not the semantics.

`examples/testing/irq_test.oak` contains `PropertyIrqCommands`: acknowledgement
is legal only in a deliverable model state and EOI only in an active one. The
Go mutation test injects the lost-edge bug into a nine-command legal history and
requires the reducer to reach exactly `enable, inject, acknowledge, inject`;
every intermediate candidate that removed the enabling command was rejected by
the target's preconditions rather than accepted as a spurious shorter failure.
A Go fuzz target checks that command minimization preserves alignment, never
introduces a command kind, never grows, and never loses a reported failure.

## Foreign targets under an emulator

`oak test --target os/arch` builds the test harness for the target through
the toolchain `oak build --target` resolves and, when the tooling has a
user-mode emulator for it (`qemu-<arch>`, or `OAK_EMULATOR` with
`OAK_EMULATOR_ARGS`; `90-backend.md` §2a), runs every case under it; the
results are the program's. Without an emulator the build is the verdict
(`built`, not run), as before. The emulated processor is the one the
dispatch probe sees: under `OAK_EMULATOR_ARGS="-cpu max"` an AArch64
binary finds SVE and SVE2, so a dispatched function's realization is
selected — and its claim checked (`93-simd.md` §6.2) — from a test on a
host that lacks the feature. `testrunner/emulator_test.go` runs a
`linux/riscv64` package under `qemu-riscv64` where one is installed.
Every case is an emulator process of its own (no resident worker), and the
processor time that classifies a timeout is the emulator's ("Timeouts and
starvation").

## The testing packages

`import(testing)` stays the root: checks, the choice tape and its primitive
draws, typed commands, the event queue, the simulated disk, crashes, and the
fair scheduler, exactly as the sections above specify. A family of library
packages builds on it. Each is imported by its quoted path beside the
bootstrap import — `import(testing)` and `import("testing/property")`
coexist, the bare form naming the bootstrap module and the quoted paths
naming entries of the standard library's package table — and its members are
qualified by the last path element (`property.range`). None allocates;
storage is the caller's; nothing existing changes.

| Package | Reach for it when | What it is |
| --- | --- | --- |
| `testing` | always | checks, the tape, commands, event queue, disk, crashes |
| `testing/iotest` | a byte-stream test needs an exact sequence of short transfers and stops | scripted in-memory reader and writer |
| `testing/property` | a test needs generated values or states an algebraic law | generators over the tape, law checks |
| `testing/differential` | two implementations must agree | first-divergence comparison helpers |
| `testing/simulation` | nodes exchange messages, threads interleave, or a concurrent history needs an oracle | simulated network, schedule exploration, linearizability checker |
| `testing/emulation` | code depends on a service | toolkit for faithful in-memory realizations of a port, and one emulator |
| `testing/hypothesis` | a stateful API has a model | the two loops of a rule-based state machine over typed commands |
| `testing/fuzz` | a `Fuzz` target assembles structured input | two helpers; fuzzer bytes are already a tape |
| `testing/stress` | the interleavings must be the machine's | start barrier, per-thread history logs, jitter, for a C or Go thread harness |

Three of these are thin on purpose. `testing/fuzz` is two functions, because
a fuzz target's `data` under a `TestChoices` cursor *is* a choice tape: the
generators of `testing/property` decode fuzzer bytes as they stand and one
harness body serves a `Property` and a `Fuzz` target. `testing/hypothesis`
is two functions, because the runner already generates command histories,
shrinks them with preconditions intact, enforces the discard budget, replays
corpus examples first, and reproduces a saved failure. `testing/stress` is
the Oak half of a harness whose threads another language starts. What the
runner does not provide, the packages do not pretend to: there is no
targeted search (no feedback channel from a case to the next case's
generator), no required coverage percentage beyond `--cover id:count`, and
`oak test` runs one backend — the C backend — per invocation.

### Scripted byte streams

Import `"testing/iotest"` for `iotest.read(state, plan, input, dst)` and
`iotest.write(state, plan, capture, src)`. Each endpoint starts with a
zero-initialized `[1]iotest.Script`. Its `position` counts bytes moved,
`step` counts instructions consumed, and `ended` records EOF. Keep the same
state, plan, and input or capture buffer across calls. Each test can use its
own local storage. There are no host calls or allocations.

A nonempty request consumes one instruction while the endpoint is live and
the plan has entries. The instruction's count caps this call. Unused count
expires at the end of the call. The endpoint moves the smallest of that
count, the request length, and the remaining backing storage. It preserves
the instruction's status and cause. If a `Ready` instruction needs more
bytes than storage permits, the endpoint reports `End` with the count that
fit. An explicit `Ready(0)` on a nonempty request lets tests exercise the
stream helpers' stalled-read or stalled-write handling.

Once the plan runs out, the endpoint services the full request up to the
remaining space. An exact fit is `Ready`. EOF is sticky. Every empty
request returns `Ready(0)` and preserves the entire state, including EOF.
Retrying a `Blocked`, `Canceled`, `Failed`, or `Stalled` call begins at the
next instruction and the first untransferred byte.

```oak
state: [1]iotest.Script
plan: [2]stream.Transfer = [stream.blocked(u32(2)), stream.ended(u32(1))]
out: [4]u8
first: stream.Transfer = iotest.read(span(&state), view(&plan), str_bytes("abcd"), span(&out))
last: stream.Transfer = iotest.read(span(&state), view(&plan), str_bytes("abcd"), span(&out)[first.count:u32(4)])
```

Here `out` begins with `abc`. The first call blocks after `ab`, the second
ends after `c`, and `d` stays unread. To exercise a consumer's usual read
or write loop, pass it a callback capturing the script and plan.
Lean proves the exact bytes transferred and the contents preserved outside
the transferred interval for both operations in the extracted array model.
[Runnable retry, property, simulation and fuzz tests](../../examples/testing/iotest/script_test.oak) · [Proofs](../../spec/lean/Oak/Stdlib/IOTestLaws.lean)

### Generators

The runner minimizes the tape, never the value ("Choice tapes and property
testing": chunks are deleted, bytes lowered, and a candidate is kept only if
it is shorter or lexicographically smaller and fails the same way). The
generators of `testing/property` are therefore written to one rule: **a
smaller tape is a simpler value**.

- Draws read their bytes most significant first (`word`, four bytes;
  `wide`, eight), so the lexicographic order of one draw's bytes is the
  numeric order of the word, and a range scales the word — `scale(w, n)` is
  `floor(w * n / 2^32)`, monotone and onto — instead of reducing it modulo
  the width.
- A draw is all or nothing: with fewer bytes left than it reads, it yields
  zero and exhausts the tape. A tape cut short inside a draw therefore
  stands for the simplest value, not for a coarser one, and deleting the low
  bytes of a failing draw is not a smaller failure. This is what lets byte
  lowering reach the exact boundary: a property that fails above 1000 over
  `range(0, 100000)` minimizes to 1001.
- An exhausted tape is every generator's simplest value: the low end of a
  range, zero, `false`, `+0.0`, the identity permutation, the empty subset,
  the sorted sequence, undamaged text.
- A biased generator's selector byte orders its classes from simple to wild.
  `biased(bits)` and the `any_*` integers draw a small value (below 256) 3
  times in 8, a boundary 2 in 8 — `2^k - 2 .. 2^k + 1` for `k` in `0 ..
  bits`, wrapped: 0, 1, 2, every power of two and its neighbors, the maximum
  and the value below — and uniform bits 3 in 8; the signed forms are the
  ZigZag reading. `any_f64`/`any_f32` draw a small whole number, one of
  sixteen specials (both zeros, ±1, the subnormal and normal range ends, the
  neighbors of one, the infinities, quiet, signaling and negative NaNs with
  payloads), or raw bits, at the same rates.

Minimality is in tape order, so it is the tape that is minimal: a sort that
drops duplicates is reported on `[1, 0, 0]` (a length draw and one element;
the zeros are the exhausted tape) rather than on `[1, 1]`, whose tape is
longer. Two equal nonzero draws cannot be lowered together by a reducer that
lowers one byte at a time; a failure that needs them keeps their value.

The primitive `test_u32`/`test_range` remain little-endian and modulo for the
scenarios that replay against them; new generators use the ordered draws.
Sequences are filled into caller storage (`fill_bytes`, `fill_range`,
`ascii`, `utf8`, `utf8_damaged`, `permutation`, `ascending`,
`nearly_ascending`, `shuffle[T]`, `subset[T]`) with the length drawn first
by `range`; `budget(choices, data, unit, max)` sizes a collection by what
the unread tape can pay for, so sizes grow with the runner's tape length and
shrink with it. Records are composed by drawing their fields. Laws are one
check each over pure functions: `law_round_trip`, `law_idempotent`,
`law_commutative`, `law_associative`, `law_monotone`.

### Differential checks

`testing/differential` reports the first divergence between two
implementations: `check_equal[T](got, want, id)` for results in storage,
`check_agree` for a function against a reference, `check_batch_map` for a
batch (SIMD, bulk) result against the scalar function mapped over the
input, `check_bulk_fold` for a bulk result against the fold of the
single-element step, `check_ulps_f64`/`check_ulps_f32` for float results
within a tolerance in units in the last place, and `unordered_equal[T]` for
results equal as multisets. A failing check first records a trace event
with the check's id whose `a` is the index of the first difference and
whose `b` packs the two lengths, so the report, the artifact, and strict
replay name it. Float results are compared with the ulp checks or by bits,
not by the generic `==` helpers (NaN is not equal to itself). Comparing
backends is outside a test: `oak test` compiles through C only, and the
interpreter is compared by pinning one constant on both sides, as
`compiler/e2e_testing_simulation_test.go` does. A foreign reference is an
extern under the rules of "Native code in tests".

### Simulated network

`simulation.Net[N, CAP, W]` is one value the test owns: `N` nodes addressed
by index, at most `CAP` messages and timers in flight, `W` bytes per
message. `net_send` applies the link's faults and queues the message;
`net_timer` wakes a node later; `net_step` advances by one event and
returns it: `DELIVER` (the body copied to the caller's buffer), `TIMER`,
`CRASH`, `RESTART`, `PARTITION`, `HEAL`, or `IDLE`. The test's loop runs
the receiving node's handler and resets a crashed node's volatile state;
the scenario owns its node state, its model, and its step budget, as with
the event queue.

Faults are explicit and drawn from the tape; an exhausted tape draws none.
`net_init(net, kinds)` enables kinds from a mask — draw it with
`test_swarm_mask(choices, data, NET_KINDS)`:

| bit | kind | effect |
| --- | --- | --- |
| 1 | loss | every link drops one message in eight (`net_set_loss` gives a link its own rate in 256ths) |
| 2 | duplicate | one send in eight is queued twice — never more than twice |
| 4 | reorder | each copy is delayed one tick plus a geometric tail of up to 32, so order of arrival is not order of sending |
| 8 | partition | one step in sixteen the nemesis may cut a random two-sided partition, cut one direction of one link, or heal every link |
| 16 | crash | the nemesis may crash a node (while fewer than half, and at least one, are down) or restart one |

Messages due at the same time are ordered by the tape. A message is
dropped when its link is cut at the send or at the delivery, or when the
receiver is down at the delivery; a timer is never lost or delayed and dies
with its node's crash. `net_cut`, `net_heal`, `net_crash` and `net_restart`
are the same actions for a test that pins a schedule. The ledger (`sent`,
`delivered`, `lost`, `severed`, `duplicated`, `overflowed`, `crashes`)
balances: `sent + duplicated = delivered + lost + severed + overflowed +
in_flight` for messages.

`net_quiesce` ends the fault phase: no kind stays enabled and every link
is whole and lossless; later steps restart the nodes that are down, then
deliver what is in flight, then report `IDLE`. That is the declared
fairness assumption of a liveness check: `test_liveness(converged, id)`
after quiescence claims the protocol converges once faults stop.

Storage is laid out for the scan: delivery times are one dense array (a
free slot holds the maximum), so finding the next event reads timestamps
only; headers and bodies are touched for the chosen slot; free slots are
an `intrusive` forward list. A `Net[N, CAP, W]` occupies `32 * CAP + CAP * W + N * (2 *
N + 5) + 68` bytes, rounded to eight. The scan is linear in the high-water
mark of slots in use.

A run is a function of the tape, and the compiled and interpreted
realizations produce the same digest of the same run
(`compiler/e2e_testing_simulation_test.go`).

### Schedule exploration

Code under test is written as step machines: each logical thread's program
counter lives in the test's state, one step is one atomic action, and the
loop asks which thread steps next, passing the set of enabled threads as a
bit mask (a thread waiting on a condition is not enabled). No enabled
thread while some have not finished is a deadlock or a lost wakeup, which
the test reports.

- **Bounded preemption** (`sched_init(sched, threads, preemptions)`,
  `sched_pick`): the running thread continues until it blocks or finishes,
  except that the tape preempts it one step in four while the budget lasts.
  A zero tape preempts nowhere, so a failing schedule shrinks toward fewer
  preemptions (iterative context bounding, Musuvathi and Qadeer, PLDI 2007).
- **PCT** (`sched_init_pct(sched, choices, data, threads, depth, steps)`):
  random priorities and `depth - 1` priority change points in `steps`
  steps; the highest-priority enabled thread runs. One run finds a bug of
  depth `d` among `n` threads with probability at least `1 / (n *
  k^(d-1))` for runs of `k` steps (Burckhardt et al., ASPLOS 2010,
  Theorem 1).
- **Exhaustive** (`Explore`, `sched_pick_all`, `explore_next`): every
  schedule within the preemption budget, depth first. `explore_choose(ex,
  n)` enumerates any other bounded choice the same way; a run of more than
  256 choices sets `truncated`, which a test checks rather than pass an
  incomplete enumeration.

Interleavings are sequentially consistent; weak-memory reorderings are the
memory model's (`66-memory-model.md`). **Atomics are not intercepted here**:
a package with `Sim` targets rejects `Atomic` storage and operations
("Deterministic event simulation"), and no native build mode routes an
`atomic_*` builtin through a scheduler. Real lock-free Oak code is
schedule-tested by a concurrent test ("Concurrent tests", above), which
runs it under every schedule on the checked interpreter, and run on real
threads (below).

### Linearizability

`History` holds up to 64 operations (`thread`, `kind`, `arg`, `ret`, the
invocation and response times, and a `key` and an `outcome`, below). Under the scheduler a test records
with `invoke` and `respond`, which stamp a logical clock; from real
threads the per-thread logs of `testing/stress` are merged with
`history_add`. `linearizable(history, linearizer, init, model, budget)`
decides whether some order of the operations keeps every pair in which one
responded strictly before the other was invoked and is a run of the
sequential `model` — a pure function from a `u64` state and an operation
to the next state, or `None` when the recorded result is not allowed there
— by the Wing and Gong search with Lowe's memoization of (linearized set,
state) configurations. It returns `LINEARIZABLE` only with a witness order
that `witness_valid`, a direct check of the definition, accepts;
`VIOLATION` only when the search space is exhausted; `UNKNOWN` when the
step budget ran out. `check_linearizable` fails on anything but
`LINEARIZABLE`. An operation that never responded may take effect or not.
Operations whose times touch are concurrent, so a coarse clock can hide a
violation but not invent one. On `VIOLATION`, `stuck` is the longest
partial linearization reached — where to look, not a minimal window.

**Outcomes.** An operation carries how it ended (`Op.outcome`).
`simulation.OK` (the default of `invoke`): it took effect and `ret` is its
result. `simulation.FAILED` (`respond_failed`): it is known not to have
taken effect — a refused request, an aborted transaction. It stays in the
history as a record; no checker places it, shows it to a model, waits for
it, or orders anything after it, and a witness that contains it is
refused. `simulation.INDETERMINATE`: the caller gave up without learning
— the operation may have taken effect at any time after its invocation,
including after the caller stopped waiting, or never. It is treated as an
operation that never responded, whatever time it carries, and reaches the
model as a pending one. A failure is a claim the recorder must be able to
make: an error whose effect is not known (a timeout, a broken connection)
is indeterminate, not failed, and recording it as failed can hide a
violation.

**Keys.** `Op.key` names the object an operation acts on (`invoke_key`;
`invoke` uses key 0). `linearizable_per_key` checks each key's operations,
in history order, against the model of one object from `init`, with
`budget` steps a key. Linearizability is local (Herlihy and Wing 1990,
Theorem 1): the history is linearizable exactly when every object's
sub-history is — provided the objects are independent, which is the
caller's declaration about the model. A model with an operation that
reads or writes more than one key must be checked whole. The result is
`VIOLATION` if some key's operations are not linearizable (`key` in the
`Linearizer` names it), else `UNKNOWN` if some key's search ran out of
budget, else `LINEARIZABLE`; no single witness order is produced. The
search is exponential in the operations open at once on one object, so a
keyed history the whole-history search cannot finish is decided key by
key: sixty operations on six registers with fifty-four writes open at once
are decided in about twelve thousand steps key by key, and are undecided
after two million steps as one history (`benchmarks/testing`, `keyed/*`).

**Bounds.** A `History` holds 64 operations in all, keyed or not, and a
search places at most 64: the placed set is one `u64`, which is also half
of a memo entry. The bound was not lifted. Per-key checking removes the
cost that made 64 operations too many to search, not the capacity of the
record; a test that needs more operations records several histories.

### Real threads

Oak starts no threads. A stress test is a C or Go harness that owns the
storage, starts the threads, and calls exported Oak loops
(`compiler/e2e_rings_test.go`). `testing/stress` is the Oak side every
such harness needs: `Gate` (workers `gate_arrive` and spin; the harness
`gate_release`s them together), `ThreadLog` (sixteen operations per
thread, aligned to 128 bytes so recording writes no line another thread
touches — a shared log or logical clock would order the threads and hide
the race under test), `begin`/`end` with timestamps from the harness's
monotonic clock, `jitter` (a pause from a per-thread seed), and `collect`
into a `History`. Compile the harness with `-fsanitize=thread -g -O1` as
well: ThreadSanitizer reports data races no history shows.

### Emulation

A mock scripts expected calls and canned answers; it has no semantics, so
it cannot find anything. An emulator is a faithful in-memory realization
of a dependency's port (`120-io.md` §1): real semantics, nondeterminism
from the tape, the faults the real thing produces, and a record of what it
was asked. `testing/emulation` is the toolkit:

- `Log[CAP]` records calls (`record`), answers assertions after the fact
  (`count_of`), and replays (`replay` returns the recorded result when the
  next call is the recorded one, `None` when the program diverged from the
  recording).
- `Faults` is a fault plan consulted by `fault` at each point the
  dependency could fail: `faults_at(k, code)` fails the k-th such call —
  looping k until a run injects nothing visits every single-fault
  execution — and `faults_random(rate, code)` fails at a tape-drawn rate.
- `check_conforms(got, want, id)` is the conformance relation: two
  realizations driven by one script answered the same calls with the same
  results, call for call. An adapter records only what the port specifies
  and normalizes what it leaves open. This is what keeps an emulator from
  drifting from the realization it stands in for.

The package ships one emulator built this way, an at-least-once message
queue (`Queue[CAP, W]`: `queue_send`, `queue_receive` with a visibility
timeout, `queue_ack`; early redelivery from the tape).

### Validation of the packages

A testing library is tested by finding bugs. Each directory under
`examples/testing/<package>` holds correct implementations and, behind the
`PLANT` constant of its `plant.oak`, deliberately buggy twins;
`testrunner/testing_packages_test.go` requires the correct twins to pass,
every planted bug to be found within its budget by the stated check and
shrunk to the stated counterexample where one is known, and every failure
to reproduce exactly from its saved artifact. The linearizability checker
agrees with a brute-force checker written from the definition on all
16,860 register histories of up to four operations and on random histories
of up to six (`examples/testing/simulation/linearizable_test.oak`).
`stdlib/README.md` records the table and the budgets;
`stdlib/VERIFICATION.md` records what is proved and what is not.
