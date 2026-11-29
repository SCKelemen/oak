# Byte streams: transfers, the in-memory realization, and bounded helpers

Status: normative for the `stream` package; a first increment, marked
direction in `STABILITY.md`. The package, its in-memory realization, the
progress and copy machines, `read_limited`, `write_limited`, `read_full`,
`write_all`, `copy`, and the transfer-returning operations of `streamnative` and `streamsim` are
implemented. A port in the sense of `120-io.md` is proposed in §8.

## 1. Position

`stream` is the contract between a consumer of bytes and whatever supplies
or accepts them: what one read or one write reports. It is the service
contract of `75-standard-library.md` §6 for sequential bytes, and it is
freestanding: `stdlib/stream.oak` imports nothing, declares no effect,
allocates nothing, and keeps no package state. The realizations depend on
it and never the reverse:

| Realization | Package | Environment | Effects |
| --- | --- | --- | --- |
| In-memory | `stream` (`read`, `write`, `read_at`, `write_at`) | freestanding | none |
| Simulated | `streamsim` (`streamsim_read`, `streamsim_write`) | capability (the choice tape) | none |
| Native | `streamnative` (`streamnative_read`, `streamnative_write`) | target | `Host.Read`, `Host.Write` |

It is a different thing from the `io` port of `120-io.md`. `io` is not a
package: no `stdlib/io.oak` exists and `io` is not a key of
`stdlib.Packages`. It is a *port path* that resolves only through a
manifest's `replace io => iosim | ionative` (`83-modules.md` §4,
`compiler/modules.go` `stdlibReplacement`), which loads the named
realization's source under the path `io`; without the directive
`import("io")` does not resolve. That port provides completion rings for
positioned file operations. `stream` provides sequential transfers and direct access to caller-owned
memory at a byte offset.

The older cursor operations of the two edges (`streamnative_fill`,
`streamnative_drain`, `streamsim_fill`, `streamsim_drain`) are unchanged.
They report an `i64` in which zero means either the end of the input or a
full buffer and a negative count is a failure; the transfer operations
report the same events as named statuses over the same hooks.

## 2. Transfers

```oak
import("stream")

pub Status: type = Ready | End | Blocked | Canceled | Failed | Stalled
pub Transfer: type = struct { count: u32, status: Status, cause: i32 }

pub ready: (count: u32): Transfer
pub ended: (count: u32): Transfer
pub blocked: (count: u32): Transfer
pub canceled: (count: u32): Transfer
pub failed: (count: u32, cause: i32): Transfer
pub stalled: (): Transfer
pub is_ready: (status: Status): Bool
```

A read is asked for `len(dst)` bytes and a write is offered `len(src)`
bytes. Either answers with one `Transfer`: `count` bytes moved, then
`status`. Progress and status are one value on every outcome
(`75-standard-library.md` §8, §13); no status is encoded as a count.

| Status | Meaning | Count |
| --- | --- | --- |
| `Ready` | The stream may move more. | At least one for a non-empty request; zero only for an empty request. |
| `End` | No byte will move after these: the input is exhausted, or the sink is full or closed. | The bytes moved before the end, possibly zero. |
| `Blocked` | Nothing more can move until the caller waits. | The bytes moved before blocking. |
| `Canceled` | The operation was withdrawn. | The bytes moved before cancellation. |
| `Failed` | The stream failed; `cause` is the realization's code, not zero where the realization has one. | The bytes moved before the failure. |
| `Stalled` | Zero progress on a non-empty request with no reason given. | Zero. |

Rules every realization satisfies:

1. `count <= ` the request's length.
2. The `count` bytes are committed: a read has written exactly `dst[0:count]`
   and left the rest of `dst` unchanged; a write has taken exactly
   `src[0:count]`, in order. No outcome loses or repeats a byte.
3. An empty request is `Ready` with zero, observes nothing, and has no
   effect — it does not consult the source, cross a host boundary, or draw
   from a tape.
4. `Ready` with zero on a non-empty request is not a legal answer. A
   realization that has nothing to say reports `Stalled`; the machines of
   §4 rename an illegal `Ready` zero to `Stalled`, so zero progress always
   has a name and no retry loop spins.
5. `End` is permanent for sequential reads from that source. The last bytes and the end may arrive in
   one transfer or in two; a consumer accepts both.
6. `cause` is zero unless the status is `Failed`.

Statuses are named for the consumer's decision, not the host's errno:
retry (`Ready`), stop (`End`), wait (`Blocked`), abandon (`Canceled`),
report (`Failed`), and a defect to report (`Stalled`). A realization that
cannot block or be cancelled never returns those two.

## 3. The in-memory realization

```oak
pub read: (position: [*]u32, src: []u8, dst: [*]u8): Transfer
pub write: (length: [*]u32, dst: [*]u8, src: []u8): Transfer
```

A reader is a position in a byte view; a writer is a length in a byte
span. Each is one `u32` the caller owns, held in a one-element span, zero
at the start. The storage is named on every call, so no state holds a
borrow. A callback can capture this scalar span or a span of named plain-data
records such as `streamsim.StreamSim` (`60-effects-allocation.md` §11).

- **Meaning.** `read` copies `n = min(len(dst), len(src) - position)` bytes
  of `src` from `position` into `dst[0:n]` and adds `n` to the position.
  `write` copies `n = min(len(src), len(dst) - length)` bytes of `src` to
  `dst[length:length + n]` and adds `n` to the length. Each returns `Ready`
  with `n` when the whole request was met and `End` with `n` when the view
  ran out or the span filled first. A request that exactly reaches the end
  is `Ready`; the next non-empty request is `End` with zero.
- **Failure.** None is recoverable. `len(position) != 1`,
  `position[0] > len(src)`, and the writer's equivalents are caller
  defects and trap by assertion before anything is written.
- **Storage.** `src` is read-only; `dst` is written only in the range
  above; the state word is the only other store. No allocation, no copy
  beyond the `n` bytes, no retained borrow.
- **Effects.** None.
- **Cost.** `O(n)` time and constant auxiliary storage. Each operation forms
  one checked window and copies up to the shorter of the two lengths.
  Both byte accesses compile to direct indexing in the emitted C (§7).
- **Determinism.** A function of its arguments.
- **Concurrency.** Single caller; the spans are exclusive borrows.
- **Security.** The cursor must fit the backing storage. The window bounds
  the copy count by the remaining capacity, so advancing the cursor fits
  in `u32`. No side-channel claim.

### 3.1 Reading a length-delimited region

`read_limited(remaining, from, dst)` gives a consumer access to a prefix of
a shared source. Initialize the one-element `u64` span to the declared byte
length and reuse it across calls. The helper holds no reference to the source
and reads directly into the caller's destination.

```oak
remaining: [1]u64 = [1024]
chunk: [4096]u8
t: stream.Transfer = stream.read_limited(span(&remaining), read_stdin, span(&chunk))
```

| Condition | Result |
| --- | --- |
| Empty destination, including an exhausted limit | `Ready(0)`. The source receives no call. |
| Nonempty destination with zero remaining | `End(0)`. The source receives no call. |
| Bytes remain | One call offers exactly `min(remaining[0], len(dst))` bytes. A valid count reduces the remaining budget by that count. |
| The source stops after delivering bytes | The returned transfer keeps both the count and the source's status and cause. A short source leaves a positive remainder. |
| The source returns `Ready(0)` on a nonempty offer | `Stalled(0)`. The budget stays intact. |
| The source reports more than it was offered | `Failed(0)` with cause zero. The budget stays intact. Treat the callback's output for that call as unconfirmed. |

A successful read that uses the last byte keeps its source status. A subsequent
nonempty call returns EOF even if the underlying source already has the next
message waiting. An application may retry a stopped source by passing the
same counter back. A callback can capture a local in-memory cursor or call
a native reader. The adapter uses constant space and performs no payload copy.
[Framed CRC-32C example](../../examples/io/framecrc/main.oak) · [Replayable tests](../../examples/io/framecrc/tests/limited_test.oak)

### 3.2 Reading and patching memory by offset

```oak
pub read_at: (src: []u8, dst: [*]u8, offset: u64): Transfer
pub write_at: (dst: [*]u8, src: []u8, offset: u64): Transfer
```

Offsets are relative to the start of the supplied view or span. Both
operations use constant working storage and leave sequential cursors alone.
A read copies into the start of `dst`. A write updates the existing bytes
of `dst` starting at `offset`. The transferred length is the smaller of the
request length and the number of bytes available from that offset. Each
operation takes O(bytes transferred) time and touches only the reported
destination range.

A full transfer, including an empty request at any offset, returns
`Ready(count)`. A short transfer returns `End(count)`. At or beyond the end
of the backing storage a nonempty request returns `End(0)`. These rules
apply to every `u64` offset. An end reported at one position permits a
subsequent access at any other position. Both operations return cause zero.

### 3.3 Writing a length-delimited region

```oak
pub write_limited: (remaining: [*]u64, into: ([]u8) -> Transfer, src: []u8): Transfer
```

Initialize the one-element counter to the frame length and keep it across
calls. An empty input returns `Ready(0)`. A nonempty input with zero budget
returns `End(0)`. Both cases bypass the sink. Any other call lends the sink
exactly the first `min(remaining[0], len(src))` bytes in one callback.

The adapter subtracts the accepted count and preserves the sink's status
and cause, including a stop on the last byte. A sink that accepts the whole
offered prefix can return `Ready` even when the original input was longer.
Advance by the returned count before retrying or starting the next frame.

On a nonempty offer, `Ready(0)` becomes `Stalled(0)`. A count larger than
the offer returns `Failed(0)` with cause zero. Both leave the budget intact.
The adapter takes constant time and space in addition to the sink's work,
borrows the input directly, and retains no buffer.

## 4. Bounded helpers

### 4.1 The progress machine: `read_full` and `write_all`

```oak
pub Progress: type = struct { done: u32, goal: u32, status: Status, cause: i32 }

pub begin: (goal: u32): Progress
pub pending: (p: Progress): Bool      // status is Ready and done < goal
pub rest: (p: Progress): u32          // goal - done: the next request's length
pub complete: (p: Progress): Bool     // done == goal
pub advance: (p: Progress, t: Transfer): Progress
pub resume: (p: Progress): Progress

pub read_full: (from: ([*]u8) -> Transfer, dst: [*]u8): Progress
pub write_all: (into: ([]u8) -> Transfer, src: []u8): Progress
```

`Progress` is the whole state of filling a destination or emptying a
source: `done` of `goal` bytes and the status of the last transfer. The
loop is the same for both directions and for every realization:

```oak
p: stream.Progress = stream.begin(len(dst))
while stream.pending(p) {
  part: [*]u8 = dst[p.done:p.goal]
  p = stream.advance(p, some_read(part))
}
```

`read_full` and `write_all` are that loop with the operation as a function
value. The result has `done == goal`, or the exact shortfall `rest(p)` and
the status that stopped it; bytes `[0, done)` moved in order, exactly once.

`advance` is total and pure. For a transfer answering a request of
`rest(p)` bytes:

- `count <= rest(p)`: `done` grows by `count`; the status and cause are the
  transfer's, except that `Ready` with zero becomes `Stalled`.
- `count > rest(p)`: a realization defect. `done` becomes `goal`, the
  status `Failed`, the cause zero. The count is clamped so that `done`
  never exceeds `goal` and an index derived from it never leaves the
  storage.

The policies `75-standard-library.md` §13 requires:

- **Termination.** Every `advance` strictly increases `done` or leaves a
  status other than `Ready`, so a loop over `pending` makes at most `goal`
  requests against any realization, including one that answers `Ready`
  with zero forever (one request, then `Stalled`). The bound is a property
  of the machine, proved in `StreamLaws.lean`; it is not the syntactic
  `counter < bound` shape, so the discipline lint reports the two helper
  loops as having no statically evident bound (`OAK-D0103`, a warning in
  the default profile; `85-discipline.md` §3).
- **Waiting.** The helpers never wait and never retry a stop. `Blocked` is
  returned to the caller with the exact count; the caller waits by its own
  means and continues with `resume(p)`, which keeps `done` and `goal` and
  clears the status.
- **Cancellation.** `Canceled` stops the loop with the exact count;
  `resume` continues if the caller decides to.
- **Cumulative-count overflow.** `done <= goal <= 2^32 - 1` is invariant,
  so `done` cannot overflow and `rest` cannot wrap.
- **Failure.** Not atomic, by design: the committed prefix is `done` on
  every outcome, and the cause of a `Failed` stop is kept.

The function values are specialized at the call when the literal captures
its realization (`60-effects-allocation.md` §11): the callee is cloned
without the parameter and calls the lifted literal directly. A named
function or a literal that captures nothing is a bare code pointer, and
the call through it is indirect in the emitted C (§7).

### 4.2 The copy machine

```oak
pub Copy: type = struct {
  limit: u64, taken: u64, given: u64, lo: u32, hi: u32,
  source: Status, source_cause: i32, sink: Status, sink_cause: i32
}

pub copy_begin: (limit: u64): Copy
pub copy_active: (c: Copy): Bool
pub copy_writes: (c: Copy): Bool               // scratch[lo:hi] is to be written next
pub copy_reads: (c: Copy): Bool                // a read of copy_request bytes is next
pub copy_request: (c: Copy, capacity: u32): u32
pub copy_took: (c: Copy, request: u32, t: Transfer): Copy
pub copy_gave: (c: Copy, t: Transfer): Copy
```

A copy moves at most `limit` bytes from a source to a sink through scratch
storage the consumer owns. `taken` bytes have left the source, `given` have
reached the sink, and the `taken - given` bytes in between are
`scratch[lo:hi]`. The loop:

```oak
scratch: [N]u8
c: stream.Copy = stream.copy_begin(limit)
while stream.copy_active(c) {
  stream.copy_writes(c) ? {
    c = stream.copy_gave(c, some_write(view(&scratch)[c.lo:c.hi]))
  } | {
    n: u32 = stream.copy_request(c, N)
    c = stream.copy_took(c, n, some_read(span(&scratch)[u32(0):n]))
  }
}
```

- **Meaning.** Every byte taken is offered to the sink, in order, before
  the next read. The copy stops when the source is not `Ready` and the held
  bytes are written, when `taken == limit`, or when the sink is not
  `Ready`.
- **Failure.** `source` and `sink` hold the two last statuses with their
  causes. When the sink stops, the bytes it did not take are still
  `scratch[lo:hi]`: nothing read is lost, and the consumer can write them
  elsewhere or resume. A count above the request is `Failed` with the count
  clamped, on either side; `Ready` with zero is `Stalled`, including a read
  through an empty scratch.
- **Invariant.** `given <= taken <= limit` and
  `taken - given == hi - lo`. Neither counter can overflow: `taken` never
  exceeds `limit`, which is the explicit cumulative-count policy, and
  `copy_request` never asks for more than the limit leaves.
- **Termination.** Every step strictly increases `taken` or `given` or
  leaves a status other than `Ready`: at most `2 * limit + 2` transfers.
- **Cost.** Two copies per byte (source to scratch, scratch to sink) plus
  constant work per transfer. A consumer whose source can read straight
  into the sink's storage uses `read_full` instead and copies once.

### 4.3 Copying an entire stream or a bounded prefix

`copy(from, into, scratch)` drives the machine to EOF, an endpoint stop, or
the largest representable byte count (`2^64 - 1`). The caller owns one
`CopyBuffer[N]` with positive capacity. The source receives a writable
span and the sink receives a read-only view of the same storage. Each
borrow lasts for its callback. The driver allocates no additional payload
buffer. A fresh call starts a new transfer. The generic driver accepts named
callbacks and captureless function values. An application can use the step
machine in §4.2 to keep its own local context at each I/O call.

```oak
scratch: [1]stream.CopyBuffer[32768]
c: stream.Copy = stream.copy(read_stdin, write_stdout, span(&scratch))
```

For a bounded copy, start with
`stream.copy_run(from, into, span(&scratch), stream.copy_begin(limit))`.
A zero limit makes zero callback calls. Reaching the limit leaves the next
source byte untouched. A short ready transfer continues immediately. The
source and sink each keep their last status and cause, including a stop that
arrives together with the final bytes.

After handling a stop, pass the returned state and the same scratch to
`copy_run`. Explicitly rearm the endpoint you are retrying or replacing
with `copy_resume_source(c)` or `copy_resume_sink(c)`. A blocked sink has
priority until its pending bytes have drained. Retrying the sink preserves
a simultaneous EOF or failure on the source. Passing a stopped state back
unchanged makes zero calls. Consume or retain any unsent bytes at
`scratch[0].data[c.lo:c.hi]` before reusing the buffer for another copy.

The driver validates each callback result before it enters the copy
machine. A count greater than the offered length is a failure with cause
zero and zero confirmed bytes for that call. A rejected read queues no
bytes. A rejected write retains the full offered suffix. A zero-byte ready
transfer on a nonempty request yields `Stalled`. The application decides
how to recover from an endpoint that violates the transfer contract.
[Compiled example](../../examples/io/streamcopy/main.oak) · [Replayable tests](../../examples/io/streamcopy/tests/copy_test.oak)

## 5. The simulated and native operations

```oak
// streamsim
pub streamsim_read: (sim: [*]StreamSim, input: []u8, dst: [*]u8, faults: u32, choices: [*]TestChoices, data: []u8): stream.Transfer
pub streamsim_write: (sim: [*]StreamSim, output: [*]u8, src: []u8, faults: u32, choices: [*]TestChoices, data: []u8): stream.Transfer

// streamnative
pub streamnative_read: (fd: i64, dst: [*]u8): stream.Transfer effects { Host.Read }
pub streamnative_write: (fd: i64, src: []u8): stream.Transfer effects { Host.Write }
```

| Event | Simulated | Native |
| --- | --- | --- |
| Bytes moved | `Ready`, the count; a short fault moves fewer | `Ready`, the count the host reported |
| End of input | `End` with zero at the script's end or an injected early end | `End` with zero when `read` returns zero |
| Sink exhausted | `End` with the bytes that still fit when the capture is full | not reported by the hook |
| Failure | `Failed`, zero, cause `-5` (the injected `EIO`) | `Failed`, zero, the hook's negative result as the cause |
| The host took nothing | — | `Stalled` (a build with no write hook takes nothing) |
| A count above the request | — | `Failed`, zero, cause zero |
| Empty request | `Ready` zero; no draw, no ledger entry | `Ready` zero; the boundary is not crossed |

`streamsim_read` and `streamsim_write` are `streamsim_fill` and
`streamsim_drain` through a call-local cursor, so the tape draws, the
fault kinds and the ledger are those operations'. `streamnative_read` and
`streamnative_write` call the same `oak_host_read_call` and
`oak_host_write_call` shims as fill and drain; the hooks and the host's
behavior are unchanged. The hosted read hook reports `-1` for every
failure, so a native cause distinguishes failure from success and nothing
finer; a freestanding hook may report its own negative codes. The hosted
write hook is `fwrite` followed by a flush and never reports a negative
result: a write the host refused appears as a short count or as zero, which
`streamnative_write` reports as `Ready` with the short count or as
`Stalled`, never as `Failed`. Naming the host's write failure needs a hook
that reports it, which is host-boundary work (`90-backend.md` §2a) this
chapter does not do. Neither
realization returns `Blocked` or `Canceled` today.

For a test that needs a stop on a particular call, `testing/iotest` accepts
a caller-owned array of transfers. A test can script `Blocked`, `Canceled`,
or an error together with a byte count, then check which bytes reached the
consumer before retrying. Both this package and the tape-driven simulator
can pass their local state to `read_full` and `write_all` through callbacks.
[Scripted byte-stream tests](110-testing.md#scripted-byte-streams)

## 6. Substitution

A consumer written against `Transfer` observes the same things from every
realization where the contract fixes them: the concatenation of the bytes
read, the concatenation of the bytes accepted, each helper's final `done`
and status, the exact shortfall at the end of input, and the answer to an
empty request. It may observe different chunking — how many transfers the
bytes arrived in — and, under faults, different stops; it must not depend
on either (`75-standard-library.md` §12, §18).

Selection is by the consumer's platform layer, which calls one
realization's operations; the contract adds no selection mechanism of its
own. A program that wants one consumer text over several realizations puts
the two operations behind a package of its own and chooses that package per
build, as `compiler/e2e_stdlib_stream_package_test.go` does with a local
`edge` package. `streamsim` imports `testing`, so a program that uses it
runs under the interpreter or `oak test`, not as an ordinary hosted binary.

## 7. Cost of the contract

Read from the emitted C and from `clang -O2` output for
`arm64-apple-darwin` (`75-standard-library.md` §4: no boxing, no vtable,
no dynamic dispatch from a static constraint):

- A `Transfer`, a `Progress` and a `Copy` are returned by value. Nothing is
  boxed, and no realization has a runtime representation beyond its state
  word.
- `read_full` and `write_all` called with a capturing literal are cloned
  per call site with the function parameter removed, and the clone calls
  the lifted literal by name: the emitted C has no function pointer in the
  clone and the assembly has no indirect branch. In the measured program
  the `write_all` clone inlined the literal, `write` and the machine into
  one function with no call in the loop; the `read_full` clone kept one
  direct call to `stream.read` per request.
- The memory operations share the bounds-proven `copy_prefix` kernel.
  For a variable length of 1 to 64 bytes, C compilers with
  `__builtin_memcpy_inline` can copy disjoint regions of four or more
  bytes using two constant-width blocks, one at each end. For one to three
  bytes the kernel copies the first, middle and last byte. Repeated stores
  write the same value. The original forward loop handles overlap, large
  transfers and constant lengths. The elision audit and
  `-DOAK_PORTABLE_INTRINSICS` use the Oak body. A source and syntax-tree
  fingerprint limits this realization to the verified kernel.
- The contract is not free and is not the same code as `bytes.copy_into`:
  each request pays the two assertions, the `min`, the store of the state
  word, and the machine's status selection, and `bytes.copy_into` has a
  different failure policy (refuse a short destination) and no state. The
  cost is constant per request and independent of the byte count.
- Called with a named function, or a literal that captures nothing, the
  emitted C calls through a function pointer. `clang -O2` inlined and
  devirtualized that call in the measured program; the language does not
  promise it, and the two indirect branches left in the object are the
  unspecialized templates'.
- The unspecialized `read_full` and `write_all` templates are emitted as
  external functions whenever the package is loaded, whether or not a call
  reaches them.

## 8. Not provided, and proposed

- **A named interface.** `Reader` and `Writer` as interface constraints
  need method requirements callable in a generic body, which the bootstrap
  checker does not support (`20-types.md` §8).
- **A `stream` port.** One import path with `replace` selecting the
  realization, as `io` has, needs realizations with identical exported
  surfaces and package-owned state. The three realizations here take
  different arguments by design.
- **One declaration of the `io` port's surface.** `iosim` and `ionative`
  each declare the port's types, operation codes and error codes in full.
  A repository test compares their exported signatures and type
  declarations (`compiler/io_port_surface_test.go`); it does not compare
  the values the code functions return or the effect clauses, and the
  loader checks nothing, so a realization outside the library is held to
  no surface. Proposal: a signature (`83-modules.md` §6.3) exported by a
  contract package and checked against the selected realization at load.
- **`Blocked` and `Canceled` realizations**, a simulated short-write fault
  for the `io` port (`120-io.md` §3), and network streams: `net/stream`
  returns `Result[u32, status.Code]`, in which a zero count is the end of
  the stream by convention and a timeout is an error code.

## 9. Evidence and remaining work

- **Implemented:** `stdlib/stream.oak`, registered as `stream` in
  `stdlib.Packages`; `streamnative_read`/`streamnative_write` in
  `stdlib/streamnative.oak`; `streamsim_read`/`streamsim_write` in
  `stdlib/streamsim.oak`.
- **Tested:** `compiler/e2e_stdlib_stream_package_test.go`. One program,
  interpreted and compiled, covers the in-memory exact counts, the end with
  partial data, untouched bytes past the count, empty requests, exact fits,
  every status through the progress machine, clamping, the top of `u32` and
  of `u64`, the copy machine's limit, a sink that fills with bytes still
  held, and adversarial function values (zero progress, always blocked, a
  count above the request, one byte a call) with their call counts. One
  consumer text runs against the in-memory realization (interpreted and
  compiled), the simulated one with tape-drawn short transfers at five
  tapes (interpreted), and the native one over a pipe written in pieces
  (compiled), and must return the same digest and, natively, the same
  output bytes. Sixty-four tapes of short, error and early-end faults keep
  the exact prefix (interpreted), and the same property runs compiled
  under `oak test` for 200 tapes (`host_capabilities_cli_test.go`,
  `PropertyStreamTransfersKeepPrefix`). A test pins that the specialized
  clones carry no function pointer. The in-memory writer also runs against
  unaligned, exact-fit, short, empty and already-full windows. Every case
  checks the cursor, status and surrounding bytes. To replay the public
  examples from the repository root, use the same seed across these runs.

  ```sh
  oak test --sanitize --run '^(Test|Property)StreamWrite' --seed 42 examples/io/streamcopy/tests
  oak test --sim '^SimStreamWriteChunks$' --seed 42 --runs 500 examples/io/streamcopy/tests
  oak test --sanitize --fuzz '^FuzzStreamWriteWindow$' --seed 42 --runs 1000 examples/io/streamcopy/tests
  ```
- **Modeled:** `spec/lean/Oak/Stdlib/StreamExtracted.lean` is generated
  from the checked package and held by the extraction drift test. It
  contains the transfers, the in-memory `read` and `write`, both machines,
  and `read_full` and `write_all` each bound to two named operations (a
  source that reports `Ready` with nothing and one that fills every
  request; a sink that takes nothing and one that takes everything). The
  helpers take function values, so they are extracted per bound operation,
  not as templates, and not over the in-memory realization, whose literal
  lifts to a name that is not a Lean identifier. The extracted `write`
  reassembles the destination prefix and the updated writable window after
  `copy_prefix` returns.
  See §2 of `95-extraction.md` for span write-back.

- **Proved:** `spec/lean/Oak/Stdlib/StreamLaws.lean`, over the extraction,
  with no `sorry` and no added axiom. The progress machine: `advance_eq`
  (closed form), `advance_within` (the exact prefix, without wrapping),
  `advance_over` (the clamp), `advance_bounded` (`done <= goal` preserved by
  any transfer), `advance_progress_or_stop` (the termination measure),
  `stopped_complete_or_named` (a stopped progress met its goal or names its
  status). The library's loops: `read_full_stalled_stalls` and
  `write_all_refused_stalls` (one request, then `Stalled`, nothing moved,
  the destination unchanged), `read_full_filled_complete` and
  `write_all_accepted_complete` (exactly the requested count). The copy
  machine: `copy_request_bound`, `copy_took_inv`, `copy_gave_inv` (the
  invariant, and that `given` and `lo` advance together),
  `copy_took_progress_or_stop`, `copy_gave_progress_or_stop`. The in-memory
  realization: `read_spec` and `write_spec` (count, status, state, the
  copied bytes in order, and every other destination byte unchanged). Not
  proved: `read_full` and `write_all` over an arbitrary realization or over
  the in-memory one (the machine laws are what bound them), the copy loop
  as a whole over arbitrary callbacks, anything about `streamsim` or
  `streamnative`, and substitution, which is tested.
- **Short memory copies.** `shortCopyStores_iff` proves that the two
  blocks or individual stores cover exactly the requested range.
  `shortCopy_refines_prefix` relates those stores on disjoint storage to
  the extracted loop's count and every output byte. The compiled kernel
  is checked against a forward-copy reference across short lengths,
  unaligned offsets, overlapping spans and exact allocation boundaries.
- **Positioned memory transfers.** `read_at_spec` and `write_at_spec` prove
  the count, status, cause and all destination bytes for every unsigned
  64-bit offset. Native conformance tests compare nonempty reads at
  representable offsets with Go's memory reader. [Go `bytes.Reader.ReadAt`](https://go.dev/src/bytes/reader.go#L50)
- **Limited reader.** Lean proves the exact window size, preservation of
  the source outcome on valid positive reads, and conservation of the byte
  budget for all callback results. The extracted filling source also leaves
  the destination unchanged on empty and exhausted reads. Native tests use
  Go's limited reader and CRC-32C as the oracle for consecutive frames.
- **Limited writer.** `write_limited_accepted` proves the exact count,
  status, cause and remaining budget for an accepting sink. The reader
  and writer share `finish_limited_exact` for arbitrary callback results.
  Native frame output is compared byte for byte with Go's `io.CopyN`.
  [Replayable writer tests](../../examples/io/framecrc/tests/limited_writer_test.oak)
- **Copy driver.** `copy_resume_endpoints` proves retry preserves the held
  interval and the other endpoint's outcome. `copy_checked_eq`,
  `copy_rejects_read_overcount`, and `copy_rejects_write_overcount` prove
  which bytes enter or leave the queue after an invalid count. Compiled
  tests compare regular-file output with Go, exercise native descriptor
  errors, and detect two seeded mutations. Oak simulations vary read and
  write sizes and statuses and check every offered byte across retries.

- **Refined:** not yet. The extraction-to-backend correspondence is the
  trusted step of `95-extraction.md`; the package is not in the
  faithfulness corpus.

The cost descriptions in §7 come from the emitted C and assembly. The
end-to-end benchmark runs the compiled binary copy example alongside C and
Go programs with the same scratch capacity. [Benchmark instructions](../../benchmarks/stdlib/README.md)
