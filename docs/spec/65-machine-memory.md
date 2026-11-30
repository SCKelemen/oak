# Machine memory: atomics, volatile access, and ordering

This chapter specifies Oak's executable machine-memory contract: fixed-width
integer atomic cells, explicit memory order, strong compare-exchange,
allocation-free source operations, and raw volatile access. Device MMIO,
architecture barriers, system registers, and inline assembly build on this
layer but remain separate contracts.

> Memory effects that matter to hardware or concurrency are language semantics,
> never backend accidents.

## 1. Atomic cells

`Atomic[T]` is storage identity for one atomically accessed machine cell.
Atomicity belongs to the cell and its accesses; a value loaded or returned by
an RMW/CAS from `Atomic[u32]` is an ordinary `u32`.

The v1 carriers are exactly `u8/u16/u32/u64` and `i8/i16/i32/i64`.
Native-width integers, pointers, booleans, records, sums, and aggregates are not
v1 carriers. Their width, provenance, layout, or lock-freedom contracts must be
specified before they can become atomic carriers.

A refinement of a carrier (`20-types.md` §12) is not a carrier either:
`Atomic[Slot]` is refused (`OAK-T0604`). A cell is zero-initialized and
`atomic_fetch_add_*` adds in place, so a cell of a refinement would hold,
and its loads would return, values that no construction `Slot(v)` checked.
A cell holds a base value: declare `Atomic[u16]`, store a `Slot` into it
freely, and construct `Slot(v)` from a loaded value where one is needed.

A source cell is declared directly:

```text
counter: Atomic[u64]
```

It is zero-initialized and has storage identity. Direct assignment/copy,
ordinary arithmetic/matching, by-value argument/return transport, and
temporary-cell operands are rejected.

Cells also embed as **storage**: a record field may be `Atomic[T]` or an
owned array of cells (`[N]Atomic[T]`), and atomic arrays may be declared
directly. A record or array containing cells is itself storage identity —
zero-initialized declaration only, never copied, passed, returned, or
constructed by literal. Atomic operations accept **storage paths** as the
cell operand (`nodes[i].next`, `seqs[cell]`): identifier-rooted access
paths, emitted in checked lvalue position and addressed — never a
temporary. Deeper embeddings (cells inside ADT payloads, views/spans of
cells, generic arguments) remain rejected in v1. A future borrowed
`AtomicRef[T]` may transport cell identity without copying it; v1 does not
manufacture an implicit pointer or heap wrapper.

**Borrowing cells across a call (landed with the rings of dbs ask 8).**
The one way atomic storage crosses a call is a writable span whose
elements are cells or records holding cells: `[*]Atomic[u32]`,
`[*]SpscCursor`. The span borrows the caller's storage — identity, never
a copy — and an atomic operation names a cell through it by storage path
(`atomic_store_release(cursor[0].tail, t)`, `atomic_load_acquire(seqs[i])`),
emitted as the addressed, bounds-checked lvalue the path denotes. An
element itself still cannot be copied out, passed by value, or returned;
a view (`[]`) cannot carry a cell, since every cell it named would be
written. This is the `AtomicRef` the paragraph above anticipated, spelled
with the span the language already has: `stdlib/rings.oak` is its
consumer — the SPSC and MPSC rings take their cursor and their cells as
spans, exactly as the io port's completion rings take theirs (`120-io.md`
section 2), and the memory-model facts they rely on are stated over the
happens-before relation of chapter 66 (`Oak.Rings`, and
`stdlib/README.md` for the contracts).

**Line size.** A record that keeps two cells apart so that the cores
writing them do not share a cache line has to know the line's size, and the
language has no name for it: `struct(align: N)` takes an integer literal
(`40-records.md` §6a) and a field's array length is a literal or the
record's own `u32` parameter — a named constant is refused in both
places — so no record can be laid out by a target's line size. Until
there is such a constant the standard library uses one literal, **128
bytes**, on every target, for the records it gives a line of their own:
`sync.RwMutex`, `sync.Counter`, the stress harness's `Gate` and
`ThreadLog`, and `rings.SpscCursor` (256 bytes, aligned to 128, the two
sides at offsets 0 and 128). The other `rings` records still separate by
64 bytes, for the reasons measured below. What the literal is measured
against:

| Target | Line size | Toolchain's destructive-interference size (`__GCC_DESTRUCTIVE_SIZE`) |
| --- | --- | --- |
| `darwin/arm64` | 128 (`sysctl hw.cachelinesize` on Apple silicon; measured below) | 256 |
| `linux/arm64`, `freestanding/arm64` | 64 on the Cortex-A and Neoverse cores, reported by the processor in `CTR_EL0`; not measured here | 256 |
| `darwin/amd64`, `linux/amd64`, `freestanding/amd64` | 64; not measured here | 64 |
| `linux/riscv64`, `freestanding/riscv64` | implementation-defined, 64 on current application cores; not measured here | 32 |
| `freestanding/arm`, `freestanding/riscv32`, `wasip1/wasm32` | none, or not observable | 64, 32, — |

The third column is what Apple clang 21 and the clang of zig 0.16 define
for each target. 128 covers every line size in the second column; it does
not cover a 256-byte line (which the AArch64 toolchain figure allows for),
and no machine with one has been measured.

`SpscCursor` had 64-byte sides and no alignment until this was measured,
so its two indices shared a 128-byte line whenever the record began in the
first half of one (on a 128-byte boundary, for instance: half of all
placements). On an Apple M4 Max (macOS 26.3, Apple clang 21.0.0
`-O2`; load average 60 to 150 on 16 cores from other work, cores not
pinned), one producer and one consumer move 4·10⁵ `u32` items through a
1024-slot ring; each row is 600 transfers, the rows of a run interleaved,
in nanoseconds per item:

| Run | Cursor | Placement in a 256-aligned block | min | 10th pct. | 25th pct. | median |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| 1 | 64-byte sides | offset 0: both indices on one 128-byte line | 2.72 | 6.36 | 11.85 | 17.64 |
| 1 | 64-byte sides | offset 128: one line | 2.59 | 5.25 | 10.27 | 18.51 |
| 1 | 64-byte sides | offset 64: two lines | 2.73 | 4.36 | 7.14 | 11.35 |
| 1 | 64-byte sides | offset 192: two lines | 2.73 | 4.66 | 7.24 | 11.89 |
| 2 | 64-byte sides | offset 0: one line | 2.74 | 5.67 | 9.96 | 16.31 |
| 2 | 64-byte sides | offset 64: two lines | 2.71 | 4.77 | 7.26 | 11.70 |
| 2 | 128-byte sides, aligned | offset 0 | 2.73 | 4.23 | 7.04 | 11.24 |
| 2 | 128-byte sides, aligned | offset 128 | 2.76 | 4.59 | 7.06 | 11.48 |

The same code is 1.4 to 1.6 times slower at the median when its two indices
share a 128-byte line (ratios 1.39 to 1.56 over four runs), and the
128-byte record behaves as the two-line placements do wherever it lands.
The minimums do not differ. The likely reason, not established, is that
the fastest transfers are those in which one thread runs ahead of the
other and the two do not write at the same time. A direct probe agrees:
two threads each incrementing their own cell took a median of 2.27 ns per
increment with the cells 64 bytes apart and 1.36 ns with them 128 bytes
apart (12 runs each, minimums equal at 1.21;
`benchmarks/sync`, `false_sharing`).

The same placement experiment on the MPSC ring (one producer, one
consumer, 600 transfers per row) showed no difference: medians of 59.2 ns
per item with the cursor's sides on one line, 57.6 on two, and 58.6 with a
128-byte record. That ring's cost per item is the sequence cell both
threads write, not the cursor. `MpscCursor` is therefore unchanged, and
`MpmcCursor` and `IntrusiveCursor`, which were not measured, are too.

The cost is memory: `SpscCursor` grows from 128 to 256 bytes, once per
ring. `rings.SeqCell` (one per slot of an MPSC or MPMC ring) is left at 64
bytes: at 128 it would double the sequence array of every ring on every
target — 64 KiB more for 1024 slots — and nothing measured here says it
would pay. No layout changed here is a wire or persistent format: a cursor
is caller-owned memory shared between threads of one program
(`compiler/e2e_rings_test.go` pins the layouts).

**What an atomic operation accesses.** Under the borrow rules
(`50-borrowing.md` §2) an atomic operation is an access of the cell its
operand names and of no other storage; a fence names no cell and accesses
nothing. The storage path decides whose access it is. Through a span
(`cursor[0].tail`) the operation uses that span, so the storage is the
lender's and may be a global as well as a local: `state: [1]SpscCursor` at
package level is lent as `span(&state)` to the ring operations exactly as
a local array is. Through an owner the body names (`cells[0]`, `slot.seq`)
the operation is a use of that owner, rejected while a writable span of
the owner is live (`OAK-B0102`). Where that owner is a global, the access
belongs to the function that names it and to every function that reaches
it through calls, and is held to the loans their callers keep: a load
reads the owner, and a store, an exchange, a compare-exchange and a
fetch-add count as writes of it, so these are also rejected while a view
of the owner's other storage is live (`OAK-B0103`). A global scalar cell
(`counter: Atomic[u64]`) owns no array storage and cannot be borrowed, so
an operation on it conflicts with no loan
(`borrowchecker/global_effects.go`,
`compiler/e2e_atomic_global_effects_test.go`).

The canonical consumers are the 1024cores queue family: the intrusive
MPSC's atomic next links and the bounded MPMC's per-slot sequence cells.

**Ring capacity.** A ring's capacity is the length of its storage span and
is a power of two no larger than 2^31: positions are `u32` counters that
wrap, the slot of a position is the position masked, and the count is the
wrapping difference of two positions. The SPSC ring admits every such
capacity, one slot included, because it tells full from empty by
`tail - head`. The rings that hand a slot over through its sequence cell
(MPSC and MPMC, whether a producer claims by compare-exchange or by
ticket) require **at least two** slots. A cell reads `pos` while its slot
is free for position `pos`, `pos + 1` while it holds that position's item,
and `pos + capacity` once the consumer has recycled it for the next round.
With one slot the last two are one value, so a producer would read a full
ring as free and overwrite the item it holds. `mpsc_check` and
`mpmc_check`, and the ticket forms `mpsc_publish`, `mpmc_publish` and
`mpmc_take`, which take no cursor and state the shape themselves, assert
the bound: every operation that reads or writes a sequence cell traps on a
one-slot ring instead of admitting it (the three ticket claims take only
the cursor and see no capacity). The bound is stated in Oak and decided by
`oak prove` (`spec/oak/stdlib_rings`, `125-verification.md` §6): the two
admission tests, transcribed, refuse an occupied slot at every position
for every capacity from two to 2^31, and the library's two-slot rings
refuse a push or a publish into a full ring and keep what they hold, from
start positions on both sides of the counters' wrap.

The SPSC package also exposes a **batched publication and zero-copy receive
surface**. It does not change the ring's memory model; it changes how many
payload operations one publication covers:

- `spsc_reserve` opens a producer-private claim of up to the available
  capacity. `spsc_put_run` fills a prefix of that claim without publishing it,
  and `spsc_commit` advances `tail` once with release ordering. A failed
  reservation or an abandoned suffix is invisible to the consumer.
- `spsc_run` acquires `tail` and returns the first contiguous visible run as
  a read-only region-indexed view of the caller's storage. It stops at the
  physical wrap point, so a wrapped logical queue is observed as at most two
  runs. No payload is copied.
- `spsc_consume` advances `head` once with release ordering. It requires a
  writable span of the same paired storage even though it does not modify
  payload bytes: this makes the borrow checker prove that a view returned by
  `spsc_run` has ended before slots are returned to the producer. The storage
  pairing itself remains the caller's ring-object invariant.

A batch therefore has one publication event for a sequence of slot writes. The
same release/acquire happens-before proof applies pointwise to every payload in
the committed prefix. Zero-copy receive does not weaken the reuse proof:
consumer reads occur while the view is live, the view must end before
`spsc_consume`, and the producer cannot reuse those slots until it acquires the
released `head`.

The batch API is still nonblocking and allocation-free. It does not turn SPSC
into a multi-producer queue, and it does not change the progress contract of
MPSC/MPMC: their compare-exchange retry loops remain lock-free rather than
hard-realtime bounded.

## 2. Single-operation memory orders

Oak defines `relaxed`, `acquire`, `release`, `acq-rel`, and `seq-cst`.
Orders are semantic compile-time facts and backends may not guess or silently
change them.

| Operation | relaxed | acquire | release | acq-rel | seq-cst |
| --- | --- | --- | --- | --- | --- |
| load | yes | yes | no | no | yes |
| store | yes | no | yes | no | yes |
| read-modify-write | yes | yes | yes | yes | yes |
| fence | no | yes | yes | yes | yes |

Illegal combinations such as release-load, acquire-store, and relaxed-fence
have no source builtin.

## 3. Strong compare-exchange

Compare-exchange has two orders because success performs an RMW while failure
performs only a read. The legal `(success, failure)` pairs are exactly:

| success | legal failure orders |
| --- | --- |
| relaxed | relaxed |
| acquire | relaxed, acquire |
| release | relaxed |
| acq-rel | relaxed, acquire |
| seq-cst | relaxed, acquire, seq-cst |

Failure can never be `release` or `acq-rel`, and it can never be stronger than
success.

Oak exposes **strong** CAS only in this slice: no spurious failure. Its API is
value-oriented rather than C's mutable `expected*` convention:

```text
observed = atomic_compare_exchange_<success>_<failure>(cell, expected, desired)
```

The operation atomically compares the cell with `expected`. If equal, it writes
`desired` and returns `expected`. If unequal, it does not write and returns the
value observed by the failed comparison. Therefore:

```text
observed == expected    => success
observed != expected    => failure; observed is the retry value
```

For fixed-width integer carriers this preserves all information needed by a
CAS loop without adding an out-parameter, reference wrapper, allocation, or
second mandatory load.

The exact source constructors are:

```text
atomic_compare_exchange_relaxed_relaxed
atomic_compare_exchange_acquire_relaxed
atomic_compare_exchange_acquire_acquire
atomic_compare_exchange_release_relaxed
atomic_compare_exchange_acq_rel_relaxed
atomic_compare_exchange_acq_rel_acquire
atomic_compare_exchange_seq_cst_relaxed
atomic_compare_exchange_seq_cst_acquire
atomic_compare_exchange_seq_cst_seq_cst
```

Each takes `(cell, expected, desired)` and returns carrier `T`. No other order
pair has a source constructor.

## 4. Other normative atomic operations

Loads:

```text
atomic_load_relaxed(cell) -> T
atomic_load_acquire(cell) -> T
atomic_load_seq_cst(cell) -> T
```

Stores:

```text
atomic_store_relaxed(cell, value) -> ()
atomic_store_release(cell, value) -> ()
atomic_store_seq_cst(cell, value) -> ()
```

Exchange (unconditional swap returning the prior value — the wait-free
RMW: one instruction, no retry; the Vyukov MPSC producer's claim):

```text
atomic_exchange_relaxed(cell, value) -> T
atomic_exchange_acquire(cell, value) -> T
atomic_exchange_release(cell, value) -> T
atomic_exchange_acq_rel(cell, value) -> T
atomic_exchange_seq_cst(cell, value) -> T
```

Fetch-add returns the pre-add value and exists for all five orders. Fences exist
for acquire, release, acq-rel, and seq-cst. Atomic exchange is a normative
source builtin: it is legal at every RMW order (the `rmw` row of
`Oak.MemoryOrder.legal`), carries the `Memory.AtomicRMW` effect, lowers to
`atomic_exchange_explicit`, and is exercised end to end by the zero-copy
receive path (`compiler/e2e_zero_copy_test.go`, `compiler/e2e_atomic_fields_test.go`).

A cell holds only values of its carrier, and a read-modify-write computes in
the carrier's width: `atomic_fetch_add` leaves `old + value` reduced mod `2^N`
in an `N`-bit cell, in two's complement for a signed carrier. It never traps,
has no undefined result and never widens the cell. This is the wrap `+` has on
the carrier itself (`20-types.md` §11.1) and the one C11 gives
`atomic_fetch_add_explicit` on `_Atomic(T)` (C11 7.17.7.5): a `u32` cell
holding 16 that is given `2^32 - 8` holds 8. Every realization computes it so;
`compiler/differential_atomic_width_test.go` holds the interpreter and the
compiled C to the same values for every carrier and operation, at and across
each wrap point.

## 5. Effects and shared semantic authority

Atomic operations project into the effect axis as:

```text
Memory.AtomicLoad[order]
Memory.AtomicStore[order]
Memory.AtomicRMW[order]
Memory.AtomicCompareExchange[success_order, failure_order]
Memory.AtomicFence[order]
```

One Semantic-IR builtin descriptor owns source identity, operation kind, arity,
order(s), result shape, legality, effect projection, checker behavior, evaluator
behavior, and backend selection. CAS legality is therefore not independently
reimplemented as unrelated source and backend tables.

Atomic operations do not semantically imply allocation, blocking, scheduler
interaction, I/O, or syscalls.

The effect check of `60-effects-allocation.md` §2 charges a call of an atomic
builtin with the class of its effect, whatever the order: a function that
forbids `Memory.AtomicStore` may not reach an `atomic_store_*`, and an effect
row or the `effects` clause of a function with a body names the class where a
value or a body performs it.

## 6. Allocation and performance contract

The machine-memory performance contract is structural:

1. `Atomic[T]` lowers to inline `_Atomic(T)` storage;
2. atomic operations allocate no Oak heap object;
3. all memory orders are compile-time data; there is no runtime order enum;
4. load/store/fetch-add/fence lower directly to explicit C11 primitives;
5. strong CAS lowers to `atomic_compare_exchange_strong_explicit` through
   `static inline` helpers and C11 `_Generic` carrier selection;
6. CAS helpers carry success/failure orders as constants, never runtime
   `memory_order` arguments;
7. semantic builtin lookup is regression-tested at zero Go allocations;
8. `<stdatomic.h>` and CAS helper source are pay-for-use;
9. generated hot paths are checked for accidental heap calls or order switches.

This removes Oak runtime overhead around the primitive. It does not claim every
backend/target implements every carrier lock-free, so the C backend makes the
target say so: for every atomic carrier the program declares storage for
(a named cell, a record field, an array element) the generated C ends with a
C99 static assertion that C11 atomics of that width are *always* lock-free
on the compiling target (`ATOMIC_{CHAR,SHORT,INT,LONG,LLONG}_LOCK_FREE == 2`,
consulted by width, so ILP32 and LP64 both read the macro that matches). A
target whose atomics fall back to a locked libatomic implementation — a
Cortex-M0+ compiling a `u32` fetch-add, for instance — fails the C build
instead of linking a hidden lock. A build that has audited the fallback and
accepts it defines `OAK_ATOMIC_ACCEPT_LOCKED`; that define is the "accepted
bounded implementation" and is visible in the build line, not in the
program. Under the strict profile the block has no opt-out: the
zero-warning posture reaches the C build (`85-discipline.md` §7). One case is
reported by Oak before the C compiler runs: a RISC-V processor known to lack
the A extension, which admits no carrier, is refused against each cell's
declaration as `OAK-R0402` (`69-riscv-memory-refinement.md` §3); the same
opt-out lifts it. Carriers the program never declares are not asserted, so a
`u32`-only program still builds on a core without 64-bit exclusives.
(`codegen/memory.go` `emitAtomicAdmission`; `compiler/e2e_atomic_admission_test.go`
cross-compiles the same C for Cortex-M4, where it builds, and Cortex-M0+,
where the `u32` assertion fails and the define lifts it.)

CAS retry count is not intrinsically bounded under contention. Realtime code
must account for that explicitly; lock-free does not mean hard-realtime.

## 7. C11 bootstrap refinement

The bootstrap backend uses `_Atomic(T)`, `atomic_*_explicit`, and exact
`memory_order_*` constants. Strong CAS uses a local C `observed` value initialized
to Oak's expected value, invokes `atomic_compare_exchange_strong_explicit`, and
returns the resulting `observed`. C's expected-value update semantics therefore
refine directly to Oak's value-returning CAS contract.

C11 `_Generic` selects the fixed-width carrier helper at compile time. There is
no Oak runtime type/order dispatch and no heap allocation.

This is an executable backend refinement, not yet a formal proof that every C
compiler and ISA implementation satisfies Oak's complete memory model.

## 7a. Native AArch64 refinement

The native backend (`94-assembler.md` §9) lowers the atomics directly
when a cell is reached by storage path through a writable span — an
element of `[*]Atomic[T]`, or an atomic field of a `[*]Record` element
(§1's borrowed cells). The cell's address is computed into a register the
seam checker knows as an element region (`add xE, xB, wI, uxtw #s` under
the length guard, then `add xC, xE, #off` for a field), and the operation
is one instruction on that base, or the exclusive loop:

| Builtin | AArch64 |
| --- | --- |
| `atomic_load_relaxed` / `_acquire` / `_seq_cst` | `ldr` / `ldar` / `ldar` (`b`/`h` for one- and two-byte carriers) |
| `atomic_store_relaxed` / `_release` / `_seq_cst` | `str` / `stlr` / `stlr` |
| `atomic_fence_acquire` / `_release` / `_acq_rel` / `_seq_cst` | `dmb ishld` / `dmb ish` / `dmb ish` / `dmb ish` |
| `atomic_fetch_add_*`, `_sub_*`, `_and_*`, `_or_*`, `_xor_*`, `atomic_exchange_*` | `ldxr`\|`ldaxr` (acquire when the order acquires), the fetch's `add`\|`sub`\|`and`\|`orr`\|`eor` … `stxr`\|`stlxr` (release when it releases), `cbnz` on the status |
| `atomic_compare_exchange_<s>_<f>` | the same loop around `cmp`/`b.ne`; the load takes the acquire form when either order acquires, the store the release form when the success order releases |

Every order maps to a form at least as strong as it asks (the CAS load is
the one place a weaker failure order shares the success order's form).
A value operand that calls a program function
(`atomic_compare_exchange_acq_rel_acquire(cells[i], seen, max(seen, v))`)
is evaluated once, before the access: the path's bounds checks run first,
in source order, then the operands, and the cell's address is formed again
after the last call from the span and its local indices — a `bl` gives the
scratch registers to the callee, and an address reloaded from the call
spill is no element region to the checker. No call sits inside the
exclusive loop. An index the call could change (one that itself calls or
reads memory: `cells[next()]`, `cursors[slots[0]].tail`) is evaluated
exactly once, first, into a register that holds a plain value across the
call, and both lowerings of the path use that value, each under its own
length guard: the cell is the one the index named before the operands ran.
Only a path whose changeable index is not the first it evaluates is left
to the C backend, which the build reports with the reason.
The checker admits an exclusive store or LSE atomic through an element
region as it does through a span base (`asm/check.go`, `atomicAccess`);
the verifier decides the atomics under its sequential model
(`asm/atomics.go`): on the Oak side an atomic is the read of the cell its
storage path names and a write into the span's log — `atomic_store` the
value, `atomic_fetch_add` and `atomic_exchange` the sum or the value with
the old value as the result, `atomic_compare_exchange` the desired value
under the guard `old = expected` with the old value as the result (the
strong CAS's observed value), in the source's order for every operation:
the storage path is evaluated once, with its bounds trap, then the value
operands, then the operation, which reads the cell as the operands left
it — so an index with an effect counts once, a store past its span traps
as a load there does, and an operand that writes the cell is seen by the
read; on the machine side `ldar`/`ldxr`/`ldaxr`
are the element's value, `cas*` the same guarded write with the compare
register receiving the observed value, `ldadd*`/`swp*`/`ldset*`/`ldclr*`/
`ldeor*` and their `st*` forms the read-modify-write, and `stxr`/`stlxr`
the store with the status register zero — the exclusive store succeeds in
the sequential model, so the retry branch is decided and the loop runs
once (`clrex` is a no-op). What an ordering *means* stays the
memory-model chapters' (§7, 69). That the instruction's ordering form is
**at least the table's** is the verifier's, since only the verifier holds
both the instruction and the Oak operation (the seam checker sees the
unit and its signature, not the body's orders): under the sequential
model alone a plain `ldr` would be "equal" to `atomic_load_acquire`, so
the form is held separately (`asm/ordering.go`).

| Strength | Loads | Stores |
| --- | --- | --- |
| 0 | `ldr`, `ldxr`, an LSE form without `a` | `str`, `stxr`, an LSE form without `l` |
| 1 | `ldapr` (the RCpc acquire load) | `stlr`, `stlxr`, an LSE form with `l` |
| 2 | `ldar`, `ldaxr`, an LSE form with `a` | |

An Oak load asks 0 when relaxed, 1 when it acquires (`acquire`,
`acq_rel`), 2 when `seq_cst`; an Oak store asks 1 when it releases
(`release`, `acq_rel`, `seq_cst`). A read-modify-write asks both at its
order; a compare-exchange asks the load of the stronger of its two orders
and the store of its success order. These are the table's rows read as
minimums: `ldapr` is accepted for an acquire load (it is what clang emits
on LRCPC cores) and not for a sequentially consistent one.

The two sides' accesses do not pair one to one by instruction (the
exclusive loop is two instructions for one operation; a load forwarded
from a register is none), so the comparison pairs them by cell and order,
path by path. Where the machine body's paths are separate — no loop; a
verdict decided with its paths merged at a join is executed once more with
every path run to its end — each machine access of a path takes, in order,
the next Oak access of its kind (load or store) at the same cell, and must
be at least as strong as that access asks. An Oak access left unpaired on
a path must either not run there (its condition is refuted under the
path's: the store of a compare-exchange on the path where the comparison
failed) or ask no more than every machine access of its kind to its span
provides on that path. A machine access that pairs with nothing is held to
the strongest order asked of its span. So a body that reads one span
relaxed and then acquiring, `ldr` then `ldar`, is proven, and the same two
instructions the other way round are not.

Where the paths are not separate (a loop on either side), or the pairing
fails, the comparison is by span: **every machine load of a span's cells
must be at least as strong as the strongest load any Oak operation asks of
that span, and every store likewise.** Either way, whichever operation an
access implements, the access is strong enough for it. A weaker access is
never proven. It is a **mismatch** when it is definite — the span is a
span of `Atomic[T]` cells, so every Oak access of it is an atomic
operation, and every machine access of that kind is weaker than every
Oak one asks: a plain `ldr` for `atomic_load_acquire`, `ldapr` for
`atomic_load_seq_cst`, `str` for `atomic_store_release`, `ldxr`/`stxr`
or a bare `ldadd`/`swp`/`cas` for an acquire-release operation.
Otherwise the body is **trusted**: a weak access beside a strong one of
the same kind on the same span is not proven and not called a bug.
An access with no instruction —
a load forwarded from the stored register — is judged by none. On the
rv64 lane the A extension's bits are read the same way (`.aq` 1, `.aqrl`
2 for a load; `.rl` for a store), but this chapter has no rv64 table, so
a weak access there is trusted, never a mismatch, and a plain `lw`/`sw`
for an ordered operation (RISC-V pairs those with fences the verifier
does not read) is trusted. An atomic fence is a system effect
(`94-assembler.md` §8, "System effects"): its `dmb` is proven in place
when it is a top-level statement of a unit body, and a fence anywhere
else is compared against a barrier only through a real call to the
function that holds it.

Before this rule every row's weaker form was proven: of the table, the
verifier enforced no row's ordering (only the values), and the seam
checker none (`asm/check.go` `atomicAccess` holds the access to a guarded
writable element, not to an order).

The verifier compares values under the sequential model, so a
function of atomics is proven in its result and its span memory as any
span writer is (`asm/atomics_test.go`: the LSE and exclusive-loop
spellings of a compare-exchange, fetch-add and exchange; a wrong stored
value refuted; `asm/ordering_test.go`: every row of the table at its
form, stronger, and weaker), and the prelude's compare-exchange helper is
translation-validated on both arm64 spellings
(`codegen/translation_validation_test.go`). Not modeled: the minimum and
maximum atomics, pair forms, and cells inside record elements; local
cells stay with the C backend. The rv64 lane decides `lr`/`sc` and the
`amo*` the same way (`asm/rv64_atomics.go`): `lr` the element, `sc` the
store with its status register zero, an `amo` the read-modify-write, so
GCC's `lr.w`/`sc.w` compare-exchange loop is proven as clang's exclusive
loop is.

## 8. Reference evaluator

The Go evaluator keeps one persistent cell per Oak atomic cell
(`object.AtomicCell`, over a `sync/atomic.Int64`). It executes
load/store/exchange, the fetch family (add, subtract, and, or, xor) and
sequential strong-CAS value semantics.

The cell records its carrier: the `T` of the `Atomic[T]` in the declaration
that creates it — a named cell's annotation, an array's element type, a record
field's declared type — which is where the C lowering takes `_Atomic(T)` from.
A cell is never copied or converted (§1), so that is the carrier of every
operation that reaches it. Every value that enters the cell is reduced to the
carrier first (the low `N` bits, sign-extended for a signed carrier): the value
of a store or an exchange, both operands of a compare-exchange, and the sum of
a fetch-add. A loaded or returned value is therefore always a carrier value,
and a fetch-add wraps where the compiled cell wraps (§4). The evaluator's
integers are otherwise 64 bits wide, so a cell without a carrier would hold
`2^32 + 8` where a `u32` cell holds 8.

Storage that holds cells is zero-initialized by the evaluator's one
zero-value routine (`evaluator/zero.go`), the routine that builds every other
declaration without an initializer. A record that holds a cell therefore
starts its other fields at the zero of their own types (`10-syntax.md` §2):
`false` for a `Bool`, the first variant with a zero payload for a sum
(`30-adts-patterns.md` §2), and every element of an owned array at its own
zero. An array of such records and a global of such a record type are built
the same way, and every cell is its own object.

Go atomics over-strengthen several Oak order variants, so the evaluator is not
a weak-memory oracle. Exact order behavior belongs to generated-C/ISA tests and
the formal memory model.

## 9. Volatile access

Volatile means the requested observable machine access must not be removed,
duplicated, or replaced by an ordinary cached language value. Its effects are
`Memory.VolatileRead` and `Memory.VolatileWrite`.

Volatile is not atomic synchronization and is not by itself a complete MMIO
ordering contract. AArch64 device-memory type, access width, DMB/DSB/ISB, DMA
coherency, and interrupt-entry ordering belong to later machine chapters. Raw
volatile C lowering intentionally adds no hidden fence.

## 10. Formal verification

`spec/lean/Oak/MemoryOrder.lean` kernel-checks both the single-order matrix and
strong-CAS relation. It proves, among other facts:

- illegal load/store/fence orders are absent;
- every ordinary source builtin satisfies the applicable legality rule;
- CAS failure can never be release or acq-rel;
- relaxed-success CAS permits only relaxed failure;
- release-success CAS permits only relaxed failure;
- the exact nine CAS source constructors all satisfy `casLegal`;
- every source CAS constructor has a legal success/failure pair;
- no source CAS can expose release/acq-rel failure ordering.

The execution-level meaning is specified by the next three chapters:

- `66-memory-model.md`: reads-from, synchronizes-with, happens-before, conflicts,
  and data races;
- `67-memory-ordering.md`: modification order, RMW adjacency, release sequences,
  and fence-mediated synchronization;
- `68-sequential-consistency.md`: one explicit global SC order and SC-read
  visibility constraints.

Lean models these layers in `Oak.HappensBefore` and `Oak.SequentialConsistency`.
These are language-level proofs; C/ISA refinement remains a separate proof and
testing obligation.

## 11. End-to-end tests

Acceptance spans the whole executable stack:

- parser/typechecker validate the exact CAS spellings, cell identity, arity, and
  carrier-typed expected/desired values;
- Semantic IR tests enumerate legal/illegal CAS pairs and keep lookup
  zero-allocation;
- evaluator tests execute both success and mismatch paths, including returned
  observed values and unchanged-on-failure storage;
- the evaluator and the compiled C are compared on every carrier and every
  atomic operation at and across the carrier's wrap point, for both signs, on
  every kind of atomic storage (`compiler/differential_atomic_width_test.go`);
- generated C is checked for strong C11 CAS, exact order constants, no heap
  calls, and no runtime order dispatch;
- native C execution validates CAS success/failure semantics;
- four pthreads perform 25,000 CAS-loop increments each against the same
  Oak-generated atomic cell; the exact final value is checked;
- the contention harness records total attempts and retries so CAS retry cost is
  explicit and measurable rather than hidden;
- Semantic IR execution tests cover HB/race, modification order, release
  sequences, fences, and global SC validation;
- ordinary Go CI, race-enabled integration where configured, golden output, and
  Lean proofs gate merge.

## 12. Verification status

| Layer | Status |
| --- | --- |
| atomic storage/source semantics | specified |
| single-order legality | proved in Lean |
| strong-CAS success/failure legality | proved in Lean |
| exact CAS source constructors | proved in Lean |
| parser/typechecker/evaluator | implemented + tested |
| C11 strong-CAS lowering | implemented + native-tested |
| compiler semantic lookup allocation | tested at zero allocations |
| contended CAS linearized final value | native-tested |
| CAS retry instrumentation | native-tested |
| core happens-before/data-race relations | specified + implemented + Lean-modeled in chapter 66 |
| modification order/release sequences/fences | specified + implemented + Lean-modeled in chapter 67 |
| global seq-cst order/read visibility | specified + implemented + Lean-modeled in chapter 68 |
| language-level memory relation set | explicit through seq-cst |
| C refinement of the total arithmetic macros | proved: `Oak.ArithmeticRefinement` transliterates `OAK_ARITH_U`/`OAK_ARITH_I` and proves each body equal to the fixed-width operator; `codegen/arithmetic_refinement_test.go` pins the emitted text |
| order tables and builtin catalogue | correspondence: `Oak.MemoryOrderRefinement` decides the `legal`/`casLegal` tables and the 29-builtin catalogue, `semir/memory_refinement_test.go` pins the same against the Go decision procedures |
| strong compare-exchange helper | refinement: `Oak.CompareExchangeRefinement` proves the `__oak_cas_*` body meets §3's value contract over C11's primitive; `codegen/compare_exchange_refinement_test.go` pins the text |
| checked, saturating, trapping arithmetic and checked shifts | refinement: `Oak.CheckedArithmeticRefinement` proves the helper decisions against 20-types §11.1a over the overflow builtins' contract; `codegen/checked_arithmetic_refinement_test.go` pins the text |
| explicit integer conversions | refinement: `Oak.ConversionRefinement` proves the `oak_conv_*` bodies to 20-types §11.1 for every admitted pair; pinned by `codegen/conversion_refinement_test.go` and `compiler/e2e_conversion_refinement_test.go` |
| C/ISA refinement of atomics and ordering | partial: the native AArch64 lowering (§7a) is checked at the seam and differentially tested against the C backend; `Oak.AArch64WeakMemory` proves MP/SB/IRIW and full/load-DMB/full-DSB consequences from an inductive `bob`/`DSB-ob`/`obs`/`ob` subset, while Sail-decoded barrier records index DMB and DSB ordering; the subset is mechanically certified against the pinned official CAT parser AST; C/LLVM, trace extraction, instruction-event tagging, DSB completion, ISB context synchronization, and complete CAT semantics remain open |
| AArch64 weak-memory litmus suite | language-level executable cases and Lean machine-projection theorems for their admitted subset, byte identity for all 156 pinned CAT library sources, an include-expanded AST certificate, eleven independent MP/SB/LB/IRIW/DMB/DSB/ISB cases plus two byte-pinned official BBM/VMSA catalogue cases against Arm's official CAT model at Herdtools7 commit `76d5bd259d4c4b553a0f52158b9638559b79a5b5` gate CI; the allowed bare-ISB case is a negative classification guard, and the stage-1 catalogue cases do not refine Oak's stage-2 path |
| target lock-free admission (C backend) | implemented + cross-compile-tested (§6) |

The next work is no longer to invent additional language-level memory-order
semantics. The restricted projection is now mechanically pinned; the remaining
closure is to formalize complete CAT semantics and connect C/LLVM-emitted
instructions to Arm event tags, reads-from, and coherence-after (target lock-free
admission is in place, §6). Higher-level SPSC/MPSC proofs should consume the
demonstrated subset rather than re-specifying atomics locally.

## Placement of statics

A static may declare its linker section with a placement clause after its
type — the clause form of `40-records.md` §6a, on a declaration:

```oak
ring: [8]u64 (section: ".shared")           // ELF
grant: [4096]u8 (section: "__DATA,grant")   // Mach-O: segment,section
```

The section name admits only `[A-Za-z0-9_.,$]`, so nothing but a plain
section spelling reaches generated C (`__attribute__((section(...)))`).
The spelling belongs to the target's object format: for a darwin target a
name without a segment (no comma, such as `.shared`) is rejected at the
declaration as `OAK-R0401`, which suggests the `__DATA,` form, rather
than reaching clang (`compiler/section_spelling.go`).
The same clause position carries a measured range, `(measured: lo, hi)`,
for a constant supplied at load (`60-effects-allocation.md` §10b); a
declaration has one clause or the other.
Fixed addresses are the linker script's job; only the section is language
surface. Together with `struct(align: N)`/`packed`, per-field `align`, and
`static_assert` over `size_of`/`offset_of`, this is the surface a ring or
grant window needs to live exactly where a stage-2 mapping expects it.
