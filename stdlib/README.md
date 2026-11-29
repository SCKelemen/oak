# Oak standard library, bootstrap implementation

`import(std)` loads the embedded Oak source in `stdlib/std.oak` through the
normal compiler pipeline. The library executes as generated C; its functions
are not Go runtime shims. Use `go run . program.oak` to emit C, then compile
that C with `cc -std=c99 -O2 program.c -o program`.

The legacy bootstrap module has unqualified exports. Repeated imports are
idempotent; conflicting declarations, aliases and unknown imports are rejected.
Standard-library files also load as qualified packages; new code should prefer
those package APIs as each bootstrap area migrates.

The experimental crypto packages `crypto/subtle`, `crypto/hmac`, and
`crypto/hkdf` are qualified imports only. See [CRYPTO.md](CRYPTO.md) for their
contracts, Go-inspired package plan, RFC tests, Tamarin models, and outstanding
ARM64/RV64 implementation and side-channel proof obligations.

## Networking

Use `import("net")` for IP values, host/port formatting, and name resolution,
`import("net/http")` for HTTP clients and servers, and
`import("net/grpc")` for RPCs. Each has a sibling test package,
`net/http/httptest` and `net/grpc/grpctest`. The lower-level packages are
`net/tcp`, `net/udp`, `net/quic`, `net/stream`, `net/status` and `net/tls`.
[Build instructions and examples](../lib/net/README.md)

## Paths, URLs and patterns

Import `"path"` for lexical operations on slash-separated paths and `"url"` for RFC 3986 reference parsing and resolution. Both packages expose byte ranges into the input. Import `"glob"` to match a whole path with `glob.matches(pattern, name)`. A single `*` stays within a path component. A complete `**` component can span directories. Malformed patterns return `path.PathError.BadPattern`.

Import `"regex"` to compile a pattern once and search multiple strings. `regex.matches(p, text)` searches for a match anywhere in the text. Anchor the expression with `^` and `$` for a whole-string match. `regex.find(p, text)` returns `.Missing` or `.Found(range)` with half-open UTF-8 byte offsets. An empty match has equal start and end offsets. Call `regex.close(p)` after the last use. Compiled expressions use the native SDK archive built by `make -C lib/net native`. [Go regexp syntax](https://pkg.go.dev/regexp/syntax)

The executable Oak examples cover nested paths, malformed patterns, Unicode and closed handles. [Pattern tests](../examples/networking/pattern_test.oak)

## Values and generic functions

`Option[T]`, `Result[T,E]`, and `Overflow` have canonical declarations within a
compilation using `import(std)`. Checked integer conversions use these declarations.
`option_or[T](item, fallback)` returns the payload or the supplied fallback.
Its fallback is evaluated eagerly, as an ordinary function argument.

Explicit calls such as `identity[u32](x)` and `ring_push[u8](cursor, data, x)`
specialize first-order unconstrained functions. Each concrete signature and body
passes type checking, borrow checking and discipline analysis. Specializations
use direct calls and inline values, with no boxes, vtables or allocation.
The compiler also infers type arguments when call arguments determine them.

The initial argument set is fixed-width integers, Bool and concrete named types.
Const parameters on functions, composite type arguments, generic methods,
and first-class generic function values are not implemented.
Constrained functions retain the existing type-checking path; unsupported generic
bodies are rejected before C emission. Programs are limited to 256 specializations.
Unused unconstrained templates are not emitted or universally body-checked.

## Ring over caller-owned storage

Create an initialized element array and a zero-initialized `[1]RingCursor`, then
borrow each with `span`. Capacity is the storage span's length and must be nonzero.
Keep that cursor paired with that storage for its active lifetime. All operations
require exclusive access; this is a sequential ring, not a concurrent SPSC queue.

```oak
import(std)

main: (): i32 {
  data: [8]u8
  state: [1]RingCursor
  storage: [*]u8 = span(&data)
  cursor: [*]RingCursor = span(&state)
  inserted: RingPush = ring_push[u8](cursor, storage, u8(42))
  item: Option[u8] = ring_pop[u8](cursor, storage)
  i32(option_or[u8](item, u8(0)))
}
```

| Operation | Contract |
| --- | --- |
| `ring_push[T]` | `Inserted` appends; `Full` leaves cursor and storage unchanged |
| `ring_pop[T]` | `Some(T)` removes the oldest element; `None` leaves an empty ring unchanged |
| `ring_check` | Checks cursor span length, nonzero capacity, head range and occupancy |

Push and pop do O(1) bookkeeping plus one element copy; storage costs O(capacity).
No operation grows or allocates. Index wraparound avoids overflowing `head+count`.
The cursor has explicit value semantics: copying it does not transfer ownership,
create independent storage, or duplicate a resource capability. This initial API
is for initialized copyable values; it does not enforce unique resources,
destruction or cursor/storage pairing through typestate.

A future owning `Ring[T,N]` wrapper can bind storage and cursor once borrowing of
aggregate storage is fully supported. The current API exposes both borrows rather
than accidentally passing a whole fixed-size ring by value.

## Atomics (`import("atomic")`)

`atomic` is the qualified spelling of the language's atomic builtins and the
home of the read-modify-writes that are compositions. The cell type is the
language's `Atomic[T]` and a cell is named by storage path, so nothing is
wrapped: `atomic.load_acquire(cursor[0].tail)` *is*
`atomic_load_acquire(cursor[0].tail)`, substituted by the module loader, and
emits the same instructions.

- `atomic.load_<order>`, `atomic.store_<order>`, `atomic.exchange_<order>`,
  `atomic.compare_exchange_<success>_<failure>`, `atomic.fence_<order>`, and
  the fetch family `atomic.fetch_add_`, `fetch_sub_`, `fetch_and_`,
  `fetch_or_`, `fetch_xor_<order>`: the builtins, at exactly the orders the
  language defines. Fetch operations and exchange return the prior value;
  compare-exchange returns the observed value.
- `atomic.fetch_max_u32_relaxed(cells, index, value)` and the `_acq_rel` and
  `_seq_cst` forms, with `fetch_min_u32`, `fetch_max_u64`, `fetch_min_u64`:
  the cell `cells[index]` becomes the unsigned maximum (minimum) of its value
  and `value`; the prior value is returned. Lock-free compare-exchange
  loops. The `_relaxed` form writes nothing when the cell already holds the
  result; the other two complete a compare-exchange on every call, so every
  call is a publication point.

No allocation, no blocking, no dependency. Which carriers a target admits,
and which operations are wait-free there, is the table in
`docs/spec/89-atomic.md` §6.

## Concurrent rings (`import("rings")`)

`rings` holds the two queue shapes a storage engine runs between threads,
over storage the caller owns and borrows as spans — a cursor record whose
atomic cells are named through the span, plus an element array. Capacity is
the storage span's length and must be a power of two no larger than 2^31;
positions are monotone `u32` counters that wrap, and the slot is the
position masked (`Oak.Rings.wrapped_difference`, `mask_eq_mod`).

```oak
package main

import("rings")

state: [1]rings.SpscCursor
data: [256]u32

produce: (n: u32): () {
  cursor: [*]rings.SpscCursor = span(&state)
  storage: [*]u32 = span(&data)
  i: u32 = 0
  while i < n {
    rings.spsc_push[u32](cursor, storage, i) ? { i = i + 1 } | { i = i }
  }
}
```

| Operation | Contract |
| --- | --- |
| `spsc_push[T](cursor, storage, item)` | producer only; `true` appends, `false` leaves a full ring unchanged; the slot write is released by the store of `tail` |
| `spsc_pop[T](cursor, storage)` | consumer only; `Some(T)` removes the oldest item, `None` leaves an empty ring unchanged; the slot read precedes the release of `head` |
| `spsc_count(cursor)` | items between the indices as this thread sees them |
| `mpsc_init(cursor, seqs)` | readies every slot (`seq = slot`) before any thread touches the ring; `seqs` is `[N]SeqCell`, one sequence cell per 64-byte line |
| `mpsc_push[T](cursor, seqs, storage, item)` | any producer, concurrently; claims a position by compare-exchange on `tail`, publishes with a release of the slot's sequence; `false` when full |
| `mpsc_pop[T](cursor, seqs, storage)` | the single consumer; `Some(T)` for the oldest published item, `None` otherwise; recycles the slot with a release of `seq = pos + capacity` |

| `mpmc_init(cursor, seqs)` / `mpmc_push[T]` / `mpmc_pop[T]` | the Vyukov bounded queue whole: producers claim on `tail`, consumers on `head`, both by compare-exchange; `false`/`None` when full/empty |
| `mpsc_claim(cursor)` / `mpsc_publish[T](seqs, storage, pos, item)` | the ticket producer: one fetch-add claim that never fails, then a publish that is `false` until the consumer recycles the slot (retry or yield); the consumer is `mpsc_pop` |
| `mpmc_claim_push` / `mpmc_publish[T]`, `mpmc_claim_pop` / `mpmc_take[T]` | the ticket MPMC: producers and consumers each claim a position by fetch-add and then publish or take it once the sequence cell allows; `mpmc_take` is `None` until published |
| `intrusive_init(cursor, nodes)` | node 0 becomes the stub; links are index + 1, 0 none |
| `intrusive_push(cursor, nodes, id)` | wait-free for any producer: one exchange on `head`, one release store of the previous node's link; the caller wrote the node's payload before |
| `intrusive_pop(cursor, nodes)` | the single consumer: `Item(id)` hands the oldest node back, `Empty`, or `Busy` when the next place is claimed but not yet linked |

**Two claim styles, the application's choice.** `mpsc_push`/`mpmc_push`
claim by compare-exchange and refuse a full ring at once, at the cost of
retried claims under producer contention; the ticket forms claim by
fetch-add — never a retry, never a refusal — but the position handed out
must be published or taken eventually (a claimed, unpublished position
stalls the consumers behind it), so the application decides how to wait.
Use one style per ring. Both share the sequence-cell handoff and the same
consumers. The cost table below records both.

FIFO per producer (`Oak.Rings.pop_returns_pushed`), no push into a full
ring (`count_le_cap`), distinct claims on every counter (`claims_distinct`,
`mpmc_consumer_claims_distinct`), the intrusive exchanges threading one
chain (`exchange_chain`, `exchange_final`), and the payload handoffs
race-free under the release/acquire pairs (`spsc_payload_race_free`,
`spsc_reuse_race_free`, `mpsc_payload_race_free`,
`intrusive_payload_race_free`).
Each SPSC side caches the other's index and refreshes it only when the cache
says stop, so an uncontended push or pop touches one cache line of the
cursor; the two indices live on separate 64-byte lines, and each MPSC/MPMC
sequence cell on its own (`SeqCell`). Costs are measured in
[`benchmarks/rings/`](../benchmarks/rings/RESULTS.md): about 10 ns per item
through the SPSC ring, 60 through the intrusive queue with four producers,
150–220 through the compare-exchange rings at four producers (claim
contention; under 25 ns with one). Witnessed
sequentially in both realizations and across pthreads, plain and under
ThreadSanitizer (`compiler/e2e_rings_test.go`), and under the memory
refinement layers: the compiled operations carry `ldar`/`stlr` and the
exclusive or LSE forms on AArch64 and the fences and `lr`/`sc`/`amoswap.aqrl`
forms on RISC-V (`compiler/e2e_rings_targets_test.go`), and the threaded
harness cross-builds for both Linux targets.

## Reductions (`import("reduce")`)

Reductions whose grouping is a language fact (`docs/spec/55-parallelism.md`
§4; `Oak.Reduce` in Lean).

| Function | Semantics |
| --- | --- |
| `tree[T](xs: []T, zero: T, f: (T, T) -> T)` | The balanced binary-counter tree: four elements give `f(f(x0, x1), f(x2, x3))`, the `simd.reduce_add` grouping; an empty view yields `zero`, which takes no other part. Identical on every backend, no associativity assumed. O(n) work, one 64-entry stack. |
| `left[T](xs: []T, zero: T, f: (T, T) -> T)` | The sequential left fold `f(f(zero, x0), x1) ...`. |
| `reduce[T](xs: []T, zero: T, f: (T, T) -> T)` | The reduction whose order the enclosing `order tree \| left \| bounded { }` block declares (`55-parallelism.md` §4): `tree` outside every block — the exact order is the default; `bounded` lowers to `chain` and is refused unless `f` declares `laws { associative }` (an operator or a plain binary function); there is no unchecked order. |
| `chain[T](xs: []T, zero: T, f: (T, T) -> T)` | The left fold from the first element, `zero` only for the empty view; what `tree` computes under associativity (`Oak.Reduce.tree_eq_chainFold`) with no stack of partials; what `reduce` computes inside `order bounded { }` when `f` declares `laws { associative }` (`10-syntax.md` §14a). |
| `lane_of(i: u32, run: u32, count: u32): u32` | The lane element `i` of a reduction lands in, with runs of `run` consecutive elements per lane: `(i / run) % count`. |
| `lanes[T](xs: []T, zero: T, f: (T, T) -> T, count: u32, run: u32)` | The lane rule as an order (`55-parallelism.md` §4): `count` lane-strided partials (a power of two up to 256), each folding its elements in index order from `zero`, then the xor butterfly over the lanes at offsets `count/2 … 1`, lane 0's value the result. One lane is `left` (`Oak.Reduce.lanes_one`); under `laws { associative, commutative, identity(zero) }` every count and run is `left` (`lanes_eq_left`). The same bits in the interpreter, the C, and a kernel's threadgroup (`group_lanes`). |
| `group_lanes[T](group: u32, xs: []T, lo: u32, m: u32, zero: T, f: (T, T) -> T, run: u32)` | `lanes` over the `m` elements at `lo` with the group's size as the lane count: in a kernel, the cooperative form whose threads are the lanes (`56-kernels.md` §7). |
| `fold[S, T](xs: []T, init: S, step: (S, T) -> S)` | The sequential left fold with a state of its own type: `left` when `S` is `T`; the online-softmax pass carrying `(max, sum)` is `fold` with the merge as its step. |
| `tree_map[T, S](xs: []T, zero: S, lift: (T) -> S, merge: (S, S) -> S)` | `tree` over the lifted elements without the intermediate array; for an associative `merge` it equals `fold(xs, lift(x0), step)` with `step(s, x) = merge(s, lift(x))` on non-empty input (`Oak.Reduce.fold_eq_tree_map`) — the two orders a program may name for one merge, and the theorem that they are one value (`55-parallelism.md` §4, "an order is a function"). |
| `group_tree[T](group: u32, xs: []T, lo: u32, m: u32, zero: T, f)` | `tree` over the `m` elements at `lo` (`m <= group` asserted); in a kernel body with a literal power-of-two `group` it is the cooperative threadgroup reduction (`56-kernels.md` §7), the same grouping computed by `group` threads together. |

When `f` is an operator declaring `laws { associative }` the two agree on
non-empty input (`Oak.Reduce.tree_assoc`), and `tree` is lowered to
`chain`. `f`, `step`, `lift`, and
`merge` carry the empty effect row (`(T, T) -> T effects { }`, `60-effects-allocation.md` §2a): a
combine performs no effects, which is what lets a kernel body call
`reduce.tree` (`56-kernels.md` §7) and what a regrouping backend relies on.

## Shape in the type (`import("shape")`)

Matrices whose dimensions are const parameters (`docs/spec/56-kernels.md`
§8b): `Mat[R, N, K]` is a row-major `N × K` matrix over a view, and the
functions over it share the dimensions in their signatures, so a shape
mismatch is a type error at the call.

| Function | Meaning |
| --- | --- |
| `Mat[R, N: u32, K: u32]`, `mat_of[R, N, K](data: View[f32, R])` | An `N × K` row-major matrix over the first `N * K` elements of `data` (the shape must fit). |
| `mat_rows`, `mat_cols`, `mat_at(m, i, j)` | The dimensions (constants of the type) and element `(i, j)` at `i * K + j`, shape-checked against the constants. |
| `mat_matvec(w: Mat[R, N, K], x: [K]f32, out: [*]f32)` | `out[i] = Σₖ w[i, k] · x[k]`, left to right from 0; the vector's length is `K` by type. |
| `mat_matmul(a: Mat[A, N, K], b: Mat[B, K, M], out: [*]f32)` | `a · b` row major into `out` (`N * M` elements); the shared `K` is the type equation. |
| `mat_row_major`, `mat_tensor` | The layout-typed `RowMajor2` and the strided `Tensor2` of the tensor package over the same storage. |

## Tensors (`import("tensor")`)

Rank-2 tensors as records over borrowed views (`docs/spec/56-kernels.md`
§8; the ml pilot's request F6): a shape, strides, and an offset into
row-major storage. Transposition and row selection are new records over
the same view, never copies; results leave through `MutTensor2` over a
caller-owned span, so nothing allocates.

| Function | Semantics |
| --- | --- |
| `tensor_of[R](data: View[f32, R], rows, cols)` / `tensor_mut_of[R](data: Span[f32, R], rows, cols)` | Contiguous row-major matrices over a view or span; the shape must fit (`assert`). |
| `RowMajor2[R]`, `ColMajor2[R]`, `row_major_of`, `col_major_of`, `row_major_at`, `col_major_at`, `row_major_transpose`, `col_major_transpose`, `row_major_tensor`, `col_major_tensor`, `matvec_rows` | Layout in the type (`56-kernels.md` §8a): matrices whose strides are their type's — `(i, j)` at `i * cols + j` (row major, `j` contiguous) or `i + j * rows` (column major). Transposition retypes the same storage; `matvec_rows(w: RowMajor2, x, out)` takes only the k-contiguous layout; either converts to the strided `Tensor2`. |
| `tensor_strided[R](data, rows, cols, row_stride, col_stride, offset)` | An explicit layout over a view: element `(i, j)` is `data[offset + i * row_stride + j * col_stride]`; the last element must fit. With `view_as[f32](rows)` (`50-borrowing.md` §8d) a record field across positions is a tensor with no copy: `k` of a `[q \| k \| v]` row is `tensor_strided(view_as[f32](rows), positions, D, 3 * D, 1, D)`. |
| `tensor_at(t, i, j)`, `tensor_get(t, i, j)`, `tensor_set(t, i, j, v)` | Element access through `tensor_index`, which traps on an out-of-shape pair; the view's bounds check guards the rest. |
| `tensor_transpose(t)`, `tensor_row(t, i)` | The transposed view (strides swapped) and row `i` as a `1 x cols` tensor, both over the same storage. |
| `tensor_sum(t)` | Every element in row-major order, left to right, from 0. |
| `tensor_matmul(a, b, out)` | `out[i, j]` is the inner product of row `i` of `a` and column `j` of `b`, accumulated left to right from 0; shapes `m x k`, `k x n`, `m x n` asserted. |
| `tensor_relu(x, out)`, `tensor_add(a, b, out)`, `tensor_scale(x, s, out)`, `tensor_fill(t, v)` | Elementwise into `out`, shapes asserted. |

A kernel (`56-kernels.md`) computes the same element function per grid
position over `t.data` and the shape scalars, since kernels take no
records. `Oak.Stdlib.TensorLaws` proves the transposition laws over the
extraction, that `tensor_sum` is the row-major left fold from zero
(`tensor_sum_spec`), and that `tensor_matmul` into a contiguous output
writes the inner product at every `(i, j)` in shape (`tensor_matmul_spec`).

## UTF-8 validation (`import("utf8")`)

`utf8.valid(bytes: []u8): Bool` is the well-formedness predicate of Unicode
Table 3-7 over Oak's portable vectors (`docs/spec/93-simd.md` §1.5): the
Keiser and Lemire lookup-table classification, sixty-four bytes a step,
zero allocation, no bounds check in its loop. The program is proved to
accept exactly the valid streams of `Oak.Utf8Validity`
(`Oak.Utf8Blocks.program_valid`), and the `is_valid_utf8` builtin lowers
to it in every module build. Measured at 13.1 GB/s beside simdutf's 13.3
(`benchmarks/state-machines/cross/`).

`utf8.locate(bytes: []u8): u32` is its positioned form: the offset of the
first ill-formed byte, or `len(bytes)` when well-formed — reject fast per
step, then the scalar decoder from a sequence boundary (`70-strings.md`
§4a). It agrees with `utf8.first_error` on every input.

The package is a leaf: it imports nothing, and `strings` builds on it
(`docs/spec/72-utf8.md`). Its scalar operations are `utf8.is_scalar(value)`,
`utf8.scalar_width(value)`, `utf8.count(src): Result[u32, utf8.Error]`,
`utf8.first_error(src)`, and `utf8.first_error_at(src, start)`; the
`strings` names `unicode_is_scalar`, `utf8_width`, `utf8_count`,
`utf8_validate`, `utf8_first_error`, and `utf8_first_error_at` are derived
from them.

| Function | Semantics |
| --- | --- |
| `valid` | true iff `bytes` is well-formed UTF-8: no overlong forms, no surrogates, nothing above U+10FFFF, no truncated sequence, no stray continuation |

## Literal sets (`import("literals")`)

`stdlib/literals.oak` is the Teddy prefilter of Hyperscan written in
Oak's portable vectors (`docs/spec/113-literals.md`): a set of literals
in eight buckets, a low-nibble and a high-nibble table of bucket masks
for each of the first three bytes of every literal, sixty-four bytes a
step, candidates verified against the literal. `build(patterns, starts,
total, tables)` fills the 96-byte tables for a set given as the
concatenated `patterns` with `starts[j] .. starts[j+1]` literal `j`;
`count`, `find_from`, `which_at`, and `literal_at` take the set the same
way. The `literals` declaration is the compile-time spelling: its tables
are precomputed by the compiler and its projected functions call this
kernel. Sound by `Oak.Teddy`; measured at 0.10 ns/byte on sixteen HTTP
tokens, the hand-written C ceiling, ahead of Vectorscan (0.18) and RE2
(1.69) (`benchmarks/scanning/`).

| Function | Semantics |
| --- | --- |
| `groups_of` | one eight-bucket group per sixteen literals: `⌈total / 16⌉` |
| `build` | fills the six nibble tables of every group (96 bytes per group); every literal at least three bytes |
| `count` | occurrences of every literal, overlapping and coincident ones each counted |
| `find_from` | first position at or after `start` where some literal occurs, else `len(bytes)` |
| `which_at` | index of the first literal occurring at `pos`, else `total` |
| `literal_at` | whether literal `j` occurs at `pos` |
| `Carry`, `carry()` | the state of a stream: the last bytes so far (one less than the longest literal, at most 63) |
| `feed` | the occurrences ending in one more chunk; the carry advances. Feeds over an input's chunks sum to `count` of the whole |

## Bit operations (`import("bits")`)

`bits` is the leaf of the library: it imports nothing, allocates nothing, and
every function is total. Each operation names its width; `W` below is `u8`,
`u16`, `u32`, or `u64` unless noted.

| Function | Result |
| --- | --- |
| `bits.count_ones_W(x)` | `u32` number of one bits |
| `bits.leading_zeros_W(x)`, `bits.trailing_zeros_W(x)` | `u32` zero bits above the highest / below the lowest one bit; the width for zero |
| `bits.bit_len_W(x)` | `u32` bits needed to represent `x`; 0 for zero |
| `bits.rotate_left_W(x, count)`, `bits.rotate_right_W(x, count)` | `x` rotated by `count mod width`; `count` is any `u32` |
| `bits.reverse_bits_W(x)` | the bits in the opposite order |
| `bits.reverse_bytes_W(x)` | the bytes in the opposite order (`u16`, `u32`, `u64`) |
| `bits.is_power_of_two_W(x)` | `Bool`; false for zero |
| `bits.next_power_of_two_W(x)` | `Result[W, Overflow]`: the least power of two at or above `x`, 1 for zero |
| `bits.add_carry_W(a, b, carry)` | `bits.SumU32` / `SumU64` `{ sum, carry }` (`u32`, `u64`) |
| `bits.sub_borrow_W(a, b, borrow)` | `bits.DifferenceU32` / `DifferenceU64` `{ difference, borrow }` (`u32`, `u64`) |
| `bits.mul_wide_W(a, b)` | `bits.ProductU32` / `ProductU64` `{ high, low }` (`u32`, `u64`) |

No count traps: a rotation by zero, by the width, or by `u32(4294967295)` is
defined, and the zero counts of zero are the width. Carries and borrows are
`Bool`. `next_power_of_two` reports `Overflow` above `2^(width-1)` instead of
wrapping to zero. The bodies are portable shift-and-mask definitions that an
optimizing C compiler selects as `cnt`, `clz`, `rbit`, `rev`, `ror`, `adcs`,
and `umull`; `docs/spec/74-bits.md` records exactly which, at which
optimization level, and what is proved.

## Bytes (`import("bytes")`)

| Function | Result and work |
| --- | --- |
| `bytes.copy_into(dst, src)` | `Result[u32,bytes.CopyError]`; copies all bytes in O(length), or returns `DestinationTooSmall` before any write |
| `bytes.equal(left, right)` | Bool; O(length) when lengths agree; not a cryptographic constant-time comparison |
| `bytes.find(src, needle)` | `Option[u32]` containing the first matching index; O(length) |
| `bytes.range_fits(length, offset, width)` | Non-wrapping complete-range predicate; zero width fits at the end. The package spelling of the core prelude's `index_range_fits` |
| `bytes.fill(dst, value)` | Initializes every byte of the mutable span |
| `bytes.copy_at(dst, offset, src)` | Whole-source offset copy or atomic `bytes.OutOfBounds` failure |
| `bytes.move_within(storage, dst, src, count)` | Overlap-safe move within one exclusive span or atomic failure |
| `bytes.order(left, right)` | The core `Ordering` in unsigned-byte lexicographic order; a shorter equal prefix is `Less` |
| `bytes.compare(left, right)` | -1, 0, or 1: the integer spelling of `bytes.order` |

Byte functions allocate nothing. Copy requires the normal nonconflicting
source/destination borrows; it is not an overlapping-memory move primitive.
The old `ByteRangeError` and `bytes_*` names remain in `import(std)` as
compatibility spellings derived from the same source until the flat prelude is
removed; short package names are not leaked into the flat namespace. The
normative contract and proof status are in `docs/spec/76-bytes.md`.

## Ordering and comparison (`import("cmp")`)

`Ordering: type = Less | Equal | Greater` is declared in the core prelude, so
`derive.compare`, `bytes.order`, and this package share one type. `cmp` holds
its operations; it depends on the core only and allocates nothing.

| Function | Result |
| --- | --- |
| `cmp.compare(a, b)` | `Ordering` of two machine integers of one type; generic, instantiated per type |
| `cmp.minimum(a, b)`, `cmp.maximum(a, b)` | The lesser and the greater machine integer |
| `cmp.clamp(x, low, high)` | `minimum(maximum(x, low), high)`; total, and `high` when the bounds are inverted |
| `cmp.reverse(o)` | Exchanges `Less` and `Greater` |
| `cmp.then(first, second)` | Lexicographic composition: `second` when `first` is `Equal` |
| `cmp.sign(o)` | -1, 0, or 1 as `i32` |
| `cmp.is_less(o)`, `is_equal`, `is_greater`, `is_less_or_equal`, `is_greater_or_equal`, `is_not_equal` | The six relations as `Bool` |
| `cmp.total_f32(a, b)`, `cmp.total_f64(a, b)` | IEEE 754 totalOrder: every NaN and both zeros ordered, `Equal` only for identical bit patterns |
| `cmp.total_bits_u32(a, b)`, `cmp.total_bits_u64(a, b)` | The same order over stored bit patterns |
| `cmp.total_key_f32(x)`, `cmp.total_key_f64(x)`, `cmp.total_key_bits_u32(p)`, `cmp.total_key_bits_u64(p)` | The signed integer key whose order is the total order |
| `cmp.partial_f32(a, b)`, `cmp.partial_f64(a, b)` | `Option[Ordering]` under `<` and `==`; `None` exactly when an operand is NaN |

```oak
import("cmp")

Version: type = struct { major: u32, minor: u32 }

newer: (a: Version, b: Version): Bool =
  cmp.is_greater(cmp.then(cmp.compare(a.major, b.major), cmp.compare(a.minor, b.minor)))
```

The integer operations reject `f32` and `f64` operands at compile time: under
`<` a NaN has no `Ordering`, so a float comparison names its order,
`total_*` or `partial_*`. The float intrinsics `min`, `max`, and `abs` are
unchanged beside the package, which is why its integer operations are spelled
`minimum` and `maximum`. `cmp` is a qualified package only; it is not part of
`import(std)`. The normative contract, emitted-instruction shapes, and proof
status are in `docs/spec/84-cmp.md`.

## Bounded bitsets (`import("bitset")`)

Bitsets use caller-owned bytes, with bit zero in the least significant bit of
byte zero. Pass the logical bit count on each call; it may be zero and need not
fill the backing storage. `bitset.storage_bytes(bits)` computes the required
byte count without overflow, including for the maximum u32 bit count.

| Function | Contract |
| --- | --- |
| `bitset.contains(storage, bits, index)` | `Result[Bool,bitset.Error]`; reads one logical bit in O(1) |
| `bitset.set(storage, bits, index, value)` | `Result[Bool,bitset.Error]`; returns the previous bit and updates it in O(1) |
| `bitset.count_ones(storage, bits)` | `Result[u32,bitset.Error]`; counts logical set bits in O(bits) |

Read operations take `[]u8`; set takes `[*]u8`. Insufficient backing storage
returns `StorageTooSmall` before index validation; an index outside the logical
range returns `BitOutOfRange`. Errors do not mutate storage. Set preserves every
other bit, including unused tail bits and spare bytes. Count ignores those bits.
Storage must be initialized; use zero-initialized arrays for an empty set.
These are sequential operations and do not implement atomic bitmap allocation.
The old `BitSetError` and `bitset_*` names remain as `import(std)` compatibility
spellings derived from the same source; generic names are not added to the flat
namespace. See `docs/spec/77-bitset.md` for the normative contract and proof
status.

## Explicit endian encoding (`import("endian")`)

`endian.read_u16_le`, `endian.read_u32_le`, and `endian.read_u64_le` decode
little-endian integers; replace `_le` with `_be` for big-endian. They accept
`(src: []u8, offset: u32)` and return `Result[u16|u32|u64,endian.Error]` with
the corresponding concrete integer type.

The matching `endian.write_u16_le` / `_u32_le` / `_u64_le` functions (and
`_be` variants) accept `(dst: [*]u8, offset: u32, value)` and return
`Result[u32,endian.Error]`: success reports the number of bytes written, not
the next offset. All accesses are byte-oriented, independent of host
endianness, with no alignment requirement beyond byte storage and no
allocation.

Every function checks that its entire range fits before indexing or writing.
`BufferTooSmall` covers both an invalid offset and an incomplete integer; failed
writes leave all bytes unchanged. Range checks subtract only after validating
the offset, so even `u32(4294967295)` fails safely. Bytes outside successful
writes remain unchanged. These operations encode integers only; they do not
provide a record format, checksum, persistence ordering, or transaction protocol.

The old `EndianError` and `bytes_read_*` / `bytes_write_*` names remain as
derived `import(std)` compatibility spellings. See `docs/spec/78-endian.md` for
the normative contract and proof-directed optimization requirements.

## Integer text (`import("strconv")`)

`strconv` converts machine integers to and from ASCII text in caller-owned
bytes. It imports nothing, so a package that only needs digits does not pull
in `strings` and its Unicode tables. Width, signedness, and radix are in every
name; there is no runtime radix or width.

| Function | Result |
| --- | --- |
| `strconv.format_u8` … `format_u64`, `format_i8` … `format_i64` `(dst, offset, value)` | Decimal at `dst[offset]`; `Ok(count)`, or `Err(BufferTooSmall)` with `dst` unchanged |
| `strconv.format_hex_uN`, `format_hex_upper_uN`, `format_binary_uN` | The same shape in hexadecimal (lower or upper case) and binary, without prefix or leading zeros |
| `strconv.MAX_DECIMAL_U64`, `MAX_DECIMAL_I32`, `MAX_HEX_U32`, `MAX_BINARY_U8`, … | The exact largest count of each formatter, for sizing a buffer |
| `strconv.parse_u8` … `parse_u64`, `parse_i8` … `parse_i64`, `parse_hex_u8` … `parse_hex_u64` `(src)` | The whole input as one number: `Ok(value)`, or `Err` of `Empty`, `InvalidDigit(position)`, or `OutOfRange` |
| `strconv.scan_uN`, `scan_iN`, `scan_hex_uN` `(src, start)` | The longest number at `start`: a record of `value`, `end`, and `Digits`, `NoDigits`, or `OutOfRange` |

A formatter checks that the whole numeral fits before it stores anything, so
a refused call changes no byte, and the fit check cannot wrap for any `u32`
offset. A parser accepts digits only, with an optional `-` for the signed
types: no `+`, whitespace, prefix, or separator. Leading zeros are accepted.
The value is never wrapped or truncated: a number outside the named type is
`OutOfRange`, and the first failure in input order is the one reported.
A scan is the same engine without the requirement that the input end at the
number; larger parsers use it to consume a field and continue at `end`.

Formatting a value below 2^32 uses only 32-bit division by a constant, and
parsing uses none, so the package suits 32-bit freestanding targets. The
`strconv_*`, `Strconv*`, and `STRCONV_*` names are the derived `import(std)`
compatibility spellings. See `docs/spec/73-strconv.md` for the normative
contract, the differences from the other digit routines in the library, and
the proofs.

## Byte ranges

`bytes.fill(dst, value)` initializes every byte in a mutable span.
`bytes.copy_at(dst, offset, src)` copies the whole source at an explicit offset.
`bytes.move_within(storage, dst, src, count)` moves bytes within one exclusive
span, handling both overlap directions. The latter two return
`Result[u32,bytes.RangeError]`; `OutOfBounds` leaves all bytes unchanged. A zero
count permits offsets at the end, but not beyond it. `bytes.order(left, right)`
returns the core `Ordering` in unsigned-byte lexicographic order, with shorter
equal prefixes first; `bytes.compare(left, right)` is the same result as -1, 0,
or 1. None of these functions allocates.

## Contiguous buffers (`import("buffer")`)

`buffer.Cursor` tracks a contiguous live range `[start, end)` in caller-owned
storage. Start with a zero-initialized `[1]buffer.Cursor` and initialized byte
array. Keep the cursor paired with the same storage; copying it does not create
independent storage. These APIs require exclusive access to the cursor and are
sequential. Corrupted cursors trap before operations access storage.

| Function | Behavior |
| --- | --- |
| `buffer.live_len(cursor, capacity)` | Number of live bytes |
| `buffer.tail_space(cursor, capacity)` | Available contiguous append space |
| `buffer.append(cursor, storage, src)` | Appends all source bytes or returns `Full`, unchanged |
| `buffer.peek(cursor, storage)` | O(1) read-only live interval borrowing the storage view; no copy or consumption |
| `buffer.peek_into(cursor, storage, dst)` | Fills the whole destination without consuming, or returns `InsufficientData`, unchanged |
| `buffer.read_into(cursor, storage, dst)` | Exact peek followed by consume on success |
| `buffer.consume(cursor, capacity, count)` | Advances start, or returns `InsufficientData`, unchanged |
| `buffer.compact(cursor, storage)` | Moves live bytes to offset zero; returns their count |
| `buffer.reset(cursor)` | Clears offsets without erasing storage |

Append, copying peek/read, and consume return `Result[u32,buffer.Error]` with the byte
count on success. Supply the actual backing capacity to metadata-only operations.
Consuming the last live byte resets both offsets. Append never compacts implicitly;
call compact to reclaim a consumed prefix. Append/read/peek_into cost O(copied bytes),
compact costs O(live bytes), and metadata operations cost O(1). Storage passed to
append/compact is `[*]u8`; copying peek/read takes `[]u8` plus a separate mutable destination.
`peek` instead returns an O(1) read-only view tied to the storage region. It
captures the current interval without consuming; writes and compaction remain
forbidden while that observation lives.
Use lexical scopes to release a write borrow before creating a read view.

Returning borrowed slices is not yet supported by Oak's borrow checker, so these
read APIs copy into caller-provided storage. There is no owning buffer object,
automatic growth, allocator, zero-copy returned view, or implicit byte erasure.
The old `ByteBufferCursor`, `BufferError`, and `buffer_*` names remain as
mechanically derived `import(std)` compatibility spellings.

## Fluent byte builder (`import("buffer")`)

```oak
import("buffer")

main: (): i32 {
  data: [4]u8
  storage: [*]u8 = span(&data)
  built: buffer.Builder = buffer.builder().
    append_byte(storage, u8(10)).
    append_byte(storage, u8(32))
  result: Result[u32, buffer.Error] = built.finish()
  count: u32 = result ? | .Ok(n) => n | .Err(e) => u32(0)
  assert(count == u32(2))
  i32(storage[0]) + i32(storage[1])
}
```

`buffer.Builder` is a small value record containing `length` and `failed`. The builder
owns no storage and holds no borrow. Keep the same storage paired with a chain.
`buffer.append_bytes(builder, storage, src)` and
`buffer.append_byte(builder, storage, value)` return updated state;
`buffer.finish(builder)` returns the length or `Full`.
An append that does not fit writes nothing, preserves the successful prefix,
and sets a sticky failure: later appends write nothing. Earlier successful writes
are not rolled back. Reset by constructing a new builder; this does not erase bytes.
Copies of builder state alias the same caller-selected storage and are not snapshots.

Uniform call syntax resolves `.append_bytes(...)`, `.append_byte(...)`, and
`.finish()` statically through the receiver type's `buffer` package, with the
receiver supplied exactly once as the first argument. The usual type, borrow,
and discipline checks run on the plain calls. Free-function spelling remains
available. The old `ByteBuilder`, `byte_builder`, and `.finish_bytes()` names
remain in `import(std)` as mechanically derived compatibility spellings.

The builder uses no boxes, heap allocation, closures or virtual dispatch. Its
value state and direct calls can be inlined and removed by the C optimizer;
that is an optimization opportunity, not a guarantee for every program or build
mode. A Linux amd64 CI regression compares a constant single-byte fluent chain's
`-O3` assembly with a direct constant return. Dynamic lengths still need bounds
checks, copying still performs work, and an unoptimized build may retain calls.

The normative cursor, builder, storage, and proof contracts are in
`docs/spec/79-buffer.md`.
Native Apple Silicon optimizer validation remains separate work.

## Text for emitters

A code emitter — a Metal source, a diagnostic, a table for another tool —
is text into a caller-owned buffer, and the pieces are already here: the
`TextBuilder` of `strings` (`STRINGS.md`) for text, runes, and integers,
`float_format` for a float's shortest round-trip spelling into a small
scratch, appended as text. No allocation, no format string; the builder's
failure is sticky and `finish_text` reports it once.

```oak
import(std)

emit_binding: (dst: [*]u8, name: []u8, value: f64, index: u32): Result[u32, TextError] = {
  digits: [32]u8                       // FLOAT_TEXT_SIZE holds any shortest spelling
  n: u32 = 0
  true ? {
    scratch: [*]u8 = span(&digits)     // the span ends with this block,
    n = float_written(float_format(scratch, value))
  }
  text: []u8 = view(&digits)           // so the view of the digits can begin
  b: TextBuilder = text_builder()
  b = append_text(b, dst, name)
  b = append_text(b, dst, text_literal(" = "))
  b = append_text(b, dst, text[u32(0):n])
  b = append_text(b, dst, text_literal(" // #"))
  b = append_u64(b, dst, u64(index))
  b = append_rune(b, dst, u32(10))
  finish_text(b)                       // "y = 1.5e-05 // #7\n"
}
```

`float_format_fixed` and `float_format_exp` are the fixed and exponent
forms with a digit count, `append_i64` and `append_u64_radix` the signed
and radix integers (`compiler/e2e_emitter_text_test.go` runs this
example). The one thing an emitter for a C-family target adds is a
suffix — `f` after an `f32` literal — which is an `append_rune`.

## Bounded array lists (`import("array_list")`)

The array-list API borrows initialized `[N]T` storage and a zero-initialized
`[1]array_list.Cursor`. `cursor[0].length` tracks the live prefix. Keep the cursor
paired with the same storage and pass its actual capacity to metadata operations.
The API uses a separate cursor and span, like the ring; there is no
owning `ArrayList[T]` aggregate or allocator-backed growth yet.

| Operation | Result | Cost |
| --- | --- | --- |
| `array_list.push(cursor, storage, value)` | Inserted index, or `Full` | O(1) |
| `array_list.insert(cursor, storage, index, value)` | Inserted index, or `OutOfBounds` / `Full` | O(length - index) |
| `array_list.get(cursor, view, index)` | Value copy, or `OutOfBounds` | O(1) |
| `array_list.set(cursor, storage, index, value)` | Previous value, or `OutOfBounds` | O(1) |
| `array_list.pop(cursor, storage)` | Last value, or `Empty` | O(1) |
| `array_list.remove(cursor, storage, index)` | Removed value, preserving order | O(length - index) |
| `array_list.swap_remove(cursor, storage, index)` | Removed value, replacing it with the last element | O(1) |
| `array_list.clear(cursor, capacity)` | Logical reset; no erasure | O(1) |

Fallible operations return `Result[Payload,array_list.Error]`. Removal outside the
live prefix returns `OutOfBounds`. Insert permits `index == length` and validates
the index before capacity. Errors preserve both length and every backing element.
Array-list get takes `[]T`; other element operations take `[*]T`. Generic calls
infer T from the arguments. Costs above exclude the size of an element copy.
Elements must be initialized, copyable values; no resource destruction or ownership
transfer is performed. Removal and clear leave stale bytes outside the live prefix.
The old `ArrayListCursor`, `CollectionError`, and `array_list_*` names remain as
derived `import(std)` compatibility spellings. See `docs/spec/81-array-list.md`.

## Intrusive lists and queues

Embed `slist: SListHook` and/or `dlist: DListHook` in a concrete node record.
Algorithms specialize for that record type and update its embedded hooks in place;
they never allocate node wrappers or copy payloads. The field names are the
bootstrap hook-selection convention. A node can participate in one singly linked
list and one doubly linked list simultaneously; multiple independently named hooks
of the same family and generic hook adapters are future work.

```oak
Task: type = struct {
  value: u32
  slist: SListHook
  dlist: DListHook
}
```

Back nodes with an initialized fixed array, and borrow it as `[*]Task`. Each list
uses a zero-initialized `[1]IntrusiveCursor`; call `intrusive_init(cursor, id)`
with a nonzero ID before use. IDs must be unique among live cursors operating on
the same pool and hook family. An ID is a caller-maintained membership label,
not a capability, generation counter, or cryptographic authority. Keep each cursor
paired with its pool and hook family; do not copy active cursors, mutate live hooks,
move/reorder linked nodes within the pool, or reuse an ID while its hooks remain linked.
Initialization rejects a nonempty cursor. Clear or pop/remove all nodes before reuse.

Links store `pool_index + 1`, with zero representing no link. Operation arguments
and successful results use ordinary zero-based pool indices. Each hook records its
owning list ID. Duplicate insertion returns `AlreadyLinked`, even into a different
list; removal through the wrong list or of a detached node returns `NotMember`.
Indices outside the pool return `OutOfBounds`; popping an empty list returns `Empty`.
These expected errors leave cursor, hooks and payloads unchanged.

| Operations | Cost |
| --- | --- |
| `slist_push_front`, `slist_push_back`, `slist_pop_front` | O(1) |
| `slist_remove` | O(length), finding the predecessor |
| `dlist_push_front`, `dlist_push_back`, `dlist_pop_front`, `dlist_pop_back`, `dlist_remove` | O(1) |
| `intrusive_queue_push`, `intrusive_queue_pop` | O(1), FIFO facade over singly linked hooks |
| `slist_validate`, `dlist_validate` | O(length), bounded full-chain validation |
| `slist_clear`, `dlist_clear` | O(length), validate then detach every member; return old count |

Push/remove take `(cursor, nodes, index)`; pop, validate and clear take
`(cursor, nodes)`. Push/pop/remove return `Result[u32,CollectionError]`. Successful
removal zeroes that hook's links and owner, preserving payload and the other hook.
All collections are sequential and require exclusive access. Metadata and touched
links are checked on ordinary operations; full validators additionally check the
whole forward chain, owner IDs, exact count/tail termination, and doubly linked
backlinks. Invalid internal state traps. This is not protection against forged
cursors, stale indices, ID collisions, or adversarial hook mutations.

Traverse from `cursor[0].head`; a nonzero link names `nodes[link - 1]`, whose hook's
`next` continues traversal. Doubly linked traversal may start at `tail` and follow
`prev`. Keep the pool and membership stable while traversing. No raw pointer bits,
PAC codes, heap objects or runtime dispatch tables are used.

See `examples/stdlib_intrusive_queue.oak` for a complete queue example.

## Intrusive transfer and splice

These operations move membership between two initialized cursors sharing the
same pool and hook family. Arguments are destination first, then source, then
`nodes`; single-node transfers also take a zero-based node index. Both cursor IDs
must be distinct and must obey the existing per-pool uniqueness contract.

| Operation | Result on success | Work |
| --- | --- | --- |
| `slist_transfer_front` / `slist_transfer_back` | Moved node index | O(source length), locating its predecessor |
| `dlist_transfer_front` / `dlist_transfer_back` | Moved node index | O(1) |
| `slist_splice_front` / `slist_splice_back` | Number of moved nodes | O(source length) |
| `dlist_splice_front` / `dlist_splice_back` | Number of moved nodes | O(source length) |
| `intrusive_queue_append` | Number of moved nodes | O(source length), FIFO append using singly linked hooks |

All return `Result[u32,ListTransferError]`. Two cursor spans with equal list IDs
return `SameList` before index validation. Passing the same writable cursor
binding as both arguments produces the borrow diagnostic `OAK-B0108` at compile time. For single-node
transfer, `OutOfBounds` rejects indices outside the pool, and `NotMember` rejects
detached nodes or nodes belonging to another list. Expected errors preserve both
cursors and every node. They do not perform a remove followed by a recoverable
failed insertion: destination capacity and membership eligibility are checked first.

Splice preserves the source's order. Back splice yields `old destination ++ old
source`; front splice yields `old source ++ old destination`. The source becomes
empty and retains its ID for reuse. Splicing an empty source into a distinct
list succeeds with count zero and changes nothing. Each moved hook gets the
destination's owner ID, so subsequent removal through the old source returns
`NotMember`. Payloads and hooks of the other family remain unchanged.

The per-node owner update makes whole-list splice linear even though connecting
list endpoints takes constant work. Splice validates the complete bounded source
chain before retagging it; destination endpoint checks and the combined-count
check also run before mutation. Single transfers use the existing local checks
and removal rules. Both inputs must satisfy their full list invariants; these
operations are not a repair mechanism for forged cursors or arbitrary hook writes.

These are sequential operations, with no heap allocation or payload copies.
They are not atomic publication primitives: callers must provide any required
synchronization. For an executable scheduler-style batch transfer, see
`examples/stdlib_queue_transfer.oak`.

## Bounded min-priority heap

The `min_heap_*` functions implement a binary min-heap in caller-owned storage.
Entries are initialized, copyable records with a `priority: u64` field; other
fields carry the payload. The smallest priority is returned first. Calls
specialize for the concrete entry type, with direct comparisons and inline values.
No allocator, boxing, callback dispatch or automatic growth is involved.

```oak
Job: type = struct {
  priority: u64
  value: u32
}
```

Use an initialized `[N]Job` array and a zero-initialized `[1]MinHeapCursor`.
Keep that cursor paired with its storage. `cursor[0].length` is the live heap
prefix. Unlike intrusive lists, this heap reorders whole entries, so array
positions are not stable handles. Do not put linked intrusive nodes or unique
resources into it; a small entry containing a priority and an external pool
index can refer to a separately stored payload.

| Function | Success / error | Work |
| --- | --- | --- |
| `min_heap_push(cursor, storage, entry)` | New length, or `Full` | O(log n) |
| `min_heap_peek(cursor, view)` | Copy of minimum entry, or `Empty` | O(1) |
| `min_heap_pop(cursor, storage)` | Removes and returns minimum entry, or `Empty` | O(log n) |
| `min_heap_replace_top(cursor, storage, entry)` | Replaces and returns old minimum, or `Empty` | O(log n) |
| `min_heap_build(cursor, storage, count)` | Heapifies initialized prefix, returns count; `OutOfBounds` if count exceeds capacity | O(count) |
| `min_heap_clear(cursor, capacity)` | Logical reset without erasing storage | O(1) |
| `min_heap_validate(cursor, view)` | Checks cursor and every parent/child ordering relation | O(n) |

Push/build return `Result[u32,CollectionError]`; peek/pop/replace return
`Result[Entry,CollectionError]`. Mutating entry operations use `[*]Entry`; peek
and validate use `[]Entry`. Use lexical scopes to release a mutable borrow before
creating a read view. Metadata-only clear takes the actual backing capacity.

Full/empty/out-of-range failures preserve cursor length and every backing entry.
Replacing the top of an empty heap returns `Empty`; it does not insert. Build
permits count zero, discards the old logical heap, and rearranges only the given
initialized prefix; backing entries after that prefix remain unchanged. Removal
and clear leave stale entries outside the live prefix. Equal priorities have no
stable order; use unique priorities or encode a tie-breaker in the key when order
among ties matters. Priorities cover the full unsigned 64-bit range.

Entry copies contribute their ordinary value-copy cost to the bounds above.
The child-index calculation checks that a node has children before multiplying,
so u32 index arithmetic cannot wrap for a valid heap length. Cursor bounds are
checked on each operation. The heap-order invariant must hold before push/pop/
replace/peek; use build after externally changing priorities. Full validation is
explicit, and corrupted cursors or invalid ordering found by validation trap.
The sift helpers are implementation operations with bounds preconditions; direct
callers must establish the appropriate partial-heap invariant themselves.

This is a sequential queue: synchronization, stable handles, decrease-key,
arbitrary removal and intrusive heap membership are not implemented by this API.
See `examples/stdlib_priority_queue.oak` for an executable example.

## Bounded circular deque

Inspired by SerenityOS AK's [CircularDeque](https://github.com/SerenityOS/serenity/blob/master/AK/CircularDeque.h),
Oak's deque supports both FIFO and LIFO use, with constant-time access at either
end and by logical index. The implementation is written in Oak and uses the
existing caller-owned storage convention. Unlike AK's overwriting enqueue,
Oak returns `Full` and preserves the queue when capacity is exhausted.

Pair a zero-initialized `[1]DequeCursor` (`head`, `count`) with initialized storage
of copyable `T`. Keep the same backing storage and capacity for its active lifetime.
Logical index zero is the front; values may wrap around the physical array.
Zero capacity is valid: pushes return `Full`, pops/front/back return `Empty`,
and indexed operations return `OutOfBounds`.

| Operation | Success | Error |
| --- | --- | --- |
| `deque_push_front/back(cursor, storage, value)` | New count | `Full` |
| `deque_pop_front/back(cursor, storage)` | Removed value | `Empty` |
| `deque_front/back(cursor, view)` | Copy of endpoint | `Empty` |
| `deque_get(cursor, view, index)` | Copy at logical index | `OutOfBounds` |
| `deque_set(cursor, storage, index, value)` | Previous value | `OutOfBounds` |
| `deque_clear(cursor, capacity)` | Resets head and count | Invalid cursor traps |

Fallible operations return `Result[_, CollectionError]`. Every error preserves
both cursor fields and all backing entries. Pop and clear leave stale bytes in
storage; they do not erase memory or run resource destruction. All operations
are O(1), excluding ordinary element-copy cost. They neither allocate nor shift
other entries. Generic specialization uses concrete values without boxing.

`deque_check` validates bounds on every operation; an empty cursor can have a
nonzero head when capacity is nonzero. `deque_offset` is a checked arithmetic
helper requiring head and offset below capacity. Its subtraction-based wrap
avoids overflow even at the maximum u32 capacity. Direct callers must preserve
cursor/storage pairing and the logical contents; the cursor is not a borrow or
an ownership token. No concurrent access, stable element handles, or intrusive
membership is provided. Existing `ring_*` APIs retain their original contracts.

## Dense reusable ID pool

SerenityOS AK's [IDAllocator](https://github.com/SerenityOS/serenity/blob/master/AK/IDAllocator.h)
provides the inspiration for explicit ID allocation and release. Oak's bounded
variant uses a caller-owned bitmap instead of AK's random selection and hash
table. IDs are deterministic zero-based slots in `[0, limit)`: allocation always
selects the lowest free ID. This suits fixed kernel object tables and database
request pools; use an explicit reservation to exclude a slot such as zero.

Supply at least `bitset_storage_bytes(limit)` initialized bytes, zeroed or cleared
before first use. A set bit means allocated. There is no separate cursor or hidden
allocator state. Keep the bitmap and limit paired while IDs are live; changing the
limit can expose previously unused bits. Do not mutate the bitmap independently
of its users.

| Operation | Success | Work |
| --- | --- | --- |
| `id_pool_allocate(storage, limit)` | Lowest free ID | O(limit), skips full bytes |
| `id_pool_reserve(storage, limit, id)` | Specified newly allocated ID | O(1) |
| `id_pool_release(storage, limit, id)` | Released ID | O(1) |
| `id_pool_contains(view, limit, id)` | Whether ID is allocated | O(1) |
| `id_pool_clear(storage, limit)` | Logical limit | O(ceil(limit / 8)) |

Results use `IdPoolError`: `StorageTooSmall`, `Full`, `OutOfBounds`,
`AlreadyAllocated`, or `NotAllocated`. Storage size is checked first. Reserve
rejects an occupied ID; release rejects a free ID. Every error leaves all bytes
unchanged. Operations ignore and preserve unused high bits in the final byte and
all spare bytes, including clear. Limit zero is valid and always full; the full
u32 argument range is checked without overflowing the byte-size calculation.

IDs are reusable numeric slots, not generation-checked handles, capabilities,
random identifiers, or PAC-authenticated pointers. Release followed by allocation
can return the same number. Applications needing stale-handle detection must
track generations separately. Clear invalidates all logical allocations and must
only be used when their users have been retired. Synchronization is caller-owned.

See `examples/stdlib_deque_ids.oak` for a compiled, executed example combining a
record-valued deque with an ID pool. Both structures operate without allocation.
Further AK-inspired work includes hash tables/maps, intrusive ordered trees, and
segmented/disjoint storage; these are not implemented by this addition.

## Sorting and searching

`sort_span[T](items)` sorts a span in place through the element type's `<`
with a pattern-defeating quicksort (Peters 2021, the algorithm behind Go's
`slices.Sort` and Rust's `sort_unstable`): insertion sort at twelve elements
or fewer, median-of-three pivots and Tukey's ninther from fifty elements, a
partition that notices already-partitioned ranges, a partial insertion sort
that finishes nearly sorted ranges in five swaps, an equal-elements
partition that makes many duplicates linear, pattern-breaking swaps after an
unbalanced split, and heapsort once the depth budget (the bit length of the
length) is spent, so the worst case is O(n log n) and sorted, reversed, and
all-equal inputs are O(n). The recursion is an explicit 48-frame stack (the
smaller side is sorted first, so one frame per halving is outstanding).
`sort_span_budget[T](items, depth)` exposes the budget; `sort_insertion`
(stable) and `sort_heap` are also exported. `sort_is_sorted[T](view)` checks
non-decreasing order, `sort_search[T](view, key)` is a binary search returning
`Option[u32]`, `sort_lower_bound[T](view, key)` the first index not less than
the key (the insertion point), `sort_dedup[T](span)` compacts a sorted span
to one element per run and returns the new length, and `sort_reverse[T]`
reverses in place. No allocation; `sort_span` is not stable, insertion sort
is. On an Apple M4 Max (`benchmarks/stdlib`, 100k u32), `sort_span` runs at
0.92× Go's `slices.Sort` on random input, 1.1× on reversed, and 1.4× on
sorted (heapsort was 1.2×, 21×, and 22×).

## Variable-length integers

`varint_encode(dst, offset, value)` writes unsigned LEB128 (one to ten bytes,
`varint_size(value)`), `varint_decode(src, offset)` reads it back as a
`VarintValue { value, next }` and rejects truncated forms, over-long forms,
and zero-padded spellings (`80 00` is not `0`), so every value has exactly
one accepted encoding, the one `varint_encode` writes — proved on the Lean
extraction (`Oak/Stdlib/VarintLaws.lean`, `round_trip` and `canonical`);
`zigzag_encode`/`zigzag_decode` map
signed to unsigned so small magnitudes stay short, and
`varint_encode_signed`/`varint_decode_signed` compose the two. Errors are the
closed `VarintError`; a failed write leaves the destination unchanged.
`varint_ok`/`varint_value` and `varint_signed_ok`/`varint_signed_value` unwrap
decode results (zero on error) and `varint_written` unwraps an encode result,
for callers that have already checked the input.

## Deterministic random numbers

`random_seed(seed)` derives a xoshiro256** state (`Xoshiro`) through
SplitMix64; `random_next(state)` yields 64 bits, `random_below(state, bound)`
a uniform value below the bound by rejection (no modulo bias),
`random_range(state, low, high)` an inclusive range, `random_bool`,
`random_fill(state, dst)` random bytes, and `random_shuffle[T](state, span)` a
Fisher-Yates permutation. Bit-exact across the interpreter and every backend;
not a cryptographic source. Tests draw from the choice tape instead
(`import(testing)`).
## URI references

`url_parse(src)` splits a URI or relative reference (RFC 3986 §3, Appendix B)
into a `Url` of byte ranges — scheme, userinfo, host, port, path, query,
fragment, each a `UrlRange { start, end, present }` into the source — and
validates every component against its grammar: scheme characters (§3.1),
userinfo, reg-name or bracketed IP-literal host, digits-only port (§3.2),
path, query and fragment character classes with `%XX` escapes needing two hex
digits (§3.3–§3.5), and no `:` in a relative reference's first segment
(§4.2). Errors are the closed `UrlError` (`InvalidScheme`, `InvalidHost`,
`InvalidPort`, `InvalidCharacter`, `InvalidPercentEncoding`,
`DestinationTooSmall`). Nothing is allocated or copied: callers slice the
source themselves (`src[range.start:range.end]`), since a function may not
return a view (OAK-B0109), as in the strings package. `url_port_number` reads
the port as `Option[u32]` (None above 65535), `url_is_absolute` (§4.3) and
`url_is_relative` classify. `url_remove_dot_segments(dst, path)` applies
§5.2.4 into caller storage (the output never exceeds the input, so `dst` must
hold `len(path)` bytes, checked before the first store), and
`url_resolve(dst, base, reference)` writes the target of a reference against
an absolute base (§5.2.2 strict, §5.2.3 merge, §5.3 recomposition; `dst` must
hold `len(base) + len(reference) + 1` bytes). `url_query_next(query, begin)`
iterates `&`-separated `key=value` pairs as ranges; keys and values stay
percent-encoded — decode them with the `encoding` package's
`percent_decode`. Properties in `examples/testing/url_test.oak`: a generated
reference parses back to the ranges it was built from, and dot-segment
removal is idempotent and leaves no `.` or `..` segment.

## UUIDs

`stdlib/uuid.oak` (`import("uuid")`, also in the flat prelude) makes and
reads RFC 9562 values in caller storage: a UUID is sixteen bytes of a span or
view. `uuid_v4(state, dst)` draws 122 random bits from a `random` generator
and stamps version 4 and the RFC variant; `uuid_v7(unix_millis, state, dst)`
writes the 48-bit millisecond timestamp big-endian, version 7, 74 random
bits, and the variant, so version 7 values sort by time under
`uuid_compare` (bytewise). `uuid_nil`/`uuid_max` write the two constants,
`uuid_version`/`uuid_variant`/`uuid_v7_millis` read the fields as `Option`
(None unless the view is sixteen bytes and, for the timestamp, version 7).
`uuid_format(dst, src, upper)` writes the 8-4-4-4-12 form (`UUID_TEXT_SIZE`
bytes, lowercase unless asked) and `uuid_parse(dst, src)` accepts exactly
that form in either case, validating the whole input before the first store;
braces, the URN prefix, and the 32-digit form are rejected. Errors are the
closed `UuidError = InvalidLength | InvalidCharacter | DestinationTooSmall |
TimestampOutOfRange` with `uuid_ok`, `uuid_written`, `uuid_failure`
unwrappers. The `random` generator is xoshiro256** and not cryptographic, so
a version 4 value from this package identifies things but must not serve as
a secret or a capability token; version 3 and 5 (MD5/SHA-1) are absent
because the `hash` package carries neither digest.
## Paths and glob patterns

`stdlib/path.oak` (`import("path")`, also in the flat prelude) is Go's `path`
package over caller-owned bytes: slash-separated, no OS-specific behavior.
`path_clean(dst, src)` applies Go's four rules (collapse slashes, drop `.`,
resolve inner `..`, drop a rooted leading `..`; the empty path is `.`),
`path_join(dst, a, b)` joins two elements and cleans (empty elements are
skipped; both empty is empty), and `path_dir(dst, src)` writes the cleaned
directory. All three clean in place inside the destination, because Go's
algorithm never writes past its read position, so a destination as long as
the input (one byte for the empty path) always fits and is checked before
the first store. `path_base`, `path_ext`, `path_split` and the iterator
`path_next_component(src, begin)` return `PathRange`s into the source that
callers slice themselves (a function may not return a view); the base of an
empty path is the empty range where Go spells `.`. `path_is_abs` tests the
leading slash.

`path_match(pattern, name)` is Go's `path.Match`: `*` any run of non-slash
characters, `?` one non-slash character (a whole UTF-8 scalar, as Go matches
runes), `[class]` and `[^class]` with `lo-hi` ranges and `\` escapes, `\c`
for a literal; the whole name must match and a malformed pattern is
`Err(BadPattern)` even after the name has already failed (Go 1.16+
semantics). `path_match_glob` adds `**` as a whole component matching zero
or more components, so `a/**/b` matches `a/b` and `a/x/y/b`, `**/b` matches
`b`, and `a/**` matches `a` and everything below it; components are compared
pairwise with `path_match`, so `a//b` and an absolute name keep their slash
structure. Matching backtracks over star positions without recursion or
allocation. Errors are the closed `PathError = BadPattern |
DestinationTooSmall` with `path_ok`, `path_written`, `path_failure`,
`path_matched`, `path_match_failure` unwrappers, and `path_match_code` /
`path_match_glob_code` return 0, 1 or 2 for callers that prefer a code.
## Floating-point text

`stdlib/float.oak` (`import("float")`, also in the flat prelude) converts
f64 and f32 to and from decimal text exactly, with the algorithm Go's
`strconv` uses on its slow path: an 800-digit decimal in caller storage,
shifted by powers of two, so no floating-point arithmetic takes part and
every backend agrees byte for byte with `strconv.FormatFloat` and
`strconv.ParseFloat`.

- `float_format(dst, value)` writes the shortest digit string that parses
  back to the same f64, in Go's `'g'`/-1 spelling: the exponent form when
  the decimal exponent is below -4 or at least 6 (`1e+06`, `100000`,
  `1e-05`, `0.0001`), exponents with at least two digits, `NaN`, `+Inf`,
  `-Inf`, and `-0` for the negative zero. `FLOAT_TEXT_SIZE` (32) bytes hold
  any shortest spelling. `float_format_fixed(dst, value, digits)` is Go's
  `'f'` with that many fraction digits and `float_format_exp` its `'e'`,
  both rounded half to even on the exact binary value (so `2.5` with no
  digits is `2`, `0.125` with two is `0.12`). `float_format_f32` and the
  `_fixed_f32`/`_exp_f32` forms do the same for f32 (shortest for the f32
  format, not the f64 one).
- `float_parse(src)` is the f64 nearest to the exact decimal value of the
  text, ties to even, subnormals and the range ends included. The whole view
  must be one number: optional sign, digits with an optional fraction,
  optional `e`/`E` exponent, or `inf`/`infinity` (optionally signed) and
  `nan` in any case; anything else — an empty view, a lone `.`, digit
  separators, hexadecimal floats, trailing bytes — is `InvalidSyntax`. A
  magnitude beyond the largest finite value is `OutOfRange`
  (`float_parse_saturating` returns the signed infinity instead); underflow
  rounds to zero or a subnormal without error. `float_parse_f32` rounds once
  from the decimal to f32 (never through an f64), with the same saturating
  variant.
- Errors are the closed `FloatError = InvalidSyntax | OutOfRange |
  DestinationTooSmall`; every format checks the destination before its
  first store. Unwrappers: `float_ok`/`float_written`/`float_failure` for
  format results and `float_parse_ok`/`float_parse_value`/
  `float_parse_failure` (plus `_f32` forms) for parse results.

`compiler/e2e_stdlib_float_test.go` checks the classic hard cases (`0.1`,
`5e-324`, the `2.2250738585072011e-308` hang value, `9007199254740993`
rounding to even, `1e23`, the exponent-form threshold, specials, the
subnormal boundary midpoints, thousand-digit inputs) in every form against
Go, compiled and interpreted, and a differential test formats and parses
thousands of random bit patterns, random decimal spellings, and exact
midpoints between adjacent doubles, comparing every line with `strconv`.
`examples/testing/float_test.oak` states the round trips as properties.
Deviations from Go: digit-separating underscores and hexadecimal floats are
rejected rather than accepted.

## Unicode normalization

`stdlib/normalize.oak` (`import("normalize")`, also in the flat prelude)
implements the four normalization forms of UAX #15 at Unicode 17.0.0 over
UTF-8 views into caller-owned spans: `normalize_nfd` and `normalize_nfkd`
decompose (canonical, or canonical plus compatibility, always the full
recursive decomposition, Hangul syllables algorithmically) and put combining
marks in canonical order; `normalize_nfc` and `normalize_nfkc` then recompose
primary composites under the blocking rule of D117, composition exclusions
and Hangul included. `normalize_form(dst, src, form)` selects a form by the
`NORMALIZE_NFD .. NORMALIZE_NFKC` constants. Every function returns
`Result[u32, NormalizeError]` with the count written; the closed error type is
`InvalidEncoding | DestinationTooSmall | RunTooLong`. Nothing allocates and
every store follows its length check, but the pass streams: when the
destination is too small the bytes written before the failure stay, so
callers size the destination with the exact `normalize_nfd_size` /
`normalize_nfc_size` / `normalize_nfkd_size` / `normalize_nfkc_size` (a
counting pass over the same algorithm) or allow 18 × 4 bytes per input scalar,
the longest decomposition at the widest encoding. The algorithm holds one run
— a starter and the marks after it — in a `NORMALIZE_RUN_LIMIT` (256) scalar
buffer; text with more consecutive non-starters than that (UAX #15's
stream-safe format caps them at 30) is refused as `RunTooLong` rather than
normalized wrongly. `normalize_is_nfd`/`normalize_is_nfkd` are the quick check
of §9 (decisive for the decomposed forms); `normalize_is_nfc`/
`normalize_is_nfkc` run the quick check and, only when a MAYBE scalar leaves
it undecided, the full pass compared byte for byte against the input. A block
table marks the 150 of 4352 blocks that hold any property, decomposition, or
Hangul syllable, so scalars elsewhere skip every lookup, and a run of ASCII
copies straight through. `normalize_ccc`, `normalize_flags`,
`normalize_compose_pair`, and `normalize_is_plain` expose the tables. The
tables come from `extract_normalize.py` (UnicodeData.txt,
DerivedNormalizationProps.txt) through `unicode17_normalize.json` and
`generate_normalize.py`; `testdata/NormalizationTest-17.0.0.txt` is checked in
and every one of its 20,034 lines passes all five-column invariants in
`compiler/e2e_stdlib_normalize_test.go`, `e2e_stdlib_normalize_laws_test.go`
compares the compiled code with an independent Go transliteration on random
sequences, and `spec/lean/Oak/Normalization.lean` proves canonical ordering
is a stable sorted permutation, NFD idempotent, and the NFC laws (`nfd (nfc x)
= nfd x`, NFC idempotent) for any data that is closed under decomposition
and whose primary composites invert it; `spec/lean/Oak/Stdlib/Normalize17.lean`
discharges both for the Unicode 17.0.0 tables (generated as key trees by
`generate_normalize.py`, decided in the kernel, with the Hangul syllables by
arithmetic), so the laws hold unconditionally for the shipped data. Invalid
UTF-8 is `InvalidEncoding`, never normalized.

## Grapheme clusters

`stdlib/grapheme.oak` (`import("grapheme")`, also in the flat prelude)
segments UTF-8 text into extended grapheme clusters, the user-perceived
characters of UAX #29 section 3.1.1 at Unicode 17.0.0: a base with its
combining marks, a Hangul syllable spelled as jamo, an emoji ZWJ sequence, a
flag pair, an Indic conjunct. `grapheme_next(src, at)` returns the byte
offset where the cluster starting at `at` ends (`len(src)` at the end), so
walking from 0 partitions the text; `grapheme_count(src)` is the length of
that walk and `grapheme_is_boundary(src, at)` whether the walk lands on
`at`. `at` must be a boundary reached from 0, because GB9c, GB11 and the
Regional_Indicator parity of GB12/GB13 count from the start of the scan.
An undecodable byte is its own cluster, so segmentation is total over any
byte view. `grapheme_class(scalar)` is the combined property word `gcb |
incb << 8 | pictographic << 10` read by `grapheme_gcb`, `grapheme_incb` and
`grapheme_is_pictographic`, with the `GB_*` and `INCB_*` constants naming the
values; the table (`grapheme_table`, 1631 ranges) is generated from the
checked-in extract `unicode17_grapheme.json` by `generate_grapheme.py`, and
the extract from the UCD files by `extract_grapheme.py`.

The rules run as a state machine — `GraphemeState { prev, ri_run, pict,
conjunct }` with `grapheme_initial`, `grapheme_breaks(state, props)` and
`grapheme_advance(state, props)` exported — so each decision is one table
lookup and a bounded state, no allocation, no recursion, no lookback.
`spec/lean/Oak/GraphemeBreak.lean` states the rules GB3 to GB13 and GB999
as scans over the preceding text (`ruleBreak`, the annex's wording) and the
machine as `breaks`/`advance` folded over the text (`machineBreak`), and
proves `machine_agrees`: for every history of well-formed symbols (an
Extended_Pictographic or InCB=Consonant scalar has class Other, a Linker has
class Extend, InCB=Extend has class Extend or ZWJ — the shape the UCD
guarantees and the Go law test checks against the table) the two decide
every position identically. `compiler/e2e_stdlib_grapheme_test.go` runs the
hand-picked cases, the qualified import, and every line of the official
`GraphemeBreakTest-17.0.0.txt` (`stdlib/testdata`); the law test
`compiler/e2e_stdlib_grapheme_laws_test.go` enumerates every sequence of
five symbol shapes (18^5) through the compiled machine and compares each
boundary decision with an independent Go transliteration of `ruleBreak`.
`examples/testing/grapheme_test.oak` states the partition, count and ASCII
properties over tape-generated text. Reverse iteration (`grapheme_prev`) is
absent: the parity and conjunct rules need unbounded lookback from the
right, so callers walk forward from 0.

## Strings and Unicode text

The [strings API](STRINGS.md) is executable through `import(std)`: strict
UTF-8/16/32 codecs, ASCII validation, Unicode 17 full casing and case folding,
searching, trimming, split/fields iteration, range-based joining, replacement,
repetition, byte order marks, UTF-16 as bytes in either byte order, Latin-1,
signed and radix number parsing and formatting, and a bounded fluent text
builder. All outputs use
caller-provided storage. `text_literal("hello")` supplies readable static UTF-8
byte views through ordinary borrowing. The placeholder string examples have been
replaced with compiled programs; see `examples/stdlib_strings.oak`.

## Verification and remaining work

The per-package status — Go end-to-end tests, Oak property and simulation
tests, the oracle each package is compared against, whether its Lean
extraction is committed, which laws are proved universally, which are only
decided on inputs, what the faithfulness harness covers, and the latest
benchmark ratio — is one table in [VERIFICATION.md](VERIFICATION.md). That
file is derived from the tree and names the theorem and test functions, so
it is the place to look before believing a sentence in this README.

Three kinds of evidence back the packages, and they are not interchangeable.
For `sort`, `varint`, `random`, `uuid`, and the hexadecimal and base64
codecs the laws are theorems about the Lean image `oak build --lean` produces from the same
source the C backend compiles (`docs/spec/95-extraction.md`): a drift test
keeps the committed image current and `TestLeanStdlibFaithful` runs the image
and the compiled program on one corpus and compares them byte for byte, so
the remaining assumptions are the extractor's stated modeling choices and the
compiler. For `grapheme`, `normalize`, `causal_frontier`, the interval time
readings, and the IO port the theorems are about a hand-written model of the
published rules, and a Go law test or a transliteration relates the Oak code
to that model on enumerated or random inputs. Everything else — the prelude
collections, `strings`, `json`, `hash`, `math`, `mx`, `url`, `path`,
`float`, the simulation packages — is checked by
implementation tests against sequence models, Go's standard library,
conformance files, or reference implementations; those are not refinement
proofs. The temporal calendar adds exhaustive native Lean conversion checks,
checked-arithmetic laws, universal canonical date/time/local-datetime/RFC3339
round trips with fractional seconds and offset-kind preservation, valid-result
contracts for date/time/local-datetime parsers, and kernel-checked buffer frame
contracts for all six ISO/RFC formatters. Period/duration component guards
are proved equivalent to unbounded arithmetic under their loop preconditions;
signed-magnitude reconstruction includes signed minima. Universal period/duration
text round trips remain open. Separate calendar and codec corpora
compare compiled Oak, interpreted Oak, and Lean on identical cases. The proofs'
native-evaluator and bit-vector-checker trust boundaries are documented in
[the temporal specification](../docs/spec/114-temporal.md).

The standard-library workflow (`.github/workflows/stdlib.yml`) runs the
package tests, the generated-table checks, the extraction drift test, and
every non-compiler package under the race detector; the compiler package's
race run is sharded in `ci.yml`; the Formal Verification workflow builds
`spec/lean` and runs the faithfulness harness. Native Apple Silicon
execution, PAC/tag representations, capability transfer/revocation,
allocator-backed pools, intrusive trees/hash tables, concurrent rings,
broader collections, and persistence protocols remain separate work;
importing this module does not implement them.

See [Oak collection ports](COLLECTION_PORTS.md) for Bloom/counting Bloom filters,
u64-key hash maps and sets, bitset algebra, validated flags, and the remaining OS
library parity work.

## `math`: transcendental functions (`import("math")`)

`stdlib/math.oak` implements `exp`, `exp2`, `expm1`, `log`, `log2`, `log1p`,
`sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `cosh`,
`tanh`, `asinh`, `acosh`, `atanh`, and `pow` over `f64`, plus `exp_f32` …
`pow_f32` over `f32`, entirely in Oak (docs/spec/20-types.md section
11.3.6). The algorithms are fdlibm's (as carried by musl), with the
Cody-Waite split constants spelled as hexadecimal literals generated from
the fdlibm bit patterns; the trigonometric functions reduce huge arguments
(at or beyond 2^20 pi/2) by a Payne-Hanek multiplication against the
relevant limbs of 2/pi in exact integer arithmetic. Because every primitive
they use is correctly rounded, the interpreter and every backend compute
identical bits — the bit-exact transcendental implementation a reproducible
training run needs.

Contract: error within 1 ulp of the correctly rounded result for
`exp exp2 expm1 log log2 log1p sin cos tan asin acos atan pow`, within 2 ulp
for `atan2 tanh sinh cosh asinh acosh atanh` (compositions of the 1-ulp
functions); the `_f32` forms compute at `f64` and round once. `pow` and
`atan2` follow IEEE 754-2019 / C99 Annex F for their special values, and
`pow` is exact for representable integer powers. `compiler/e2e_math_test.go`
is the fourth witness: an arbitrary-precision reference over special
points, interval boundaries, random arguments, the nearest doubles to
multiples of pi/2, and the Annex F cases, failing on any case beyond the
bound and on any difference between compiled and interpreted results.

## `hash`: SHA-256, BLAKE3, and CRC-32C (`import("hash")`)

`stdlib/hash.oak` implements SHA-256 (FIPS 180-4), BLAKE3 (hash mode,
32-byte output), and CRC-32C (the
Castagnoli polynomial `0x82F63B78`, reflected, all-ones initial value,
final complement — RFC 3720 appendix B.4) in Oak over the total fixed-width
arithmetic — CRC-32C table-driven, SHA-256 compressing whole blocks in
place from the input, BLAKE3's quarter round by value, every block and
table access proven by the extent facts (`benchmarks/kernels/RESULTS.md`
measures them against Rust and Go) — so the interpreter and every backend
compute the same bits and
`oak test` can check a frame's checksum or a hash chain without a foreign
implementation. Everything lives in caller-owned or bounded local storage:
no allocation, every store bounds-checked.

SHA-256 is incremental: `sha256_init(): Sha256State`, `sha256_update(state,
view): Sha256State` over any number of pieces, `sha256_final(state, out:
[*]u8): Bool` writes the 32-byte big-endian digest and is false when `out`
is shorter; `sha256(view, out)` is the one-shot form. CRC-32C is a running
value: `crc32c(view): u32`, and `crc32c_update(crc, view)` continues a
finished checksum across pieces, so `crc32c_update(crc32c(a), b)` is the
checksum of `a ++ b`. BLAKE3 has the same incremental shape —
`blake3_init`, `blake3_update`, `blake3_final(state, out)` — and a one-shot
`blake3(view, out)`; the state carries the open chunk and the chaining-value
stack (room for the 54 levels a 64-bit length can need), and the tree is the
specification's: 1024-byte chunks, parents merged by the chunk counter's
trailing zeros, the last parent taking the root flag.

On AArch64 the two hot kernels run through the CPU's instructions:
`stdlib/hash.arm64.oakasm` (embedded and attached by the loader whenever
`hash` is imported, its function names rewritten to the package's internal
names) realizes `crc32c_step7_asm` — seven `crc32cx` steps over the 64-bit
words `crc32c_update` folds 56 bytes at a time — and `sha256_block_asm` — one
compression through `sha256h`/`sha256h2`/`sha256su0`/`sha256su1`, the state
read from and written to a span and the block and round constants read
through views under the assembler checker's dominating length guards. Each
unit is the realization a `dispatch` slot selects (`93-simd.md` §6):
`crc32c_step7` dispatches to it on FEAT_CRC32 and `sha256_block_hw` on
FEAT_SHA256, decided once at startup by the processor probe, so an ARMv8.0
core without the extension runs the Oak body rather than faulting. The
body is the definition: the seam checker admits the unit only within the
declared registers and proven memory, the extraction and the interpreter see
the Oak body, non-AArch64 targets and `-DOAK_PORTABLE_INTRINSICS` builds run
it, and the differential tests (`compiler/e2e_stdlib_crc_sha_hw_test.go`)
plus the faithfulness harness compare the two paths byte for byte. The CRC
and SHA-2 instructions have no semantics in the asm verifier, so their
verdicts are "trusted" (`94-assembler.md` §5), which is exactly what the
differential tests cover. An AArch64 build requires FEAT_CRC32 and
FEAT_SHA256 (every Apple M-series core and Armv8.1+ server core has both;
a core without them takes SIGILL at the first call — build with
`-DOAK_PORTABLE_INTRINSICS` for such a target). Measured on an M4 Max
(`benchmarks/stdlib/RESULTS.md`): CRC-32C at parity with Go's hardware path
(0.97×, from 20×), SHA-256 within 1.26× (from 7.3×); the remaining SHA gap
is one call and one 96-byte state copy per 64-byte block. BLAKE3 stays
portable.

`compiler/e2e_hash_test.go` checks the FIPS known-answer vectors, the
RFC 3720 CRC-32C check value (`0xE3069283` for `"123456789"`), and random
inputs at every length class around the 64-byte block and 56-byte padding
boundary against Go's `crypto/sha256` and `hash/crc32`, compiled and
interpreted, one-shot and split across an update boundary. BLAKE3 is checked
against a compact reference written from the specification in the test,
itself anchored to the official vectors for the empty and one-byte inputs,
at every tree shape that matters: partial and full blocks, one chunk, the
first parent, an odd chunk count, a full power-of-two tree, and larger
random inputs.

For the big-endian frame header, `import("endian")` provides
`endian.read_u16_be/u32_be/u64_be(view, offset): Result[T, endian.Error]` and
the matching `endian.write_*_be(span, offset, value)`, alongside the
little-endian forms.

The package extracts whole to Lean (`spec/lean/Oak/Stdlib/HashExtracted.lean`,
regenerated by the drift test) and `TestLeanStdlibFaithful` compares the
extracted CRC-32C and SHA-256 with the compiled program on a corpus; no laws
about the digests are proved yet (`VERIFICATION.md`).

## `mx`: MXFP4 blocks (`import("mx")`)

`stdlib/mx.oak` implements the OCP Microscaling (MX) MXFP4 block format
in Oak (`docs/spec/20-types.md` §11.3.1a): thirty-two E2M1 elements — sign,
two exponent bits, one fraction bit, the eight magnitudes 0, 0.5, 1, 1.5,
2, 3, 4, 6 — packed two to a byte under one E8M0 scale (an unsigned
exponent with bias 127; `0xFF` is NaN). `Fp4Block` is a proven 17-byte
`struct { scale: u8, packed: [16]u8 }`; element `i` sits in `packed[i / 2]`,
even indices in the low nibble.

- `fp4_round_f32(x)` rounds to the nearest E2M1 code, ties to even;
  magnitudes past 6 clamp to 6 (the format has no infinity), NaN is zero,
  infinities clamp with their sign.
- `fp4_widen(code)` and `e8m0_widen(code)` are exact.
- `fp4_scale_of(values)` is the OCP MX v1.0 §6.3 block scale: the largest
  power of two at or below the largest magnitude, divided by 4, clamped to
  the E8M0 range; an all-zero block scales by 1.
- `fp4_quantize(values: [32]f32)` divides by the scale (an exact power of
  two) and rounds each element; `fp4_get(block, i)` and
  `fp4_dequantize(block)` multiply back, exact except where the product
  leaves the `f32` range.

Everything is `f32` and `u32` bit work, so the interpreter and the backends
agree bit for bit. `compiler/e2e_mx_test.go` checks every element code,
every rounding tie, the scale range, the layout, and a 64-block
pseudo-random sweep against a Go rendering of the same arithmetic,
compiled and interpreted. Block arithmetic is deliberately absent: a
kernel widens to `f32` and computes there.

## `encoding`: hex, base64, base32, percent (`import("encoding")`)

`stdlib/encoding.oak` implements the binary-to-text codecs a wire protocol
or a storage format reaches for — hexadecimal, base64 and base32 in the
RFC 4648 alphabets, and RFC 3986 percent-encoding — in Oak over borrowed
bytes, on the `strings` contract: input as a view `[]u8`, output into a
caller-owned span `[*]u8`, every function returning
`Result[u32, EncodingError]` with the count written, and every `_size`
function validating the input without writing. Nothing allocates; a
destination that is too short is reported before the first store, so a
failed call leaves the destination unchanged. The package is also part of
the flat `import(std)` prelude.

- `EncodingError: type = InvalidCharacter | InvalidLength | InvalidPadding
  | NonCanonical | DestinationTooSmall | SizeOverflow`, with
  `encoding_error_code` (1 to 6) and the `Result` helpers `encoding_ok`,
  `encoding_value` (0 on error) and `encoding_failure` (the code, 0 on
  success).
- Hex: `hex_encode(dst, src, upper)`, `hex_decode(dst, src)` (either case
  accepted), `hex_encoded_size(len)`, `hex_decoded_size(src)`; an odd
  length is `InvalidLength`, a non-digit `InvalidCharacter`. `hex_digit`
  and `hex_value` read the per-symbol tables.
- Base64 (RFC 4648 §4 and §5): `base64_encode(dst, src, url, pad)` selects
  the standard (`+/`) or URL-safe (`-_`) alphabet and optional `=`
  padding; `base64_decode(dst, src, url)` is strict — one alphabet, padding
  either complete or absent, a length of 1 mod 4 is `InvalidLength`,
  misplaced or excess `=` is `InvalidPadding`, and nonzero trailing bits in
  the final symbol are `NonCanonical`. `base64_encoded_size(len, pad)` and
  `base64_decoded_size(src, url)`.
- Base32 (RFC 4648 §6 and §7) with the same shape: `base32_encode(dst, src,
  hex, pad)`, `base32_decode(dst, src, hex)` (lowercase accepted),
  `base32_encoded_size(len, pad)`, `base32_decoded_size(src, hex)`; `hex`
  selects the base32hex alphabet.
- Percent (RFC 3986): `percent_encode(dst, src, keep)` leaves the
  unreserved set (`ALPHA DIGIT - . _ ~`) and every byte in `keep` as is and
  escapes the rest as uppercase `%XX`; `percent_decode(dst, src,
  plus_as_space)` accepts either hex case and decodes `+` as a space only
  when asked, and a `%` not followed by two hex digits is
  `InvalidCharacter`. `percent_encoded_size(src, keep)` and
  `percent_decoded_size(src, plus_as_space)`.

Every symbol lookup is a 256-entry table read (`stdlib/generate_codec_tables.py`
emits the tables into `encoding.oak`; CI re-runs it and diffs). A decoder
makes two passes by design: the first ORs every byte's table value, which is
below the alphabet size exactly when every byte is valid, so the whole
input is validated before the first store and a rejected input leaves the
destination untouched; the second decodes four base64 symbols per 24-bit
word (two hex digits per byte) without re-checking. The error a rejected
body reports keeps its order: misplaced `=`, then a length no encoder
produces, then a character outside the alphabet. On an M4 Max the compiled
C encodes and decodes base64 and hex within 25% of Go's `encoding/base64`
and `encoding/hex`.

Sizes are `u32`; an input whose encoding would not fit is `SizeOverflow`
rather than a wrapped count. `compiler/e2e_stdlib_encoding_test.go` checks
the RFC 4648 §10 test vectors for base64, base32 and base32hex, padded and
unpadded, the URL alphabet against the standard one, hex in both cases, the
percent cases including a kept set and `+`, every rejection class with the
destination shown unchanged, and the qualified `import("encoding")` form.
`examples/testing/encoding_test.oak` is the round-trip property over
tape-generated bytes for every codec and alphabet. Line wrapping, the
`base64` MIME dialect, and the non-strict "ignore whitespace" decoders are
deliberately absent.
## `time`: instants, civil time, RFC 3339 (`import("time")`)

`stdlib/time.oak` gives programs a notion of time without a clock: an
`Instant { nanos: i64 }` is nanoseconds since the Unix epoch, wherever the
value came from (the operating system, a message, a simulation's `SimClock`),
and a `Duration { nanos: i64 }` is a signed span. Both cover 1677-09-21 to
2262-04-11 around the epoch, and every arithmetic step is checked over the
prelude's `i64_checked_*` rows, so overflow is `Err(Overflowed)`, never a
wrap. The error type is closed: `TimeError = Overflowed | InvalidCivil |
InvalidFormat | InvalidOffset | InvalidDuration | DestinationTooSmall | Unattested`.
Nothing allocates; text goes into caller-owned spans.

- **Durations**: `duration_nanos/micros/millis/seconds/minutes/hours` (the
  scaled constructors return `Result`), `duration_as_micros/millis/seconds/
  minutes/hours` (whole units toward zero), `duration_add`, `duration_sub`,
  `duration_scale`, `duration_negate` (the minimum has no negation),
  `duration_compare`.
- **Instants**: `instant_nanos`, `instant_seconds`, `instant_add`,
  `instant_sub`, `instant_since(a, b)` (`a - b`), `instant_compare`,
  `instant_unix_seconds` (floored) and `instant_subsecond_nanos`.
- **Calendar**: `Civil { year: i32, month: u8, day: u8, hour: u8, minute:
  u8, second: u8, nanos: u32 }` in the proleptic Gregorian calendar (year 0
  and negative years included, so `-0400-02-29` is a date). `days_from_civil`
  and `civil_from_days` are Howard Hinnant's algorithms over i64 days;
  `weekday(days)` (0 Sunday .. 6 Saturday), `day_of_year`, `is_leap_year`,
  `days_in_month` (0 outside 1..12), `civil_valid`. `civil_to_instant(c,
  offset_minutes)` and `instant_to_civil(i, offset_minutes)` convert through
  a fixed offset east of UTC below a day in magnitude (`InvalidOffset`
  otherwise); there are no time zones, only offsets.
- **RFC 3339** (RFC 3339 §5.6): `format_rfc3339(dst, instant,
  offset_minutes, fraction_digits)` writes
  `YYYY-MM-DDTHH:MM:SS[.f{n}](Z|±HH:MM)` with `Z` for offset 0, `n` in
  0..9 fraction digits truncated from the nanoseconds, and upper-case
  letters, returning the length (`rfc3339_size` tells it in advance).
  `parse_rfc3339(src): Result[Zoned, TimeError]` is strict about shape
  (exactly these separators and widths, one to nine fraction digits, nothing
  after the zone) and returns the UTC instant with the offset it was written
  in. Decisions: lower-case `t` and `z` are accepted on input as the RFC
  allows and never written; a leap second (`:60`) is `InvalidCivil` because
  the library cannot know when one occurred; `-00:00` is offset 0 (the
  "unknown offset" convention is not distinguished); the RFC's space
  separator note is not honored; a numeric offset must be `±HH:MM` with
  `HH < 24` and `MM < 60`, else `InvalidOffset`. Every `Instant` has a
  four-digit year, so nothing is unprintable.
- **Duration text** in Go's spelling: `format_duration(dst, d)` writes
  `0s`, `12ns`, `1.5µs`, `500ms`, `1h2m3.5s`, `-2562047h47m16.854775808s`
  exactly as Go's `Duration.String()` (at most `DURATION_TEXT_SIZE` bytes);
  `parse_duration(src)` accepts what Go's `ParseDuration` accepts (sign, one
  or more `<decimal>[.<decimal>]<unit>` terms with `ns us µs μs ms s m h`,
  `0` alone) and computes the fraction the way Go does, in `f64`, so the two
  agree bit for bit on every input, long fractions of an hour included.

`compiler/e2e_stdlib_time_test.go` checks the calendar (the epoch, leap
days across 1600/1900/2000/2100, years 0 and negative, the range ends,
weekdays and days of the year), civil conversions at several offsets, the
RFC 3339 spellings and thirty-one rejected shapes, Go's `RFC3339Nano` output at
random offsets, duration spellings and rejections, and every overflow edge,
with every expectation computed by Go's `time` package; each program runs
compiled and interpreted. A differential test formats 3000 random instants
at seven offsets and 1000 random durations in Oak, compares each line with
Go, parses it back, and parses 400 random duration spellings to Go's value.
`examples/time/time_test.oak` (`oak test examples/time`) states the round
trips as properties over the full i64 range.

- **Time sources** (the one sanctioned way to read time): a `TimeSource` is
  a record the consumer owns and passes by span, so who advances it is the
  environment's decision. `time_source_fixed(start)` never moves unless
  `time_source_set` steps the wall clock; `time_source_sim(start)` advances
  only through `time_source_advance(source, d)` (both clocks together, false
  and unchanged on a negative duration or an overflow), `time_source_set`
  and `time_source_shift_wall` (wall only); `time_source_native()` is
  unreadable until `time_source_refresh(source, wall_nanos, mono_nanos)` has
  run — reading it earlier traps, because a forgotten platform refresh is a
  bug the simulation cannot see. Every source carries the classic pair:
  `time_now(source)` is the wall clock (an `Instant`, free to jump) and
  `time_monotonic(source)` a `Duration` since creation that never decreases
  (a native host whose monotonic reading regresses is clamped). Deadlines
  are monotonic: `time_deadline(source, d)`, `time_expired(source,
  deadline)`, `time_remaining`, `time_elapsed`. Code written against a
  source — timeouts, leases, rate limiters, retries — is simulation-testable
  and fuzzable as it stands; `examples/timesim` is the worked consumer and
  `timesim` below drives it.

### ISO dates, periods, and civil timestamps

The same import now provides `Date`, `Time`, `DateTime`, `Period`,
`OffsetDateTime`, `WeekDate`, and explicit `MonthEnd.Reject/Clamp` arithmetic.
The new civil APIs support years 0000–9999 independently of `Instant`'s range.
`parse_iso_date` accepts complete calendar, ordinal, and week dates in basic or
extended form. `parse_iso_time` and `parse_iso_datetime` handle extended clock
and local date/time text. Each has a canonical `format_iso_*` counterpart.

`parse_iso_period` preserves calendar months/days separately from its exact time
component (`P1D` is distinct from `PT24H`). `parse_iso_duration` admits only the
`PT` units that have an exact elapsed length. Their formatters use integer-only
nanosecond precision, including the minimum signed duration. Month addition
requires an explicit reject-or-clamp policy. Period addition applies months,
then days, then the time component. Extracted-parser proofs establish bounded
component accumulation, integer/fraction scanner arithmetic invariants, and
sign coherence of successful period parses. The UInt64 decimal writer/scanner
bridge is proved for every value, including termination, 1–20 output digits,
buffer preservation, and stopping at unit delimiters. Full period/duration text
round-trip proofs remain open.

`parse_rfc3339_datetime` and `format_rfc3339_datetime` preserve `Z`, `+00:00`, and
`-00:00` as distinct offset kinds, including RFC 9557's update to their meaning.
`offset_datetime_to_instant` converts explicitly and can report `Overflowed`.
All new formatters leave the destination unchanged on error and preserve the
suffix beyond the returned length on success; these frame contracts are proved
over the extracted implementation. Existing Go-style duration and `Zoned`
timestamp APIs retain their behavior.

See [the temporal specification](../docs/spec/114-temporal.md) for the exact
admitted ISO/RFC profiles, errors, storage contracts, implementation proofs, and
remaining proof gates. This is a nanosecond profile without leap seconds or
named zones, not full ISO 8601 acceptance.

### Interval readings and attestation

A `TimeSource` may carry an attested error bound: `time_source_attest(source,
bound)` (a non-negative `Duration`, refused otherwise) is the platform
layer's statement of its synchronization error, or a scenario's decree;
`time_source_unattest` withdraws it. `time_interval(source)` is the
clock-ordered reading `Result[TimeInterval, TimeError]`: `[wall - bound,
wall + bound]` while attested, `Err(.Unattested)` otherwise, so a consumer
that orders events by time refuses rather than guesses.
`time_interval_before(a, b)` is definitely-before (`a.latest < b.earliest`;
overlapping intervals are unordered) and `time_interval_contains(i, at)`
membership. `Oak.TimeInterval` (`spec/lean/Oak/TimeInterval.lean`) proves
the reading contains the true time exactly when the clock's departure is
within the bound, that definitely-ordered honest intervals order their true
times the same way, and that an unattested source yields no ordering.

## `timehost`: the host's clocks for freestanding targets (`import("timehost")`)

`stdlib/timehost.oak` is `timenative`'s twin for a kernel, a hypervisor,
or firmware (`docs/spec/90-backend.md` §2a): `timehost_source(out)` and
`timehost_refresh(source)` read two extern hooks the host defines —
`int64_t oak_time_host_realtime_nanos(void)` and
`int64_t oak_time_host_monotonic_nanos(void)` — instead of `clock_gettime`
and the `CLOCK_*` target constants, so the package compiles freestanding on
every target in the closed set, ILP32 microcontrollers included. The
monotonic hook must not go backwards (a stalled reading is admitted; the
source keeps its value), the wall clock may be zero when the host has
none. `Oak.Freestanding` carries the invariants; `compiler/e2e_mcu_test.go`
runs it on a Cortex-M3 and an RV32 core under QEMU.

## `timesim`: simulated time with clock faults (`import("timesim")`)

`stdlib/timesim.oak` (a library package over `time` and `import(testing)`,
docs/spec/110-testing.md "Simulated time") is the environment side of a
`TimeSource` under deterministic simulation. `timesim_init(sim, faults,
tick_nanos)` makes a `TimeSim`; `timesim_advance(sim, source, d, choices,
data)` moves a simulated source by `d` and injects at most one fault drawn
from the choice tape (one roll in eight, uniformly among the enabled kinds;
a shrunk or exhausted tape injects nothing, so a shorter tape is a run with
fewer faults and strict replay reproduces them); `timesim_sync(sim, source,
clock, choices, data)` advances the source to the scheduler's `SimClock`
reading (ticks since the last sync times `tick_nanos`) so the event
timeline and the consumer's clock agree, faults included, and
`timesim_ticks(sim, d)` converts a duration back to ticks for scheduling.

The fault mask: `TIME_FAULT_JUMP_BACK` (1, the wall clock steps back up to a
day), `TIME_FAULT_JUMP_FORWARD` (2), `TIME_FAULT_STALL` (4, neither clock
advances this step), `TIME_FAULT_COARSE` (8, the wall clock is quantized to
`coarse_nanos`, 10 ms unless `timesim_set_coarse` says otherwise),
`TIME_FAULT_DRIFT` (16, the wall clock runs up to two percent fast or slow
against the monotonic one), `TIME_FAULT_BOUND_BREAK` (32, the wall clock is
stepped past the attested bound with the attestation left standing — the
interval reading lies, and `timesim_interval_honest(sim, source, interval)`
says so against `timesim_true_now`), `TIME_FAULT_UNATTEST` (64, the
attestation is withdrawn, so `time_interval` refuses), `TIME_FAULT_ALL`. The ledger (`jumps_back`,
`jumps_forward`, `stalls`, `coarsened`, `drifted`, `skew` — how far the wall
clock has departed from the monotonic timeline) is there to classify on.
The law every fault respects, asserted inside `timesim_advance`: **the
monotonic clock never decreases**; a consumer whose deadlines are monotonic
is unaffected by every fault but the stall, and the stall only delays.

Generators, each drawing a class first so the reducer moves toward the
simplest value: `timesim_instant` (near the epoch, at the range ends, on a
second or day boundary plus or minus a nanosecond, anywhere),
`timesim_duration` (zero, a nanosecond, up to a minute, up to a year, the
range ends, anywhere), `timesim_step(choices, data, max_millis)` (a
non-negative step), `timesim_offset_minutes` (zero, whole hours, the
extremes, anywhere in -1439..1439), `timesim_civil` (always valid; years 0,
-400, -1, the century rules, 1970, the instant range ends; days 1, the
month's last, February 28/29), and `timesim_rfc3339(dst, choices, data)`
(text for a generated instant, offset and fraction width, damaged one time
in four by a replaced byte or a truncation, for parser fuzzing). `Instant`
and `Duration` are records of one `i64`, so a typed command
(`derive.test_generate`) carries them through a carrier scalar — the
example's `Advance: u16` is whole milliseconds.

`examples/timesim` is the consumer that proves the point: a lease and a
one-shot timer written against `[*]time.TimeSource`, tested under a frozen
source (a wall step neither expires nor extends a lease), under every fault
mask (the monotonic clock never decreases; a client whose own deadline has
not passed can always renew; the timer never fires early, never twice, and
fires once its deadline has passed; clock faults and wall steps never move a
monotonic deadline; at most one client believes it holds the lease and the
server agrees with it), through the discrete-event simulator with client
crashes and restarts driving the source from `SimClock`, and as typed
command histories. `testrunner/timesim_example_test.go` runs it under the
Go suite; `.github/workflows/testing.yml` runs it with `oak test`.

## `timenative`: the operating system's clocks (`import("timenative")`)

`stdlib/timenative.oak` is the native realization of a `TimeSource`, and the
platform layer is the only code that imports it. `timenative_source(out)`
fills a refreshed native source; `timenative_refresh(source)` reads both
host clocks into it (false, unchanged, for a fixed or simulated source
handed to production code by mistake). The clocks are read through two
shims the code generator defines for a program that binds them
(`oak_time_native_realtime_nanos`, `oak_time_native_monotonic_nanos`,
`docs/spec/90-backend.md` §2a), each a `clock_gettime` reading in
nanoseconds with `effects { Os.Syscall }`. The C library defines the clock
ids and `struct timespec` per target, so the package builds wherever an
operating-system clock exists, `wasip1/wasm32` included: until 2026-11-28 it
named `CLOCK_REALTIME`/`CLOCK_MONOTONIC` as target constants and filled a
boundary `timespec` through `c.out`, which cannot express wasi-libc's
pointer-typed `clockid_t` or its 32-bit `tv_nsec`. Nothing is linked but the
C library. A freestanding build that imports the package is refused at
compile time and pointed at `timehost`.
`compiler/e2e_stdlib_timesim_test.go` checks the wall clock against Go's
within a minute, that the monotonic clock starts at zero and never decreases
over a thousand refreshes, and that a fixed source is refused;
`clock_targets_cli_test.go` runs it natively and under Wasmtime and checks
the freestanding refusal.

## `objc`: the Objective-C runtime (`import("objc")`)

`stdlib/objc.oak` is Darwin-only and deliberately thin: `objc_class(name)`
resolves a class by its NUL-terminated name (`objc_getClass` over `c.cstr`)
and `objc_sel(name)` registers a selector (`sel_registerName`), both as
opaque `c.Ptr` values. Sending a message is the language form
`c.msg_send[(params) -> ret](receiver, selector, args...)` inside `unsafe`
(`docs/spec/92-ffi.md` §2.12): the bracketed signature is the sender's
assertion about the selector's implementation, checked at the call like an
extern signature, lowered to `objc_msgSend` cast to that prototype, and
recorded as the `OAK-B0122` assumption a strict module admits explicitly.
Nothing models Objective-C types, ownership, or dispatch beyond that; the
runtime's nil-receiver rule applies unchanged. A module that imports the
package declares the framework it drives (`framework Foundation`) in its
`oak.mod`, which brings the runtime library. arm64 only in this increment.
`compiler/e2e_ffi_objc_test.go` drives Foundation: `[[NSString alloc]
initWithUTF8String:"oak"]` has length 3, `[NSNumber numberWithInt:41]`
answers 41, and an `NSRange` boxed in an `NSValue` comes back by value.

## `host`: the host boundary's write hook from Oak (`import("host")`)

`stdlib/host.oak` is the runtime-in-Oak answer to printing (`docs/spec/90-backend.md`
§2a): `host_write(fd, bytes)` hands a `[]u8` view to the one write hook of
the freestanding host boundary, `int64_t oak_host_write(int64_t fd, const
uint8_t *buf, size_t len)`, as a pointer and a length for that call
(`92-ffi.md` §2.5), and returns how many bytes the host took;
`host_write_all` retries short writes and reports whether every byte went;
`host_stdout()`/`host_stderr()` are the two descriptors a host is expected
to tell apart. Hosted builds define the hook over the C library (weak, so a
harness may still supply its own), a freestanding build takes the kernel's
or firmware's definition, and a build with neither writes nothing and
reports zero — the binding goes through a null-checked shim, never the
weak address itself. Text formatting stays in caller storage (`float`,
`strings`); this package is the one place a program admits it writes to
the host. `compiler/e2e_host_test.go` runs it hosted and cross-compiles it
for a Cortex-M4 with no libc symbol.

## Host capabilities: process inputs, streams and entropy

These packages follow one pattern
(`docs/notes/host-capabilities-2026-11.md`): a portable value with pure
operations, a native edge that alone declares the host effect and that only
the platform layer (`main`) imports, a simulated realization that drives the
same value from the choice tape with faults and a ledger, and freestanding
hooks. Code between the edges takes the values, never the host, so it runs
unchanged under a unit test, a fuzzer, a deterministic simulation, an
emulator and in production, and it can say so with `forbids { Host.Read,
Host.Write, Host.Entropy }`. `host_capabilities_cli_test.go` runs every
native edge on the host and under Wasmtime, checks the generator against
NIST and an independent implementation, drives the simulated realizations
under `oak test`, and pins that programs importing none of them keep their C.

### `process`: arguments and environment as one value (`import("process")`)

`stdlib/process.oak` is pure: an `Inputs` record over a caller-owned store
of length-prefixed entries, arguments first (argument 0 the program's name),
then name/value pairs. `inputs_add_arg`/`inputs_add_env` build one by hand
(arguments before variables; a variable name is non-empty and holds no `=`
or NUL; a later entry for a name wins); `inputs_arg(inputs, store, i)` and
`inputs_env(inputs, store, name)` return zero-copy views through
region-indexed returns, the empty view when absent, with `inputs_arg_count`
and `inputs_env_present` telling absent from empty; `inputs_arg_fits`,
`inputs_reserve_arg` and their `env` twins let a capture copy from the host
straight into the store. Everything is bytes, not text.

### `processnative`: capturing them at the edge (`import("processnative")`)

`stdlib/processnative.oak` declares `Host.Read`: `processnative_args`
appends every argument and `processnative_env(name)` the named variable,
each all-or-nothing (a full store leaves the record unchanged and returns
false; an unset variable returns true with no entry);
`processnative_args_size` sizes the store. The bytes come from shims the
code generator defines for a program that binds them — the argc/argv that
`main` keeps and getenv, on every hosted target and wasi-libc
(`docs/spec/90-backend.md` §2a); only such a program gets
`main(int argc, char **argv)`. Variables are captured by name rather than
enumerated: portable to wasi-libc's lazy environment, and the program states
what it reads. A freestanding build has no arguments or environment.

### `processsim`: inputs from the tape (`import("processsim")`)

`stdlib/processsim.oak` appends the name `sim` and up to `max` arguments
drawn from the tape — words, the empty argument, `-`, `--`, `--name`,
`--name=value`, short-flag clusters, values that start with `-`, raw bytes
including invalid UTF-8, long arguments — and decides set or unset for a
named variable with a word, empty, long, raw or `=`-holding value. A zero
tape is the name alone and nothing set.

### `stream`: the byte-stream contract (`import("stream")`)

`stdlib/stream.oak` is what one read or one write reports
(`docs/spec/122-stream.md`): a `Transfer` of a count, a `Status` (`Ready`,
`End`, `Blocked`, `Canceled`, `Failed`, `Stalled`) and a cause, with the
count and the status together on every outcome. It is freestanding — no
import, no effect, no allocation — and the two edges below depend on it.
`read(position, src, dst)` and `write(length, dst, src)` are the in-memory
realization: a reader over a byte view and a writer into a byte span, each
with one `u32` of caller state. `Progress` (`begin`, `pending`, `rest`,
`advance`, `resume`) is the bounded machine behind `read_full(from, dst)`
and `write_all(into, src)`: it never waits, keeps the exact prefix on every
stop, cannot overflow, and names a zero-progress answer `Stalled` so no
loop spins. `Copy` (`copy_begin`, `copy_active`, `copy_writes`,
`copy_request`, `copy_took`, `copy_gave`) is the same for a copy of at most
`limit` bytes through scratch the consumer owns. A function literal that
captures its realization is specialized into a direct call.

### `streamnative`: the byte-stream edge (`import("streamnative")`)

`stdlib/streamnative.oak` fills a `buffer.Cursor`'s free tail from a
descriptor (`streamnative_fill`: the count, 0 at end of input, negative on a
host error, 0 without reading when the tail is full — compact first) and
drains its live bytes to one (`streamnative_drain`, possibly short;
`streamnative_drain_all` retries), declaring `Host.Read` and `Host.Write`.
Reads use the generated `oak_host_read` shim, read(2) with EINTR retried
behind a weak hook; writes use the host boundary's write hook. A
freestanding build reads through the firmware's hook or sees end of input.
The code between parses and formats bytes in the buffers, sans-I/O.
`streamnative_read(fd, dst)` and `streamnative_write(fd, src)` are the same
two hooks reported as a `stream.Transfer`: `End` at the end of the input,
`Failed` with the hook's negative result as the cause, `Stalled` when the
host took nothing.

### `streamsim`: simulated streams (`import("streamsim")`)

`stdlib/streamsim.oak` delivers a scripted input into a cursor in
tape-drawn chunks and captures drained output into caller storage, with
faults from the tape — short reads and writes, EIO, an early end of input —
one roll in eight among the kinds the mask enables, counted in the
`StreamSim` ledger. A zero tape delivers whole chunks with no faults.
`streamsim_read` and `streamsim_write` are the same simulation reported as
a `stream.Transfer`, with the same draws and ledger; a full capture is
`End` with the bytes that still fit.

### `crypto/drbg`: a seedable generator (`import("crypto/drbg")`)

`stdlib/crypto/drbg.oak` is HMAC_DRBG over HMAC-SHA-256 (NIST SP 800-90A
Rev. 1 §10.1.2), pure, with its key, chain value and request count in a
caller-owned record: `drbg_instantiate(seed)` with entropy, nonce and
personalization (at least 32 bytes), `drbg_generate(out, additional)` up to
65536 bytes per request, `drbg_reseed`, `drbg_uninstantiate`. The same seed
gives the same bytes on every target. It reproduces the NIST CAVP
`HMAC_DRBG.rsp` SHA-256 vector and matches an independent Go implementation
across lengths, additional inputs and reseeds. Experimental, like the rest
of `crypto/` (see CRYPTO.md).

### `entropynative`: seeding at the edge (`import("entropynative")`)

`stdlib/entropynative.oak` declares `Host.Entropy`:
`entropynative_fill(dst)` reads getentropy(2), 256 bytes per call, through a
weak `oak_host_entropy` hook the code generator defines (macOS, Linux,
wasi-libc); `entropynative_u64` seeds a `random.Xoshiro`;
`entropynative_drbg(state, label)` instantiates a generator from 48 fresh
bytes and an application label. A freestanding build reads the firmware's
hook, a hardware generator, and fails when there is none, so a board
cannot seed silently from nothing.

### `pagesnative`: memory from the host (`import("pagesnative")`)

`stdlib/pagesnative.oak` declares `Memory.Allocate`:
`pagesnative_map(bytes, ok)` returns the address of `bytes` of zeroed memory
(at most 4 GiB - 1, a `Buffer`'s length), with `ok[0]` saying whether it
came, and `pagesnative_unmap(p, bytes)` hands it back. The platform layer
owns the region as a `Buffer[u8]` (`c.own[u8](p, bytes)` in an `unsafe`
block, 92-ffi.md §2.8) and hands a span of it, with an `arena` or `slab`,
to code that allocates by bookkeeping and can `forbids { Memory.Allocate }`;
a test hands the same code a fixed array and an arena with a failure plan.
The shims the code generator defines map anonymous pages on macOS and Linux
(zero and committed lazily), take 64 KiB-aligned zeroed memory from
wasi-libc's allocator in a WASI module, and call a kernel's weak hooks on a
freestanding target, failing without them.

### `entropysim`: entropy from the tape (`import("entropysim")`)

`stdlib/entropysim.oak` fills bytes straight from the tape
(`entropysim_fill`), so a fuzzer steers every value a simulated decision
reads, and seeds a generator from it (`entropysim_drbg`) for code whose API
takes one; with `ENTROPYSIM_UNAVAILABLE` set, one roll in eight reports the
source unavailable. A zero tape is all-zero entropy, the worst case code
must still survive.

## `slab`: a bounded typed slab with generation handles (`import("slab")`)

`stdlib/slab.oak` is the runtime-in-Oak answer to allocation without a heap
(`docs/spec/60-effects-allocation.md` §7–§8): like `arena`, it hands out
slot indices, never memory. The program owns a `[N]T` payload array and a
`[N]SlabSlot` metadata array; `slab_init(slots)` threads the free list,
`slab_alloc(slab, slots)` returns a `SlabHandle { slot, generation }` and
the slab after it (or `ok: false` with the slab unchanged when full),
`slab_free(slab, slots, handle)` returns the slot keeping its generation,
and `slab_resolves(slots, handle)` says whether a handle still names the
object in its slot — a handle kept past a free never resolves to the
object that reused the slot, because reuse advances the generation first
(`Oak.Handles`). Capacity is `len(slots)` and is never exceeded
(`Oak.Slab`); a slot whose generation reaches the largest `u32` is retired
rather than wrapped. `compiler/e2e_slab_test.go` runs the laws in both
realizations.

## `arena`: reservations over an owner (`import("arena")`)

`stdlib/arena.oak` is bump allocation over an owner's element index space
(`docs/spec/92-ffi.md` §2.8.4): an `Arena { used, capacity }` hands out
offsets, never memory. `arena_reserve(a, count, align)` returns a
`Reservation { ok, offset, arena }`, the aligned start of a range that fits
after every earlier reservation and the arena after it, or `ok = false`
with the arena unchanged. `arena_align_up` rounds up without wrapping (an
offset that cannot be rounded becomes the largest `u32`, which no capacity
admits), and `arena_reset`/`arena_remaining` complete the surface. The
program carves the ranges with `subslice` over `view(&b)` or `span(&b)` of
a `Buffer[T]` or a fixed array, so the borrow checker decides what may be
live at once. Executed over a libc allocation in
`compiler/e2e_buffers_test.go`.

An arena may carry a **failure plan** for allocation-failure testing:
`arena_failing(capacity, fail_at)` fails every reservation, as if full, once
`fail_at` have succeeded (`arena_new`'s plan, `ARENA_NEVER_FAILS`, is never
reached), and `arena_reservations` counts the successes across resets.
Running the code under test once per plan from 0 until a run completes
without reaching it exercises every allocation-failure path in turn, as
Zig's `checkAllAllocationFailures` does, and a tape-drawn plan fuzzes them;
the consumer's source does not change (`host_capabilities_cli_test.go`).

## `objsim`: the object-store port (`import("objstore")`)

`docs/spec/121-object-store.md`: keyed objects written whole, each with a
generation the store draws from one monotone counter, and the conditional
mutations a storage engine coordinates with — `obj_put(store, region, key,
value, if_generation)` and `obj_delete(store, region, key, if_generation)`
apply exactly when `if_generation` is `obj_any()`, `obj_absent()` for a
missing key, or the key's current generation; a refusal is
`PreconditionFailed` with the current generation, so the loser of a
compare-and-set resynchronizes from the completion. `obj_get`, `obj_stat`
and `obj_list` read; keys and values are windows into the caller's region.
`objsim` is the simulated realization: up to 16 objects, 64-byte keys,
256-byte values, and two tape-driven faults — `obj_fault_unavailable`
(the request never happened) and `obj_fault_lost_ack` (it happened and the
answer was lost), counted by `objsim_unavailable` and `objsim_lost_acks`.
`Oak.ObjectStore` proves the precondition contract (`putIf_admits`,
`putIf_exclusive`, `gen_monotone`, `delete_then_put_above`,
`refusal_reports_current`); `compiler/e2e_objstore_test.go` runs the
semantics and a seeded fault sweep. A native realization over the io port
(`objfs`) is increment two.

## `iosim` and `ionative`: the IO port (`import("io")`)

`docs/spec/120-io.md` fixes one completion-ring port two packages realize
with an identical exported surface. A program imports the port as `io`
and its manifest selects the realization — `replace io => iosim` for a
simulation build, `replace io => ionative` for the operating system — so
nothing in the program text changes (`compiler/e2e_io_port_test.go` is
one consumer under both).

- Storage is caller-owned and bounded: `IoRing`, `[N]IoRequest`,
  `[N]IoCompletion`, and one byte region every buffer is a `(base, len)`
  window into. `io_submit` returns false when the submission storage is
  full; `io_wait`/`io_poll` complete into the completion storage from
  index 0 and return the count (the storage must hold every pending
  request). Ops: `io_op_open`, `close`, `pread`, `pwrite`, `fsync`,
  `fdatasync`, `fsyncdir` (the directory's path bytes in the window);
  errors are the closed set `io_err_*` in `IoCompletion.error`, 0 for
  success. A request with `link` set must complete before the next one
  starts, and its failure cancels the rest of the chain (`io_err_canceled`).
- `iosim` is pure Oak over `SimDisk` (this module): a 64-block, 64-byte
  device holding up to 8 files of 512 bytes; bytes are packed into words,
  writes tear at block boundaries exactly as the device's mask allows,
  `io_wait` completes chains in a tape-chosen order, `io_poll` completes a
  tape-chosen subset. `io_attach(data, faults)` binds the run's tape and
  fault mask; `iosim_crash`/`iosim_restart` are the scenario's crash
  events (files close, unsynced bytes vanish, sizes revert);
  `iosim_trusted(slot)` says whether the durability contract applies to a
  file; `iosim_fault_count(kind)` reads the device's ledger; the
  submit/complete ledger (`iosim_ledger_*`) is the scenario's to forward to
  `testing_trace`. `testrunner/io_sim_test.go` runs a linked-fsync log
  through torn, dropped and lost-fsync faults and a crash.
- `ionative` is the portable backend of §5: bindings to
  `stdlib/native/oak_io_host.c` (`openat`, `close`, `pread`, `pwrite`,
  `fsync`, `fdatasync`, directory `fsync`), each declaring
  `effects { Os.Syscall }`; errno is mapped onto the port's errors in the
  shim and the raw code is readable through `ionative_last_errno`. Link
  the shim into any program that imports it. A `Sim` test package rejects
  it (undeclared externs), so the operating system cannot enter a
  simulation by mistake.
- `Oak.IoPort` (`spec/lean/Oak/IoPort.lean`) proves the contract's shape:
  a failed linked request cancels exactly the rest of its chain, a
  completed fsync covers every write completed before its submission and
  claims nothing else, and a read of a written range sees the write.
