# Oak Standard Library Architecture

Status: normative architecture; the v1 package cut and migration from the
bootstrap prelude are direction until their entries in `STABILITY.md` say
otherwise.

## 1. Purpose

The standard library is Oak's common vocabulary for values, algorithms,
storage, text, data formats, effects, and host capabilities. It follows the
language priorities in order:

1. correctness;
2. performance;
3. simplicity.

The order is operational. An API does not become acceptable by being small if
it loses a failure, ownership, progress, or validity fact. An optimization does
not become acceptable by being fast if the equality it relies on is unstated or
false under Oak's machine semantics. After the required facts and costs are
visible, Oak chooses the smallest orthogonal API.

The library is not a second language. Records, ADTs, pattern matching,
constraints, effects, borrowing, propositions, protocols, and ordinary
functions remain its building blocks. A library concern receives syntax only
when ordinary composition cannot preserve its semantics or cost.

## 2. Design ancestry

Oak adapts ideas; it does not promise source compatibility with another
standard library.

| Tradition | What Oak takes | What Oak does not inherit |
| --- | --- | --- |
| Go and Deno | Small packages, explicit imports, concrete APIs, readable names, narrow interfaces, portable service boundaries | Multiple returns, ambient global services, interface values where static structure is sufficient |
| Zig, Rust, and Odin | Visible allocation and storage, value semantics, explicit errors, predictable machine shape, unsafe boundaries | Allocator use hidden behind an innocent operation; unchecked behavior as the ordinary fast path |
| Standard ML, OCaml, F#, Elm, and Roc | ADTs as everyday vocabulary, exhaustive matching, pure functions, local inference, compositional transformations | A mandatory garbage collector or persistent allocation for ordinary collection use |
| Haskell | Laws, separation of pure description from effects, folds and traversals as reusable algebras | A universal hierarchy whose effects, allocation, evaluation order, or specialization are not evident at a call |
| Scala, Swift, and weePickle | Discoverable fluent APIs, builders, collection-preserving operations, protocol-oriented reuse, direct source-to-destination transforms | Deep inheritance/implicit-resolution towers, mandatory intermediate trees, or abstraction whose runtime representation is unclear |
| Futhark | Shape-aware data parallelism, fusion justified by semantics, explicit reduction laws | Implicit reassociation or parallel execution of ordinary sequential code |
| Coq, Lean, and Z3 | Machine-checked local laws, refinement obligations, proof-producing or proof-checked discharge | Treating a model as proof of its implementation |
| TLA+ and Apalache | State-machine and temporal validation of concurrent protocols | Replacing implementation correspondence and executable testing with model checking alone |

These precedents are design input. This chapter and the other files in
`docs/spec/` are the authority.

## 3. One coherent library, several environments

The compiler and standard library ship as one tested release unit through v1.
Packages are namespace and dependency boundaries, not independently selected
versions. A dotless first import segment remains reserved for this library as
specified by `83-modules.md`.

Every package belongs to one of three environments:

- **freestanding** packages require no operating system, allocator, scheduler,
  thread runtime, or global mutable state;
- **capability** packages perform effects only through values or ports that
  grant the required authority;
- **target** packages expose a named ABI, architecture, or host realization and
  never become a transitive requirement of a portable package.

Portable packages may select target-specific realizations internally when both
implement one semantic contract. A caller must not import an architecture
package merely to obtain the portable operation.

### 3.1 Portability matrix

Portability is proved and tested against profiles rather than inferred from one
successful host build. The standard library is designed for at least these
classes:

| Profile | Environment | Governing constraints |
| --- | --- | --- |
| Hosted desktop/server | macOS and Linux across supported 64-bit architectures | OS services exist only behind capabilities; target dispatch preserves portable semantics |
| Oak OS | Freestanding kernel, hypervisor, and userland on modern ARM machines | No libc or host OS assumption; bounded storage, explicit authority, static/realtime paths |
| Microcontroller | STM32-class and similar 32-bit freestanding systems | Small memory/code budgets; heap, FPU, threads, wide atomics, SIMD, and unaligned access may be absent |
| Portable model | Host/interpreter/Lean semantics independent of one ABI | Fixed-width machine arithmetic, explicit endian conversion, no assumed pointer width |

A portable package must not assume:

- a heap, filesystem, process, environment, thread runtime, or wall clock;
- 64-bit pointers or `usize`-sized data interchange;
- host byte order, permissive unaligned access, or a particular C ABI;
- floating-point hardware, SIMD, or lock-free atomics;
- one address space, or that all address spaces are coherent ordinary RAM.

Required target features are part of package/build admission. When a semantic
capability is unavailable, the build rejects it with a located explanation or
selects an explicitly documented portable realization. It does not link a stub
that fails only when called. A fallback that changes a material cost, timing,
atomic-progress, or side-channel guarantee is a distinct profile or contract.

Optimized realizations may be selected by build target or checked runtime CPU
dispatch. Each realization implements the same portable semantics and is tested
against the same corpus. Cross-compilation proves only that a program builds;
emulation, target hardware, and the Oak OS/STM32 consumers provide execution
evidence appropriate to the package.

## 4. API character

Oak's default public API has the shape of a good Go package: a short package
name, a small set of concrete types, functions whose names describe their work,
and interfaces no larger than the behavior a consumer needs. Oak expresses the
same ideas with ADTs, exhaustive matching, static constraints, effects, and
borrows.

The following rules apply:

- Prefer a concrete parameter when the operation requires a concrete semantic
  type.
- Prefer a structural record or operation constraint for a small, local,
  statically dispatched requirement.
- Give a constraint a named interface when it is shared across packages and has
  a stable semantic meaning or laws.
- A structural constraint and a named interface are compile-time predicates by
  default. Both specialize without boxing, a vtable, or dynamic dispatch.
- Existential or dynamically dispatched values require an explicit type and
  representation; an interface annotation alone never introduces them.
- Do not add a universal abstraction until at least two consumers need to be
  generic over at least three materially different implementations.

Package APIs use qualified names. Fluent calls are appropriate when they retain
the same clear ownership, effect, failure, and cost contract as the qualified
function. Fluent syntax must not make allocation or mutation disappear.

## 5. Bootstrap core and imports

The v1 core import contains only canonical types required across otherwise
independent packages:

```oak
pub Optional[T]: type = Some: T | None
pub Result[T, E]: type = Ok: T | Err: E
pub Ordering: type = Less | Equal | Greater
pub Overflow: type = | Overflow
```

`Optional[T]` represents ordinary absence. `Result[T, E]` represents an
operation that either produces a value or reports a recoverable cause. The
types have one nominal identity throughout a compilation so compiler-generated
checked arithmetic, derivation, and library packages agree.

Oak has no multiple-return feature. When success contains several meaningful
fields, an API returns a named record. When progress and status coexist, it
returns a named domain outcome rather than discarding one fact to fit
`Result`. Anonymous tuple conventions must not become a second multiple-return
mechanism.

The bootstrap prelude exports the specified `Ordering`, and `84-cmp.md`
specifies it together with the qualified `cmp` package of operations over it.
`derive.compare`, `bytes.order`, and `cmp` produce and consume that one type.
A package importing `std` that previously declared `Ordering` can remove its
local declaration.

The prelude accepts `Optional[T]` and the earlier `Option[T]` spelling.
They use one nominal declaration, including its constructor tags and generated
C representation. Existing functions can take one spelling and return the
other. New APIs use `Optional[T]`.

The core prelude is `core.oak`: `Option`/`Optional`, `Result`, `Ordering`,
and `Overflow`, and nothing else. A qualified package import loads that core
alone, so it does not reserve the names of unrelated standard library
packages in the importing package. Unqualified standard library names are
available only through `import(std)` (or an explicit compatibility alias).

`import(std)` keeps the historical flat spellings as a compatibility
surface. When a package is also loaded qualified in the same compilation,
the flat splice omits that package's duplicate declarations and resolves
its flat names to the package's canonical declarations, so the two import
styles share one nominal identity. A program that uses only `import(std)`
keeps the previous flattened implementation. Byte sequences, bounded
bitsets, fixed-width byte-order conversion, contiguous byte queues/builders,
and bounded array lists have qualified `bytes`, `bitset`, `endian`,
`buffer`, and `array_list` packages specified by `76-bytes.md` through
`81-array-list.md`, with flat spellings derived only for compatibility.
Retiring the bootstrap compatibility spellings and cutting the remaining
operations into qualified packages are explicit pre-v1 work; documentation
must not claim the complete migration is already done.

The qualified `slices` package compares views in place. `equal(left, right)`
uses the element type's `==`. It returns false for different lengths, true
for two empty views, and otherwise compares successive pairs until the first
mismatch. `equal_by(left, right, same)` takes a pure `(A, B) -> Bool` and
allows distinct left and right element types. It calls the predicate in
index order with the left element first, and only when the lengths agree.

`first_mismatch(left, right)` returns the zero-based index of the first
unequal pair as `.Some(i)`. If all shared elements agree and one view ends
first, it returns `.Some(i)` at that end. Two equal views yield `.None`,
including two empty views. `first_mismatch_by(left, right, same)` accepts
a pure `(A, B) -> Bool` and compares the left element with the right one
in ascending index order. Both forms stop at the first disagreement or
when either view ends, using constant auxiliary space.

`order(left, right)` returns the lexicographic `Ordering` of two views of
the same machine integer type. The first unequal pair decides the order
using the element type's signed or unsigned comparison. When the shared
prefix is equal, the shorter view sorts first and equal lengths yield
`.Equal`. `order_by(left, right, compare)` accepts a pure
`(A, B) -> Ordering`. It visits pairs in index order with the left element
first, once per pair through the first non-`.Equal` result. It uses the
same length rule if every visited pair compares equal. Both operations
read caller-owned storage and use constant auxiliary space.

`match_at(src, pattern, offset)` is true when the entire pattern fits at
the given element offset and each source element equals its corresponding
pattern element. An empty pattern matches every offset through `len(src)`
inclusive. `has_prefix` tests offset zero. `has_suffix` tests the last
possible starting offset and returns false for a longer pattern. The
pattern-matching `_by` variants take a pure `(T, T) -> Bool` as their last argument
and invoke it with the source element first. A named span supplies either
operand through `view(s)`. Each operation uses constant auxiliary space
and takes at most one element comparison per pattern element.

`find(src, value)` and `find_last(src, value)` return the first and last
matching element positions as `Option[u32]`. Index zero is the start of the
supplied view. An empty view or an absent value yields `.None`.
`contains(src, value)` reports whether the forward search finds a match.
All three use the element's equality. The corresponding `_by(src, key, same)`
forms accept a pure `(T, K) -> Bool`. They visit elements in search order,
pass the element first, and stop as soon as the comparison succeeds.
All six use constant auxiliary space.

`sort.sort_first_true(n, predicate)` searches the indices in `[0, n)`.
The pure `(u32) -> Bool` predicate must be false on a prefix and true on
the remaining suffix. The result is the length of the false prefix. An
empty or entirely false domain returns `n`. An entirely true nonempty
domain returns zero. The search uses constant space, accepts every
`u32` length, and calls the predicate at most 32 times, always with an
index below `n`. For `n == 0` it makes no calls. A predicate can read
borrowed views or compute its answer directly from the index. This
follows the index-predicate convention of [Go’s sort.Search](https://pkg.go.dev/sort#Search).

For binary search, `sort.sort_lower_bound_by(items, key, compare)` and
`sort.sort_search_by(items, key, compare)` take a borrowed `[]T`, a key of
type `K`, and a pure `(T, K) -> Ordering`. For a given key, comparison
results across the view must occur in the order `.Less`, `.Equal`, `.Greater`.
Each group may be empty. The lower bound is the first index after the
`.Less` group, including `len(items)` when all elements precede the key.
Search returns `.Some(i)` at the first equal position or `.None` when
the equal group is empty. Indices are relative to the supplied view.
The lower bound performs at most 32 comparisons for a `u32` view length,
and zero for an empty view. Search can perform one more comparison at the
insertion point. Both operations use constant auxiliary space.

`sort.sort_upper_bound_by(items, key, compare)` returns the first index in
the `.Greater` group, or `len(items)` when that group is empty. It takes at
most 32 comparisons. To find all occurrences in one call, use
`sort.sort_equal_range_by(items, key, compare)`. Its `SortRange` result has
`u32` fields `start` and `end`, the lower and upper insertion positions.
`items[r.start:r.end]` is precisely the matching run. For a miss, both
fields equal the insertion position. These operations accept the same pure
comparator, use constant auxiliary space, and allocate no storage.

`sort.sort_stable_by(items, scratch, compare)` orders a writable span of
records using a pure `(T, T) -> Ordering` comparator. The comparator must
give a consistent total ordering of the keys. Records comparing `.Equal`
retain their original relative order, including their payloads. The
separately borrowed scratch span holds elements of the same type.
`sort_stable_scratch_len(n)` gives the exact worst-case capacity in elements
for this merge schedule. Up to 16 elements need zero scratch. For larger
inputs, each pass merges runs of width `w = 16, 32, 64, …` while `w < n`.
The longest right run at width `w` holds `min(w, n - w)` elements. The
required capacity is the maximum of these lengths. It never exceeds
`n / 2` rounded down and is nondecreasing with the batch length.
The call returns `.Err(.ScratchTooSmall)` before changing either span
if capacity is short. Success returns `.Ok(n)`. Scratch contents after
a successful sort are unspecified. With adequate workspace, an already
ordered input needs one forward scan and leaves both spans untouched.
The sort makes O(n log n) comparisons in the worst case and allocates
no memory. `sort.sort_is_sorted_by(view, compare)` checks the same
ordering on a borrowed view and stops at the first descent.

`sort.sort_dedup_by(items, same)` takes a writable `[*]T` and a pure
equivalence relation `(T, T) -> Bool`. It keeps the original first element
of each consecutive run in order, even when a key reappears after a different
key. Its `u32` return value selects the compacted prefix. For an empty span
the result is zero. The suffix has unspecified contents. An input of length
`n > 0` takes exactly `n - 1` calls to `same`, with the earlier element
first. The algorithm uses constant space and makes no writes before the first
duplicate. `sort.sort_dedup(items)` uses the element's ordering and keeps the
first representative when compacting a sorted span.

`slices.move_within(storage, dst, src, count)` copies elements between two
ranges of one writable span. Offsets and count are in elements, relative
to that span. A successful move returns `.Ok(count)`. Every destination
element takes its value from the original source range, including when the
ranges overlap. Elements outside the destination retain their values.
If either range exceeds the span, the call returns `.Err(.OutOfBounds)`
before writing. A zero-length range can start anywhere through the end
of the span. Equal source and destination offsets still require a valid range.

`slices.copy_prefix(dst, src)` copies `min(len(dst), len(src))` elements from
a read-only view into a separately borrowed writable span and returns that
count as a `u32`. `slices.copy_at(dst, offset, src)` copies the entire view
starting at the given destination element offset. On success it returns
`.Ok(len(src))`. If the offset exceeds the destination length or the source
exceeds the remaining capacity, it returns `.Err(.OutOfBounds)` before
writing. An empty source fits at the end of the destination.
`slices.copy_into(dst, src)` is `copy_at` at offset zero. All three operations
require the same element type, including phantom tags, and use constant
auxiliary space. Only the copied destination interval is written.

`slices.fill(dst, value)` assigns `value` to every element of a writable span
and returns `()`. An empty span accepts the operation. `slices.fill_at(dst,
offset, count, value)` assigns the same value to exactly `count` elements
starting at `offset` and returns `.Ok(count)`. The offset is relative to
the supplied span. A range extending past the end returns
`.Err(.OutOfBounds)` before the first store. A zero count is valid through
offset `len(dst)` inclusive. Both functions take a value of the span's element
type, including phantom tags, and use constant auxiliary space.

The core carries one function beside those types: the non-wrapping range
predicate `index_range_fits(length, offset, width)` of section 8. It is the
guard every range-checked foundation package states, so it sits below them
rather than in one of them; a language-level bounds predicate may replace it.

No filesystem, network, clock, entropy, environment, formatting, collection,
or text service enters every program through the core import.

## 6. Dependency layers

Exact package names in this table are directional until stabilized. The layer
boundaries and dependency direction are normative.

| Layer | Responsibilities and likely packages | May depend on |
| --- | --- | --- |
| Core | `std`: `Optional`, `Result`, `Ordering`, `Overflow` | language primitives only |
| Pure foundation | comparison, numeric helpers, `bits`, `bytes`, `endian`, `strconv`, `utf8`, portable `math`, `atomic` (the builtin namespace and its compositions, `89-atomic.md`) | core |
| Storage and algorithms | `buffer`, array lists, rings, deques, heaps, bitsets, intrusive structures, slabs, arenas, `sort`, deterministic hashes | pure foundation and caller-provided storage |
| Text and data | `strings`, `unicode`, normalization, graphemes, `encoding`, `json`, `url`, `path`, `uuid`, pure calendar/time values | pure foundation and storage algorithms |
| Parallel and machine-portable | `reduce`, `shape`, `tensor`, concurrent rings, `sync` (locks and waits as step machines over atomics), portable `simd` consumers | lower freestanding layers and explicit law/memory-model facts |

| Parallel and machine-portable | `reduce`, `shape`, `tensor`, `strided` (strided views; the stride model `tensor` shares), `canon` (the lane, tile and split rules of the canonical order, with measured constants), `kernels` (the canonical matvec, row sum and layer norm as kernel declarations), concurrent rings, portable `simd` consumers | lower freestanding layers and explicit law/memory-model facts |
| Service contracts | I/O, files, networking, clocks, entropy, processes, object storage | lower layers plus explicit capabilities/effects |
| Realizations | simulated, native, freestanding, and target-specific implementations of service contracts | the contract they implement and target packages they name |
| Verification | `testing`, generators, shrinking, deterministic scheduling, simulated storage/time/network faults; the `testing/*` family (`property`, `differential`, `simulation`, `emulation`, `hypothesis`, `fuzz`, `stress`; `110-testing.md`, "The testing packages") | public contracts; production packages never depend on test runners |

Dependencies point downward. A package may import its own layer or a lower
one, and the import graph is acyclic. A cycle indicates a missing lower-level
concept or an overly broad package. In particular:

- pure time values and calendar arithmetic do not depend on a clock;
- deterministic pseudorandom algorithms do not depend on entropy;
- paths do not perform filesystem access;
- codecs do not perform I/O;
- ordinary hashing is separate from cryptographic and constant-time claims;
- portable algorithms do not expose a target ABI in their public signatures;
- replicated data types (`crdt`, [106-crdt.md](106-crdt.md)) depend on
  `causal_frontier` alone: no clock, transport, allocator, or identity.

`probabilistic/filters` (approximate-membership filters over caller storage:
Bloom, blocked and counting Bloom, cuckoo, quotient, and xor) sits in the
storage-and-algorithms layer and depends on the core only. Its mixer is
ordinary hashing in the sense above: the stated false-positive rates assume
uniformly distributed key hashes and make no claim against chosen keys, so
untrusted keys are hashed with a keyed function first
([`stdlib/README.md`](../../stdlib/README.md)).

The foundation packages `bytes`, `slices`, `endian`, `utf8`, `bits`, `cmp`, `strconv`,
and `atomic` are leaves: each imports no package and builds on the core
prelude alone, so every other package may depend on any of them. `bits` is
specified by `74-bits.md`, `strconv` by `73-strconv.md`, `cmp` and the core
`Ordering` it operates on by `84-cmp.md`, and `atomic` by `89-atomic.md`.
`strings` imports `utf8` and `strconv` and restates both under its
established names. The service contract `stream` (`122-stream.md`) is a leaf
in its own layer: it imports nothing, and its realizations `streamnative`
and `streamsim` import it. The one predicate `bytes`, `endian`, and `utf8` share,
the non-wrapping range check of section 8, is the core prelude's
`index_range_fits(length, offset, width)`; `bytes.range_fits` is its package
spelling (`76-bytes.md` §5). UTF-8 well-formedness belongs to `utf8`
(`72-utf8.md`), below `strings` and every other text package. `utf8` is in
this layer although its validator is a portable-vector program: the vectors
of `93-simd.md` are language values, not a package it depends on.

**The layering is machine-checked.** `stdlib/layering_test.go` holds one
table, `packagePlacements`, that assigns every embedded library package its
layer from the table above and its environment from section 3. The test
parses each package's import clauses with the Oak parser and fails when a
package is unplaced, when an import does not resolve to a placed package,
when an import points upward, when the graph has a cycle, when a foundation
leaf or a contract leaf imports anything, or when a package's environment disagrees with its
source (a package that binds an extern symbol is a target package; a
freestanding package declares no operating-system, host, or allocation
effect). It asserts the first law of section 18 directly: a freestanding
package reaches no capability or target package through any chain of
imports. A dependency the rules reject and the library still has is listed
in that file's `knownExceptions` with its reason, and an exception that no
longer occurs fails the test. Port paths such as `io` and `objstore`, which
name a service whose realization a `replace` directive selects and which
have no package of their own (`120-io.md` §1), are recorded there as
`portPaths`, and a source file compiled into more than one package as
`sharedFragments` (today only the `utf8` kernel that `strings` also
compiles, `72-utf8.md` §5). Changing a package's layer is a change to that
table and is reviewed as one.

The experimental crypto package plan and initial HMAC/HKDF contracts are in
[`stdlib/CRYPTO.md`](../../stdlib/CRYPTO.md). Crypto combines pure primitives
with explicit entropy, secret-storage and protocol capabilities. Public
vectors, symbolic Tamarin protocol properties, implementation refinement,
and functional/leakage preservation to both ARM64 and RV64 are separate gates.

## 7. The public contract

Every exported operation documents the following facts. A fact enforced by the
type/effect system may be referenced rather than repeated, but it may not be
omitted from the contract.

| Dimension | Required statement |
| --- | --- |
| Meaning | Inputs, result, ordering, canonicalization, and success postconditions |
| Failure | Every recoverable cause; which failures trap; whether failure is atomic |
| Storage | Owners, borrowed regions, pointer provenance/address space/alignment/nullability, mutation authority, initialization, copies, and invalidation |
| Effects | Complete checked effects, including transitive callback or implementation effects |
| Cost | Time/work, span when parallel, auxiliary storage, allocation, copies, blocking, syscalls, and bounds |
| Determinism | Which inputs, seeds, clocks, target facts, or schedules may change the result |
| Concurrency | Required synchronization, permitted callers, memory ordering, progress guarantee, and reclamation rule |
| Security | Input limits, validation boundary, side-channel claim if any, and authority consumed |
| Evidence | Specified, implemented, tested, modeled, proved, and refined status without conflating the stages |

Names reinforce the contract. Use names such as `copy_into`, `encode_into`,
`sort_in_place`, `collect_in`, and `open_with` when they expose material work or
policy. A good name is not a substitute for an effect or cost fact.

## 8. Absence, failure, and progress

Use the smallest result that preserves the semantics:

- `Optional[T]` for search misses, empty-container observations, and other
  ordinary absence with no failure cause;
- `Result[T, E]` for recoverable failure where success and failure are
  disjoint;
- a named ADT for a domain state machine;
- a named record/ADT outcome when progress can accompany end-of-input,
  blocking, cancellation, or failure.

External input, capacity exhaustion, invalid encodings, unavailable resources,
and operating-system failures are recoverable values. A statically knowable
mistake is a compiler diagnostic. A violated internal/programmer invariant may
trap through an attributable assertion. APIs never turn a recoverable failure
into a plausible zero, empty value, sentinel index, or default object.

Failure is atomic by default: observable caller-owned state is unchanged. An
operation that intentionally commits a prefix returns the exact committed or
consumed count on every outcome and documents the resumability rule. It must not
report only the terminal error after losing progress.

Length and offset validation is performed without wrapping the expression being
validated. Prefer subtraction after establishing an ordering, checked
arithmetic, or a proved bound. The core prelude states the common case once:
`index_range_fits(length, offset, width)` is true exactly when
`[offset, offset + width)` lies inside `length` elements, and it never forms
`offset + width`. Untrusted sizes are bounded before allocation,
iteration, indexing, and decompression.

## 9. Pointers, storage, and allocation

Pointers are a first-class part of Oak's systems model. `*T`, views/spans,
owned arrays, foreign pointers, and resource handles are different contracts,
not competing spellings for one value:

- an owned value establishes storage lifetime and destruction/custody policy;
- a view/span establishes a bounded borrow with provenance and read/write
  authority;
- a raw pointer identifies an address but does not by itself establish extent,
  lifetime, initialization, uniqueness, address space, or ownership;
- a handle identifies a resource through its issuing authority and may not be a
  memory address at all.

Pointer-oriented APIs are appropriate for allocators, intrusive structures,
kernels, FFI, DMA, shared memory, memory-mapped devices, boot code, and other
machine boundaries. The standard library must not add an allocation, copy, or
indirection merely to hide a pointer that is part of the domain's real machine
contract.

Raw pointer creation, arithmetic, reinterpretation, and dereference require the
relevant checked derivation or a visible `unsafe` assumption as specified by
`50-borrowing.md`. Converting a pointer and extent into a view/span establishes
a temporary borrow only after alignment, initialization, lifetime, aliasing,
and access authority are proved or explicitly assumed. A pointer is never
treated as an owner merely because it is non-null.

Phantom and GADT indices should define zero-overhead typed pointer/handle
wrappers when they can carry address space, mutability, nullability, alignment,
device, allocation domain, provenance, access width, or custody state. A static
fact erases to the underlying pointer bits; a dynamic fact is represented and
checked honestly. Pointer-to-integer conversion is target-specific and does not
make a pointer a portable serialized value.

Freestanding APIs prefer views for read-only input, spans for caller-authorized
mutation, raw/typed pointers where an extent cannot truthfully be promised, and
explicit state records over caller-owned storage. The ordinary operation does
not grow storage.

An operation that creates or grows storage must identify its storage policy in
its type or arguments and carry `Memory.Allocate`. Suitable policies include a
caller-supplied destination, arena, slab, pool, or explicit allocator
capability. A convenience wrapper may choose a policy only when its name and
effect make that choice visible.

Collection families remain distinct:

1. non-owning algorithms over views/spans;
2. fixed-capacity or caller-backed collections;
3. growable collections parameterized by explicit storage policy;
4. persistent collections only with an explicit owner and measured copying or
   sharing policy.

No single `List` type stands for all four. APIs state whether values are copied,
moved, borrowed, or retained and which mutations invalidate positions, views,
handles, or iterators. Zeroed bytes are not assumed to initialize an arbitrary
`T`.

### 9.1 Intrusive structures are the default (owner policy, 2026-11-29)

For linked and ordered structures the library's default is the intrusive
form (`import("intrusive")`): the caller owns the element array, the links
live in caller-owned hook arrays beside it, and the container owns nothing.
Containers that own a dense array of copied elements remain available
where they measure better; they are not the default.

The preference follows from the rules above rather than adding one. Storage
is the caller's, so there is nothing to allocate and no capacity of the
container's own: an insertion cannot fail with "full". Lifetimes are the
element array's and explicit. An element is linked, never copied, so a
handle (its index) stays valid for as long as the element exists and
removal by handle is O(1) with no search. One element can be in several
structures at once through one hook array per membership. Every link is a
bounds-checked index, so misuse cannot reach memory outside the hook array.

The decision rule, with the measurements behind it
(`benchmarks/stdlib/RESULTS.md`, "Intrusive containers"; Apple M4 Max,
minima under load): use the intrusive form when elements are erased or
moved by handle, are in more than one structure, or are larger than a few
words. Use a dense form when elements are small, membership is single,
and the workload is scans or lookups with no erase by handle:

- a static sorted span with binary search answered a lookup in 10.8 ns
  against 17.3 ns for the red-black tree at 1,000 keys, and 3 to 11 times
  faster at 100,000 and 1,000,000;
- a plain binary heap of keys popped in 79.8 ns against 152.4 ns for the
  addressable heap, whose position array pays only for erase and re-key;
- a FIFO of small copyable values is a ring.

Where the intrusive form is the intended tool it measured ahead: list push
and pop 1.99 ns against 15.43 ns for the prelude's embedded-hook list,
erase by handle 19.3 against 57.4 ns, and hooks in a parallel array walked
3.3 to 6.2 times faster than hooks embedded in the element record.

## 10. Composition without an abstraction tower

Oak takes folds, traversals, builders, and laws from functional libraries, but
introduces them in cost-visible increments.

Sequence algorithms over views/spans come first. A general iterator protocol is
admitted only after its borrow provenance, per-step effects, completion value,
worst-case work per yield, and specialization shape are specified. `map` or
`filter` never implies a new collection: APIs say `map_into`, return a lazy view
with known storage, or accept an explicit builder/storage policy.

A reusable abstraction is admitted only when it has:

- a minimal complete operation set;
- stated algebraic laws where applicable;
- at least three useful implementations and two generic consumers, unless it is
  a fundamental language/compiler contract;
- one predictable specialized machine shape;
- no hidden allocation, blocking, copying, scheduling, or dynamic dispatch;
- tests that apply the same laws to every implementation.

Named laws are semantic claims, not comments. `10-syntax.md` permits an author
to state a law and records an open proof obligation. The supported standard
library applies a stricter release gate: an open obligation may be modeled and
tested, but it does not justify a published optimized realization. A fact used
for optimization is discharged by checked types/refinements, exhaustive
decision, SMT/Lean proof, or another explicit machine-checked artifact.

### 10.1 Low-level and high-level elevations

Important domains should expose two elevations over one semantic engine when
both have real consumers:

- the **low-level API** exposes the incremental machine: explicit state,
  events/visitors, pointers or caller-owned buffers where the domain requires
  them, limits, partial progress, suspension, and exact failures;
- the **high-level API** derives or composes typed whole-value operations over
  that machine: encode/decode, parse/format, collect/build, or direct
  source-to-destination transformation.

The high-level API is not a second implementation. Both elevations share the
same state transitions, errors, validation rules, and proofs. A conformance test
must show that the high-level result is the completed low-level machine result.
Low-level does not mean unchecked: pointer preconditions and unsafe assumptions
remain explicit, and a checked low-level API is preferred whenever its facts are
available.

As in weePickle's visitor-shaped transforms, a source may drive a destination
directly without materializing an intermediate value tree. Oak's version keeps
the source and destination types, effects, storage, and failure in the
signature. `71-codecs.md` supplies the phantom-typed producer/consumer basis for
this shape. A dynamic value/AST remains an explicit useful package for programs
that need inspection or rewriting; it is never a mandatory toll for typed
conversion.

Phantom parameters should distinguish facts such as format, encoding,
validation, ownership domain, endian policy, schema, and protocol phase without
adding runtime fields. GADT result indices may make only legal transitions
constructible and distinguish incomplete, failed, and completed machines.
These facts erase or specialize when static; they must not introduce boxes,
tags, or dispatch that the represented domain does not require.

The high-level elevation remains honest about storage. A caller-buffer form is
the portable baseline. A collecting convenience names and accepts an arena,
pool, allocator, or other storage policy and carries its allocation effect. The
word `high-level` never means ambient allocation, exception throwing, or loss of
partial-progress information.

## 11. Proof-directed performance

Correctness facts are a primary source of performance. Oak prefers making a
fact available to the compiler over adding an unchecked fast API.

```text
reference semantics
  -> checked type/effect/proposition/protocol fact
  -> optimized realization permitted by that fact
  -> correspondence evidence against the reference
```

Examples include:

- a bounds proof removes a bounds check;
- an alignment fact selects aligned loads;
- unique borrows establish non-aliasing;
- validated UTF-8 enables block decoding without revalidation inside the
  validated region;
- exact shape facts select tiled/vector kernels;
- associativity permits regrouping, and commutativity permits reordering;
- a protocol invariant removes an impossible state branch;
- a fixed capacity gives a loop and memory bound.

The optimized path and portable path implement one public semantics. Hardware
dispatch is not permission for different values. Property, differential, and
conformance tests compare realizations; proof or extraction relates the
load-bearing ones to their model.

An `unsafe` assumption is not a proof. A benchmark is not a proof. A proof of a
hand-written model is not implementation refinement. Floating-point arithmetic
does not acquire mathematical associativity because reassociation is faster.

## 12. Authority, nondeterminism, and services

There is no ambient standard-library authority. Filesystem roots, sockets,
clocks, entropy, processes, environment access, devices, and host output enter
through explicit capability values or selected ports with checked effects.

Nondeterminism is likewise explicit:

- a pseudorandom generator is deterministic from its complete state;
- entropy acquisition is a separate effectful service;
- calendar and duration operations are pure;
- reading a clock requires a clock capability and states its error/ordering
  model;
- testing substitutes simulated realizations without changing consumer source;
- iteration order that affects output is specified or parameterized by an
  explicit seed/policy.

Simulation realizations implement the same contract as native realizations and
add controlled faults, schedules, and observations. They must not weaken the
consumer's production contract merely to make a test convenient.

## 13. Text, data, and I/O

Bytes, encoded text, Unicode scalars, and grapheme clusters remain different
semantic levels. Validation is fallible and preserves the input borrow's
provenance. Byte slicing does not manufacture valid text. Normalization,
case-mapping, scalar iteration, and grapheme segmentation state their Unicode
version and expansion/storage bounds.

Codecs are pure transformations over supplied input and output storage. They
report exact consumed/written progress when streaming, reject malformed and
non-canonical forms according to an explicit policy, and never perform I/O.
Canonicalization does not grant filesystem or URL authority and is not a
substitute for application validation.

I/O contracts preserve progress and status together. A read can produce bytes
and reach end-of-input or failure in the same operation; a write can accept a
prefix and then block or fail. Zero progress on a non-empty request has a named
meaning so retry helpers cannot spin forever. `write_all`-style helpers require
an explicit waiting, cancellation, and cumulative-count overflow policy.

### Buffered line boundaries

`import("bufio")` splits a caller-owned byte view. For the first LF at byte
`k`, `split_line(src, at_eof)` returns `.Token` with `advance = k + 1`.
The half-open payload ends at `k`, reduced by one when byte `k - 1` is CR.
If there is no LF, a final nonempty view is a token with `advance = len(src)`
and the same trailing-CR rule. A final empty view yields `.End`.

A nonfinal view without LF yields `.NeedMore(cursor)`. Retaining those bytes
and passing the cursor to `resume_line` on an extended view yields the same
token as scanning the entire view again. The cursor stores only an offset.
Empty reads may repeat. Across append-only refills each new byte is examined
a bounded number of times. Tokenizing performs no allocation or UTF-8 decoding.

`LineReader[N]` owns `N` bytes and the scan state, with `N >= 1`. A zero-initialized
reader starts empty. `next_line(reader, read)` repeatedly takes one
`stream.Transfer` into the free tail until it can return a result.
`.Token(range)` identifies the half-open payload in `reader[0].data`.
Consume that range before advancing, supplying bytes or moving the reader.
Complete lines precede a simultaneous stop. EOF also releases a final
unterminated line and remains sticky. Each other stop is returned once as
`.Stopped(transfer)`, including its original count and cause. Retrying
preserves the partial line. A zero-byte ready read becomes a stall. A
source count beyond the offered tail commits zero bytes and yields a
failure with cause zero.

When an undelimited prefix fills the buffer before EOF is known, the reader
returns `.NeedSpace(N)` and leaves the source untouched. A successful
`move_reader(src, dst)` copies the unread bytes into `dst`, replaces its
state, and resets `src` to empty. If those bytes exceed the destination
capacity it returns false and preserves both readers.

`poll_line(reader)` exposes the same refill loop to applications that
schedule their own I/O. It returns `.Line(outcome)` or `.Fill(offset)`.
For a fill, the caller has exclusive use of `data[offset:N]` until it calls
`supply(reader, transfer)` exactly once. The transfer reports the consecutive
bytes written from that offset. Complete the refill before moving the reader
or asking for another outcome.
[Public examples](../../stdlib/README.md#buffered-lines-importbufio) · [Extracted laws](../../spec/lean/Oak/Stdlib/BufioLaws.lean)

### Buffered bytes and tokens

A `LineReader[N]` also serves delimited tokens and raw bytes. Every form
reads the same unread bytes in stream order, so line, token and byte forms
may follow one another on one reader. Each form has the stop rules of the
line reader. Bytes that arrive with a stop are read first. EOF is sticky.
Each other stop is returned once with its original status and cause, and the
next call retries the source. No form allocates.

`next_until(reader, read, delim)` returns a `ReadLine` and
`poll_until(reader, delim)` a `Poll`, with the meanings they have for lines.
`.Token(range)` is the bytes before the first `delim`. The token excludes the
delimiter and consumes it. No other byte is special, so a CR stays in the
token. At EOF the remaining nonempty bytes are a final token, and `.End`
follows. When `N` buffered bytes hold no delimiter before EOF is known, the
result is `.NeedSpace(N)` and nothing is consumed. A search resumes where it
stopped only for the delimiter it was searching for. A search for any other
delimiter starts at the first unread byte, so across refills each byte is
examined a bounded number of times per delimiter.

`peek(reader, read, n)` returns a `Peek` and consumes nothing.
`.Bytes(range)` identifies exactly `n` bytes in `reader[0].data`. A request
for zero bytes succeeds without reading the source. A request with `n > N`
returns `.NeedSpace(N)` without reading the source. When the stream ends
with fewer than `n` unread bytes the result is `.Short(range)`, which
identifies all of them and may be empty. A peek may move the unread bytes
within the storage, which invalidates earlier ranges. `poll_peek(reader, n)`
returns `.Peek(outcome)` or `.Fill(offset)`, with the fill contract of
`poll_line`.

`buffered(reader)` is the number of unread bytes held. `take(reader, dst)`
copies the first `min(len(dst), buffered)` of them to the front of `dst` and
consumes them. `discard(reader, n)` consumes `min(n, buffered)` bytes. Both
return that count and neither reads the source.

`read_full(reader, read, dst)` fills `dst` from the buffered bytes and then
from the source, and returns a `stream.Transfer`. Its count is the prefix of
`dst` written. The status is `Ready` exactly when the count is `len(dst)`.
`End` reports a short read at EOF. Any other status is a stop of the source,
and passing `dst[count:len(dst)]` continues the same request. A stop that
arrives with the last bytes of a request stays pending for the next
operation that needs input. While the buffer is empty and at least `N` bytes
are still wanted, the source reads into `dst` directly. A direct read obeys
the refill rules: a count beyond the offered bytes commits none and fails
with cause zero, and a zero-byte ready read becomes a stall.
[Public examples](../../stdlib/README.md#buffered-bytes-and-tokens-importbufio) · [Extracted laws](../../spec/lean/Oak/Stdlib/BufioLaws.lean)

### Buffered output

A zero-initialized `bufio.Writer[N]` with `N >= 1` owns a fixed array and
starts empty. Its pending bytes occupy a single contiguous interval.
`bufio.write(w, into, src)` returns a `stream.Transfer`. Its count is the
prefix of this input accepted into the queue or delivered directly. Small
writes fill the free tail. A full queue is flushed when more input needs
space. An input larger than the capacity can go straight to the sink when
the queue is empty. Empty writes make no sink call.

`bufio.flush(w, into)` writes the pending interval, advancing it after each
short ready write. It returns the number delivered during this call. Every
non-ready status returns control immediately, including a stop accompanying
the final byte. Unsent bytes remain queued in order. A subsequent call can
retry after the application handles the stop. An empty flush returns ready
with count zero. A nonempty request with a zero-byte ready response yields
a stall. A count larger than the offer yields failure with cause zero and
commits zero for that transfer. Earlier valid transfers retain their counts.

For caller-driven I/O, `stage` copies as many input bytes as fit in the free
tail and returns the count. `pending_bytes` borrows the pending interval.
Supply its sink outcome to `acknowledge` after the borrow ends. Acknowledging
a partial transfer adjusts the start offset. Draining the entire interval
resets both offsets to zero. These operations allocate no storage and the
writer holds no sink or borrowed view between calls.
[Public example](../../stdlib/README.md#buffered-output-importbufio) · [Extracted laws](../../spec/lean/Oak/Stdlib/BufioLaws.lean)

## 14. Concurrency and parallelism

A sequential collection is not thread-safe by implication. Concurrent variants
are separate types or packages with an explicit memory model, participant roles,
and progress guarantee such as blocking, lock-free, wait-free, or bounded retry.
Index links alone do not establish liveness, membership, ABA safety, or safe
reclamation.

Blocking is a service, not a property of a lock. `sync` (`stdlib/README.md`,
"Synchronization") states every waiting operation as a step machine over the
primitive's atomic state — non-blocking, allocation-free, portable to a
freestanding target — and leaves parking to a realization: `syncnative`
drives the machines on operating-system threads through a host shim and is
the only package that declares `Thread.Block`; `syncsim` drives the same
machines under the deterministic scheduler. Its progress guarantee is
stated, not implied: the try operations are lock-free, the blocking ones
are neither fair nor bounded, and the reader-writer mutex prefers writers.

Ordinary algorithms remain sequential. Parallel execution is requested through
an explicit API or order block whose laws permit its grouping and ordering. The
contract states total work, dependency span, storage, synchronization, numeric
semantics, cancellation, and deterministic-result policy.

## 15. Security posture

Safe standard-library operations have no undefined behavior. Unsafe and foreign
operations are narrow, visible, and state the exact assumption they introduce.
Raw pointers crossing such a boundary state provenance, extent, alignment,
initialization, aliasing, lifetime, address-space, and retention requirements as
applicable; no one pointer property is inferred from another.

Parsers and decoders are designed for hostile inputs: bounded work and storage,
checked size arithmetic, located errors where useful, canonical-form policy,
and no partial mutation unless progress is part of the result. Resource handles
carry identity and generation/liveness facts; wrapping a generation into renewed
validity is forbidden.

Cryptographic, secret-dependent, and constant-time APIs live behind an explicit
contract. An ordinary equality, hash, sort, encoding, or memory operation makes
no side-channel promise. Randomized hashing is not an entropy API, and a digest
is not authentication.

## 16. Package admission and maturity

A package or major API enters the supported standard library only when it has:

1. a focused responsibility and downward-only dependency placement;
2. a complete public contract from section 7;
3. a portable or reference semantics;
4. execution tests for boundaries and failure-state guarantees;
5. property/model/differential tests appropriate to the domain;
6. hostile-input and overflow tests for parsers, codecs, storage, and services;
7. benchmarks for material hot paths, including allocation and code-size data;
8. machine-checked discharge of every fact used to justify a supported
   optimization, plus formal targets for remaining semantic laws;
9. builds and appropriate execution evidence across its declared portability
   profiles;
10. documentation and one representative low-level and high-level consumer when
    the package exposes both elevations;
11. an honest maturity entry using specified, implemented, tested, modeled,
    proved, and refined independently.

Small foundational packages receive the strongest correspondence effort first.
Large catalogs do not become trustworthy merely by accumulating unit tests.

## 17. v1 design sequence

The architecture is applied in this order:

1. settle the `Optional`/`Result`/`Ordering` core identity and migrate
   `Option` (`Ordering` is settled by `84-cmp.md`; the `Option` migration
   remains);
2. cut the flat bootstrap bytes and collections into qualified freestanding
   packages without changing semantics;
3. publish the public-contract template in generated package documentation and
   make omissions reviewable;
4. stabilize view/span algorithms, bounded storage, text, and codecs;
5. stabilize structural and named constraint vocabulary from real consumers;
6. add allocator-backed conveniences only after the allocation capability and
   failure contracts are complete;
7. validate the freestanding foundation in Oak OS and an STM32-class profile,
   beside macOS and Linux host builds;
8. grow hosted services through replaceable capabilities and simulation;
9. freeze a package only after its proofs, benchmarks, and at least two external
   consumers agree with its shape.

The existing bootstrap implementations are evidence and migration input. They
do not force v1 to preserve an accidental unqualified namespace.

## 18. Required architectural laws

- A freestanding package has no transitive dependency on a capability or target
  realization package. (Checked for every embedded package by
  `stdlib/layering_test.go`, section 6.)
- A portable operation has one result semantics across all selected target
  realizations.
- A package admitted to a portability profile has no undeclared dependency on a
  target feature or hosted service.
- A structural or named static constraint introduces no runtime representation
  or dispatch by itself.
- A pointer becomes a safe bounded borrow only under proved or explicitly
  assumed extent, lifetime, alignment, initialization, and aliasing conditions;
  the conversion does not manufacture ownership.
- An allocation-free operation performs no transitive allocation, including in
  callbacks selected by its contract.
- Failure atomicity holds unless the result type reports the committed prefix.
- Optimization from a proposition or algebraic law is admitted only after the
  relevant fact is machine-checked, and preserves the reference semantics under
  exactly that fact's hypotheses.
- Simulation substitution preserves the service contract observed by the
  consumer.
- A high-level operation agrees with completion of its low-level machine and
  introduces no storage or effect absent from its contract.
- Evidence maturity is monotone and each stage remains distinct.
