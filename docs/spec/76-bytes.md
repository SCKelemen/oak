# Bytes

Status: normative. The qualified package and its reference implementation are
stabilizing. The pre-v1 flat compatibility names are direction and will be
removed with the flat bootstrap surface.

## 1. Scope

The `bytes` package provides allocation-free operations over byte views and
caller-owned mutable spans. It is a freestanding pure-foundation package: it
requires no allocator, operating system, runtime, global state, or target
feature.

This foundation surface is deliberately concrete:

```oak
import("bytes")

pub CopyError: type = | DestinationTooSmall
pub RangeError: type = | OutOfBounds

pub range_fits: (length: u32, offset: u32, width: u32): Bool
pub copy_into: (dst: [*]u8, src: []u8): Result[u32, CopyError]
pub equal: (left: []u8, right: []u8): Bool
pub match_at: (src: []u8, needle: []u8, offset: u32): Bool
pub has_prefix: (src: []u8, prefix: []u8): Bool
pub has_suffix: (src: []u8, suffix: []u8): Bool
pub find: (src: []u8, needle: u8): Option[u32]
pub find_last: (src: []u8, needle: u8): Option[u32]
pub fill: (dst: [*]u8, value: u8): ()
pub copy_at: (dst: [*]u8, offset: u32, src: []u8): Result[u32, RangeError]
pub move_within: (storage: [*]u8, dst: u32, src: u32, count: u32): Result[u32, RangeError]
pub order: (left: []u8, right: []u8): Ordering
pub compare: (left: []u8, right: []u8): i32
```

`Ordering` is the core comparison outcome of `84-cmp.md`. `bytes` depends on
the core only; it does not import `cmp`.

`Option` is the current implementation spelling of the v1 `Optional` type
specified by `75-standard-library.md`. The package will migrate when the
canonical type does.

## 2. `copy_into`

`copy_into(dst, src)` copies the complete logical source into the prefix of
`dst`.

- When `len(dst) >= len(src)`, it writes `src[i]` to `dst[i]` for every
  `0 <= i < len(src)`, leaves the remaining destination suffix unchanged, and
  returns `Ok(len(src))`.
- When `len(dst) < len(src)`, it returns `Err(DestinationTooSmall)` before any
  write. The destination is byte-for-byte unchanged.
- An empty source succeeds with `Ok(0)` and performs no write.

The mutable destination and immutable source are ordinary checked borrows. They
must satisfy Oak's provenance, lifetime, initialization, bounds, and exclusivity
rules. `copy_into` is not an overlapping-memory move primitive; a caller needing
overlap semantics must use an API whose contract states an overlap direction or
temporary-storage rule.

Work is O(`len(src)`) after the constant-time capacity check. The operation uses
O(1) auxiliary storage, performs no allocation, and makes one read and one write
per copied byte. It does not trap for an in-contract call.

## 3. `equal`

`equal(left, right)` returns true exactly when the views have the same length
and the byte at every index is equal. A length mismatch returns false.

A length mismatch takes O(1) work. For equal lengths, the reference
implementation skips equal 16-byte blocks, then compares bytes up to the
first difference or the end. Every load stays inside both views. Auxiliary
storage is O(1). Execution time depends on the common prefix. Cryptographic callers
must use a separately specified operation.

### 3.1. Binary patterns

`match_at(src, needle, offset)` returns true exactly when the entire pattern
fits at the given byte offset and every corresponding byte agrees. The offset
is relative to the supplied view. An empty pattern matches every offset from
zero through `len(src)` inclusive. Any offset beyond the end returns false,
including a value that would wrap if the pattern length were added to it.

`has_prefix(src, prefix)` matches at offset zero. `has_suffix(src, suffix)`
matches at `len(src) - len(suffix)` when the suffix fits. Both return false
for an oversized pattern and true for an empty one, including on empty input.
All three accept arbitrary bytes, use O(1) auxiliary storage, and take at
most O(pattern length) work. The corresponding `strings.text_has_prefix`
and `strings.text_has_suffix` functions validate both arguments as UTF-8.

## 4. `find` and `find_last`

`find(src, needle)` returns `Some(i)` for the least index `i` at which
`src[i] == needle`, or `None` when no such index exists. Empty input returns
`None`.

The reference implementation reads bytes in ascending order, stopping at the first match.
A match at index `i` takes `i + 1` byte comparisons. An absent byte takes
`len(src)` comparisons. The scan uses O(1) auxiliary storage.

`find_last(src, needle)` returns `Some(i)` for the greatest index at which
`src[i] == needle`. Empty input and an absent byte yield `None`. Both searches
return offsets relative to the supplied view and accept arbitrary binary input.
Reverse search uses O(1) auxiliary space and O(length) worst-case work. It
skips complete 16-byte blocks with no match and scans backward through the
candidate block or remaining prefix. Every load stays inside the view.

## 5. Ranges, initialization, movement, and ordering

`range_fits(length, offset, width)` is true exactly when `offset <= length` and
`width <= length - offset`. It checks the ordering before subtraction and never
forms `offset + width`, so hostile `u32` offsets cannot wrap the validation. A
zero-width range fits at the end but not beyond it.

The predicate is defined once, in the core prelude, as
`index_range_fits(length, offset, width)` (`75-standard-library.md` §8), and
`bytes.range_fits` is its package spelling: a forwarding definition, not a
second one. That placement lets `endian` and `utf8` state the same guard
without importing `bytes`, so all three are leaves over the core prelude. The
flat `bytes_range_fits` is derived from `bytes.range_fits` as before.

`fill(dst, value)` writes `value` to every byte. `copy_at(dst, offset, src)`
copies the complete source at that offset and returns `Ok(len(src))`; an invalid
range returns `Err(OutOfBounds)` before any write. Both are O(the number of
written bytes), O(1) auxiliary storage, and allocation-free.

`move_within(storage, dst, src, count)` is the overlapping move primitive. Its
single exclusive span makes aliasing explicit. It copies backward when the
destination begins above the source and forward otherwise, with memmove
semantics. Either complete range being invalid returns `Err(OutOfBounds)` with
the entire storage unchanged. Success returns `Ok(count)`. Work is O(count),
auxiliary storage O(1), with no allocation.

`order(left, right)` is the unsigned-byte lexicographic comparison as an
`Ordering`. With `k` the first index at which the sequences differ, the result
is `Less` when `left[k] < right[k]` and `Greater` otherwise; when one sequence
is a prefix of the other the shorter is `Less`, and equal sequences are
`Equal`. When the shorter view has 8 through 16 bytes, the implementation
compares its first eight bytes with the other view as unsigned big-endian
words. If they match, it compares the last eight bytes of that same common
range. The windows may overlap, and every overlapping byte has already
compared equal. Other lengths use a scan that skips equal 16-byte blocks
and locates the first difference in the remaining bytes. Every load stays
within both views. Worst-case work is O(minimum input length), with O(1)
auxiliary storage and zero allocations.

`compare(left, right)` is the same comparison spelled -1, 0, or 1: it is
`order` followed by the mapping `Less`, `Equal`, `Greater` to -1, 0, 1, with
no second scan. It is kept for callers that carry an integer; new code uses
`order`.

## 6. Common contract

All operations are deterministic functions of the bytes and logical
lengths visible through their arguments. They perform no I/O, blocking,
syscalls, synchronization, target dispatch, or transitive callbacks. Mutation
is limited to the destination ranges named by `copy_into`, `fill`, `copy_at`,
and `move_within`.

The caller supplies and retains all storage. No operation retains a pointer or
borrow after returning. Concurrent access is permitted only when the ordinary
Oak borrowing and memory-model rules permit it; this package adds no atomicity
or synchronization. Logical lengths are `u32`, so every accessed index is
representable on 32- and 64-bit targets and no pointer-width assumption enters
the public result.

The package belongs to the freestanding profile and must build for hosted
macOS/Linux, Oak OS, and STM32-class targets without a heap or libc. A future
SIMD or target-specific realization must preserve these exact results, failure
atomicity, storage effects, and side-channel non-claim. Such a realization is
admitted only after its semantic equivalence is mechanically checked or its
remaining correspondence is explicitly recorded.

## 7. Evidence and remaining work

- **Specified:** this document.
- **Implemented:** `stdlib/bytes.oak`; the legacy flat builder derives the old
  `bytes_*` spellings from the same declarations without exporting them from
  the qualified package.
- **Tested:** `compiler/e2e_stdlib_bytes_package_test.go` executes the qualified
  package through both the C backend and interpreter; checks copying, fill,
  hostile range inputs, atomic failures, both overlap directions, lexicographic
  comparison, equality, first-match search, and flat-surface agreement; and
  rejects allocator calls and unrelated higher-level package code.
  `compiler/e2e_stdlib_cmp_package_test.go` checks `order` and `compare`
  against Go's `bytes.Compare` over every pair of an 18-sequence corpus of
  prefixes, extremes, and first- and last-byte differences, in both lanes.
- **Modeled:** `spec/lean/Oak/Stdlib/BytesExtracted.lean` is generated from the
  checked Oak package and held by the extraction drift test.
- **Proved:** `spec/lean/Oak/Stdlib/BytesLaws.lean` proves short-copy rejection
  and destination preservation for arbitrary arrays and fuel, unequal-length
  rejection, empty search/copy/compare, non-wrapping range edges, and atomic
  rejected offset copies and moves whose destination starts past the logical
  end, directly over the extraction. `copy_into_spec` and `copy_at_spec` prove
  successful contents, destination size, and every destination-frame byte
  for lengths below `2^32`, a source that fits the destination interval, and
  fuel strictly above the source length. `index_range_fits_success_iff`
  identifies the exact nonwrapping range guard for the core predicate, for
  every `u32` length, offset, and width; `range_fits_eq_index_range_fits` and
  `range_fits_success_iff` carry it to the package spelling. `equal_at_stop` and `find_at_stop`
  characterize both scans at the first deciding index or the logical end.
  `equal_spec` proves byte-for-byte array equality. `match_at_spec`,
  `has_prefix_spec`, and `has_suffix_spec` prove the complete binary pattern
  predicates for every representable view and sufficient loop fuel.
  `find_last_at_stop` characterizes the rightmost match or absence for every
  representable view with fuel strictly above its length.
  In the forward scans an index of `k` needs at most `k + 1` loop-fuel steps. `order_at_stop`
  characterizes lexicographic order the same way: at the first differing index
  the result is the unsigned order of the two bytes there, and otherwise the
  order of the lengths. For short views, `BytesOrderWords.lean` proves the
  bounded eight-byte reads implement big-endian comparison and that the two
  windows cover every possible deciding index. The packed-word proof expands
  the eight bytes into base-256 digits and uses their unsigned bounds.
  In `BytesOrderLaws.lean`,
  `order_spec` uses the existence of a first mismatch or prefix end to prove
  agreement with Lean's lexicographic byte-array order for every representable
  pair, with fuel greater than the shorter length. Equal results characterize
  byte-for-byte equality. The non-strict order is antisymmetric, and both
  strict and non-strict comparisons are transitive. `compare_eq_order` carries
  the result to the integer spelling (-1, 0, 1).
- **Refined:** not yet. The extractor/compiler correspondence remains the
  project-wide boundary described by `95-extraction.md` and
  `126-verification-chain.md`.

`TestE2EStdlibBytesMatch` compares the pattern predicates and ordering with Go
on 6,865 records in default and portable C builds. It catches four seeded
pattern defects and three ordering defects, including ignoring either word.
The ARM64 lane requires translation proofs for the packed read, block scan,
and pattern helpers and runs the same corpus on ARM64 hosts.
`TestWasmBytesMatch` exercises views ending at the edge of WebAssembly linear
memory. The unit, property, fuzz, and deterministic chunk-arrival tests are
runnable Oak programs in `examples/text/byte_match_test.oak` and
`examples/text/string_order_test.oak`. To repeat the ordering fuzz campaign
with address and undefined-behavior sanitizers, use the same seed.

```sh
oak test --fuzz '^FuzzStringOrder$' --sanitize --seed 6341 --runs 2000 examples/text
```

`compiler/lean_stdlib_bytes_copy_test.go` adds 174 shared independent-Go-oracle
cases for compiled/interpreted copies and kernel-decided extraction results,
including whole frames, empty/exact/short ranges, hostile offsets, and fuel
boundaries. These are correspondence tests, not compiler-refinement proofs.

Full extracted semantic theorems for successful overlap-safe movement and its
frames and the remaining move-rejection cases remain open.
