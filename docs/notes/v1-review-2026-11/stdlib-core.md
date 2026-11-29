# stdlib-core: core standard library and the v1 package cut

Reviewer `stdlib-core`. Snapshot `specification` @ `6152059b` (`$OAK`); every
reproduction was re-run with `$OAK_HEAD` (newest `specification`) and is marked.
Probe sources and outputs are under
`probes/stdlib-core`
(called `$WORK` below).

Terms used throughout:

- **prelude**: `stdlib/std.oak`, spliced unqualified into any program that imports a library package.
- **flat surface**: `import(std)`, the prelude plus 23 packages flattened by regex in `stdlib/source.go`.
- **qualified package**: `import("bytes")` and friends, the intended v1 surface.

## 1. Scope covered

Read in full: `stdlib/source.go`, `stdlib/std.oak`, and the sources of `bytes`,
`bitset`, `bitset_algebra`, `endian` (first half; the rest is the same shape),
`buffer`, `array_list`, `hash_table`, `filters`, `sort`, `rings`, `slab`,
`arena`, `wide`, `varint`, `random`, `causal_frontier`; `compiler/stdlib.go`;
`internal/doccmd/doccmd.go`; `docs/spec/75-standard-library.md`, `STABILITY.md`,
`76-bytes.md` (first sections), `83-modules.md` section 9;
`docs/notes/standard-library-design.md`; `stdlib/VERIFICATION.md`;
`stdlib/COLLECTION_PORTS.md`; `stdlib/README.md` (headings and the ring
sections); workflows `stdlib.yml`, `rings.yml`.

Ran:

- 45 `oak test` probes in seven directories (`$WORK/probes/{bytes,hash_table,sort,varint,bits,storage,rings}`) covering 15 packages.
- About 40 single-file programs for API and basics checks.
- `oak vet` on a one-import program for each of the 56 registered packages.
- `oak prove` on 12 theorems of my own and on the three law packages under `spec/oak/stdlib_*`.

Not done:

- `math.oak`, `literals.oak` and `hash.oak` were read at the declaration level only (signatures, comments, strict-profile warnings); no accuracy or digest probes.
- The prelude collections (`deque_*`, `min_heap_*`, `slist_*`/`dlist_*`, `id_pool_*`) were read but only the sequential ring was probed.
- `77`–`81` spec chapters were compared to the sources by signature only (script), not prose.
- No Lean build: Lean theorem names were checked by `grep`, not elaborated.
- No Go tests were run.
- Rings were probed single-threaded only.

## 2. What is solid

Checked, at the snapshot and at head:

- **Every registered package loads.** `oak vet` on `package main; import("<pkg>"); main: (): i32 { 0 }` exits 0 for all 56 entries of `stdlib.Packages`.
- **Spec and source agree for the five cut packages.** Every `pub` signature in the `oak` blocks of `76-bytes.md`, `77-bitset.md`, `79-buffer.md`, `81-array-list.md` matches the source exactly; `78-endian.md` lists two of the twelve functions and those match.
- **Edge-case probes pass** for `bytes`, `bitset`, `bitset_algebra`, `endian`, `buffer`, `array_list`, `hash_table`, `filters`, `sort`, `varint`, `wide`, `random`, `slab`, `arena`, and the SPSC and sequential rings:
  - `bytes`: overlapping `move_within` in both directions, zero-length ranges at the end, offsets whose sum would wrap `u32`, atomic failure of `copy_into`/`copy_at`, unsigned ordering.
  - `hash_table`: eight keys forced into one bucket of an eight-slot table, a full table (new key refused, existing key replaced), tombstone reuse without duplicates, a table that is all tombstones, 1,000 insert/remove pairs in four slots, capacities 0 and 1, payload replacement.
  - `sort`: `sort_span` and `sort_heap` on 14 input shapes × 16 lengths up to 100,000; `sort_insertion` up to 4,097; `sort_span_budget` at budgets 0, 1, 255, 256 and 2^32−1; each result checked sorted and a permutation by an order-independent fingerprint. Search and lower bound on empty input, duplicates and both extremes. `i64`, `u8`, `u64` extremes. NaN input neither traps nor loses elements. `sort_insertion` keeps the relative order of `+0.0` and `-0.0`.
  - `varint`: sizes at every boundary, exact-fit and one-short destinations, wrapping offsets, truncated, zero-padded, and overflowing tenth-byte encodings, ZigZag extremes.
  - `wide` and `u128`: carry, borrow, wrap at 2^128, `(2^64−1)^2`, shifts across the half boundary, division.
  - `random`: xoshiro256** reference outputs for state {1,2,3,4} (11520, 0, 1509978240, 1215971899390074240); bounds 0, 1, 2^63+1, 2^64−1; inclusive range at the top of `u64`.
  - `slab`: stale handles, double free, forged slot index, generation retirement at 2^32−1.
  - `arena`: counts and alignments that would wrap, zero-size reservation at the end, the failure plan across a reset.
  - SPSC ring: 64 push/pop rounds with both counters started at 2^32−6, so the positions wrap.
- **No name hijack.** A user package exporting `equal` and `contains` beside `import("bytes")` resolves to the user's functions (`$WORK/hijack`, exit 51 as computed by hand).
- **Function-typed generic parameters and `try` work**, so a comparator sort and generic `Result` helpers are expressible today (section 5).

## 3. Findings

### F1. `rings.mpsc_push` and `rings.mpmc_push` accept a push into a full capacity-1 ring; the item is lost and the ring never delivers again

Severity: **high** (data loss in a configuration the package's own check admits). **CONFIRMED**; reproduces at head.

`mpsc_check` and `mpmc_check` require a power of two (`stdlib/rings.oak:247-253`, `344-350`); 1 passes. With one slot, the published sequence `pos + 1` equals the next position, so the admission test `seq - pos == 0` (`rings.oak:280-283`) succeeds for a full ring.

```oak
package main

import("rings")

// Exit code encodes: 100*first + 10*second + (pop is Some ? popped value : 0)
main: (): i32 {
  state: [1]rings.MpscCursor
  seqs: [1]rings.SeqCell
  data: [1]u32
  cursor: [*]rings.MpscCursor = span(&state)
  cells: [*]rings.SeqCell = span(&seqs)
  storage: [*]u32 = span(&data)
  rings.mpsc_init(cursor, cells)
  first: Bool = rings.mpsc_push[u32](cursor, cells, storage, u32(7))
  second: Bool = rings.mpsc_push[u32](cursor, cells, storage, u32(9))
  popped: u32 = rings.mpsc_pop[u32](cursor, cells, storage) ? | .Some(v) => v | .None => u32(0)
  third: Bool = rings.mpsc_push[u32](cursor, cells, storage, u32(5))
  again: u32 = rings.mpsc_pop[u32](cursor, cells, storage) ? | .Some(v) => v | .None => u32(0)
  code: u32 = (first ? u32(100) | u32(0)) + (second ? u32(10) | u32(0)) + popped + (third ? u32(20) | u32(0)) + again
  i32_bits_u32(code)
}
```

`$OAK run main.oak` exits **130**; a correct ring gives 132 (first accepted, second refused, pop 7, third accepted, pop 5). Here the second and third pushes report success and both pops return `None`. `oak test $WORK/probes/rings` shows the same for `mpmc_push` (`TestMpmcCapacityOne`, `invariant:12`). Capacity 2 behaves (`TestMpscCapacityTwo` passes).

The ticket producers (`mpsc_publish`, `mpmc_publish`, `mpmc_take`) use the same sequence scheme and assert only `capacity > 0`; I did not run them at capacity 1 (SUSPECTED to share the defect).

Why it matters: the Lean ring model (`spec/lean/Oak/Rings.lean`, built by `rings.yml`) proves `claims_distinct` and `mpsc_payload_race_free` on a hand-written model; the only capacity hypothesis in the file is `0 < cap`. The proofs neither cover nor contradict the admission test, so the model passed while the code is wrong. No Go test uses an MPSC or MPMC ring of one slot.

### F2. Slicing a view or span whose element is a record from another package emits C that does not compile

Severity: **high**. **CONFIRMED**; reproduces at head. Compiler defect (C backend); reported here because it blocks the storage-passing convention of `hash_table`, `slab`, `rings`, `array_list`.

```oak
package main

import("slab")

main: (): i32 {
  slots: [4]slab.SlabSlot
  whole: []slab.SlabSlot = view(&slots)
  part: []slab.SlabSlot = whole[u32(0):u32(2)]
  i32_bits_u32(len(part))
}
```

```
program.c:1246:15: error: unknown type name 'oak_view_oak_slab__SlabSlot'; did you mean 'oak_view_oak_slab_SlabSlot'?
```

The slice helper mangles the element type with two underscores, the typedef with one. Same failure for `hash_table.HashSetSlot`, `array_list.Cursor`, and a record from a user package (`oak_view_oak_example_dcom_shijack_sutil__Slot`, `$WORK/hijack`). The flat surface does not hit it because its types are unqualified, which is probably why no test caught it.

### F3. Importing any library package puts the whole bootstrap prelude in scope unqualified and reserves its 77 names

Severity: **high** (freeze blocker). **CONFIRMED**; reproduces at head. The roadmap PR knows the prelude must be cut; the facts below are the part that cannot be changed after the freeze.

- `import("bytes")` alone makes `ring_push`, `RingCursor`, `CollectionError`, `option_or` and the rest usable unqualified (`$WORK/p1/main.oak` compiles and runs).
- A user declaration with any of those names is rejected, including the private `id_pool_storage_bytes`, because the check covers every declaration of the spliced source (`compiler/stdlib.go:83-95`):

```oak
package main

import("bytes")

ring_push: (x: u32): u32 = x + u32(1)

main: (): i32 {
  i32_bits_u32(ring_push(u32(1)))
}
```

```
import: declaration "ring_push" conflicts with a standard library export
```

The message has no diagnostic code, file or line.

- `stdlib/std.oak` declares 76 public names and one private one: `Option`, `Result`, `Overflow`, `option_or`, the sequential ring, binary codec errors, `CollectionError`, intrusive singly and doubly linked lists, queues, transfer and splice, a min-heap, a deque, an ID pool.
- `docs/spec/75-standard-library.md:129-137` says the v1 core contains exactly `Optional`, `Result`, `Ordering`, `Overflow`.
- A program with no library import cannot name `Option` or `Result` at all (`ADT type Option not found`, `$WORK/p1/main2.oak`).

After 1.0, adding one name to the prelude breaks any program that declares it, and removing one breaks any program that uses it.

### F4. A writable span cannot be passed where a read-only view is expected, so read operations of the library cannot be called on storage held as a span

Severity: **high** (freeze risk for every signature). **CONFIRMED**; reproduces at head. The brief lists the missing coercion as an authoring gotcha; the consequence for the library API is the finding.

All five spellings are rejected (`$WORK/spanview`):

```oak
scan: (s: [*]u8): Bool = bytes.find(s, u8(0)) ? | .Some(i) => true | .None => false
// error[OAK-T1101]: argument 1: expected []u8, got [*]u8
// bytes.find(view(s), ...)   -> view argument must be &owner of an owned array
// v: []u8 = s                -> expected type []u8, got [*]u8
// v: []u8 = s[u32(0):len(s)] -> expected type []u8, got [*]u8
// v: []u8 = view(&s)         -> view requires an owned array [N]T or a Buffer[T]
```

The library passes all mutable storage as spans and takes views in every reader: `bytes.equal/find/compare`, `sort.sort_is_sorted/sort_search/sort_lower_bound`, `hash_table.hash_table_find/hash_set_contains/hash_table_count`, `array_list.get`, `bitset.contains/count_ones`, `buffer.peek_into`, `endian.read_*`, `varint.varint_decode`, `min_heap_peek`, `deque_get`. A helper that receives `items: [*]u32` cannot call `sort.sort_lower_bound` on it. Either the language admits a read-only reborrow of a span, or the readers need span-taking forms; the choice changes the frozen signatures.

### F5. The `rings` example in the README does not compile; a span of a global cannot be live across any call that performs an atomic operation

Severity: **high** for the package (the documented use is rejected). **CONFIRMED**; reproduces at head. The rule lives in the borrow checker (another reviewer); the README is mine.

`stdlib/README.md:84-103` (globals `state`, `data`; `produce` binds spans and calls `rings.spsc_push`) fails with two `OAK-B0102` errors. Minimal form without the library:

```oak
package main

Cell: type = struct { v: Atomic[u32] }

cells: [1]Cell
data: [4]u32

bump: (c: [*]Cell, d: [*]u32): () {
  x: u32 = atomic_load_relaxed(c[0].v)
  d[0] = x
  atomic_store_release(c[0].v, x + u32(1))
}

main: (): i32 {
  c: [*]Cell = span(&cells)
  d: [*]u32 = span(&data)
  bump(c, d)
  0
}
```

```
error[OAK-B0102]: inline:bump:1:9:31: owner "cells" cannot be used while writable access is active
error[OAK-B0102]: inline:bump:1:9:31: owner "data" cannot be used while writable access is active
```

The same program without `Atomic` compiles (`$WORK/glob/k.oak`), and rings over stack-local storage compile. The location `inline:bump:1:9:31` names a compiler-internal context, not a source position. The threaded ring tests keep the storage in C statics and run the loops on pthreads from a C harness (`compiler/e2e_rings_test.go:289-566`), so no test exercises rings over Oak globals. Oak has no thread API, so today a concurrent ring is reachable only through C.

### F6. Native proof of library laws: what exists, what the prover decides, and one defect

Severity: **high** against the maintainer's direction (verification is the point of v1). **CONFIRMED**; reproduces at head.

What exists today:

- No `theorem` or law clause appears in any `stdlib/*.oak` file.
- Nine native theorems about the library live in `spec/oak/stdlib_varint`, `stdlib_sort`, `stdlib_encoding`, run by `spec_laws_test.go`. All are decided by enumeration over small domains: `u16` round trip, `i16` ZigZag, sorting **pairs** of `u8`, hex and base64 on one or two bytes. `oak prove` takes 1.2–2.2 s per package.
- Every universal library law (pattern-defeating quicksort returns a sorted permutation; varint round trip and canonical form; `random_below < bound`; codec round trips; byte-copy frames) is a Lean theorem over the extraction in `spec/lean/Oak/Stdlib/*Laws.lean`.

What the native prover decided when I stated laws over the real library code (`$WORK/prove1`, `prove2`, `prove3`; about 2 s each):

```
decided   zigzag_round_trip: at the bit level (191 BDD nodes; the Oak solver); the Go decider agrees
decided   range_fits_exact: at the bit level (59253 BDD nodes; the Oak solver); the Go decider agrees
decided   storage_bytes_covers: at the bit level (1607 BDD nodes; the Oak solver); the Go decider agrees
decided   deque_offset_in_range: at the bit level (161254 BDD nodes; the Oak solver); the Go decider agrees
decided   array_list_push_pop: all 256 cases
open      align_up_ge: the bit-level decision exceeded its node budget
open      pack_halves: ... the body contains a call to wide__high: parameter value is not a fixed-width scalar, record, or sum type
open      varint_size_range: ... (bit-level: the body has a data-dependent loop)
open      endian_le32_round_trip: ... whose body contains a local of type Result[u32, endian__Error]
open      filter_mix_is_not_identity: the bit-level decision exceeded its node budget
```

- `zigzag_round_trip` is over all of `i64`; `VERIFICATION.md` lists ZigZag as "not stated" in Lean and the native law file states only the `i16` instance. `range_fits_exact` is over three `u32` (the native counterpart of Lean's `range_fits_success_iff`).
- The bit-level decider refuses: any body with a `Result` or `Option` local (nearly every library function), any data-dependent loop, `u128`, and it exhausts its node budget on `%` by a variable and on 64-bit multiplication, including the reflexive statement `filter_mix(x) == filter_mix(x)`.
- Enumeration handles real library code (spans, `Result`, loops) but stops at 65,536 cases, so a `u32` round trip of straight-line `endian` code is open.

Defect: `oak prove <file.oak>` rejects qualified library imports, while `oak prove <dir>` accepts the same file.

```
$ oak prove laws.oak        # laws.oak begins: package main / import("bytes")
oak prove: import: unsupported module "bytes"        (exit 2)
```

The single-file path uses the legacy loader (`compiler/stdlib.go:35`).

Section 3a gives the per-package status and what a native replacement needs.

### F7. `sort` orders only types with a built-in `<`; a record sort fails with errors located inside the library, and there is no comparator or key form

Severity: **medium** (blocks a common 1.0 use; additive fix, but the names should be settled first). **CONFIRMED**; reproduces at head.

```oak
package main

import("sort")

P: type = struct { key: u32, tag: u32 }

main: (): i32 {
  ps: [3]P
  sort.sort_span[P](span(&ps))
  0
}
```

```
error[OAK-T1103]: <stdlib>/sort.oak:29:34: [type error] operator < requires numeric types, got P and P
```

The generic functions declare no constraint, so the error points at the library source, not the call. The language can express the missing API: a ten-line `insertion[T](items: [*]T, less: (T, T) -> Bool)` over a record builds and sorts correctly (`$WORK/basics/comparator.oak`, exit 123), and `reduce` already takes function-typed parameters. The header comment's stability claim for `sort_insertion` is observable only through signed zeros today.

### F8. `oak vet` on a user program prints the library's own strict-profile warnings

Severity: **medium**. **CONFIRMED**; reproduces at head. The roadmap PR notes that `oak vet` shows them; the numbers are new.

- `package main; import("json"); main: (): i32 { 0 }` prints 101 `OAK-D0103` warnings, all in library files; `import("bytes")` prints 7.
- Over all 56 packages there are **334** distinct warned loop sites (the brief's 199 is a subset). Top files: `strings` 55, `iosim` 34, `json` 30, `float` 20, `url` 19, `path` 18, `encoding` 18, `tensor` 15, `time` 14, `literals` 12.
- In my scope: `literals` 12, `hash` 10, `filters` 6, `bytes` 5 (`equal`, `find`, `fill`, `move_within`, `compare`), `hash_table` 3, prelude 2 (`id_pool_allocate`), `varint` 2, `random` 2, `slab` 1, `bitset_algebra` 1, `sort` 1. Clean: `bitset`, `endian`, `buffer`, `array_list`, `arena`, `wide`, `causal_frontier`, `math`, `rings`.
- Generic bodies are checked only when instantiated, so these counts understate: calling `sort.sort_span[u32]` adds 19 warned loops in `sort.oak`; the prelude's list, heap and deque loops are uncounted.
- The simplest loop in the library fails the recognizer: `while i < len(dst) { dst[i] = value; i = i + u32(1) }` in `bytes.fill`.
- With `--profile strict` the library's warnings stay warnings and the exit status is 0 (`$WORK/strict`), as `83-modules.md` says the flag covers the root module only. A strict program therefore gets no bounded-loop guarantee for the library code it calls.

### F9. `oak doc` cannot show a standard-library package and never shows doc comments

Severity: **medium**. **CONFIRMED**; reproduces at head.

```
$ oak doc --package bytes
oak doc: modules failed:
error[OAK-M0102]: package example.com/docprobe: directory ... contains no .oak files
```

`internal/doccmd/doccmd.go` documents a module directory and prints names and types only. A library source copied into a module does not type-check on its own (`ADT type Result not found`), because library packages rely on the spliced prelude. There is no command that lists the public API of `bytes`. Of 1,166 public declarations in the registry, 507 (43%) have a comment on the line above; `endian`, `unicode` and `wide` have none, `array_list` one in ten. Step 3 of the v1 sequence in `75-standard-library.md` section 17 (publish the public-contract template in generated package documentation) has not started.

### F10. A failed library assertion is reported at the user's directory with the library's line number; bounds and division traps print nothing

Severity: **medium**. **CONFIRMED**; reproduces at head. Compiler lowering; affects every `check` assertion in the library.

```oak
package main

import("array_list")

main: (): i32 {
  data: [4]u32
  state: [2]array_list.Cursor
  r: Result[u32, array_list.Error] = array_list.push[u32](span(&state), span(&data), u32(1))
  0
}
```

```
oak: assertion failed at /…/agents/stdlib-core/traps:10        (exit 133)
```

Line 10 is the closing brace of the user's file; the assertion is `stdlib/array_list.oak:10`. An out-of-range span store and `filters.filter_index` with `cells: 0` (a public function that divides by `cells` without the validation its siblings perform, `stdlib/filters.oak:25-36`) both exit 133 with no output.

### F11. The value-threaded allocators hand out live storage when the caller reuses an old state value, and report failure through `ok: Bool` beside a zero payload

Severity: **medium** (design, freeze risk). **CONFIRMED**; reproduces at head.

```oak
package main

import("slab")

main: (): i32 {
  slots: [4]slab.SlabSlot
  s: slab.Slab = slab.slab_init(span(&slots))
  a: slab.SlabAlloc = slab.slab_alloc(s, span(&slots))
  b: slab.SlabAlloc = slab.slab_alloc(s, span(&slots))
  code: u32 = (a.ok ? u32(10) | u32(0)) + (b.ok ? u32(1) | u32(0)) + (a.handle.slot == b.handle.slot ? u32(100) | u32(0)) + (slab.slab_resolves(span(&slots), a.handle) ? u32(0) | u32(50))
  i32_bits_u32(code)
}
```

Exit **161**: both allocations succeed, both name slot 0, and the first handle silently stops resolving. `slab_alloc` never checks `slots[head].live` (`stdlib/slab.oak:84-104`). `arena` is a pure value, so two reservations from one `Arena` value alias by construction. `arena.Reservation { ok, offset, arena }` and `slab.SlabAlloc { ok, handle, slab }` return `offset: 0` and slot 0 on failure, both valid values; `75-standard-library.md:233-235` forbids turning a recoverable failure into a plausible zero.

### F12. No library type is opaque; every state record's fields are public API

Severity: **medium** (freeze risk). **CONFIRMED**.

`grep -c 'pub(opaque)' stdlib/*.oak stdlib/crypto/*.oak` totals 0 against 100 `pub … : type = struct` declarations, although `pub(opaque)` is a frozen language form. `array_list.Cursor.length`, `buffer.Cursor.start/end`, `buffer.Builder.failed`, `arena.Arena.used`, `slab.Slab.free_head`, `slab.SlabSlot.generation/live` are all writable by clients. My slab probe forged `slots[i].generation = 4294967294` from test code. `COLLECTION_PORTS.md` asks users to "treat fields as private by convention" for `FlagBits`. Freezing as is fixes the representation of every cursor and builder.

### F13. `Ordering` is missing from the prelude, and the `Option` to `Optional` rename has not started

Severity: **medium** (freeze blocker, known as a decision; the state is the finding). **CONFIRMED**.

- `grep '\bOrdering\b' stdlib/*.oak` is empty. `derive.compare` requires the user to declare `Ordering: type = Less | Equal | Greater` (`compiler/derive.go:163`). `bytes.compare` returns `i32` and `76-bytes.md` specifies that.
- `grep -c '\bOptional\b' stdlib/*.oak` totals 0; `stdlib/std.oak:2` declares `Option`.

Both change every signature that mentions absence or ordering.

### F14. `stdlib/VERIFICATION.md` is stale and wrong in places

Severity: **medium**. **CONFIRMED** (five claims checked against the tree, plus coverage).

| Claim | Result |
| --- | --- |
| `filters`, `hash_table`, `bitset_algebra` are tested by `e2e_oak_libraries_test.go` | True: five tests. They import `import(std)` only. |
| `sort`: Oak tests `PropertySortPermutes`, `PropertySortAdversarial`; Go oracle "seven shapes, fourteen lengths, both depth-budget fallbacks"; Lean `sort_u32_span_correct` | True: names exist, the Go test matches, no `sorry` in the five sort law files (not elaborated). |
| `varint`: `round_trip`, `canonical`, `overlong_tenth_byte_rejected` and eight others in `VarintLaws.lean` | True: all eleven names exist. |
| `bitset`: model over logical sizes 0, 1, 7, 8, 9, 63, 64, 65 | True: `compiler/e2e_stdlib_bits_endian_test.go:81`. |
| `arena` is tested by `e2e_buffers_test.go` and `e2e_ffi_inbound_test.go` | **False for the second**: `grep -ci arena compiler/e2e_ffi_inbound_test.go` is 0. The failure-plan API is tested in `host_capabilities_cli_test.go`, which the row omits. |

Also:

- The file says "One row per package", but `rings`, `slab`, `literals`, `wide`, `utf8`, `shape`, `protobuf`, `host`, `process`, `processnative`, `processsim`, `streamnative`, `streamsim`, `entropynative`, `entropysim`, `pagesnative`, `timehost`, `objsim`, `crypto/drbg` have none.
- The `url` and `path` rows list an extraction file and also say "not extracted"; both files exist.
- The `time` row says the package is not extracted, while `TimeCalendarExtracted.lean` and 39 `Time*Laws.lean` files exist.
- The footer says the snapshot is 2026-09-14.
- `83-modules.md` section 9 lists 17 library packages; the registry has 56 (67 at head).

### F15. Five packages have no test that imports them by path

Severity: **medium**. **CONFIRMED** by `git grep -l -E 'import\(\\?"<pkg>\\?"\)' -- '*_test.go' '*.oak' ':!stdlib/*'` (the pattern also matches escaped quotes inside Go strings).

`filters`, `hash_table`, `bitset_algebra`, `causal_frontier` and `unicode` have no by-path import in any test or Oak file outside `stdlib/`; they are tested only through `import(std)`. `sort` and `varint` are imported by path only by the two-theorem and four-theorem law packages under `spec/oak`, a benchmark, and `compiler/lean_stdlib_faithful_test.go` (which skips without a Lean toolchain); their e2e and property suites use the flat surface. The qualified view is the v1 surface; the flat one is the surface to be removed. All five load and my probes exercised four of them by path, so nothing is broken today; the coverage is what is missing. `stdlib/` contains no `*_test.oak` file; the Oak tests under `examples/testing` use the flat surface.

### F16. Fifty-two single-type accessor helpers, some returning a default on error

Severity: **low** (freeze risk by volume). **CONFIRMED**.

`grep` finds 52 public functions named `*_ok`, `*_value`, `*_written`, `*_failure`, `*_error_code` in ten packages. `varint.varint_value` returns `VarintValue { value: 0, next: 0 }` for an error (`stdlib/varint.oak:88`); `binary_result_value` returns 4294967295 (`stdlib/std.oak:59`). Generic helpers work: `is_ok[T, E]` and `or_else[T, E]` written in user code build and run (`$WORK/basics/generic_result.oak`). The prelude offers only `option_or`.

### F17. Smaller correctness and contract notes

Severity: **low**. **CONFIRMED** by reading and probing.

- `sort.sort_span_budget` stores the depth budget in eight bits of a packed stack word (`stdlib/sort.oak:324-341`); a budget of 256 or more is truncated and its bit 8 aliases the `balanced` flag. Results stay correct (budgets 256 and 2^32−1 pass the full sweep); only the documented meaning of the parameter is lost.
- `varint.varint_decode` reports `Truncated` for ten continuation bytes at the end of input (`TestVarintRejections` id 50); no further input can make that valid, so a streaming caller waits for a byte that turns the answer into `Overlong`.
- `hash_table` never reclaims tombstones (documented in `COLLECTION_PORTS.md`); a table under churn degrades to a linear scan per miss with no rebuild helper.
- `random.splitmix64_next(state)` returns the output but not the advanced state; the caller must know the increment constant.
- `bitset.count_ones` tests one bit per iteration.

### Outside my scope

- **Nested match in a local initializer emits invalid C** (C backend). **CONFIRMED**; reproduces at head. It is the natural way to inspect a library error.

  ```oak
  package main

  E: type = A | B
  R: type = Ok: u32 | Err: E

  pick: (r: R): i32 {
    code: i32 = r ? | .Ok(n) => 1 | .Err(e) => (e ? | .A => 2 | .B => 3)
    code
  }

  main: (): i32 = pick(.Err(.B))
  ```

  ```
  program.c:568:43: error: expected expression
    568 |       code     = ( /* match expression */ )    ;
  ```

  The same expression as a function's expression body compiles and returns 3.

- **A `for` loop gives the whole diagnostic `parse failed: ..`** (parser). **CONFIRMED**; reproduces at head. Source: `for i in 0..10 { total = total + i }` inside `main`. No code, file or line.
- **Uncoded library diagnostics**: `import: declaration "x" conflicts with a standard library export` and `sort_span belongs to the standard library package "sort"; add import("sort")` carry no code or location.
- **Head adds eleven `net/*` packages to the registry in one commit** (`b3da74ac`: `net/http`, `net/grpc`, `net/tcp`, `net/udp`, `net/quic`, `net/tls`, `net/stream`, `net/status`, `net/internal/nettest`, `net/http/httptest`, `net/grpc/grpctest`), none with a stability mark. Nothing else in my scope changed between the snapshot and head.

## 3a. Verification status of the core packages and what native laws need

| Package | Universal laws today | Proved by | Native `oak prove` today | What a native replacement needs |
| --- | --- | --- | --- | --- |
| `bytes` | exact range guard; `copy_into`/`copy_at` contents and frames; atomic rejections | Lean on the extraction (`BytesLaws.lean`) | `range_fits` exactness decided at the bit level (my probe); nothing for the loops | loops over spans in the decider, or enumeration over small fixed arrays |
| `bitset` | failure atomicity, `count_zero` | Lean (`BitsetLaws.lean`) | `storage_bytes` bounds decided (my probe); read-after-set open | `Result` locals at the bit level |
| `endian` | rejected writes preserve storage; sample values | Lean (`EndianLaws.lean`) | `u32` round trip open; the code is straight-line | `Result` locals and fixed arrays at the bit level; then every round trip is decidable |
| `buffer` | cursor arithmetic, atomic failures, sticky builder | Lean (`BufferLaws.lean`) | none stated | as `endian`, plus loops for copies |
| `array_list` | cursor validation, atomic failures, `clear` (`u8`) | Lean (`ArrayListLaws.lean`) | push/pop round trip decided for `u8` by enumeration (my probe) | as above |
| `sort` | sorted permutation for `u32` arrays below 2^31 | Lean (`PdqsortSorted.lean` and three more) | pairs of `u8` by enumeration | native induction with loop invariants; the largest item |
| `varint` | round trip, canonical form, size ≤ 10 | Lean (`VarintLaws.lean`) | `u16` round trip and `i16` ZigZag by enumeration; ZigZag over `i64` decided at the bit level (my probe) | loops; state the `i64` ZigZag law now |
| `random` | step equals reference; `below < bound`; range membership | Lean (`RandomLaws.lean`) | none | a decision procedure for 64-bit multiplication that does not expand a BDD |
| `hash` (CRC-32C, SHA-256) | append laws | Lean (`HashLaws.lean`, `Sha256Laws.lean`) | none | loops and arrays |
| `math` | none | differential tests against the extraction, bit-exact on 58 patterns | none | a native float theory |
| `causal_frontier` | lattice laws | Lean hand model plus a transliteration | none | quantification over arrays |
| `rings` | SPSC invariants, claim distinctness, race freedom | Lean hand model, not the code | none | a native state-machine or protocol theorem over the real push and pop for small capacities; F1 would have failed it |
| `slab` | handle and capacity models (`Oak.Handles`, `Oak.Slab`) | Lean hand model | none | as `rings` |
| `arena` | none | — | `align_up ≥ offset` open (node budget on `%`) | division at the bit level |
| `filters`, `hash_table`, `bitset_algebra`, `wide`, `literals`, prelude collections | none | tests only | `wide`: `u128` unsupported | `u128`; laws to be written |

Three increments, in order of cost:

1. **Now (S).** Accept qualified imports in `oak prove <file>`; put a `laws.oak` beside each v1 package with the scalar laws the bit-level decider already closes (ZigZag over `i64`, `range_fits`, `storage_bytes`, `deque_offset`), and run them in CI.
2. **Decider (L).** Support `Result`/`Option` locals, fixed-size arrays and spans over them, and `u128` at the bit level, and raise or parallelize enumeration past 65,536 cases. That closes the straight-line packages (`endian`, `bitset.set/contains`, `wide`, `arena`) and bounded instances of the rest.
3. **Induction (XL).** Loop invariants and structural induction natively, to replace the Lean proofs of `sort`, `varint`, `bytes` copies and the codecs. Until then those laws rest on Lean.

## 3b. Package inventory

Counts come from a script over `stdlib/source.go` and the sources (`$WORK/inventory.py`), because `oak doc` cannot document library packages (F9). "Pub" is public declarations (types/functions/values). "Doc" is the share with a comment on the line directly above. Tests are from `git grep` for the import and from `VERIFICATION.md`; I did not run them. Mark is the package's own row in `STABILITY.md`, or the feature row that covers it. Tier is my proposal: **S** in the v1 promise once the P0 items land, **X** importable but experimental, **T** target or realization package outside the portable promise, **O** out of the library.

| Package | Lines | Pub | Doc | Tests | Spec | Mark | Laws | Tier |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| prelude `std.oak` | 861 | 76 (15/61/0) | 31% | `e2e_stdlib_test.go`, `_collections_`, `_splice_`, `_heap_`, `_deque_id_` | 75 §5 | direction | none | S for the four core types; collections X |
| `bytes` | 111 | 10 (2/8/0) | 80% | `e2e_stdlib_bytes_package_test.go`, `lean_stdlib_bytes_copy_test.go` | 76 | stabilizing | Lean | S |
| `bitset` | 62 | 5 (1/4/0) | 80% | `e2e_stdlib_bitset_package_test.go`, `e2e_stdlib_bits_endian_test.go` | 77 | stabilizing | Lean | S |
| `endian` | 140 | 13 (1/12/0) | 0% | `e2e_stdlib_endian_package_test.go`, `e2e_stdlib_bits_endian_test.go` | 78 | stabilizing | Lean | S |
| `buffer` | 156 | 16 (3/13/0) | 56% | `e2e_stdlib_buffer_package_test.go`, `_buffer_test.go`, `_buffer_views_test.go` | 79 | stabilizing | Lean | S |
| `array_list` | 92 | 10 (2/8/0) | 10% | `e2e_stdlib_array_list_package_test.go`, `e2e_stdlib_collections_test.go` | 81 | stabilizing | Lean | S |
| `sort` | 409 | 9 (0/9/0) | 100% | `e2e_stdlib_sort_pdq_test.go`, `e2e_stdlib_sort_varint_random_test.go`, `examples/testing/sort_varint_random_test.oak` (all flat) | README | none | Lean, 2 native | S |
| `varint` | 91 | 15 (3/12/0) | 26% | same Go file; same Oak file (flat) | README | none | Lean, 4 native | S |
| `random` | 93 | 9 (1/8/0) | 88% | same Go file; `e2e_stdlib_uuid_test.go` | README | none | Lean | S |
| `math` | 1199 | 40 (0/40/0) | 50% | `e2e_math_test.go` | 20 §11.3.6 | covered by the float row (stabilizing) | none | S |
| `wide` | 12 | 3 (0/3/0) | 0% | `e2e_u128_test.go` | 20 §11 | none | none | S |
| `hash` | 594 | 12 (2/10/0) | 75% | `e2e_hash_test.go`, `e2e_stdlib_crc_sha_hw_test.go`, `e2e_native_blake3_package_test.go` | README | none | Lean | S for CRC-32C and SHA-256 (crypto reviewer decides BLAKE3) |
| `hash_table` | 122 | 11 (2/9/0) | 9% | `e2e_oak_libraries_test.go` (flat only) | `COLLECTION_PORTS.md` | none | none | X |
| `filters` | 143 | 11 (2/9/0) | 27% | same (flat only) | `COLLECTION_PORTS.md` | none | none | X |
| `bitset_algebra` | 71 | 9 (3/6/0) | 11% | same (flat only) | `COLLECTION_PORTS.md` | none | none | X; move `bitset_combine`/`bitset_find_next` into `bitset` |
| `rings` | 622 | 35 (8/27/0) | 74% | `e2e_rings_test.go`, `_batch_regression_`, `_targets_`, `semir/ring_litmus_test.go` | 65 §1 | none | Lean hand model | X |
| `slab` | 115 | 12 (5/7/0) | 58% | `e2e_slab_test.go` | 60 §7–8 | none | Lean hand model | X |
| `arena` | 77 | 10 (2/7/1) | 60% | `e2e_buffers_test.go`, `host_capabilities_cli_test.go` | 60 §6, 92 §2.8 | none | none | X |
| `literals` | 467 | 9 (1/8/0) | 100% | `e2e_literals_test.go` | 113 | none | none | X (the compiler reads its source, `compiler/literals.go:219`) |
| `causal_frontier` | 54 | 5 (1/4/0) | 20% | `e2e_causal_frontier_test.go` (flat) | 105 | none | Lean hand model | O (belongs to the database project) or X |
| `strings` | 1286 | 113 (8/105/0) | 20% | `e2e_stdlib_text_test.go`, `_text_encoding_`, `_utf8_diff_` | 70 | language strings frozen; package unmarked | hand models | text reviewer |
| `utf8` | 277 | 2 (0/2/0) | 100% | `e2e_stdlib_utf8_test.go` | 70 | none | — | text reviewer |
| `unicode` | 72 | 14 (1/8/5) | 0% | `e2e_stdlib_text_test.go` (flat only) | README | none | none | text reviewer |
| `encoding` | 548 | 28 (1/27/0) | 35% | `e2e_stdlib_encoding_test.go`, `_diff_` | README | none | Lean, 3 native | text reviewer |
| `float` | 762 | 22 (1/20/1) | 36% | `e2e_stdlib_float_test.go` | README | none | none | text reviewer |
| `json` | 948 | 63 (12/51/0) | 34% | `e2e_json_codec_test.go`, `_decode_`, `e2e_derived_json_test.go` | 71 | derived codecs stabilizing | none | text reviewer |
| `url` | 466 | 25 (4/21/0) | 48% | `e2e_stdlib_url_test.go` | README | none | none | text reviewer |
| `uuid` | 209 | 18 (1/15/2) | 61% | `e2e_stdlib_uuid_test.go` | README | none | Lean | text reviewer |
| `path` | 467 | 23 (3/20/0) | 56% | `e2e_stdlib_path_test.go` | README | none | none | text reviewer |
| `grapheme` | 190 | 30 (1/10/19) | 46% | `e2e_stdlib_grapheme_test.go`, `_laws_` | README | none | Lean hand model | text reviewer |
| `normalize` | 449 | 40 (1/22/17) | 55% | `e2e_stdlib_normalize_test.go`, `_laws_` | README | none | Lean hand model | text reviewer |
| `protobuf` | 109 | 9 (3/6/0) | 22% | `lib/rpc/native/cmd/oak-rpc-gen/main_test.go`, `examples/protobuf` | none found | none | none | X |
| `reduce` | 242 | 10 (0/10/0) | 100% | `e2e_reduce_laws_test.go` and three more | 55 §4 | stabilizing; `reduce.reduce` direction | Lean hand model | X |
| `tensor` | 284 | 30 (4/26/0) | 96% | `e2e_stdlib_tensor_test.go` | 56 | stabilizing | Lean | X |
| `shape` | 84 | 9 (1/8/0) | 77% | `e2e_shape_test.go` | 56 §8b | none | none | X |
| `mx` | 135 | 9 (1/7/1) | 88% | `e2e_mx_test.go` | 20 §11.3.1a | none | none | X or O |
| `time` | 1247 | 108 (15/89/4) | 37% | `e2e_stdlib_time_test.go`, `_time_iso_`, `e2e_time_interval_test.go` | 114 | none | Lean | hosted reviewer |
| `timesim` | 386 | 23 (1/14/8) | 65% | `e2e_stdlib_timesim_test.go` | 110 | none | none | X |
| `timenative` | 44 | 2 | 100% | `e2e_stdlib_timesim_test.go`, `clock_targets_cli_test.go` | 92 §2.11 | none | none | T |
| `timehost` | 43 | 2 | 100% | `e2e_mcu_test.go` | 90 §2a | none | none | T |
| `host` | 59 | 4 (0/4/0) | 75% | `e2e_host_test.go`, `e2e_host_transitive_test.go` | 90 §2a | none | none | hosted reviewer (needed for output) |
| `process` | 192 | 14 (1/13/0) | 64% | `host_capabilities_cli_test.go` | host-capabilities note | none | none | hosted reviewer |
| `processnative` | 99 | 3 | 100% | same | same | none | none | T |
| `processsim` | 132 | 2 | 100% | same | same | none | none | X |
| `streamnative` | 67 | 6 | 66% | same | same | none | none | T |
| `streamsim` | 123 | 9 (1/4/4) | 44% | same | same | none | none | X |
| `entropynative` | 62 | 3 | 100% | same | same | none | none | T |
| `entropysim` | 59 | 3 (0/2/1) | 66% | same | same | none | none | X |
| `pagesnative` | 41 | 2 | 100% | same | same | none | none | T |
| `iosim` | 1002 | 59 (6/53/0) | 27% | `e2e_io_port_test.go`, `e2e_iosim_read_flip_test.go`, `testrunner/io_sim_test.go` | 120 | stabilizing | Lean hand model | X |
| `ionative` | 316 | 46 (6/40/0) | 10% | `e2e_io_port_test.go` (through `replace`) | 120 | stabilizing | — | T |
| `objsim` | 324 | 23 (3/20/0) | 43% | `e2e_objstore_test.go` | 121 | none | none | X |
| `objc` | 32 | 2 | 100% | `e2e_ffi_objc_test.go` | 92 §2.12 | none | none | T |
| `crypto/subtle` | 17 | 1 | 100% | `e2e_crypto_test.go` | `CRYPTO.md` | experimental in prose | none | X |
| `crypto/hmac` | 64 | 3 | 66% | `e2e_crypto_test.go` | `CRYPTO.md` | experimental in prose | none | X |
| `crypto/hkdf` | 50 | 3 | 66% | `e2e_crypto_test.go` | `CRYPTO.md` | experimental in prose | none | X |
| `crypto/drbg` | 175 | 6 (1/5/0) | 66% | `host_capabilities_cli_test.go` | host-capabilities note | none | none | X |
| `testing` (three files) | 692 | 77 (8/69/0) | 40% | `testrunner/`, `examples/testing/sim_*_test.oak` | 110 | stabilizing | none | testing reviewer |

Totals: 56 registered packages plus the prelude and `testing`; 1,166 public declarations; 43% with a comment above. Five packages have their own row in `STABILITY.md`; five more are covered by a feature row.

## 4. Freeze risks

Each is a surface that would be painful to keep; the decision and my recommendation follow.

1. **The prelude's contents and the flat surface (F3).** Decide what a program sees without asking. Recommendation: the prelude is `Optional`, `Result`, `Ordering`, `Overflow` and four to six generic helpers, available with no import; the ring, lists, heap, deque and ID pool become packages; `import(std)` is removed before 1.0. Keeping the flat surface freezes two names for every function and the five regex tables in `stdlib/source.go:390-404` that derive them.

2. **Name stutter.** Two regimes coexist. Short names: `bytes.equal`, `bitset.set`, `endian.read_u16_le`, `buffer.append`, `array_list.push`, `rings.spsc_push`, `wide.pack`, `math.exp`. Prefixed names, counted by script: `sort.sort_*` 9 of 9, `varint.varint_*` 10 of 12, `random.random_*` 7 of 8, `slab.slab_*` 7 of 7, `arena.arena_*` 7 of 7, `hash_table.hash_table_*` 9 of 9, `causal_frontier.causal_frontier_*` 4 of 4, `uuid.uuid_*` 15 of 15, `path.path_*` 20 of 20, `url.url_*` 21 of 21, `float.float_*` 20 of 20, `json.json_*` 49 of 51, `normalize.normalize_*` 22 of 22, `grapheme.grapheme_*` 10 of 10, `host.host_*` 4 of 4; types too (`slab.SlabSlot`, `varint.VarintError`, `hash_table.HashTableError`). Recommendation: no package name inside a member name (`sort.in_place`, `sort.search`, `varint.encode`, `random.next`, `slab.alloc`, `slab.Slot`, `arena.reserve`); if a flat surface survives, derive it by the single rule `<package>_<member>`.

3. **Absence and failure conventions.** Five styles are in use:
   - `Option[T]` (to become `Optional[T]`; not started, F13).
   - `Result[T, E]` with three naming schemes for `E`: `pkg.Error` (`bitset`, `endian`, `buffer`, `array_list`), operation-specific (`bytes.CopyError`, `bytes.RangeError`), prefixed (`VarintError`, `FilterError`, `HashTableError`, `CausalFrontierError`, `CollectionError`, `IdPoolError`).
   - `Bool`: `rings.spsc_push`, `hash_table_remove`, `hash.sha256_final`, `host.host_write_all`.
   - a record with `ok: Bool` (`arena.Reservation`, `slab.SlabAlloc`, `slab.SlabFree`; F11).
   - a sentinel: `literals.find_from` returns `len(bytes)`, `literals.which_at` returns `total`, `RingPush` is its own two-variant type.

   Success payloads differ too: `array_list.push` returns the index, `min_heap_push` the new length, `deque_push_back` the count, `hash_table_put` whether it inserted, `bitset.set` the previous bit.

   Recommendation: `Optional` for absence, `Result[T, pkg.Error]` for every recoverable failure including "full", one `Error` type per package unless an operation's failure set is strictly smaller, no `Bool`, `ok` record or sentinel; generic `is_ok`, `is_some`, `unwrap_or` in the prelude replace the 52 helpers of F16.

4. **Read-only access to storage held as a span (F4).** Decide with the language reviewers whether a span reborrows as a view. Recommendation: admit the reborrow; otherwise every reader needs a second form.

5. **State passing.** Three conventions:
   - a cursor in a one-element span checked at run time (`assert(len(cursor) == u32(1))` in `array_list`, `buffer`, the prelude collections, `rings`, `random`);
   - a value threaded through return records (`arena`, `slab`, `buffer.Builder`, `strings.TextBuilder`);
   - no state, with the logical size passed on every call (`bitset` `bits`, `id_pool` `limit`, `filters` `config`, `literals` with four table parameters per call).

   Nothing ties a cursor to its storage. Recommendation: pick one mutable-state convention before the freeze; if it stays the one-element span, make the length a type fact so the assertion and its trap disappear; give the value-threaded allocators a liveness check (F11) or move their state into storage.

6. **Parameter order and size names.** Mostly state, then destination, then source (`copy_into(dst, src)`, `append(cursor, storage, src)`, `write_u16_le(dst, offset, value)`), but `peek_into(cursor, storage, dst)`, `read_into(cursor, storage, dst)`, `random_fill(state, dst)` and `sha256_final(state, out)` put the destination last; capacity is a parameter of `buffer.consume`, `buffer.live_len`, `array_list.clear` and absent from `buffer.reset`. The live size is `live_len` (`buffer`), a `length` field with no accessor (`array_list`, heap), `count` (ring, deque, `hash_table_count`, `spsc_count`), `count_ones` (`bitset`, flat name `bitset_count`), `slab_live`. Recommendation: order `(state, storage, dst, src, scalars)`; `len` for live elements, `capacity` for extent, `remaining` for the difference, `count_*` only for counting matches.

7. **Generic functions without declared constraints (F7).** `sort` needs `<`; `hash_table` needs fields `key: u64` and `state: u8`; the heap needs `priority: u64`; the lists need a field named `slist` or `dlist`. All are stated in comments and enforced by errors inside the library at instantiation. The language has constraint diagnostics (`OAK-T0101`–`T0104`). Recommendation: every public generic declares its constraint so the error is at the call.

8. **Public fields (F12).** Recommendation: `pub(opaque)` for every cursor, builder, arena, slab and flag record, with `len` and `capacity` accessors.

9. **Float helpers split between builtins and `math`.** `sqrt`, `floor`, `min`, `max`, `abs` are unqualified builtins for floats only; `math.sqrt` is `package math has no member sqrt`; integer `min(a, b)` is rejected with "min requires floating-point operands". Decide where numeric helpers live before the names are frozen. Recommendation: keep the float builtins, widen `min`/`max`/`abs` to integers (a compatible widening later, but decide now), add `clamp`, and re-export the builtins from `math` so the obvious spelling works.

10. **Package paths for realizations.** `processnative`, `streamnative`, `entropynative`, `pagesnative`, `timenative`, `timehost`, `ionative` and their `…sim` twins are top-level names; head introduces `net/http/httptest` and `net/internal/nettest`. Recommendation: `<port>/native`, `<port>/sim` before the freeze, and decide whether `internal/` is enforced.

## 5. Gaps against a 1.0 user's expectations

Each row was checked with a program under `$WORK/basics` unless noted.

| Expectation | State | Evidence | Can it follow 1.0 compatibly? |
| --- | --- | --- | --- |
| Growable vector, map, set | **absent** | no `grow`/`realloc` in any library source; `Memory.Allocate` appears only in `pagesnative`; `array_list` and `hash_table` are fixed capacity; `hash_table` keys are `u64` only and no function hashes a byte string to `u64` | Yes, as new packages, provided the allocation capability contract of `75` section 17 step 6 exists and the bounded names leave room |
| Generic sort and binary search | **partial** | numeric element types only; no comparator, no key, no `upper_bound` (F7) | Yes, additively; rename first |
| `min`/`max`/`clamp`/`abs` | **partial** | float builtins only; integers rejected; `clamp` undefined | Yes (widening), decision needed now |
| Integer parsing and formatting | **present** | `strings.text_parse_u64/i64(src, radix)` reject overflow; `append_u64`, `append_i64`, `append_u64_radix` | — |
| Checked arithmetic | **present** | builtins `u64_checked_add`, `u64_saturating_add`, `i32_checked_mul`, `i32_checked_sub` build and behave; per `20-types.md` §11.1 the `checked` forms need `Result` and `Overflow` in scope, which today means importing a library package (F3) | — |
| Iteration helpers | **absent** | no `for`; only `reduce.fold/tree/left/chain`; no `any`, `all`, `find_if`, `map_into` | Yes |
| String builder | **present, twice** | `strings.TextBuilder { length, status: u32 }` and `buffer.Builder { length, failed: Bool }` with different failure representations | Unify before freeze |
| Formatted printing | **partial** | `host.host_write_all(host.host_stdout(), …)` plus a builder; printing `answer=42` takes eight lines; no `print`; `derive.format` exists with a fixed signature | Yes |
| Error propagation | **present** | `try` works on `Result` | — |
| API documentation | **absent** for the library | F9 | Tooling; gate the cut on it |

## 6. Debt and maintainability

- **Regex flattening.** `stdlib/source.go:390-546` derives the flat surface with five hand-kept identifier tables and `strings.Replace` calls. A new public function in `buffer` or `array_list` named like an existing word is silently renamed or missed.
- **Identifier rewriting by name.** `compiler/stdlib.go:164-186` renames flat library names across the whole program, skipping any name that is bound locally anywhere (`boundNames`). It is correct in my probes and fragile by construction.
- **Tests live in Go strings.** No `*_test.oak` under `stdlib/`; edge cases are generated by Go into single `main` programs that exit 42. The 37 probes in `$WORK/probes` are ordinary `oak test` files and could seed per-package suites.
- **Duplication.** `id_pool_*` reimplements `bitset` bit addressing (`id_pool_storage_bytes` equals `bitset.storage_bytes`); the four `*_splice_*` and four `*_transfer_*` functions in `std.oak:348-556` differ in two lines each; `mpsc_push` and `mpmc_push`, and `mpsc_publish` and `mpmc_publish`, have identical bodies.
- **Documents that drift.** `VERIFICATION.md` (F14), `83-modules.md` section 9, and `STABILITY.md` (five package rows for 56 packages) are hand-kept against a registry that grew by eleven packages in one commit.
- **Hand models beside code.** `rings`, `slab`, `causal_frontier`, `grapheme`, `normalize` are related to their proofs by naming or transliteration; F1 is what that permits.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| SC-01 | Reduce the prelude to the core types and move its collections into packages | F3 | A program importing `bytes` may declare `ring_push`; `std.oak` declares only `Optional`, `Result`, `Ordering`, `Overflow` and generic helpers; a collision reports a coded, located diagnostic | M | P0 | SC-02 |
| SC-02 | Rename `Option` to `Optional` and add `Ordering` | F13 | `grep -c '\bOption\b' stdlib` is 0; `derive.compare` uses the prelude's `Ordering`; `bytes.compare` returns it and `76-bytes.md` says so | M | P0 | — |
| SC-03 | One naming convention; rename the prefixed packages | Freeze risk 2 | A test fails if a public member of a package starts with the package name; flat names, if kept, come from one rule and the regex tables are deleted | M | P0 | decision Q1, Q3 |
| SC-04 | Read-only access through a span | F4 | `scan: (s: [*]u8): Bool = bytes.find(s, …)` (or the chosen spelling) compiles; a borrow test covers it | M | P0 | language decision |
| SC-05 | One failure convention | Freeze risk 3, F11, F16 | No public library function returns `Bool`, an `ok` record or a sentinel for a recoverable failure (list in risk 3); the 52 accessor helpers are replaced by generic ones | M | P0 | SC-02 |
| SC-06 | Stability in the registry and an experimental mechanism | Q2 of the assignment | `stdlib.Packages` records a tier per package; importing an experimental package without the module's opt-in is a coded error; a test fails when a registered package has no `STABILITY.md` row | M | P0 | decision Q4 |
| SC-07 | Fix or forbid one-slot MPSC and MPMC rings | F1 | The program in F1 exits 132, or `mpsc_check` rejects capacity 1 and the spec says "at least two"; `TestE2ERings` gains capacity 1 and 2 cases for all push, publish and take forms | S | P0 | — |
| SC-08 | Emit one name for slice helpers of imported record types | F2 | The four-line program in F2 builds and exits 2; an e2e test slices a view and a span of one record type from each library package | S | P0 | — |
| SC-09 | Opaque state records with accessors | F12 | Every cursor, builder, arena, slab and flag type is `pub(opaque)`; `len` and `capacity` exist; assigning `cursor[0].length` from user code is rejected | M | P0 | SC-03 |
| SC-10 | Declared constraints on public generics | F7, risk 7 | `sort.…[P]` on a record without an ordering reports one error at the user's call line | M | P0 | type-system reviewer |
| SC-11 | `oak doc` for library packages, with comments | F9 | `oak doc bytes` prints every public declaration with its comment; CI fails if a public declaration of an S-tier package has none | M | P0 | SC-06 |
| SC-12 | Native law files for the v1 packages; `oak prove <file>` accepts qualified imports | F6 | `oak prove` on `laws.oak` for `bytes`, `bitset`, `varint` decides at least `range_fits_exact`, `storage_bytes_covers`, `zigzag_round_trip` over `i64`; CI runs them; the file form no longer prints "unsupported module" | S | P0 | — |
| SC-13 | Bit-level decider: `Result`/`Option` locals, fixed arrays, `u128`, larger enumeration | F6 | `endian_le32_round_trip (v: u32)`, `pack_halves (a: u64, b: u64)` and `bitset_read_after_set` from `$WORK/prove1`/`prove3` are decided in under 10 s | L | P0 if v1 gates on native laws (Q5), else P1 | prover reviewer |
| SC-14 | Native induction over loops | F6 | A native theorem states that `sort` in place returns a sorted permutation for every `u32` span and is decided without Lean | XL | P1 | SC-13 |
| SC-15 | Comparator sort, `upper_bound`, integer `min`/`max`/`abs`, `clamp` | Section 5 | `sort.by[P](items, less)` sorts the records of `$WORK/basics/comparator.oak`; `min(a, b)` accepts `i32` | S | P1 | SC-03, SC-10 |
| SC-16 | Generate `VERIFICATION.md` and the package list of `83` §9 from the registry | F14 | A test fails when a registered package lacks a row or a row names a missing file | S | P1 | SC-06 |
| SC-17 | Per-package `*_test.oak` suites importing by path | F15 | `oak test stdlib/…` runs suites for every S-tier package; `filters`, `hash_table`, `bitset_algebra`, `causal_frontier`, `unicode` each have one test importing by path | M | P1 | — |
| SC-18 | `oak vet` hides library warnings by default; S-tier packages pass strict | F8 | `oak vet` on an empty `main` importing `json` prints nothing; `oak vet --profile strict` over the S-tier packages reports no `OAK-D0103`, preferably by teaching the recognizer `i < len(x)` and `i < n && cond` | M | P1 | discipline reviewer |
| SC-19 | Attribute library assertions to the library file; give traps a message | F10 | The program in F10 prints `array_list.oak:10`; a bounds trap prints a located message | S | P1 | — |
| SC-20 | Liveness check in `slab_alloc`; README ring example that compiles | F5, F11 | The program in F11 traps or returns an error; every `oak` block in `stdlib/README.md` is compiled by a test | S | P1 | borrow decision for F5 |
| SC-21 | Growable collections, iteration helpers, print helpers, a byte-string hash | Section 5 | New packages with the same convention as SC-03 to SC-05 | L | P2 | allocation contract |

## 8. Open questions for the maintainer

1. **Is `import(std)` part of 1.0?** Recommended: no. Remove it before the release candidate; it doubles the surface and needs the regex flattener.
2. **What is in scope with no import?** Recommended: the four core types and the generic helpers, always available, so `Result` does not depend on importing an unrelated package.
3. **Short names everywhere?** Recommended: yes, the convention of the five cut packages, applied before any further package is marked stabilizing.
4. **How is a package marked experimental?** Nothing exists: no path prefix, no module flag, no diagnostic; "experimental" for `crypto/*` is prose only. Recommended: an `x/` first segment for experimental packages (`import("x/rings")`), an `experimental x/rings` line in `oak.mod` to opt in, `oak mod compat` treating their changes as non-breaking, and graduation by adding the unprefixed path while `x/` stays as an alias for one minor version.
5. **Does 1.0 require natively checked laws for every package in the cut?** Recommended: require a native `laws.oak` per S-tier package (SC-12) and the decider work of SC-13; keep the Lean proofs of loop-carrying laws as evidence until SC-14, and do not hold 1.0 for a native proof of the quicksort.
6. **One convention for mutable state?** Recommended: decide between the one-element span and a real mutable parameter mode with the language reviewers before SC-03 renames anything.
7. **Are the concurrent rings in the promise?** Recommended: experimental until Oak has a thread API, the borrow rule of F5 is settled, and the ring laws are stated over the code.
8. **Where do realization packages live?** Recommended: `<port>/native` and `<port>/sim`, renamed before the freeze.
