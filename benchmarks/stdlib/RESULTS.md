# Standard library benchmark results

## Baseline, 2026-09-12

Measured Oak revision: `03caff729fa15e92d69b9867745e8015ec89e630`, the base
after pattern-defeating quicksort (#173), the table-driven codecs (#172), the
table-driven CRC-32C and in-place SHA-256 with proven accesses (commit
5def923), and the Lean extractor rounds. Same machine and toolchain as the
first baseline (Apple M4 Max, macOS 26.3.1, Apple clang 21.0.0 `-O2`, Go
1.27.1), scale 1.0, five samples per backend, medians; the machine was
running other test suites, so absolute numbers are a little slower than on
2026-09-11 and the Oak/Go ratio is the figure to read. Raw data:
[baseline-2026-09-12-m4max.json](baseline-2026-09-12-m4max.json). The
hashes are also measured against Rust and Go in
[`benchmarks/kernels/`](../kernels/RESULTS.md), which owns that comparison.

| Workload | Oak ns/item | Oak MB/s | Go ns/item | Go MB/s | Oak / Go time | C reference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| encoding/base64_decode | 1.74 | 575.5 | 1.46 | 682.8 | 1.19× | — |
| encoding/base64_encode | 1.90 | 525.8 | 1.73 | 578.3 | 1.10× | — |
| encoding/hex_decode | 2.03 | 492.6 | 1.66 | 601.1 | 1.22× | — |
| encoding/hex_encode | 2.49 | 401.0 | 2.69 | 371.5 | 0.93× | — |
| encoding/percent_encode | 8.01 | 124.9 | 7.80 | 128.3 | 1.03× | — |
| hash/crc32c | 2.08 | 480.3 | 0.10 | 9610.2 | 20.01× | — |
| hash/sha256 | 2.68 | 373.5 | 0.37 | 2730.6 | 7.31× | — |
| random/pcg | — | — | 3.66 | 2186.3 | — | — |
| random/xoshiro | 0.78 | 10191.6 | 2.57 | 3113.1 | 0.31× | — |
| sort/random | 52.12 | 76.7 | 51.35 | 77.9 | 1.02× | c_qsort 70.7 ns/item |
| sort/reversed | 2.17 | 1843.3 | 1.84 | 2174.9 | 1.18× | c_qsort 15.1 ns/item |
| sort/sorted | 1.89 | 2116.4 | 1.68 | 2379.2 | 1.12× | c_qsort 4.5 ns/item |
| strings/append_u64 | 36.23 | 313.8 | 30.56 | 372.1 | 1.19× | — |
| strings/parse_u64 | 18.36 | 619.4 | 25.85 | 439.9 | 0.71× | — |
| strings/utf8_scan | 5.90 | 169.5 | 3.29 | 304.3 | 1.80× | — |
| strings/utf8_validate | 3.94 | 254.0 | 2.82 | 355.2 | 1.40× | — |
| time/format_rfc3339 | 57.23 | 524.2 | 125.85 | 238.4 | 0.45× | — |
| time/parse_rfc3339 | 19.71 | 1521.9 | 33.56 | 893.9 | 0.59× | — |
| uuid/v7_format | 56.38 | 638.5 | 66.01 | 545.4 | 0.85× | — |
| varint/decode | 7.49 | 733.0 | 10.02 | 548.2 | 0.75× | c_loop 8.0 ns/item |
| varint/encode | 13.55 | 405.3 | 12.50 | 439.4 | 1.08× | c_loop 12.0 ns/item |

What moved since 2026-09-11: base64 decode 6.10× → 1.19×, base64 encode
2.52× → 1.10×, hex decode 4.74× → 1.22× (one table lookup per symbol, one
pass); sort on sorted and reversed input 21× → 1.1–1.2× and random 1.22× →
1.02× (pdqsort with the heapsort fallback); CRC-32C 40.6× → 20.0× and
SHA-256 8.9× → 7.3× (tables and in-place compression; the rest of the gap
is Go's hardware CRC32C and SHA-2 instructions, see the kernels harness).
Everything else is within noise of the first baseline.

## Round two, 2026-09-12: UTF-8

`utf8_validate`, `utf8_count`, and `utf8_decode` now classify a sequence
through a 256-entry lead table (width plus the class of the second byte's
accepted range, Unicode Table 3-7) and two 8-entry range tables instead of
a chain of comparisons followed by `unicode_is_scalar` and `utf8_width`
checks, and the validator consumes eight ASCII bytes per step when the next
word has no high bit set. The interior loads sit under `len(src) >= 4 &&
at < len(src) - 4` (and the eight-byte form), the wrap-free guard the
checker turns into an extent fact, so they compile to `( src ).base[ at + k ]`
without bounds checks; the last few bytes of an input go through a checked
tail that pads missing bytes with zero, which no range accepts.
Acceptance is unchanged and checked against Go's `unicode/utf8` on 1,440
inputs (every width mix at every alignment modulo eight, each with nine
kinds of damage) in `compiler/e2e_stdlib_utf8_diff_test.go`.

| Workload | before ns/byte | after ns/byte | Go ns/byte | Oak / Go before → after |
| --- | ---: | ---: | ---: | ---: |
| strings/utf8_validate | 3.94 | 3.43 | 3.08 | 1.40× → 1.11× |
| strings/utf8_scan | 5.90 | 5.39 | 3.31 | 1.80× → 1.63× |

The benchmark corpus is 60% ASCII by scalar and 37% by byte, so runs of
eight ASCII bytes are rare there (about 2% of positions); ASCII-dominant
text gains far more from the word step. The remaining scan gap is the
per-scalar `Result[TextScalar, TextError]` returned by value and matched by
the caller; a consumer that only needs boundaries can call `utf8_count` or
walk with the same tables through `grapheme_next`.

`varint` was measured with one-byte fast paths for encode and decode and
left unchanged: the gain was inside the noise (encode 1.08× → 1.14×,
decode 0.75× → 0.79× on a loaded machine), below the bar for touching a
loop the extraction proofs on `sam/stdlib-laws` are being written against.
`uuid/v7_format` and `time/format_rfc3339` were not touched; their
generated C shows no cheap win (the cost is the digit loops themselves).

## Normalization, 2026-09-12

The `normalize` package (`import("normalize")`) adds three workloads. Go's
standard library has no normalizer and the module takes no dependency, so
the Go column is a plain allocating transliteration of the UAX #15
definitions over the same Unicode 17.0.0 extract
(`goref/normalize.go`), not a tuned library: read the ratio as "against a
naive reference", not against `x/text`. The corpus is the harness's random
UTF-8 text (60 % ASCII, then two-, three-, and four-byte scalars, most of
them plain); the ASCII quick-check corpus is the decimal text. Output
buffers are sized by the package's own `_size` functions before timing.
M4 Max, clang 21 `-O2`, scale 1, five samples.

| Workload | Oak ns/byte | Oak MB/s | Go ns/byte | Go MB/s | Oak / Go time |
| --- | ---: | ---: | ---: | ---: | ---: |
| normalize/nfc | 29.62 | 33.8 | 74.41 | 13.4 | 0.40× |
| normalize/nfd | 21.32 | 46.9 | 37.20 | 26.9 | 0.57× |
| normalize/is_nfc_ascii | 0.34 | 2923.8 | 0.38 | 2657.6 | 0.91× |

Before the block table that lets a scalar in one of the 4202 property-free
blocks skip every lookup, NFC ran at 36.9 ns/byte and NFD at 24.6 (against
the same reference at scale 0.25). The remaining cost is the per-scalar
decode, the two binary searches for scalars in marked blocks, the run
buffer round trip, and the re-encode; a direct-indexed first-level table for
the Latin and combining-mark blocks would remove most of the searches.

## Hardware hashes, 2026-09-12

`stdlib/hash.arm64.oakasm` realizes `crc32c_step7` (seven `crc32cx` over
the 64-bit words `crc32c_update` folds 56 bytes at a time) and
`sha256_block_hw` (one compression through `sha256h`/`sha256h2`/`sha256su0`/
`sha256su1`) as asm units whose Oak bodies stay the portable definition.
Same machine and toolchain as the baseline above, `--only hash`, five
samples; raw data in
[hash-hw-2026-09-12-m4max.json](hash-hw-2026-09-12-m4max.json).

| Workload | Oak ns/byte before | Oak ns/byte after | Go ns/byte | Oak / Go before → after |
| --- | ---: | ---: | ---: | ---: |
| hash/crc32c | 2.08 | 0.10 | 0.10 | 20.0× → 0.97× |
| hash/sha256 | 2.68 | 0.43 | 0.34 | 7.31× → 1.26× |

CRC-32C is at parity: both sides are bound by the three-cycle latency of the
dependent `crc32cx` chain, and the Oak side's seven-word call amortizes the
call over 56 bytes. The remaining SHA-256 gap is structural rather than in
the rounds: one call per 64-byte block, an eight-word state copied into a
local and back around the call, and a `subslice` per block; Go compresses
many blocks per call. Walking several blocks inside the unit would need the
checker to admit a 16-byte vector load at a byte index (today an indexed
access must move by whole elements of the span's element type), so it waits
on that assembler extension. Off AArch64 and under
`-DOAK_PORTABLE_INTRINSICS` the portable rows of the baseline apply.

## crdt, 2026-11-29

Apple M4 Max (16 logical CPUs), Darwin 25.3.0, Apple clang
21.0.0 at `-O2`, Go 1.27.1, scale 1, 11 samples. **The machine was heavily
loaded during these runs** (load average near 300 from unrelated jobs), so
the medians the driver prints moved by a factor of two to five between
runs; the table gives the *minimum* over the samples of each side, which was
stable to within about 10%. Rerun on a quiet machine before quoting these
elsewhere:
`python3 benchmarks/stdlib/run.py --only crdt/ --samples 11 --output results/crdt.json`.

| Workload | Unit | Oak | Go (slices) | Oak / Go | Go (maps) |
| --- | --- | ---: | ---: | ---: | ---: |
| `crdt/gcounter_merge_8` | ns/word | 0.65 | 0.49 | 1.34× | 17.3 |
| `crdt/gcounter_merge_64` | ns/word | 0.16 | 0.42 | 0.38× | 6.1 |
| `crdt/gcounter_merge_1024` | ns/word | 0.15 | 0.41 | 0.35× | 5.8 |
| `crdt/pncounter_merge_8` | ns/word | 0.39 | 0.48 | 0.81× | — |
| `crdt/pncounter_merge_64` | ns/word | 0.13 | 0.47 | 0.28× | — |
| `crdt/pncounter_merge_1024` | ns/word | 0.19 | 0.42 | 0.45× | — |
| `crdt/lww_merge` | ns/record | 0.61 | 0.77 | 0.79× | — |
| `crdt/mvreg_merge` | ns/merge (8 + 8 siblings, 64 actors) | 40.6 | 92.5 | 0.44× | — |
| `crdt/gset_merge_100k` | ns/element | 2.43 | 3.54 | 0.69× | — |
| `crdt/orset_ops_1k` | ns/add-or-remove | 310 | 259 | 1.20× | — |
| `crdt/orset_ops_100k` | ns/add-or-remove | 9,112 | 9,056 | 1.01× | — |
| `crdt/orset_merge_1k` | ns/entry | 0.75 | 1.08 | 0.70× | 97.5 |
| `crdt/orset_merge_100k` | ns/entry | 1.14 | 1.44 | 0.79× | 277 |
| `crdt/orset_delta_1k` | ns/delta applied | 210 | 158 | 1.33× | — |
| `crdt/orset_delta_100k` | ns/delta applied | 19,159 | 16,909 | 1.13× | — |
| `crdt/orset_sync_full_1k` | ns/full merge | 2,617 | 4,332 | 0.60× | — |
| `crdt/orset_sync_full_100k` | ns/full merge | 162,600 | 179,242 | 0.91× | — |

The Go side is a straightforward implementation of the same layouts
(`goref/crdt.go`); the map-based column keeps the counter in a map by actor
and joins the set in maps, then sorts into the canonical layout, and is
there for context only. Oak and Go agree on every checksum, and the delta
and full-sync workloads end in the same state.

What the numbers say:

- **Counter and vector joins vectorize.** `vv_merge` is one
  compare-and-select per word with every index proved in range by the
  extent checker (`len(src) == len(dst)` guards the loop), so the generated
  C has no bounds check and clang emits NEON compare/select: 0.15 ns per
  word against Go's scalar 0.41. At 8 actors the call overhead and the
  vector loop's entry checks dominate: about 5 ns per merge for Oak and
  4 ns for Go.
- **Delta against full state.** Replicating one mutation of a 100,000
  element set costs 19 µs as a delta and 163 µs as a full merge, 8.5×; at
  1,000 elements 0.21 µs against 2.6 µs, 12×. Both are dominated by moving
  memory: a delta moves the tail after one insertion or removal, a full
  merge rewrites the set.
- **Insertion is the remaining gap.** Closing a slot (remove) is a forward
  overlapping copy and compiles to `memmove`; opening one (add) is a
  backward copy, which neither the extent checker's offset form nor clang's
  idiom recognition turns into a block move, so it stays a check-free
  16-byte-per-iteration loop. That is the 1.2× on `orset_ops_1k` and the
  1.3× on `orset_delta_1k`; at 100,000 elements both sides are bound by
  memory bandwidth and level.

Optimizations made while measuring (minimum ns per operation, same machine
and load):

| Workload | First version | Now | Change |
| --- | ---: | ---: | --- |
| `crdt/orset_ops_1k` | 452 | 310 | shifts moved into helpers over a window whose length bounds every index: no bounds check in the loops, `memmove` for the one-slot close |
| `crdt/orset_ops_100k` | 11,612 | 9,112 | the same |
| `crdt/orset_delta_1k` | 256 | 210 | the same, and the capacity pre-check searches for a freed slot only when the store is full |
| `crdt/gcounter_merge_64` | 0.19 | 0.16 | loop guarded by `len(src) == len(dst)`, so the source index is proved too; the difference is within the noise of these runs, the point is that vectorization no longer depends on clang removing a check |

A blocked variant of the opening shift (64 entries at a time through a
local buffer, two non-overlapping copies) was measured and rejected: it was
three to four times slower than the plain loop, most likely because the
element-wise store into the buffer defeats store-to-load forwarding for
the block load that follows (not confirmed with counters).

### crdt sequence, 2026-11-29

The sequence type (`stdlib/crdt_seq.oak`, Fugue) on the same machine and
toolchain, scale 1, 7 samples, load average between 60 and 240 from
unrelated jobs while it ran. The table gives the **minimum** over the
samples of each side. On the Oak side the medians were within 3% of the
minimum, except `seq_random_100k` (28% above); on the Go side within 17%.
Rerun on a quiet machine before quoting:
`python3 benchmarks/stdlib/run.py --only crdt/seq --samples 7 --output results/crdt-seq.json`.

| Workload | Unit | Oak | Go (slices) | Oak / Go |
| --- | --- | ---: | ---: | ---: |
| `crdt/seq_type_1k` | ns/insert | 11.9 | 26.2 | 0.46× |
| `crdt/seq_type_100k` | ns/insert | 12.0 | 26.1 | 0.46× |
| `crdt/seq_random_1k` | ns/insert-or-delete | 684 | 1,579 | 0.43× |
| `crdt/seq_random_100k` | ns/insert-or-delete | 58,564 | 104,323 | 0.56× |
| `crdt/seq_merge_1k` | ns/node merged and indexed | 9.26 | 7.58 | 1.22× |
| `crdt/seq_merge_100k` | ns/node merged and indexed | 12.1 | 10.9 | 1.10× |

The Go side (`goref/crdt_seq.go`) is a straightforward implementation of
the same layout, not an independent design: sorted node slice, order
slots, the two depth columns, block counts, `slices.Insert` for the
shifts. Oak and Go agree on every checksum (the nodes, the vector, the
order and the visible values).

Memory: 40 bytes per element ever inserted (the node; a deleted element
keeps its node), 8 bytes per actor, and, derived and rebuildable, 16
bytes per node of capacity for the index; `seq_index` needs 24 bytes per
node of scratch while it runs. For the 100,000-element document that is
4.0 MB of state and 1.6 MB of index.

What the numbers say:

- **Typing is constant time**: 12 ns per character at both sizes. The
  position is found from the end, the node is appended, the index slot is
  appended, nothing moves.
- **Editing in the middle is bound by moving memory.** At 100,000
  elements an insert costs 59 µs. Most of that is the id-sorted node
  array: the editing actor's ids sort between the two actors that typed
  the document, so every insert moves about 50,000 records of 40 bytes
  and renumbers the order. With an editing actor whose ids sort last the
  same workload measured 12.4 µs per edit in Oak and 11.4 µs in Go
  (minimum of 7), which is the index alone: three block moves of about
  half the document's slots. This is the cost of the dense canonical
  layout and the reason the order-statistic tree over a slab is the
  first follow-up; it is not hidden by the choice of benchmark actor.
- **The index columns are stored backward for a measured reason.** With
  the columns stored forward, an insert opens a slot by a backward copy,
  which stays a scalar loop (the finding recorded above for the dot
  store). The top-actor variant of `seq_random_100k` took 97.7 µs per
  edit that way (median of 5; the minimum was not recorded) against Go's
  11.1 µs. Stored backward, the same insert closes toward lower addresses,
  which is the forward overlapping copy that compiles to `memmove`: 12.4
  µs. The document end is at the low end of each column, so typing still
  moves nothing.
- **Merge and rebuild are 10% to 22% behind the Go twin.** The union is
  a 40-byte record copy per node on both sides; the rebuild is the same
  threaded walk, and Oak's version indexes the scratch through
  bounds-checked accesses. Not pursued.

Not measured: documents of 1,000,000 elements, and the automerge-perf
editing trace (259,778 single-character edits). The trace was not fetched
or wired in; nothing here is a replay of it.

Figures other projects publish for that trace, for orientation only —
different workload, machines, languages and data structures (run-length
encoded, tree-indexed), **published by others and not measured here**,
all as recorded in `docs/notes/crdt-research-2026-11.md`, section 4: the
Fugue paper reports about 23 bytes per character and 94,000 operations
per second for its optimized implementation (618 bytes per character for
its simple one); the Automerge 2.0 blog reports 661 ms for Automerge
2.0.2-unstable and 1,074 ms for Yjs to insert the roughly 260,000
operations; Gentle reports 56 ms for Diamond Types in native Rust. Per
operation those are roughly 2.5 µs, 4.1 µs and 0.2 µs on a document that
grows to about 100,000 characters, against 59 µs (worst-placed actor) and
12 µs (best-placed) per random edit here at 100,000 elements: the dense
arrays of this version are one to two orders of magnitude behind
tree-indexed, run-length implementations on mid-document edits, and that
gap is what the follow-ups are for.

## UUID, 2026-11-29

`uuid_format` and `uuid_parse` were rewritten as straight-line code: two
table reads per byte at constant positions, the stores and loads under a
literal length guard (`len(dst) >= u32(36) && len(src) >= u32(16)`) that
the checker turns into extent facts, so the generated C indexes
`( dst ).base[ k ]` without a bounds test. The parser used to scan all 36
characters with an early-exit loop and a per-position hyphen test, then
decode in a second loop that re-read the table; it now forms the sixteen
byte values once, folds their invalid-digit flags and the four hyphen
positions into one test, and stores only after it. The generators build
two 64-bit words and store them through one sixteen-byte guarded block
instead of byte loops with variable shifts. Four workloads were added
(`uuid/format`, `uuid/parse`, `uuid/v4`, `uuid/v7_monotonic`); the Go twins
of format and parse follow `github.com/google/uuid` (`encoding/hex` per
group, a 256-entry value table).

Same machine and toolchain as the baseline (Apple M4 Max, macOS 26.3.1,
Apple clang 21.0.0 `-O2`, Go 1.27.1), but **not a quiet machine**: other
build and test jobs held the load average between 20 and 380 for the whole
session, and the five-sample medians of a scale-1 run swung by a factor of
two from run to run. Two sets of numbers are therefore recorded, and
neither is a baseline to compare against the tables above.

Harness, Oak against Go. "Before" is the old package under the new
workloads: scale 1, five samples, medians, taken while the load average was
between 20 and 30 (the five samples of every workload lay within 4% of
their median). "After" is the minimum of 60 samples at scale 0.2 (200,000
values) taken at a load average above 100; the minimum of 21 samples at
scale 1 agreed with it to within 5% for Oak and 7% for Go. The absolute
times of the two rows are not
comparable (the Go twins did not change and read 25–35% slower in the
second); the ratio is the figure to read. Every time includes the FNV-1a
checksum of the output, about 1 ns per byte, which is most of each number.

| Workload | Oak ns/item before | Go before | Oak / Go before | Oak ns/item after | Go after | Oak / Go after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| uuid/format | 49.93 | 48.42 | 1.03× | 59.78 | 62.03 | 0.96× |
| uuid/parse | 49.19 | 27.71 | 1.78× | 31.93 | 36.99 | 0.86× |
| uuid/v4 | 21.11 | 22.17 | 0.95× | 26.91 | 29.45 | 0.91× |
| uuid/v7_format | 51.88 | 57.81 | 0.90× | 64.98 | 78.56 | 0.83× |
| uuid/v7_monotonic | — | — | — | 28.11 | 29.33 | 0.96× |

A second run of the same 60 samples a minute later read 0.85×, 0.95×,
1.00×, 0.83× and 1.04× in the same order (Oak 55.45, 35.02, 29.51, 64.99,
30.82 ns/item), so the run-to-run spread under this load is about ±10%:
only the parse change (1.78× to 0.86–0.95×) is far outside it, and
`uuid/v4` and `uuid/v7_monotonic` are level with Go.

Oak alone, without the checksum: the old and the new generated C linked
into one timing loop each and run alternately twelve times (1,000,000
values per run, median of nine runs inside each, minimum over the twelve),
at a load average near 160. Raw per-call cost, so the checksum does not
dilute it:

| Operation | before ns/item | after ns/item |
| --- | ---: | ---: |
| `uuid_format` | 17.73 | 9.97 |
| `uuid_parse` | 48.01 | 9.72 |
| `uuid_v4` | 6.86 | 4.57 |
| `uuid_v7` + `uuid_format` | 22.01 | 14.45 |
| `uuid_v7_monotonic` | — | 6.36 |

An earlier alternation at a load average near 20, before the generators
were changed, read `uuid_format` 13.6 → 8.3 and `uuid_parse` 37.3 → 8.2.
The timing loop is not part of the harness and is not committed.
These loops include the benchmark wrapper's slice construction and the
`Result` returned by value on every call. A rerun on a quiet machine should
replace this section.

### Batches, vectors, and a C ceiling (same day)

Three more workloads and a plain C implementation of each operation in the
bridge (`c_plain`, checksum-checked against Oak by the runner). Same loaded
machine (load average 240–260), 60 samples at scale 0.2; the columns are
the **minimum** over the 60, because the medians of this run were not
usable (Go's format median was five times its minimum). Checksum included.

| Workload | Oak ns/item | C plain | Go | Oak / C | Oak / Go |
| --- | ---: | ---: | ---: | ---: | ---: |
| uuid/format | 59.78 | 61.08 | 64.89 | 0.98× | 0.92× |
| uuid/format_simd | 52.34 | 61.08 | 60.18 | 0.86× | 0.87× |
| uuid/parse | 31.73 | 33.94 | 37.00 | 0.93× | 0.86× |
| uuid/v4 | 24.96 | 23.37 | 27.38 | 1.07× | 0.91× |
| uuid/v4_batch | 23.28 | 23.34 | 27.30 | 1.00× | 0.85× |
| uuid/v7_monotonic | 26.05 | 23.34 | 27.31 | 1.12× | 0.95× |
| uuid/v7_monotonic_batch | 24.05 | 25.20 | 27.35 | 0.95× | 0.88× |
| uuid/v7_format | 64.42 | — | 78.59 | — | 0.82× |

The single-value generators are 7–12% behind the C loop, which keeps the
generator in registers; the batch forms close that gap, which is what they
are for. Per call without the checksum (the alternating timing loop
described above, minimum of six runs, one million values):

| Operation | single call ns/item | batch or vector ns/item | kept |
| --- | ---: | ---: | --- |
| version 4 | 4.58 | 2.80 (`uuid_v4_batch`) | yes, 1.6× |
| monotonic version 7, eight per millisecond | 5.40 | 3.62 (`uuid_v7_monotonic_batch`) | yes, 1.5× |
| format | 8.41–9.95 | 1.98–2.57 (`uuidsimd_format`) | yes, about 4× |
| format, scalar batch loop inside the package | 9.10 | 9.93 | no: not faster |
| parse, scalar batch with validation before the first store | 10.91 | 21.46 | no: two passes, slower |
| parse over the vectors, validate-all then decode | 10.44–10.89 | 10.91–11.13 | no: not faster |
| parse over the vectors, one pass | 10.46 | 8.80–9.37 | no: within 15%, and it would store before validating a batch |

## Hot spots, in the order they are worth pursuing

1. **CRC-32C 20× and SHA-256 7.3× slower.** The portable tables are in;
   the remainder is Go's use of the arm64 `CRC32CX` and SHA-2 instructions.
   The path is Oak's `asm` units (native on AArch64 hosts since the
   assembler rounds), guarded by the same checksums the harness already
   verifies; `benchmarks/kernels/` records the Rust comparison.
2. **`utf8_scan` 1.63×.** A boundary-only walk (`utf8_count`) is level with
   Go; the decode loop pays for the `Result` per scalar. A `TextScalar`
   with a sentinel `next == offset` for failure, or a scan API that yields
   values into a caller span in batches, would remove the tag; both are API
   additions rather than rewrites.
3. **`strings/append_u64` 1.08–1.19×** and **`percent_encode` 1.03×**:
   digit-at-a-time loops with a checked store per byte; a two-digits-per-step
   table (as Go's `strconv` uses) and a proven-extent destination window
   would close the rest.

## Next measurements

The `float`, `path`, `url`, and `grapheme` packages have landed and need
workloads (shortest formatting and correctly rounded parsing against
`strconv`; `Clean`/`Match` against Go's `path`; parse and resolve against
`net/url`; segmentation against `x/text`). Linux numbers from the CI
artifact (`stdlib-benchmark-ubuntu-latest`) should be recorded here
alongside the M4 Max once the workflow has run on `specification`.

## First baseline, 2026-09-11 (kept for reference)

Measured Oak revision: `a8ecd2a5ac2688da4524e53c01477c71c13254dc` (the harness
commit itself adds no library code). Machine: Apple M4 Max, macOS 25.3.0
(Darwin 25.3.0, arm64), Apple clang 21.0.0 with `-std=c99 -O2`, Go 1.27.1
darwin/arm64. Corpora at scale 1.0, five samples per backend, medians.
Machine-readable data with raw samples, commands, and the SHA-256 of every
generated C file: [baseline-2026-09-11-m4max.json](baseline-2026-09-11-m4max.json).
Not a dedicated benchmark host: affinity, frequency, and thermal state were
not controlled.

| Workload | Oak ns/item | Oak MB/s | Go ns/item | Go MB/s | Oak / Go time | C reference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| encoding/base64_decode | 8.29 | 120.6 | 1.36 | 735.9 | 6.10× | — |
| encoding/base64_encode | 4.24 | 236.1 | 1.68 | 594.7 | 2.52× | — |
| encoding/hex_decode | 7.33 | 136.4 | 1.55 | 646.7 | 4.74× | — |
| encoding/hex_encode | 2.10 | 475.1 | 2.59 | 385.7 | 0.81× | — |
| encoding/percent_encode | 7.70 | 129.9 | 7.11 | 140.7 | 1.08× | — |
| hash/crc32c | 3.87 | 258.4 | 0.10 | 10488.4 | 40.59× | — |
| hash/sha256 | 3.00 | 333.2 | 0.34 | 2961.1 | 8.89× | — |
| random/pcg | — | — | 3.55 | 2252.8 | — | — |
| random/xoshiro | 0.78 | 10317.8 | 2.51 | 3185.6 | 0.31× | — |
| sort/random | 60.88 | 65.7 | 50.07 | 79.9 | 1.22× | c_qsort 64.7 ns/item |
| sort/reversed | 36.51 | 109.6 | 1.75 | 2285.7 | 20.86× | c_qsort 13.8 ns/item |
| sort/sorted | 33.56 | 119.2 | 1.55 | 2573.0 | 21.59× | c_qsort 4.2 ns/item |
| strings/append_u64 | 30.38 | 374.2 | 28.40 | 400.4 | 1.07× | — |
| strings/parse_u64 | 16.46 | 691.0 | 23.13 | 491.6 | 0.71× | — |
| strings/utf8_scan | 5.24 | 191.0 | 2.93 | 341.6 | 1.79× | — |
| strings/utf8_validate | 3.50 | 286.0 | 2.63 | 380.1 | 1.33× | — |
| time/format_rfc3339 | 53.09 | 565.0 | 116.50 | 257.5 | 0.46× | — |
| time/parse_rfc3339 | 19.23 | 1559.9 | 31.22 | 961.0 | 0.62× | — |
| uuid/v7_format | 55.82 | 644.9 | 57.67 | 624.3 | 0.97× | — |
| varint/decode | 7.20 | 763.2 | 9.62 | 570.8 | 0.75× | c_loop 7.9 ns/item |
| varint/encode | 13.53 | 405.8 | 11.98 | 458.2 | 1.13× | c_loop 11.8 ns/item |

"Items" are elements for sort, values for varint/decimal/time/uuid, draws
for random, and bytes for the codecs, hashes, and UTF-8 scans; MB/s is over
the workload's byte count (for sort, the 4 bytes per element; for varint,
the encoded length). The paired sample ratios are tight: every workload's
five Oak/Go ratios lie within ±5% of the median, so the ordering below is
not noise, but a shared laptop is not a benchmark host and the absolute
numbers will move.

Oak is ahead or level on the workloads that are plain fixed-width
arithmetic over one pass: xoshiro (3.2× faster; Go's loop has the same
shape, so this is the C compiler versus the Go compiler), RFC 3339
formatting and parsing (2.2× and 1.6× faster than `time`, which allocates
and handles time zones), decimal parsing, varint decoding, hex encoding,
uuid v7. It is behind wherever the Go standard library uses a table, a
hardware instruction, or a smarter algorithm, and wherever Oak's own code
makes two passes or returns aggregates through `Result`.

### Hot spots as seen on 2026-09-11

1. **Table-driven single-pass codecs: base64 decode 6.1×, hex decode 4.7×,
   base64 encode 2.5× slower.** The generated C shows why. `base64_value`
   compiles to a six-way branch cascade per symbol
   (`unit >= 65 && unit <= 90`, then lowercase, digits, `+`/`-`, `/`/`_`),
   and `base64_decode` runs it twice per byte: once inside
   `base64_decoded_size`, which validates the whole input before the first
   store, and again in the decode loop. Go decodes with one 256-entry
   table lookup per symbol in a single pass and reports the error position
   after the fact. The fix is a 256-byte value table (`[256]u8` with 255
   for "invalid") indexed once per input byte, decoding four symbols into a
   24-bit word in one pass with the destination checked once up front
   (the output length is a function of the input length), and the same
   table shape for hex. Both keep the strict-rejection contract; the
   validation pass disappears rather than moving. Expected: within 1.5× of
   Go without SIMD. Bounds checks are not the cost here: the loops already
   compile to `( src ).base[ i ]` under the `i < len` guard.

2. **Sort: 21× slower on sorted and reversed input, 1.2× on random.**
   `sort_span` is insertion sort to sixteen elements then heapsort, and
   heapsort does the same O(n log n) work on any input; Go's `slices.Sort`
   is pattern-defeating quicksort, which detects sorted and reversed runs
   and finishes them in O(n). The generated `sort_sift_down_u32` also
   performs six `oak_span_index_u32`/`oak_span_store_u32` calls per level,
   each with a bounds check, although root, child, and right are provably
   below `end ≤ len`. The fix is pdqsort (or introsort with the pattern
   checks) in `sort.oak`, with the inner partition loop written against an
   unchecked body behind a checked entry as the JSON codecs do; the
   heapsort can stay as the fallback. Expected: level with Go on random
   input, O(n) on presorted input.

3. **CRC-32C 41× and SHA-256 8.9× slower** — resolved 2026-09-12 by the AArch64 units above (0.97× and 1.26×); the portable analysis stands for other targets. `crc32c_update` is
   bit-serial: an eight-iteration inner loop per byte. Go uses the arm64
   `CRC32CX` instruction and reaches 10 GB/s; a slicing-by-8 table (2 KiB
   of u32, eight bytes per step) is the portable answer and typically
   lands at 2–3 GB/s, a 10× gain; the hardware instruction through Oak's
   `asm` blocks would close the rest on AArch64. SHA-256 is a different
   case: at 333 MB/s the portable C is already within about 2× of what a
   table-free portable SHA-256 reaches, and Go's 3 GB/s comes from the
   SHA-2 extension. In the generated `sha256_compress` the message
   schedule `w[i]` and the state `h[i]` are indexed through ten `oak_index`
   bounds checks per round group, and `sha256_compress` takes and returns
   `[8]u32` and takes `[64]u8` by value (`next.h = sha256_compress(next.h,
   next.block)` copies 96 bytes in and 32 out per block). Unrolling the
   64-round loop by four (or eight, so the schedule window sits in
   registers) and passing the block as a view would help portable
   throughput; parity with Go needs the hardware path.

Also worth noting, below the top three: `utf8_scan` is 1.8× behind because
`utf8_decode` returns `Result[TextScalar, TextError]` (a tagged struct)
per scalar and computes the width through nested ternaries; a fused
validate-and-count over ASCII runs, as `json_string_scan` already does for
the codecs, applies here. `percent_encode` is level with Go despite Go
allocating its result. `varint_encode` is 1.1× behind Go and 1.15× behind
the C loop because it computes `varint_size` before writing.

### Next measurements as planned on 2026-09-11

The `float`, `path`, `url`, and `grapheme` packages land after this
baseline and get workloads then (shortest formatting and correctly rounded
parsing against `strconv`; `Clean`/`Match` against Go's `path`; parse and
resolve against `net/url`; segmentation against `x/text`). Linux numbers
from the CI artifact (`stdlib-benchmark-ubuntu-latest`) should be recorded
here alongside the M4 Max once the workflow has run on `specification`.
