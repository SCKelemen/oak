# Standard library benchmarks

`sort/lower_bound_by` looks up 100,000 widened `u64` keys in a sorted
`u32` view. In original random order, it alternates a stored key with the
next integer after a stored key. The checksum includes every insertion
position. On an Apple M5 Max, the median of 31 samples was 27.69 ns/query
for Oak through Apple Clang 21 at `-O2`, 27.67 for a C lower-bound loop,
and 66.06 for Go 1.27.3 `sort.Search`. To reproduce the comparison, run
`python3 benchmarks/stdlib/run.py --only sort/lower_bound_by --samples 31 --output /tmp/search.json`.

`sort/first_true` uses the same queries and checksum. Its Oak predicate
captures the borrowed ID view and the lookup key. The C and Go references
search for the same insertion point. Run
`python3 benchmarks/stdlib/run.py --only sort/first_true --samples 31 --output /tmp/first-true.json`.

`sort/equal_range_by` checks both endpoints of 100,000 lookups. The stored
IDs project to 32,768 possible groups. Half the queries select a stored
group and half fall in gaps. Oak, C, and Go each scan up to eight adjacent
elements after the lower bound, then bisect any remaining suffix if the
scan reaches its limit. On an Apple M5 Max the median over 31 samples was
72.56 ns/query for Oak through Apple Clang 21 at `-O2`, 71.85 for C, and
93.99 for Go 1.27.3. Run
`python3 benchmarks/stdlib/run.py --only sort/equal_range_by --samples 31 --output /tmp/ranges.json`.

The two `sort/dedup` workloads copy 100,000 words, compact them in place
and checksum the retained prefix. On an Apple M5 Max, medians over 31
samples were 1.35 ns/input for Oak, 1.53 for C and 1.44 for Go on distinct
words. With groups of eight they were 0.66 for Oak, 0.46 for C and 1.78
for Go. Go's `slices.CompactFunc` also clears the discarded tail. Run
`python3 benchmarks/stdlib/run.py --only sort/dedup --samples 31 --output /tmp/dedup.json`.

The stable-sort workloads use 100,000 records with 1,024 possible keys.
Oak reuses the 34,464-word workspace reported by `sort_stable_scratch_len`,
saving 62,144 bytes over a half-length array. Go uses `slices.SortStableFunc`.
The libc `qsort` comparator breaks ties by original position. All three
time the input copy, sort and checksum of every key and payload. The table
gives the range of medians from two 31-sample runs on an M5 Max, in
nanoseconds per input record.

| Input | Oak | Go | libc with position tie-breaker |
| --- | ---: | ---: | ---: |
| Random key order | 45.52–64.98 | 183.89–186.49 | 65.8–86.3 |
| Already ordered | 1.41–1.73 | 3.39–4.08 | 3.8–4.6 |

Run `python3 benchmarks/stdlib/run.py --only sort/stable --samples 31 --output /tmp/stable.json`.

`slices/match_u32` compares a 32-element pattern against 40-element rows at
nine offsets. Half the rows match, one quarter differ at the first element,
and one quarter differ at the last. The runner checks the same corpus through
Oak views, projected writable spans, C `memcmp`, and Go `slices.Equal`.

`slices/equal_u32` compares complete views with lengths cycling from zero
through 32. Every fifth pair has different lengths. The remaining pairs
exercise equality and mismatches at the first or last element. Each backend
uses the same distinct buffers. The C reference checks the lengths before
calling `memcmp` with the runtime width.

`slices/mismatch_u32` uses the same corpus and checksums the first differing
element position or the first missing element of a shorter view. Oak runs
both the default comparison and an explicit equality predicate. C and Go
scan the shared prefix in ascending index order.

`slices/order_u32` compares the same views lexicographically and checksums
the three possible orderings. It runs the default Oak order, an explicit
numeric Oak comparator, a C loop comparing unsigned words, and Go
`slices.Compare`.

`slices/find_u32` and `slices/find_last_u32` search views of zero through 40
elements. Rows cycle through misses, hits at the front or back, and duplicate
hits. The checksum includes each returned position. Oak also runs a widening
comparator against a `u64` key. Go uses `slices.Index` for forward search.
The reverse Go reference and both C references use scalar loops.

`slices/move_u32` moves 1–128 elements at a time within a 256-word buffer.
Moves alternate direction, with source and destination starts one or 128
elements apart. Every timed batch starts with fresh values. The checksum
includes the returned counts, the last word of each destination, and the
complete final buffer. The references use C `memmove` and Go `copy`.

`slices/copy_u32` uses the same lengths and offsets with two separate
256-word buffers. It times successful `copy_at` calls against a full span
and `copy_prefix` calls with equal-length source and destination windows.
The C reference uses `memcpy` after a destination bounds check. Go uses
`copy`. The checksum covers the returned counts and destination data.

`slices/fill_u32` fills ranges of 1–128 words with a different 32-bit
value on each call. Oak uses either a checked range or a writable span
over that range. C and Go use indexed loops. The checksum observes one
word after each fill and every word in the final 256-word buffer.

```sh
python3 benchmarks/stdlib/run.py --only slices/ --samples 31 --output /tmp/slices.json
```


This harness times Oak's standard-library packages, compiled through the C
backend, against the same workloads written with Go's standard library and,
where a reference is cheap and unambiguous, against plain C (libc `qsort`,
a LEB128 loop). It exists to find where Oak is slow and to keep the numbers
honest while that is fixed; it is not a ranking of languages.

Requirements: Python 3, Go (the version in `go.mod`), and a C99 compiler.
Nothing is downloaded. On this repository's root:

```sh
python3 benchmarks/stdlib/run.py --output results/local.json
```

`--scale` multiplies every corpus size (`1.0` is the documented size,
`0.02` is the CI sanitizer smoke), `--samples` sets the timed runs per
backend, `--only sort/` restricts to a workload prefix, `--cflags` replaces
the default `-O2`, `--sanitize` runs the Oak side under ASan/UBSan for
correctness only, `--skip-go` times Oak alone, and `--inspect DIR` keeps
the generated C.

For direct Wasm, build the same UTF-16 entry point with the two Oak compiler
binaries under comparison. The Python runner requires the `wasmtime` package.

```sh
oak_before build --target core/wasm32 --wasm-exports bench_utf16 -o /tmp/before.wasm benchmarks/stdlib/oak/strings
oak_after build --target core/wasm32 --wasm-exports bench_utf16 -o /tmp/after.wasm benchmarks/stdlib/oak/strings
python3 benchmarks/stdlib/wasm_utf16.py /tmp/before.wasm /tmp/after.wasm > /tmp/utf16-wasm.json
```

The runner checks every UTF-16 unit, the returned length and the neighboring
destination bytes on four 128 KiB corpora. It measures fuel for a single
conversion in a metered instance, then measures process CPU time in separate
unmetered instances. Each workload warms up both modules and alternates the
order of 17 pairs of 15-call batches. CPU time includes Python-to-Wasm calls.
The JSON includes the paired samples,
module hashes and Wasmtime version.

For the end-to-end stream copy workload, run
`python3 benchmarks/stdlib/streamcopy/run.py --output /tmp/streamcopy.json`.
It builds the Oak example and C and Go references, verifies each binary's
output by SHA-256, then times a 64 MiB cached regular file copied to
`/dev/null`. All three use 32 KiB scratch. The Go reference wraps its file
descriptors as `io.Reader` and `io.Writer` to select the userspace path in
`io.CopyBuffer`. Each timed trial includes process startup.

A zero median means the sample was below the clock resolution. The report retains the raw times and leaves derived rates and speed ratios unavailable.

The grapheme counter has paired ARM64 and WASI measurements for ASCII
records, mixed text, Han characters and emoji ZWJ sequences. See
[the inputs and timings](grapheme-count-arm64-wasi-2026-12-01.json).
Run `python3 benchmarks/stdlib/run.py --only grapheme/ --samples 11 --output /tmp/grapheme.json`
to compare the ASCII count against the Go reference on a local corpus.

## What is measured

Each workload is one operation over one deterministic corpus, generated
before timing by a SplitMix64 stream that `runner.h` and `goref/corpus.go`
implement byte for byte. Every backend must produce the same checksum
(FNV-1a over the output, or the value itself) in a preflight run before any
timing, and every timed run must reproduce it; the driver refuses to report
a workload whose Oak and Go checksums disagree. Timing covers the operation
over the whole corpus and the checksum, and for the sorts the copy of the
input into the work buffer; corpus generation, compilation, and the process
start are outside. Runs alternate backend order within a sample. Medians
over samples are reported per workload as ns per item, MB/s, and the ratio
of Oak's median time to Go's.

| Workload | Oak | Go | C reference | Corpus at scale 1 |
| --- | --- | --- | --- | --- |
| `bytes/match_short`, `bytes/match_long` | Binary prefix, interior and suffix predicates | `bytes.HasPrefix`, `bytes.HasSuffix` | libc `memcmp` and the scalar Oak loop | About 4 MiB of records with 9- or 257-byte patterns. Half match, one quarter differ in the first byte and one quarter in the last. Byte counts measure pattern bytes offered. |
| `bytes/find_last_short`, `bytes/find_last_long` | Reverse byte search over a view | `bytes.LastIndexByte` | Scalar reverse loop | About 4 MiB of 17- or 1,025-byte records with a varying target. Equal numbers of last-byte hits, middle hits, first-byte hits and misses to within one record |
| `path/is_local`, `path/valid_fs_name` | Check lexical containment and UTF-8 filesystem-name syntax | `filepath.IsLocal`, `fs.ValidPath` | `memchr` for locality | 65,536 paths. Each starts with a four-digit hexadecimal component and ends with one of eight suffixes covering nested names, parents, dot elements, empty elements and malformed UTF-8. |
| `path/split_short`, `path/split_long` | Find the directory/file boundary | `path.Split` | Previous scalar Oak loop and scalar C loop | Short uses the paths above. Long uses 4,096 paths of 1,025 bytes with the slash first, middle, last, or absent in equal proportions. |
| `stream/limited_frames` | Read consecutive 257-byte frames into a 64-byte span with `stream.read_limited` | `io.LimitedReader` over `bytes.Reader` | bounded `memcpy` | 16,384 frames at full scale. Each read contributes its first and last byte to a checksum. Each frame ends with an EOF probe. |
| `stream/limited_writes` | Offer a 64-byte record to `write_limited` with a memory sink | bounded `copy` | system `memcpy` and fixed-width first/last blocks | 65,536 records with quotas from 0 to 64. Each backend verifies every accepted byte and untouched suffix. Throughput counts accepted bytes. |
| `stream/positioned_headers` | Read an unaligned four-byte header and write it to the record at the mirror position | `bytes.Reader.ReadAt` and `copy` | fixed-size `memcpy` | 65,536 records of 61 bytes. Each backend verifies the complete destination before timing. |
| `stream/write_17`, `stream/write_4096` | Append fixed-size blocks with `stream.write` into caller memory | builtin `copy` | bounded `memcpy` | About 4 MiB appended past a five-byte prefix. The last block is three bytes short. Each backend validates the entire destination before timing. Every call contributes its accepted count and last byte to the checksum. |
| `bufio/short`, `bufio/long`, `bufio/mixed` | Split a byte buffer into lines and checksum the lengths | `bufio.ScanLines` | libc `memchr` | About 4 MiB of 32-byte, 4096-byte, or mixed 1–4097-byte records. The mixed widths vary alignment and cross the 32- and 64-byte scan boundaries. |
| `bufio/reader_mixed` | `bufio.poll_line` and `bufio.supply` with an 8 KiB reader and `stream.read` | `bufio.Scanner` over `bytes.Reader` with an 8 KiB buffer | — | Same mixed records and checksum, including copying from the memory source, refills and compaction. |
| `bits/count_ones`, `bits/zeros`, `bits/reverse`, `bits/rotate`, `bits/carry`, `bits/mul_wide` | `bits.count_ones_u64`; `leading_zeros`/`trailing_zeros`/`bit_len`; `reverse_bits`/`reverse_bytes`; `rotate_left_u64`/`rotate_right_u32`; `add_carry`/`sub_borrow`; `mul_wide_u64` (the last four as dependent chains) | `math/bits` | compiler builtins (`__builtin_popcountll`, `clzll`, `ctzll`, `bswap64`, overflow builtins, `unsigned __int128`) | 4,000,000 u64 of mixed bit lengths |
| `url/parse_ipv6` | `url_parse` with IPv6 validation | `net/url.Parse` + `netip.ParseAddr` | — | 65,536 references, one quarter each compressed, IPv4-embedded, expanded, and invalid double compression |
| `bitset/count` | `bitset.count_ones` | `math/bits.OnesCount8` | — | 1 MiB of bytes with three high padding bits set in the final byte |
| `bitset/find_set`, `bitset/find_clear` | Repeated `bitset_find_next` | Sum matching positions with `math/bits.TrailingZeros8` | — | 1 MiB with one match per 4 KiB and three matching padding bits outside the logical width |
| `sort/random`, `sort/sorted`, `sort/reversed` | `sort_span[u32]` (pdqsort) | `slices.Sort` (pdqsort) | libc `qsort` | 100,000 u32 |
| `sort/dedup_unique`, `sort/dedup_groups` | `sort_dedup` on distinct words and `sort_dedup_by` on groups of eight | `slices.Compact` and `slices.CompactFunc` | in-place compaction loop | 100,000 consecutive u32. All backends time the input copy, compaction and checksum of the retained prefix. Go also clears the discarded tail on the grouped workload. |
| `sort/stable_random`, `sort/stable_sorted` | `sort_stable_by` with reusable scratch | `slices.SortStableFunc` | libc `qsort` with ordinal tie-breaker | 100,000 words with a 10-bit key and the original position in the low bits |
| `cmp/sort_compare` | a heapsort ordered by matching `cmp.compare` (`oak`) and the same heapsort ordered by `<` (`oak_direct`) | `slices.SortFunc` over `cmp.Compare` | libc `qsort` | 100,000 u32 |
| `cmp/sort_total_f64` | the heapsort ordered by `cmp.total_f64` | `slices.SortFunc` over a totalOrder key | libc `qsort` with the same key | 100,000 raw 64-bit patterns as f64 (NaNs, zeros, infinities, subnormals) |
| `cmp/clamp` | `cmp.clamp` over a span | `min(max(x, low), high)` loop | plain C loop | 4,000,000 u32 |
| `protobuf/put_fixed64` | `protobuf.put_fixed64` | `encoding/binary` tag and little-endian payload | Bounded fixed64 writer | 262,144 values, cycling through all five tag widths, one reusable destination and final checksum |
| `protobuf/next_bytes` | Iterate matching byte windows using `protobuf.next_bytes` | Checked wire scan using `encoding/binary.Uvarint` | — | 262,144 empty and three-byte elements interleaved with unrelated varints. Both readers checksum each ending offset and the first byte of each nonempty payload |
| `varint/encode`, `varint/decode`, `varint/decode_signed` | Unsigned encode, unsigned and ZigZag decode | `encoding/binary` `PutUvarint`, `Uvarint`, `Varint` | Bounded LEB128 with canonical decoding | 1,000,000 values, widths 1..10. All decoders checksum each value inline. |
| `encoding/base64_encode`, `encoding/base64_decode` | `base64_encode`/`base64_decode` (strict, padded) | `encoding/base64` `StdEncoding` | — | 16 MiB random bytes |
| `encoding/hex_encode`, `encoding/hex_decode` | `hex_encode`/`hex_decode` | `encoding/hex` | — | 16 MiB random bytes |
| `encoding/percent_encode` | `percent_encode` (unreserved set, uppercase escapes) | `url.QueryEscape` (allocates) | — | 4 MiB, 70% unreserved, no spaces |
| `hash/sha256` | `sha256` | `crypto/sha256` (hardware SHA-2 on arm64/x86) | — | 32 MiB |
| `hash/crc32c` | `crc32c` (bit-serial) | `hash/crc32` Castagnoli (hardware CRC32C) | — | 32 MiB |
| `random/xoshiro` | `random_next` | a Go xoshiro256** in the harness | — | 100,000,000 draws |
| `random/pcg` | — | `math/rand/v2` PCG (no Oak counterpart; context only) | — | 100,000,000 draws |
| `uuid/v7_format` | `uuid_v7` + `uuid_format` | a Go implementation of the same layout in the harness | — | 1,000,000 UUIDs |
| `uuid/format`, `uuid/format_simd`, `uuid/parse` | `uuid_format` (lowercase), `uuidsimd_format` (one call), `uuid_parse` (strict) | `encoding/hex` over the five groups and a 256-entry value table, the way `github.com/google/uuid` formats and parses, written in the harness | a table-driven loop in the bridge (`c_plain`) | 1,000,000 random values and their hyphenated text |
| `uuid/v4`, `uuid/v7_monotonic`, `uuid/v4_batch`, `uuid/v7_monotonic_batch` | `uuid_v4`, `uuid_v7_monotonic` (eight values per millisecond), and their batch forms (one call; eight per batch for the monotonic one) | a Go implementation of the same layout and counter rule in the harness | the same in C in the bridge (`c_plain`) | 1,000,000 UUIDs |
| `strings/match_ends` | Typed string prefix/suffix | `strings.HasPrefix` and `strings.HasSuffix` | Checked Oak byte-view predicates | 16,384 prevalidated 1,024-byte UTF-8 records and a six-byte pattern. Prefix and suffix alternate, half of each match. Setup is outside the timer. |
| `strings/index_rune` | UTF-8 byte offset of the first matching scalar | `strings.IndexRune` | — | 16,384 prevalidated 1,024-byte records. The targets `/`, `x`, `é`, and `ê` exercise early hits, late hits and misses. |
| `strings/order_short`, `strings/order_long` | Lexicographic string order | `strings.Compare` | Scalar Oak, C `memcmp` plus length comparison | 16,384 validated UTF-8 keys compared with a 15- or 257-byte key. Cases cycle through equality, a proper prefix, an early difference, and a late difference. |
| `strings/utf16_ascii`, `strings/utf16_mixed`, `strings/utf16_short_ascii_runs` | `strings.utf8_to_utf16` | `utf8.ValidString` and `utf16.AppendRune` | — | 128 KiB of repeated ASCII, `hello λ世🙂!`, or `aaλ`, rounded to whole patterns. Both use a reusable, exact-size destination. Setup verifies every output unit before timing. |
| `strings/utf16_supplementary`, `strings/utf32_supplementary` | `strings.utf8_to_utf16`, `strings.utf8_to_utf32` | `utf8.ValidString` and Go rune iteration, with `utf16.AppendRune` for UTF-16 | — | 128 KiB of repeated 🙂🚀🧭🌍. Setup checks every output unit. Each timed call validates the input and converts into an exact-size reusable destination. |
| `grapheme/count_ascii_crlf` | `grapheme.grapheme_count` | byte length minus CRLF pairs (ASCII corpus) | — | 64 KiB of ASCII records ending in CRLF |
| `strings/utf8_validate`, `strings/utf8_scan` | `utf8_validate`, `utf8_decode` loop | `utf8.Valid`, `utf8.DecodeRune` loop | — | 32 MiB, 60/25/10/5% of 1..4-byte scalars |
| `strings/parse_u64`, `strings/append_u64` | `text_parse_u64`, `append_u64` | `strconv.ParseUint`, `strconv.AppendUint` | — | 1,000,000 numbers, 1..20 digits uniform |
| `strconv/parse_u64`, `strconv/parse_i64`, `strconv/format_u64`, `strconv/format_i64` | `strconv.parse_u64`, `parse_i64`, `format_u64`, `format_i64` at an offset | `strconv.ParseUint`, `ParseInt`, `AppendUint`, `AppendInt` | — | the same 1,000,000 numbers; the signed workloads read the text as `i64` (above the maximum is out of range) and format the bit patterns as `i64` |
| `strided/compose` | sixteen movement operations per chain (four rounds of `permute`, `shrink`, `expand`, `shrink`) through `strided.Strided` values | the same operations over a struct of ten `uint32` | the same over a C struct | 1,000,000 chains |
| `strided/index_view`, `strided/index_copy` | summing a buffer through a permuted and shrunk view with `strided.address`; materializing the view into a contiguous buffer first, then summing | the same loops | the same loops | 786,432 of 1,048,576 u32 (not scaled) |
| `strided/walk_view_order_*`, `strided/walk_memory_order_*` | summing an `n × n` buffer through its transpose in the order of the view's shape, and with the stride-one axis innermost | the same loops | the same loops, unchecked | `n` = 128, 1024, 4096: 64 KiB, 4 MiB, 64 MiB of u32 (not scaled) |
| `time/format_rfc3339`, `time/parse_rfc3339` | `format_rfc3339` (9 fraction digits, `Z`), `parse_rfc3339` | `time.AppendFormat`, `time.Parse(RFC3339Nano)` | — | 1,000,000 instants in ±2^61 ns |
| `crdt/gcounter_merge_{8,64,1024}`, `crdt/pncounter_merge_{8,64,1024}` | `gcounter_merge`, `pncounter_merge` in place | a slice loop with `max`; `go-map`: a `map[uint32]uint64` by actor | — | 2^24 words joined per run, 16 source vectors round-robin |
| `crdt/lww_merge` | fold of `lww_merge` | the same comparison on a struct | — | 1,000,000 records, timestamps in 0..4095 |
| `crdt/mvreg_merge` | `dots_merge` | the same two-pointer join over slices | — | 1,000,000 joins of two 8-sibling registers, 64 actors |
| `crdt/orset_ops_{1k,100k}` | `awset_add` / `awset_remove` | the same layout with `copy` | — | 100,000 (2,000) mutations on a 1,000 (100,000) element set |
| `crdt/orset_merge_{1k,100k}` | `dots_merge` | slices; `go-map`: maps joined by definition, then sorted | — | 2,000 (20) joins of two replicas that differ in 20% of the elements |
| `crdt/orset_delta_{1k,100k}`, `crdt/orset_sync_full_{1k,100k}` | `dots_apply_delta` per recorded delta; one `dots_merge` of the mutated replica | the same in place with `slices.Insert`/`Delete`; the same join | — | 1,000 deltas; 2,000 (20) full merges reaching the same state |
| `crdt/gset_merge_100k` | `gset_merge` | the same branch-light two-pointer union | — | 20 unions of two 100,000-element sets |
| `crdt/seq_type_{1k,100k}` | `seq_insert` at the end of an empty document, by actor 0 | the same layout (`goref/crdt_seq.go`): slices, `slices.Insert` | — | 1,000,000 inserts: 1,000 documents of 1,000 elements (10 of 100,000) |
| `crdt/seq_random_{1k,100k}` | `seq_insert` and `seq_delete` (one in four) at uniformly random visible positions, by actor 1 | the same | — | 100,000 (2,000) edits on a document of 1,000 (100,000) elements typed in runs of 64 by actors 0 and 2, so the editor's nodes go to the middle of the id-sorted array |
| `crdt/seq_merge_{1k,100k}` | `seq_merge` of two divergent replicas, then `seq_index` of the result | the same two-pointer union and threaded walk | — | 2,000 (20) merges of two replicas of the document above that made 40 (4,000) random edits each |
| `crdt/encode_{gset_100k,orset_100k,seq_typed_100k,seq_edited_1k}`, `crdt/decode_…` | `gset_encode`, `dots_encode`, `seq_encode` (validity check, size pass, write) and `gset_decode`, `dots_decode`, `seq_decode` (validating scan, then fill) | the same algorithms over slices with `encoding/binary` (`goref/crdt_codec.go`); the encoded bytes must be equal | — | 20 encodings or decodings of the G-Set's first operand, of the 100k observed-remove set's base and of the 100k typed document; 500 of the 1k document after its 2,000 random edits (2,531 nodes). Items are elements and bytes are encoded bytes, so bytes per item is the encoded size of an element |
| `crdt/sync_ship_{1k,100k}` | `sync_send`, `sync_receive`, `sync_ack_encode`, `sync_ack` in a loop: a replica's log of about 750 changes shipped in messages of at most 1,400 bytes to a replica that holds the state before them, which validates, applies and logs each delta and acknowledges | the same protocol over slices with `encoding/binary` (`goref/crdt_sync.go`); the checksum covers the bytes and messages sent, so every message must be equal | — | the delta workload's 1,000 mutations on a 1,000 (100,000) element set, of which 728 (767) change it; items are changes, bytes are message bytes |

| `probabilistic_filters/{bloom,blocked,counting,cuckoo,quotient}_{add,hit,miss}`, `…/{counting,cuckoo,quotient}_remove`, `…/xor{8,16}_{build,hit,miss}`, `…/fuse8_{build,hit,miss}`, `…/cuckoo_{hit,miss}_batch`, each `_l2` and `_mem`; `…/legacy_{bloom,blocked}_{add,hit,miss}` | `probabilistic/filters` at 12 bits per key and 8 probes (Bloom family), 71.5% load (cuckoo, quotient), 1.23 n + 32 cells (xor); the `legacy_` rows run the flat `filters` package at the same bits and probes | the same algorithms written over Go slices in `goref/probabilistic_filters.go` (identical counts required); no twin for the `legacy_`, `fuse8_` and `_batch` rows | — | 750,000 keys (`_l2`, every filter inside a 16 MiB L2) and 24,000,000 keys (`_mem`, every filter beyond the last-level cache); SplitMix64 keys, a disjoint stream for the misses |

| `intrusive/list_*`, `intrusive/rb_*`, `intrusive/hash_*`, `intrusive/heap_*` | package `intrusive` (index-linked hooks in caller arrays); `oak_legacy` is the flat prelude's `dlist_*` / `min_heap_*` | the same index-linked structures written in Go (`go`), `container/list` (`go_container`), `map` (`go_map`), `container/heap` | pointer-linked `list_head`-style list, red-black tree with `rb_node`-layout nodes, `hlist`-style chains, array heap with back-references | lists 100,000 x 10 rounds to 1,000,000; trees and hash find 1,000 x 1,000 rounds, 100,000 x 10, 1,000,000; hash insert/erase and heap 1,000,000 |
| `intrusive_layout/*` | variants against the package's simple form, same checksum: hooks embedded in 16/64/256-byte records, sorted span and Eytzinger search, bulk builds, batched lookups, timer wheel against heap | — | embedded-hook tree records, 4-ary and plain heaps | 1,000 to 4,000,000 elements, stated per row in RESULTS.md |

The Oak side of each workload is a small `package main` under `oak/<pkg>/`
exposing `bench_*` wrappers that take views and spans and return counts or
checksums; `bridge_<pkg>.c` includes the generated C for that package (`oak_<pkg>.c`) in
its own translation unit (its `main` is renamed away) and fills the
`BenchWorkload` table `runner.c` drives. The Go twins live in `goref/`.
Both runners print one JSON line per preflight and per timed run; the
driver joins them.

## What is not measured

Allocation counts are not instrumented (Go's `QueryEscape` and
`AppendFormat` allocate; Oak writes into caller storage). Core affinity,
frequency, thermal state, and caches are not controlled; the CI runners
are shared virtual machines and their numbers are indicative only. The C
compiler and flags are recorded in the results (`-O2` by default, no LTO,
Oak's generated C and the bridge in one translation unit). Nothing here is
a formal statement about the packages; correctness is a checksum
agreement on one corpus per workload, not a proof.

## Adding a package

Add `oak/<pkg>/{oak.mod,main.oak}` with `bench_*` wrappers, a
`bridge_<pkg>.c` with a workload table, the Go twin in
`goref/workloads.go` under the same workload names and checksum
definitions, and the package name to `PACKAGES` in `run.py`. Corpus
generators must be added to both `runner.h` and `goref/corpus.go`.
Planned once the packages land on `specification`: `float` (shortest
formatting and correctly rounded parsing against `strconv`), `path`
(clean and match against Go's `path`), URL reference resolution against `net/url`, general Unicode grapheme segmentation.

`uuid_shared/` is a separate thread-scaling harness for the shared
version 7 generator (its own README).

See [RESULTS.md](RESULTS.md) for the recorded baselines.
The per-package status table `stdlib/VERIFICATION.md` carries the latest
Oak / Go ratio next to each package's tests and proofs.
