# Standard library benchmark results

## UTF-8 rune search on ARM64, 2026-12-01

On an Apple M5 Max, `strings.index_rune` took a median **27.89 ns per search**
and Go's `strings.IndexRune` took **15.17 ns**. Each of the 31 samples searched
16,384 prevalidated 1 KiB strings for one of `/`, `x`, `é`, or `ê`. Both
implementations produced the same checksum across early hits, late hits and
misses. These targets exercise the one- and two-byte paths.
[Corpus, compiler versions and raw samples](strings-index-rune-2026-12-01-m5max.json).

Reproduce with `python3 benchmarks/stdlib/run.py --only strings/index_rune --samples 31 --output /tmp/rune-search.json`.

## Percent encoding on ARM64, 2026-11-30

A buffer with room for three bytes per input byte lets the encoder write in
one pass. For tighter buffers it computes the exact size before writing.
Both paths use the same scalar check for unreserved bytes.

The table shows the reduction in CPU time for mixed URL text on an M5 Max.
The Linux ARM64 VM ran on the same machine. Native timing uses generated C
at `-O2` with Apple Clang 21 on macOS and GCC 12 on Linux. Direct Wasm
ran in Wasmtime 51.0.0.

| Destination capacity | macOS native | Linux native | macOS Wasm | Linux Wasm | Wasm fuel, before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Exact output length | 12.6% | 42.6% | 19.7% | 24.4% | 52,300,222 → 42,743,544 |
| Three times the input length | 51.0% | 65.0% | 54.6% | 58.1% | 52,300,222 → 26,016,418 |

Each percentage is the median of 25 alternating before-and-after pairs.
The two-export Wasm module grew from 2,176 to 2,177 bytes.
[Inputs, build commands, hashes and paired samples](percent-encoding-arm64-2026-11-30.json).

## Base64 and hex group bounds on ARM64, 2026-11-30

The decoder now rounds the body length down to a multiple of four before its
group loop. Both ARM64 hosts decoded 4,294,967,295 Base64 characters and
4,294,967,294 hex digits, including the final partial groups.

| Decoder | Wasmtime fuel for 131,069 decoded bytes | Wasm CPU change, macOS / Linux VM | Native elapsed change, macOS / Linux VM |
| --- | ---: | ---: | ---: |
| Base64 | 15,073,546 → 14,898,798 | +1.81% / +0.93% | −0.53% / −0.35% |
| Hex | 20,709,149 → 20,578,085 | −0.58% / +0.16% | −3.67% / +2.82% |

The four-export Wasm module, which also includes both size functions, grew
from 6,251 to 6,350 bytes. The native benchmark decodes 4 MiB and checksums
the result. Percentages are median changes over 25 alternating pairs on an
M5 Max and its Linux ARM64 VM. [Inputs, hashes and paired samples](encoding-u32-bounds-arm64-2026-11-30.json).

## Validated UTF-8 to UTF-16 conversion on ARM64, 2026-11-29

Oak's vector UTF-8 validator already classifies byte pairs and carries incomplete
sequences across blocks, as simdjson does. simdutf8 measures all-ASCII input
separately. Applying that distinction to conversion exposed a second scalar
decode of every ASCII byte after validation. The UTF-16 writer in `10cda8b3`
widens those bytes directly when the measured unit count equals the source byte
length. [simdjson validator](https://github.com/simdjson/simdjson/blob/master/src/generic/stage1/utf8_lookup4_algorithm.h)
and [simdutf8 implementation notes](https://github.com/rusticstuff/simdutf8#technical-details).

The table shows end-to-end CPU time for a 128 KiB resident input, in
microseconds. Before and after used the same compiler at `-O2`. Each median
covers nine timed batches of 16 calls, alternating the revisions after two
warm-up batches. The ARM64 Linux container ran on the same Apple M5 Max.

| Input | macOS Clang 21 before | After | Linux GCC 12 before | After |
| --- | ---: | ---: | ---: | ---: |
| ASCII | 322 | 6.6 | 937 | 38 |
| Mixed ASCII, Greek, CJK and emoji | 287 | 274 | 694 | 303 |
| Emoji | 188 | 182 | 335 | 215 |

Holding Linux fixed and changing only the compiler gave 34.5 µs with GCC
and 8.5 µs with Zig 0.15.2's Clang on the optimized ASCII workload. On the
mixed input the same builds took 272 and 303 µs respectively.

A subsequent change to the shared UTF-8 decoder subtracts the contribution
of the validated prefix bits after adding the shifted bytes. Apple Clang's
`-Rpass=inline -Rpass-missed=inline` reports show that the helper's cost fell
from 225 to 190 against a threshold of 225. At `-O2` the helper then inlines
into all three writers. In a separate paired run, mixed UTF-16 unit conversion
fell from 265 to 123 µs on macOS and measured 314 and 313 µs on Linux GCC.
Direct Wasmtime fuel for this mixed conversion fell a further 0.6%.

The UTF-32 writer also widens a validated all-ASCII view directly. Against the
original revision, 128 KiB of ASCII took 299 to 10 µs on macOS and 155 to 38 µs
on Linux. Wasmtime's deterministic fuel fell 69.5% for that conversion.
All-emoji UTF-32 on Linux showed little change. Five additional paired trials
ranged from 3% faster to 5% slower, with a median slowdown of about 2%.

Reproduce the current ASCII and mixed workloads with the standard runner.
Setup verifies every output code unit. The Go comparison validates UTF-8
and encodes into a reusable destination of the same capacity.

```sh
python3 benchmarks/stdlib/run.py --only strings/utf16 --samples 11 --output /tmp/oak-utf16.json
```

## Four-byte UTF-8 input on ARM64 and Wasm, 2026-11-29

For valid UTF-8, a scalar count equal to the byte length divided by four
implies that every scalar takes four bytes. The UTF-32 writer in
`f28ed40f` uses fixed-width reads in this case. The UTF-16 sizer in
`c3de0c60` doubles the count, saving a second scan for surrogate pairs.

The table gives the reduction from `c3d59803` for 128 KiB of repeated
🙂🚀🧭🌍. Each native trial alternated the two generated libraries in one
process, with 32 conversions per batch, four warm-up pairs and 31 timed
pairs. Each cell reports the median of three trials' median paired
reductions in process CPU time. Both builds used `-O2` on an Apple M5 Max.
Linux ran in an ARM64 container with the benchmark pinned to one virtual
CPU. The Wasm column measures fuel consumed by one complete conversion in
Wasmtime.

| Output | macOS Clang 21 | Linux GCC 12 | Direct Wasm fuel |
| --- | ---: | ---: | ---: |
| UTF-16 units | 8.5% | 20.6% | 16.5% |
| UTF-32 units | 9.5% | 55.6% | 22.5% |
| UTF-16 big-endian bytes | 7.1% | 18.9% | 14.3% |

Across the three trials, the Linux UTF-32 reduction ranged from 51% to 58%.
For mixed ASCII, Greek, CJK and emoji text, median native time changes for
the three outputs ranged from 1.0% faster to 1.7% slower across the two
platforms. The mixed Wasm path used 14–16 additional fuel per conversion.
ASCII fuel was identical. The three-export Wasm module grew from 6,581 to
6,935 bytes.

A separate comparison compiled the benchmark bridge and generated C into
standalone executables, as the standard runner does. Across 11 paired
invocations with alternating revision order, each process timed 66 calls.
Discarding the first five calls and comparing the median elapsed time per
invocation gave the following reductions on the same four-character corpus.

| Standalone output | macOS Clang 21 | Linux GCC 12 |
| --- | ---: | ---: |
| UTF-16 units | 8.3% | 25.4% |
| UTF-32 units | 8.2% | 45.1% |

Mixed UTF-16 had the same median time on macOS and took 0.6% longer on
Linux. ASCII UTF-16 had the same median time on macOS and took 0.5% less
time on Linux.

The standard runner verifies every output unit before measuring these workloads.

```sh
python3 benchmarks/stdlib/run.py --only strings/utf16_supplementary --samples 11 --output /tmp/oak-wide-utf16.json
python3 benchmarks/stdlib/run.py --only strings/utf32_supplementary --samples 11 --output /tmp/oak-wide-utf32.json
```

## Mixed UTF-8 to UTF-16 sizing on ARM64 and Wasm, 2026-11-29

On mixed text the UTF-16 converter validates the source and counts its
scalars, then scans for four-byte leads to size the destination. The second
scan now checks 16 bytes at a time. Subtracting 112 from each unsigned byte
with saturation leaves its high bit set exactly for values of 240 or above.
Counting those bits adds one extra UTF-16 unit per supplementary scalar.

The standard runner's 128 KiB `hello λ世🙂!` workload measured the following
reductions in end-to-end time. Before and after used the same benchmark
bridge and `-O2` flags. Each of three trials alternated 11 pairs of
standalone executable invocations, taking the median of 61 conversions
after five warm-up calls per invocation. Linux ran in an ARM64 container
on the same Apple M5 Max as macOS, pinned to one virtual CPU.

| Mixed UTF-16 units | Median time reduction | Range of three trials |
| --- | ---: | ---: |
| macOS, Apple Clang 21 | 2.2% | 0.0–4.4% |
| Linux, GCC 12 | 12.7% | 11.9–13.7% |

For the same input, direct Wasmtime fuel dropped from 30,679,321 to
26,911,472 for UTF-16 units (12.3%) and from 35,078,527 to 31,310,678
for big-endian UTF-16 bytes (10.7%). ASCII and all-supplementary fuel
stayed identical. The module exporting the three converters grew by
97 bytes to 7,032 bytes.

```sh
python3 benchmarks/stdlib/run.py --only strings/utf16_mixed --samples 66 --output /tmp/oak-mixed-utf16.json
```

## ASCII runs in mixed UTF-8 on ARM64 and Wasm, 2026-11-29

The scalar counter consumes one or two ASCII bytes inline. For longer
runs it scans 16-byte blocks and uses the first set bit of the mixed
block's lane mask to locate the first non-ASCII byte. UTF-16 conversion
uses this counter to validate and size the input before writing.

We compared against `bd1ccdcf` using the same 128 KiB inputs and standalone
`-O2` benchmark bridge on an Apple M5 Max. Linux ran in an ARM64 container on
the same machine. Each of three trials alternated the order of 11 pairs of
process invocations. Each process warmed up for five conversions and timed
61 more. The table shows the median reduction in elapsed time across trials,
with the range in parentheses.

| UTF-16 input | macOS, Apple Clang 21 | Linux, GCC 12 |
| --- | ---: | ---: |
| Repeated `aaλ` | 17.5% (17.4–22.4%) | 9.5% (8.5–10.9%) |
| Repeated `hello λ世🙂!` | 6.7% (6.0–11.2%) | 5.0% (4.1–6.0%) |

The ASCII control's median time changed by 0.0% on macOS and increased
0.2% on Linux. All-supplementary text showed a 0.0% median change on macOS.
On Linux the three trials ranged from 8.2% slower to 3.5% faster.

For direct Wasm, Wasmtime fuel for UTF-16 units fell from 35,193,523 to
30,999,276 for `aaλ` (11.9%) and from 26,911,472 to 25,707,277 for the
mixed phrase (4.5%). The ASCII control used 47 additional fuel units per
128 KiB conversion. All-supplementary fuel was identical. The module
exporting the three converters grew by 186 bytes to 7,218 bytes.

The single-export `bench_utf16` module was also timed in Wasmtime 51.0.0
with fuel metering disabled. On the same M5 Max, the median CPU-time
reduction for `aaλ` was 12.9% on macOS (11.9–14.1% across three trials)
and 9.6% on Linux (4.5–11.2%). For the mixed phrase the medians were 0.1%
and 1.7% respectively. Each trial alternated 17 pairs of 15 calls and
included the Python-to-Wasm call overhead. The Linux process was pinned
to one virtual CPU. Build and run commands are in the
[benchmark README](README.md).

```sh
python3 benchmarks/stdlib/run.py --only strings/utf16_short_ascii_runs --samples 66 --output /tmp/oak-short-ascii.json
```

## Short stream copies on ARM64, 2026-11-29

The original limited-write result used one C reference, a call to the system
`memcpy` for every record. On this Apple M5 Max, Apple Clang 21 at `-O2`
emitted a call in the loop. On this macOS build, that symbol resolved to
`_platform_memmove` in `libsystem_platform.dylib`. For disjoint copies
shorter than 64 bytes, its ARM64 instructions loop over eight-byte chunks
and then the individual trailing bytes.

The Go 1.27.3 binary calls `runtime.memmove`. For a 27-byte record it
loads and stores the first 16 and last 16 bytes. The five bytes in the
middle are copied twice, and the entire copy fits in a straight-line
sequence after the size check. The system routine handles those same
27 bytes with three eight-byte transfers and three single-byte transfers.
[Go ARM64 memory-copy source](https://go.dev/src/runtime/memmove_arm64.s)

| Implementation | Median ns per frame |
| --- | ---: |
| C calling the system `memcpy` | 12.08 |
| C copying fixed-width blocks at the two ends | 6.23 |
| Go `copy` | 6.32 |
| Oak `stream.write_limited` with a memory sink | 7.22 |
| Oak with its portable byte loop, separate run | 12.41 |

The two C implementations ran in the same binary on the same records.
Switching only the copy strategy accounted for the measured C–Go gap
on this corpus. Oak also checks the frame quota and the destination window.
Each row is the median of 31 runs on a shared host over 65,536 records,
with 2,069,310 accepted bytes. The portable run compiled the same generated
C with `-DOAK_PORTABLE_INTRINSICS`. Both runs verified the complete
destination and produced identical checksums. [Release samples](stream-short-copy-release-2026-11-29-m5max.json) · [Portable samples](stream-short-copy-portable-2026-11-29-m5max.json)

```sh
python3 benchmarks/stdlib/run.py --only stream/limited_writes --samples 31 --output /tmp/short-copy.json
python3 benchmarks/stdlib/run.py --only stream/limited_writes --samples 31 --cflags='-O2 -DOAK_PORTABLE_INTRINSICS' --output /tmp/portable-copy.json
```

## Length-limited writes, 2026-11-29

Each of 65,536 resident 64-byte records carries a quota from 0 to 64 bytes.
Oak lends the permitted prefix to a memory sink. C and Go copy that prefix
directly. Each backend verifies the entire destination before timing,
including the untouched suffix of every record. The timed loop processes
2,069,310 accepted bytes and checksums each transfer.

| Median per record | Oak `stream.write_limited` | C `memcpy` | Go `copy` |
| --- | ---: | ---: | ---: |
| 31 runs on Apple M5 Max | 12.07 ns | 11.76 ns | 6.36 ns |

Oak took 1.03 times the C reference time and 1.90 times the Go reference
time for this memory sink. The benchmark used Apple Clang 21 at `-O2` and
Go 1.27.3 on a shared machine. [Raw samples and checksums](stream-limited-writes-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only stream/limited_writes --samples 31 --output /tmp/limited-writes.json`.

## Positioned memory transfers, 2026-11-29

One operation reads a four-byte header and writes it into the record at the
mirror position. The corpus holds 65,536 resident 61-byte records. The
preflight checks every destination byte, including the 57 bytes around each
header. Timings are median nanoseconds per read-and-write pair across 31
runs on a shared Apple M5 Max with Apple Clang 21 at `-O2` and Go 1.27.3.

| Oak `read_at` and `write_at` | Go `bytes.Reader.ReadAt` and `copy` | Fixed-size C `memcpy` |
| ---: | ---: | ---: |
| 2.00 ns | 3.92 ns | 1.95 ns |

The C reference knows the header fits at each offset. The Oak and Go callers
check transfer success. All three returned the same checksum.
[Raw samples and checksums](stream-positioned-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only stream/positioned_headers --samples 31 --output /tmp/positioned.json`.

## Slash path splitting, 2026-11-29

Median nanoseconds per `path_split` on an Apple M5 Max, across 31 runs with
resident inputs. Oak and the C loop used Apple Clang 21 at `-O2`. The Go
reference used Go 1.27.3. Each implementation checksummed the directory/file
boundary for every path.

| Input | Oak | Previous Oak loop | Go `path.Split` | Scalar C loop |
| --- | ---: | ---: | ---: | ---: |
| 65,536 short paths averaging 12.75 bytes | 2.35 ns | 2.52 ns | 2.86 ns | 1.91 ns |
| 4,096 paths of 1,025 bytes | 19.78 ns | 243.41 ns | 241.76 ns | 203.86 ns |

The long corpus puts a slash at the beginning, middle, or end, or leaves it
absent, in equal proportions. The former scalar loop took 12.3 times as long
as the new split on that corpus. Short-input timings varied across runs on the
shared host. [Raw samples and checksums](path-split-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only path/split --samples 31 --output /tmp/path-split.json`.

## Matching prevalidated UTF-8 strings, 2026-11-29

Each run alternates prefix and suffix checks across 16,384 resident 1,024-byte
UTF-8 records. The six-byte pattern is `é/oak`. Half of each kind match.
The program knows the input is valid before timing begins. The checked view
APIs validate the record and pattern on each call. The typed APIs reuse the
validity established during setup and compare only the pattern bytes.

| Median time per lookup over 31 runs | ns |
| --- | ---: |
| Oak `strings.has_prefix` / `has_suffix` | 4.70 |
| Oak `strings.text_has_prefix` / `text_has_suffix` | 101.99 |
| Go `strings.HasPrefix` / `HasSuffix` | 3.56 |

All three produced the same checksum on a shared Apple M5 Max with Apple
Clang 21 at `-O2` and Go 1.27.3. On this corpus, the checked view API took
21.7 times as long per lookup. Callers receiving raw bytes still pay for
initial validation before they can reuse a `string`. [Raw samples and checksums](strings-match-ends-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only strings/match_ends --samples 31 --output /tmp/typed-ends.json`.

## Binary pattern matching, 2026-11-29

The benchmark rotates through prefix, interior (offset 3) and suffix matches
over approximately 4 MiB of resident records. Half the patterns match. A
quarter differ in the first byte and a quarter in the last. All four
implementations produced the same checksum for each corpus.

| Pattern | Oak | Scalar Oak | Go | libc `memcmp` |
| --- | ---: | ---: | ---: | ---: |
| 9 bytes | 3.66 ns | 4.09 ns | 2.26 ns | 2.35 ns |
| 257 bytes | 8.31 ns | 63.07 ns | 5.53 ns | 6.36 ns |

These are median nanoseconds per record over 31 runs on a shared Apple M5
Max, with Apple Clang 21 at `-O2` for generated Oak and C, and Go 1.27.3.
The 257-byte corpus took 7.6 times as long with Oak's scalar equality loop
as with its 16-byte block comparison. The Go column uses `bytes.HasPrefix`
and `bytes.HasSuffix`. The C column calls `memcmp` at the known valid
position. Byte throughput counts pattern bytes offered per call, including
bytes after an early mismatch. [Raw samples and checksums](bytes-match-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only bytes/match --samples 31 --output /tmp/match.json`.

## Reverse byte search, 2026-11-29

Each benchmark searches approximately 4 MiB of resident records for a
varying byte. A repeating four-record cycle puts the target at the end, in
the middle, at the beginning, or leaves it absent. The odd widths vary the
starting alignment. Each backend checksums the returned position.

| Record width | Oak `bytes.find_last` | Go `bytes.LastIndexByte` | Scalar C loop |
| --- | ---: | ---: | ---: |
| 17 bytes | 2.12 ns | 5.21 ns | 3.81 ns |
| 1,025 bytes | 19.55 ns | 242.72 ns | 259.53 ns |

Timings are median nanoseconds per lookup over 31 runs on a shared Apple M5
Max with Apple Clang 21 at `-O2` and Go 1.27.3. The C reference walks one
byte at a time. All three implementations produced the same checksum.
[Raw samples, checksums and build revision](bytes-find-last-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only bytes/ --samples 31 --output /tmp/bytes.json`.

## Protobuf repeated byte fields, 2026-11-29

Each traversal reads 262,144 matching elements in a resident 1,179,648-byte
message. Half the elements are empty, half contain three bytes, and an
unrelated varint precedes each pair. Both implementations checksum the
ending offset of each match and the first byte of each nonempty payload.

| Median of 31 traversals | ns per matching element | MB/s |
| --- | ---: | ---: |
| Oak `protobuf.next_bytes` | 5.58 | 806.9 |
| Go wire scan using `encoding/binary.Uvarint` | 5.65 | 796.4 |

Measured on a shared Apple M5 Max with Apple Clang 21 at `-O2` and Go 1.27.3.
The corpus exercises one-byte tags and lengths. Both checksums agreed.
[Raw samples, checksums and build revision](protobuf-repeated-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only protobuf/next_bytes --samples 31 --output /tmp/repeated.json`.

## Protobuf fixed64 field writes, 2026-11-29

Each run writes 262,144 unsigned 64-bit fields into an exactly sized,
reusable byte buffer. The field numbers cycle through all five tag widths.
Oak uses `protobuf.put_fixed64`, the Go reference uses `encoding/binary`,
and the C reference writes bounded little-endian fields. All three validate
the field number and available space and checksum the same 2,883,582 output
bytes. The checksum pass is included in each timing.

| Median ns/field, 31 runs | Oak | C | Go |
| --- | ---: | ---: | ---: |
| Wire encode and checksum | 17.88 | 16.04 | 16.89 |

Measured on an Apple M5 Max with Apple Clang 21 at `-O2` and Go 1.27.3
on a shared host. This workload covers field serialization in memory.
[Raw samples, checksums and build revision](protobuf-fixed64-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only protobuf/put_fixed64 --samples 31 --output /tmp/fixed64.json`.

## Signed and unsigned varint decoding, 2026-11-29

Each traversal decodes one million adjacent canonical varints (5,491,476
bytes). Oak, C, and Go checksum each value as they read it. The signed
workload reads the same corpus through the ZigZag decoder. All three
implementations produced the same checksum for each workload.

| Median ns/value, 31 traversals | Oak | C | Go |
| --- | ---: | ---: | ---: |
| Unsigned LEB128 | 9.93 | 9.42 | 11.53 |
| Signed ZigZag | 9.28 | 9.81 | 13.28 |

Measured on an Apple M5 Max with Apple Clang 21 at `-O2` and Go 1.27.3.
Earlier unsigned results used a second checksum pass in C and Go. For a
like-for-like comparison, use the three columns from this run.
[Raw samples, checksums and build revision](varint-decode-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only varint/decode --samples 31 --output /tmp/varint-decode.json`.

## Slash-path classification, 2026-11-29

Each traversal classifies 65,536 resident names in a fixed order. The corpus
mixes ordinary ASCII and Unicode components, dot and parent steps, empty
components, and malformed UTF-8. A rolling checksum observes every verdict.
Oak and Go agreed on both predicates. The C locality reference uses
`memchr` to locate the separators and a counter for directory depth.
The table shows median nanoseconds per name across 31 traversals on an
Apple M5 Max with Apple Clang 21 at `-O2` and Go 1.27.3.

| Predicate | Oak | Go | C |
| --- | ---: | ---: | ---: |
| Lexical locality | 5.91 | 27.45 | 6.84 |
| Filesystem-name syntax | 5.60 | 9.74 | — |

These measurements cover short names in memory. The Go references are
`filepath.IsLocal` on macOS and `io/fs.ValidPath`.
[Raw samples, build revisions and checksums](path-names-2026-11-29-m5max.json)

Reproduce with `python3 benchmarks/stdlib/run.py --only path/ --samples 31 --output /tmp/path-names.json`.

## In-memory stream writes, 2026-11-29

Each runner appends about 4 MiB of resident data after a five-byte prefix.
The last write exceeds the available space by three bytes. Before timing,
each backend checks the whole destination, including the retained prefix.
Timed calls accumulate the accepted count and last copied byte. The Oak
runner also checks the returned status and cause. The table gives medians
from 31 traversals on an Apple M5 Max with Apple Clang 21 at `-O2` and Go
1.27.3. Units are nanoseconds per write.

| Block | Oak `stream.write` | C bounded `memcpy` | Go `copy` |
| --- | ---: | ---: | ---: |
| 17 bytes | 3.28 | 2.42 | 2.52 |
| 4,096 bytes | 91.80 | 110.35 | 112.14 |

Before the change, Apple Clang already hoisted the destination bounds check
outside the byte loop. The shared copy loop emits direct indexing even at
the C source level. A separate 31-pair comparison alternated the old and
new executables. The median new/old time ratio was 0.97 for 17-byte writes
and 1.02 for 4,096-byte writes. The middle halves ranged from 0.94 to
1.14 and from 0.94 to 1.44 respectively on this busy host. The timing
effect of the change is within the variation across runs.
[Raw samples, corpus checksums, build revisions and paired-run procedure](stream-write-2026-11-29-m5max.json)

Reproduce the steady-state comparison at each recorded revision with
`python3 benchmarks/stdlib/run.py --only stream/write --samples 31 --inspect /tmp/oak-write-c --output /tmp/oak-write.json`.

## Length-limited reads, 2026-11-29

Each implementation read 16,384 adjacent 257-byte frames from resident
memory into a 64-byte buffer. Each frame required five successful reads
and one EOF probe. The first and last byte of every read contributed to
the checksum. All implementations agreed. The table gives median time
across 31 traversals on an Apple M5 Max, macOS 26.6, Apple clang 21 at
`-O2` and Go 1.27.3. Other jobs were running on the host.
[Raw timings, checksum and build identifiers](stream-limited-2026-11-29-m5max.json)

| Implementation | ns/frame |
| --- | ---: |
| Oak `stream.read_limited` over `stream.read` | 16.78 |
| C bounded `memcpy` | 14.53 |
| Go `io.LimitedReader` over `bytes.Reader` | 32.50 |

Reproduce with `python3 benchmarks/stdlib/run.py --only stream/limited_frames --samples 31 --output /tmp/limited.json`.

## Binary stream copy, 2026-11-29

Oak, C and Go each copied the same cached 64 MiB regular file through a
32 KiB userspace buffer. All three reproduced the input SHA-256 in a
regular output file before timing. Timed runs wrote to `/dev/null` and
included process startup. The table gives the median of 15 trials per
executable in rotating order on an Apple M5 Max running macOS 26.6, with
Apple clang 21 at `-O2` and Go 1.27.3. The host was busy (one-minute
load average above 260) and the sample ranges overlap.
[Raw samples, checksum and revision](streamcopy-2026-11-29-m5max.json)

| Implementation | Median elapsed |
| --- | ---: |
| Oak `stream.copy` | 22.42 ms |
| C `read` and `write` | 20.87 ms |
| Go `io.CopyBuffer` | 25.70 ms |

Reproduce with `python3 benchmarks/stdlib/streamcopy/run.py --samples 15 --mib 64 --output /tmp/streamcopy.json`.

## Buffered stdout, 2026-11-29

The `readlines` example normalized 262,144 copies of `oak\r\n` from a regular
file into 1 MiB of LF-terminated output. Each binary produced the expected
SHA-256 before timing. With stdout redirected to `/dev/null`, the previous
example wrote each payload and newline separately. The updated example
batched them in an 8 KiB writer. Medians include process startup across 12
trials per executable on an Apple M5 Max, macOS 26.6, Apple clang 21 at
`-O2`. [Raw samples, code hashes and methodology](bufio-writer-2026-11-29-m5max.json)

| Output strategy | Median elapsed |
| --- | ---: |
| Write each payload and newline | 4,296.53 ms |
| Batch with `bufio.Writer[8192]` | 11.91 ms |

To repeat the comparison from the repository root at `e8165192`, use the
same Oak compiler for both examples.

```sh
work=$(mktemp -d)
mkdir "$work/before"
git show bb3936ea:examples/text/readlines/main.oak > "$work/before/main.oak"
cp examples/text/readlines/oak.mod "$work/before/"
go build -o "$work/oak" .
"$work/oak" build --opt 2 -o "$work/unbuffered" "$work/before"
"$work/oak" build --opt 2 -o "$work/buffered" examples/text/readlines
python3 -c 'import sys; sys.stdout.buffer.write(b"oak\r\n" * 262144)' > "$work/input"
time "$work/unbuffered" < "$work/input" > /dev/null
time "$work/buffered" < "$work/input" > /dev/null
```

## Buffered stream reader, 2026-11-29

Both readers consumed 9,828 mixed-length records from a 4 MiB memory source
through an 8 KiB buffer. The timed loop includes copying refills, scanning,
compaction and checksumming payload lengths. The checksums agreed. Medians
are from 11 traversals on an Apple M5 Max running macOS 26.6, with Apple
clang 21 at `-O2` and Go 1.27.3. [Raw samples and checksums](bufio-reader-2026-11-29-m5max.json)

| Reader | ns/line | GB/s |
| --- | ---: | ---: |
| Oak `bufio.poll_line` with `stream.read` | 25.13 | 16.96 |
| Go `bufio.Scanner` with `bytes.Reader` | 26.65 | 16.00 |

Reproduce with `python3 benchmarks/stdlib/run.py --only bufio/reader_mixed --samples 11 --output /tmp/reader.json`.

## Buffered line splitting, 2026-11-29

Median nanoseconds per line on an Apple M5 Max, macOS 26.6, Apple clang 21
at `-O2`, and Go 1.27.3. Each traversal scans approximately 4 MiB of
resident data and checksums the payload lengths. The earlier and optimized
Oak binaries used the same C harness. Each ran 36 samples across four
processes, interleaved with the Go reference. The libc column includes
samples from both Oak binaries. [Samples and build identifiers](bufio-2026-11-29-m5max.json)

| Record widths | Earlier Oak | Optimized Oak | Go ScanLines | libc memchr |
| --- | ---: | ---: | ---: | ---: |
| 32 bytes | 6.72 | 6.50 | 8.16 | 3.37 |
| 4096 bytes | 244.63 | 65.43 | 85.35 | 122.07 |
| Mixed, 1–4097 bytes | 32.46 | 14.35 | 18.47 | 21.37 |

The first 32 bytes use the existing word search. On longer lines four
16-byte comparisons share one branch per 64 bytes. The mixed corpus varies
alignment and includes empty lines. Run the current scanner and both
references with `python3 benchmarks/stdlib/run.py --only bufio/ --samples 36 --output /tmp/bufio.json`.

## Bits builtin forms, 2026-11-29

The C backend's builtin forms of the `bits` package
(`docs/spec/74-bits.md` §3.1) against the Oak bodies they replace, Go's
`math/bits`, and hand-written C over the same builtins. Each pair of
columns is one A/B on one tree: the same generated C compiled with
`-DOAK_PORTABLE_INTRINSICS` (the Oak bodies, which is the C the backend
emitted before the builtin forms) and without it, the two runs back to
back. Apple M4 Max, macOS 26.3.1, Go 1.27.1, `--only bits/`, scale 1.0, 31
samples per backend, at `-O1` — the `oak build` default — and `-O2`, with
Apple clang 21.0.0 and Homebrew clang 23.1.1. Cells are the median and the
interquartile range; every ratio uses the Go median of its own run.

**The machine was heavily loaded by other test suites (load average about 70
to 110 throughout).** Timings fall on a few discrete steps about 5% to 10%
apart (1.05, 1.15; 1.46, 1.53, 1.68, …) as the cores change frequency, and
Go's own median moves between runs by as much (`bits/carry` 1.35 to 1.55).
Read a difference under about 10% as noise.

Raw data: `bits-{portable,builtin}-{clang21,llvm23}-{O1,O2}-2026-11-29-m4max.json`.

`-O1`, Apple clang 21 (revision `8fc43a0c`):

| Workload | Oak bodies ns/item | Go | Oak / Go | Builtin forms ns/item | C builtins | Go | Oak / Go |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bits/carry | 1.81 (1.81–1.81) | 1.46 | 1.23× | 1.68 (1.54–1.68) | 2.36 | 1.46 | 1.15× |
| bits/count_ones | 0.75 (0.75–0.75) | 0.42 | 1.76× | 0.44 (0.43–0.45) | 0.44 | 0.42 | 1.04× |
| bits/mul_wide | 3.53 (3.53–3.53) | 1.97 | 1.79× | 1.96 (1.80–1.96) | 1.88 | 1.80 | 1.09× |
| bits/reverse | 1.05 (1.05–1.05) | 1.05 | 1.00× | 1.05 (1.05–1.15) | 1.05 | 1.05 | 1.00× |
| bits/rotate | 1.05 (1.01–1.05) | 1.06 | 0.99× | 1.15 (1.05–1.15) | 1.15 | 1.06 | 1.09× |
| bits/zeros | 2.01 (2.01–2.21) | 0.78 | 2.58× | 1.53 (1.50–1.62) | 1.53 | 0.72 | 2.14× |

`-O1`, LLVM 23 (revision `8fc43a0c`):

| Workload | Oak bodies ns/item | Go | Oak / Go | Builtin forms ns/item | C builtins | Go | Oak / Go |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bits/carry | 1.76 (1.76–1.77) | 1.46 | 1.21× | 1.53 (1.42–1.53) | 2.15 | 1.35 | 1.13× |
| bits/count_ones | 0.82 (0.82–0.83) | 0.46 | 1.79× | 0.44 (0.40–0.44) | 0.44 | 0.41 | 1.06× |
| bits/mul_wide | 3.70 (3.54–3.87) | 1.97 | 1.88× | 1.66 (1.66–1.66) | 1.66 | 1.80 | 0.92× |
| bits/reverse | 1.08 (1.05–1.29) | 1.05 | 1.03× | 1.05 (1.05–1.05) | 1.05 | 0.97 | 1.08× |
| bits/rotate | 1.05 (1.05–1.06) | 1.06 | 0.99× | 1.05 (1.05–1.05) | 1.05 | 0.98 | 1.07× |
| bits/zeros | 2.20 (2.20–2.21) | 0.71 | 3.10× | 1.70 (1.53–8.79) | 1.70 | 0.71 | 2.39× |

`-O2`, Apple clang 21 (revision `8fc43a0c`):

| Workload | Oak bodies ns/item | Go | Oak / Go | Builtin forms ns/item | C builtins | Go | Oak / Go |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bits/carry | 1.81 (1.81–1.97) | 1.46 | 1.24× | 1.53 (1.53–1.61) | 2.16 | 1.46 | 1.05× |
| bits/count_ones | 0.14 (0.14–0.15) | 0.42 | 0.34× | 0.14 (0.14–0.14) | 0.14 | 0.42 | 0.33× |
| bits/mul_wide | 3.53 (3.53–3.53) | 1.98 | 1.78× | 1.80 (1.80–1.97) | 1.79 | 1.80 | 1.00× |
| bits/reverse | 1.15 (1.05–1.21) | 1.05 | 1.09× | 1.05 (1.05–1.05) | 1.05 | 1.15 | 0.91× |
| bits/rotate | 1.15 (1.15–1.15) | 1.06 | 1.09× | 1.05 (1.05–1.07) | 1.05 | 1.10 | 0.95× |
| bits/zeros | 0.48 (0.47–0.48) | 0.71 | 0.67× | 0.43 (0.43–0.43) | 0.43 | 0.71 | 0.61× |

`-O2`, LLVM 23 (revision `8fc43a0c`):

| Workload | Oak bodies ns/item | Go | Oak / Go | Builtin forms ns/item | C builtins | Go | Oak / Go |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bits/carry | 1.76 (1.69–1.81) | 1.55 | 1.14× | 1.55 (1.55–1.59) | 2.16 | 1.46 | 1.06× |
| bits/count_ones | 0.15 (0.15–0.16) | 0.42 | 0.36× | 0.15 (0.15–0.16) | 0.15 | 0.42 | 0.37× |
| bits/mul_wide | 1.80 (1.80–1.80) | 1.97 | 0.91× | 1.79 (1.79–1.79) | 1.79 | 1.80 | 0.99× |
| bits/reverse | 1.05 (1.05–1.05) | 1.05 | 1.00× | 1.05 (1.05–1.15) | 1.05 | 1.06 | 1.00× |
| bits/rotate | 1.05 (1.05–1.05) | 1.06 | 0.99× | 1.05 (1.05–1.06) | 1.05 | 1.06 | 0.99× |
| bits/zeros | 0.43 (0.43–0.44) | 0.71 | 0.61× | 0.48 (0.47–0.49) | 0.48 | 0.78 | 0.61× |

What changed and what did not:

- **`bits/count_ones` at `-O1`: 1.76×–1.79× → 1.04×–1.06×** (within noise
  of Go and equal to the C builtin loop). The count is `cnt`/`addv` at the
  default level instead of a shift-and-mask sequence. At `-O2` the loop was
  already vectorized and is unchanged.
- **`bits/mul_wide`: 1.78×–1.88× → 0.92×–1.09×** wherever the compiler did
  not recognize the by-parts product (Apple clang 21 at both levels, LLVM
  23 at `-O1`): `umulh`, `mul` instead of four widening multiplies. LLVM 23
  at `-O2` already selected `umulh` and is unchanged.
- **`bits/carry`: 1.14×–1.24× → 1.05×–1.15×.** The overflow builtins give
  `adcs` and `sbcs`; hand-written C with the per-word `ull` builtins and an
  `unsigned long long` carry is slower than both. The remaining 5% to 15%
  is at the resolution of this machine; the emitted loop differs from Go's
  by one `and #1` per carried flag, which LLVM inserts because the carry is
  a one-bit value across the loop.
- **`bits/zeros` at `-O1`: 2.58×–3.10× → 2.14×–2.39×, not at Go's time.**
  The instructions are selected (`clz`; `rbit`, `clz`), and the Oak loop is
  now the same code as the C builtin loop at the same level (equal
  columns). What remains is the loop, not the package: at `-O1` clang
  neither vectorizes nor regroups the three per-word terms, and adds them
  into the running total one after another (`add`; `add …, lsl #8`; `sub …,
  lsl #16`; `add`), four dependent operations per word; Go's compiler sums
  the three terms first and reaches the total in two plain additions. At
  `-O2` the same source is 0.61× of Go.
  `docs/spec/05-ergonomics-and-cost.md` ("The mechanical backend") leaves
  reassociation and vectorization to the level the program is built at.
- **`bits/reverse`, `bits/rotate`:** no builtin form; the Oak loop and the
  C builtin loop are the same instructions (`rbit`/`rev`, `ror`) in every
  configuration, and every ratio is within noise of 1.

Under `--sanitize` (ASan and UBSan, whose `builtin` check reports a
count-zeros builtin evaluated at zero) all six workloads pass their
checksum preflight with both compilers.

## Bits, 2026-11-29 (Oak bodies only)

Superseded by the section above: these are the measurements that motivated
the builtin forms, taken before them.

The `bits` package (`docs/spec/74-bits.md`) against Go's `math/bits` and the
C compiler's builtins. Oak revision `48449aa7015272fe61941656ff5c247cb25e8bed`, Apple M4 Max, macOS 26.3.1, Go
1.27.1, `--only bits/`, scale 1.0, 31 samples per backend, medians, `-O2`
with two C compilers: Apple clang 21.0.0 (the system `cc`) and Homebrew
clang 23.1.1. **The machine was heavily loaded by other test suites (load
average above 100 throughout)**, so read the ratios, not the absolute
numbers, and treat differences under about 10% as noise. Raw data:
[bits-2026-11-29-m4max.json](bits-2026-11-29-m4max.json) and
[bits-llvm23-2026-11-29-m4max.json](bits-llvm23-2026-11-29-m4max.json).
The Go column is from the Apple clang run; each ratio uses the Go figure of
its own run.

| Workload | Oak ns/item (clang 21) | C builtin (clang 21) | Go ns/item | Oak / Go (clang 21) | Oak ns/item (LLVM 23) | C builtin (LLVM 23) | Oak / Go (LLVM 23) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| bits/carry | 1.81 | 2.20 | 1.46 | 1.24× | 1.76 | 2.28 | 1.12× |
| bits/count_ones | 0.15 | 0.15 | 0.46 | 0.33× | 0.15 | 0.15 | 0.33× |
| bits/mul_wide | 3.53 | 1.79 | 1.80 | 1.96× | 1.80 | 1.82 | 0.92× |
| bits/reverse | 1.15 | 1.15 | 1.05 | 1.09× | 1.12 | 1.15 | 1.07× |
| bits/rotate | 1.15 | 1.13 | 1.06 | 1.09× | 1.05 | 1.05 | 1.00× |
| bits/zeros | 0.47 | 0.46 | 0.78 | 0.61× | 0.52 | 0.51 | 0.67× |

`count_ones` and `zeros` are independent per word, so the C compiler
overlaps or vectorizes the iterations of the Oak loop exactly as it does
the builtin loop (the two columns agree), and Go's compiler does less of
that. `reverse`, `rotate`, `carry`, and `mul_wide` are dependent chains and
measure instruction latency. In `reverse` and `rotate` the Oak loop is the
same instructions as the builtin loop (`rbit`/`rev`, `ror`); `carry`
selects `adcs` for the sum and `subs`/`ccmp` for the difference. `mul_wide`
is the one workload decided by the compiler: Apple clang 21 keeps the four
32-bit partial products of the portable definition, about twice Go's
`umulh`; LLVM 23 recognizes the by-parts product and emits `umulh`, `mul`,
at parity. At `-O1`, the `oak build` default, the population count is not
recognized: `count_ones` and `zeros` measured 1.8× and 3.0× Go's time in a
separate `--cflags=-O1` run on the same machine (not kept as raw data).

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

## Ordering and comparison, 2026-11-29

Measured Oak revision: `fd1f9cfbd270ce6276be28e6a859a06062292411`, the `cmp`
package and core `Ordering` (`docs/spec/84-cmp.md`). Apple M4 Max, macOS
26.3.1, Apple clang 21.0.0 `-O2`, Go 1.27.1, scale 1.0, eleven samples per
backend, medians. The machine was running other test suites, so the ratios
are the figures to read. Raw data:
[cmp-2026-11-29-m4max.json](cmp-2026-11-29-m4max.json).

| Workload | Oak ns/item | Go ns/item | Oak / Go time | References |
| --- | ---: | ---: | ---: | --- |
| cmp/sort_compare | 40.27 | 95.75 | 0.42× | oak_direct 74.27 ns/item, c_qsort 79.83 ns/item |
| cmp/sort_total_f64 | 63.00 | 111.98 | 0.56× | c_qsort 92.26 ns/item |
| cmp/clamp | 1.54 | 2.41 | 0.64× | c_loop 1.54 ns/item |

`cmp/sort_compare` sorts 100,000 random `u32` with one in-place heapsort
written twice in `oak/cmp/main.oak`: `oak` orders by matching the `Ordering`
that `cmp.compare` returns, `oak_direct` by the machine `<`. The `Ordering`
form is not slower; here it is 1.8 times faster. The two sift-down loops
compile to the same instructions except for the choice between the two
children, which is an unpredictable branch on random data: through
`cmp.is_less(cmp.compare(left, right))` clang emits `cmp; csel`, and for the
short-circuit `right < end && items[child] < items[right]` it emits
`cmp; b.lo`. The measurement is of that one if-conversion decision, not of a
property of `Ordering`; it shows that the value leaves no residue (no tag is
materialized in either loop) and that this C shape happens to be the one
clang selects on. Go's figure is `slices.SortFunc` over `cmp.Compare`, a
different algorithm (pdqsort) through an indirect comparator call, so that
ratio is not a like-for-like comparison of comparators.

`cmp/sort_total_f64` sorts 100,000 raw 64-bit patterns as `f64`, so the
corpus contains NaNs of both signs, both zeros, infinities, and subnormals,
by `cmp.total_f64`; the C and Go references sort the same patterns by the
same totalOrder key. `cmp/clamp` clamps 4,000,000 `u32` into a fixed window
and matches the plain C loop to the reported precision; the Oak loop
vectorizes to `umax.4s; umin.4s`.
## Integer text, 2026-11-29: strconv

Measured Oak revision: `b531e488fc9f2d67f01486d80db2762dbcc8e756`, with the
`strconv` package (`docs/spec/73-strconv.md`) and `strings.append_u64` /
`text_parse_u64` derived from it. Same machine and toolchain as the earlier
sections (Apple M4 Max, Apple clang 21.0.0 `-O2`, Go 1.27.1), scale 1.0.

The machine was heavily loaded by other test suites for the whole session
(load average between 160 and 380 on 16 cores), so the medians the driver
prints moved by a factor of two or more between runs and are not reported.
The table gives the **minimum** ns per item over every sample of four runs
(9, 9, 9, and 15 samples) for each side, before and after; the ratio is the
figure to read and the absolute numbers are inflated. Raw data for the last
run: [strconv-2026-11-29-m4max.json](strconv-2026-11-29-m4max.json). These
numbers should be re-recorded on a quiet machine.

| Workload | Oak ns/item (min) | Go ns/item (min) | Oak / Go time |
| --- | ---: | ---: | ---: |
| strings/append_u64, before | 42.18 | 38.53 | 1.09× |
| strings/append_u64, after | 34.87–37.72 | 36.67–38.56 | 0.95–0.98× |
| strings/parse_u64, before | 21.89 | 30.98 | 0.71× |
| strings/parse_u64, after | 20.67–23.50 | 29.32–31.24 | 0.71–0.75× |
| strconv/format_u64 | 35.01–35.07 | 37.35–38.70 | 0.91–0.94× |
| strconv/format_i64 | 34.94–34.99 | 39.10–39.34 | 0.89× |
| strconv/parse_u64 | 19.21–21.27 | 29.71–30.73 | 0.65–0.69× |
| strconv/parse_i64 | 20.83–20.97 | 37.21–38.69 | 0.54–0.56× |

The workload time includes the harness's byte-serial FNV-1a over the output
(formatting) and the newline scan and fold (parsing), which dominate. Timing
the Oak entry points alone on the same corpus (minimum of 60 repetitions, no
checksum): `strings.append_u64` plus its newline 26.7 ns before and 21.1–22.1
ns after; `strconv.format_u64` plus a newline store 17.9–19.3 ns; the parse
loop 20.9–21.6 ns before, 20.3–21.0 ns after, and 19.8–21.0 ns through
`strconv.parse_u64`.

In the generated C at `-O2` on arm64, `strconv`'s decimal length is a
branch-free chain of conditional selects behind one branch, each division by
100 is a multiply-high and shift, the pair-table index needs no bounds check,
and the two remaining checks per pair are the destination stores. The decimal
scan loop is one digit test, the two range comparisons, and one multiply-add
per byte, with no division. The native backend lowers the same bodies and
proves them equal, but emits a hardware `udiv` for each constant division and
repeats it for the quotient.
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

### crdt causal delta anti-entropy, 2026-11-29

The anti-entropy layer of `stdlib/crdt_sync.oak` (`docs/spec/106-crdt.md`
section 15) on the same machine and toolchain, scale 1, 9 samples. **The
machine was heavily loaded** (load average between 125 and 250 from
unrelated jobs while it ran); the table gives the **minimum** over the
samples of each side. Rerun on a quiet machine before quoting:
`python3 benchmarks/stdlib/run.py --only crdt/sync_ship --samples 9 --output results/crdt-sync.json`
(with `OAK_BENCH_CRDT_STATS=1` the bridge prints the change, slot, byte
and message counts below).

One run: a replica has applied the delta workload's 1,000 mutations to
the base set, logging each change with `sync_record` (728 of them change
the 1,000-entry set, 767 the 100,000-entry one; a removal of an absent
element is not a change). Its whole log is then shipped to a replica
that holds the base, in messages of at most 1,400 bytes: `sync_send`,
`sync_receive` (the validating scan, each delta applied in place and
logged again for the receiver's own neighbors), `sync_ack_encode`,
`sync_ack`, until everything is acknowledged. The setup checks that the
receiver ends byte-equal to the sender.

| Workload | Changes | Messages | Oak ns/change | Go ns/change | Oak / Go | Message bytes/change | Log bytes/change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `crdt/sync_ship_1k` | 728 | 4 | 387 | 269 | 1.44× | 6.96 | 31.8 |
| `crdt/sync_ship_100k` | 767 | 5 | 26,198 | 24,046 | 1.09× | 9.09 | 32.9 |

The Go side (`goref/crdt_sync.go`) is the same protocol over the
slice-based dot store of `goref/crdt.go`, not an independent design; its
checksum covers the receiver's state, the bytes and messages sent and the
receiver's log, so it equals Oak's only if every message does.

What the numbers say:

- **Memory.** A logged change is 1.32 slots of 24 bytes on average: its
  new entry or its removed one, and both for an add that replaces an
  entry. The log holds a change until every neighbor has acknowledged it.
- **Bytes.** A record is its head (1 byte), and per entry the key (2
  bytes at 1,000 entries, 3 at 100,000), the actor (1) and the sequence
  number (1 or 2): 7 to 9 bytes per change, against 16 per entry in
  memory. The header and the acknowledgement are 10 bytes per message.
- **Time at 100,000 entries** is the element moves of a dense array:
  `crdt/orset_delta_100k` applies the same deltas with `dots_apply_delta`
  and no protocol at 19.2 µs per delta, of which three in four change the
  store, which is 25 µs per change.
- **Time at 1,000 entries** is where the protocol shows. Applying the
  deltas alone is 210 ns per delta in Oak and 158 in Go (the rows above),
  about 290 and 220 per change; the layer adds about 100 ns per change in
  Oak and 50 in Go. Oak reads each record four times (the validating
  scan, the fit check, the application, the copy into the log) where the
  Go twin reads it twice, and sizes each record before writing it; one of
  the four could be removed by logging during application, and was not,
  to keep the check that precedes the first store a function of its own
  (`sync_fits`, whose frame is what `sync_receive_failure_frame` rests
  on).

### crdt canonical encoding, 2026-11-29

The encoding of `stdlib/crdt_codec.oak` (`docs/spec/106-crdt.md` section
14) on the same machine and toolchain, scale 1, 9 samples, load average
near 67 from unrelated jobs while it ran. The table gives the **minimum**
over the samples of each side; the medians the driver printed were up to
five times the minimum for single rows (`decode_seq_typed_100k`: 85.6
ns against 17.2). Rerun on a quiet machine before quoting:
`python3 benchmarks/stdlib/run.py --only crdt/encode --samples 9 --output results/crdt-encode.json`
and the same with `crdt/decode`.

| Workload | Encoded bytes/element | In memory | Oak ns/element | Go ns/element | Oak / Go |
| --- | ---: | ---: | ---: | ---: | ---: |
| `crdt/encode_gset_100k` | 1.00 | 8 | 2.18 | 2.17 | 1.00× |
| `crdt/decode_gset_100k` | 1.00 | 8 | 2.37 | 3.93 | 0.60× |
| `crdt/encode_orset_100k` | 4.01 | 16 | 5.99 | 6.97 | 0.86× |
| `crdt/decode_orset_100k` | 4.01 | 16 | 11.10 | 14.98 | 0.74× |
| `crdt/encode_seq_typed_100k` | 3.88 | 40 | 19.83 | 18.83 | 1.05× |
| `crdt/decode_seq_typed_100k` | 3.88 | 40 | 17.18 | 15.36 | 1.12× |
| `crdt/encode_seq_edited_1k` | 8.51 | 40 | 73.46 | 79.74 | 0.92× |
| `crdt/decode_seq_edited_1k` | 8.51 | 40 | 28.72 | 30.48 | 0.94× |

An element is a set element, a dot-store entry or a sequence node. Encode
is the whole call: the validity check (`gset_valid`, `dots_valid`,
`seq_valid`), the size pass and the write. Decode is the validating scan
and the fill. The Go side (`goref/crdt_codec.go`) is the same algorithms
over slices with `encoding/binary`, not an independent design; it is a
third implementation of the format (after the package and the test's Go
codec) and its bytes equal Oak's on every run, by the checksum.

What the bytes are:

- **G-Set**: the keys are 1 to 4 apart, so every gap is one byte. A set of
  random 64-bit keys would be nine to ten bytes per element.
- **Dot store**: per entry a key delta (1 byte here), the dot's actor (1)
  and its sequence number (2 for most: each of six actors issued about
  16,700). The eight-byte vector words are 64 bytes in 401,011.
- **Typed sequence**: 1.03 bytes of structure per node (the link; the
  nodes at the 1,563 run boundaries name a parent far away in id order
  and take three) and 2.85 of value (the values are 1,000 to
  101,000). Text with one-byte values would be about 2 bytes per
  character.
- **Edited sequence**: 2.27 bytes of structure per node (links 1.89,
  right origins 0.38) and 6.23 of value: the benchmark's edits carry
  63-bit values, which are nine bytes each.

What the times say:

- Decoding is two passes over the bytes and costs 2.4 ns per one-byte
  element, 11 ns per three-integer entry, 17 to 29 ns per node.
- Encoding a sequence is the slow row. Typed text is 20 ns per node for
  three passes over 40-byte records. The edited document is 73 ns per
  node because a parent or a right origin that is not the previous node
  is found by binary search, in `seq_valid`, in the size pass and in the
  write pass; folding the validity check into the size pass would remove
  one of the three and was not done, to keep `seq_valid` the one
  statement of validity.

Counted on these corpora, not built: run-length coding of the link column
would save 0.95 bytes per node on the typed document (100,000 links in
3,126 runs) and next to nothing on the edited one (2,531 links in 1,926
runs).

Not measured: the automerge-perf trace (as for the sequence above), states
with large clouds, and encodings above a few megabytes.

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

## Probabilistic filters, 2026-11-29

`probabilistic/filters` (stdlib/probabilistic/filters*.oak) against the same
algorithms written over Go slices (`goref/probabilistic_filters.go`; every
count must be identical, and is) and against the flat `filters` package's
Bloom filter (`legacy_` rows, Oak only). Apple M4 Max (16 MiB L2 per
performance cluster, no L3), macOS 26.3, Apple clang 21.0.0 `-O2`, Go
1.27.1, scale 1.0, seven samples per backend. Raw data:
[probabilistic-filters-2026-11-29-m4max.json](probabilistic-filters-2026-11-29-m4max.json).

**Read this before the numbers.** The machine was running several other
build and proof jobs during the run (load average between 150 and 240 on
16 cores). The `_l2` workloads (750,000 keys) were stable between samples
and their minima are usable. The `_mem` workloads (24,000,000 keys, every
filter beyond the cache) depend on memory bandwidth that the other jobs
were consuming; their samples vary by a factor of two to three, the Oak and
Go sides ran minutes apart, and the Oak / Go column for `_mem` rows is not a
meaningful comparison. They are recorded as measured, not as a baseline; a
run on an idle machine should replace them. Count is the wrapper's result:
keys stored, keys reported present (for `_miss` rows the number of false
positives out of the same number of absent keys), keys removed, keys built
over. Add and build rows include clearing the storage; remove rows include
restoring the filled filter with `memcpy`.

| Workload | Oak median ns/key | Oak min | Go median | Go min | Oak / Go (minima) | Count | Bits per key |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| blocked_add_l2 | 3.54 | 3.49 | 6.72 | 6.66 | 0.52× | 750000 | 12.00 |
| blocked_add_mem | 54.44 | 38.62 | 22.54 | 18.07 | 2.14× | 24000000 | 12.00 |
| blocked_hit_l2 | 3.63 | 3.62 | 11.43 | 7.87 | 0.46× | 750000 | 12.00 |
| blocked_hit_mem | 50.33 | 31.60 | 30.94 | 26.21 | 1.21× | 24000000 | 12.00 |
| blocked_miss_l2 | 3.96 | 3.91 | 7.92 | 7.90 | 0.49× | 3138 | 12.00 |
| blocked_miss_mem | 64.88 | 46.00 | 34.95 | 27.13 | 1.70× | 101121 | 12.00 |
| bloom_add_l2 | 8.61 | 8.10 | 11.54 | 11.50 | 0.70× | 750000 | 12.00 |
| bloom_add_mem | 57.78 | 35.31 | 38.38 | 34.87 | 1.01× | 24000000 | 12.00 |
| bloom_hit_l2 | 8.31 | 8.25 | 11.08 | 10.38 | 0.79× | 750000 | 12.00 |
| bloom_hit_mem | 74.27 | 64.09 | 51.38 | 41.67 | 1.54× | 24000000 | 12.00 |
| bloom_miss_l2 | 8.85 | 7.61 | 11.11 | 11.04 | 0.69× | 2276 | 12.00 |
| bloom_miss_mem | 122.69 | 44.91 | 37.69 | 32.69 | 1.37× | 75284 | 12.00 |
| counting_add_l2 | 13.51 | 12.49 | 14.07 | 14.02 | 0.89× | 750000 | 48.00 |
| counting_add_mem | 137.03 | 104.10 | 90.34 | 81.41 | 1.28× | 24000000 | 48.00 |
| counting_hit_l2 | 11.68 | 11.53 | 15.44 | 14.53 | 0.79× | 750000 | 48.00 |
| counting_hit_mem | 133.90 | 115.30 | 73.57 | 66.58 | 1.73× | 24000000 | 48.00 |
| counting_miss_l2 | 12.81 | 11.63 | 15.15 | 13.88 | 0.84× | 2287 | 48.00 |
| counting_miss_mem | 166.46 | 131.04 | 68.88 | 62.80 | 2.09× | 75992 | 48.00 |
| counting_remove_l2 | 13.75 | 13.75 | 18.17 | 15.56 | 0.88× | 750000 | 48.00 |
| counting_remove_mem | 232.70 | 189.38 | 95.64 | 79.54 | 2.38× | 24000000 | 48.00 |
| cuckoo_add_l2 | 16.36 | 15.65 | 24.01 | 19.44 | 0.81× | 750000 | 22.37 |
| cuckoo_add_mem | 166.15 | 115.90 | 65.31 | 49.59 | 2.34× | 24000000 | 22.37 |
| cuckoo_hit_l2 | 3.89 | 3.83 | 5.22 | 4.94 | 0.78× | 750000 | 22.37 |
| cuckoo_hit_mem | 72.33 | 39.97 | 25.26 | 20.82 | 1.92× | 24000000 | 22.37 |
| cuckoo_miss_l2 | 4.42 | 4.33 | 5.17 | 5.09 | 0.85× | 68 | 22.37 |
| cuckoo_miss_mem | 60.24 | 29.71 | 23.03 | 21.89 | 1.36× | 1943 | 22.37 |
| cuckoo_remove_l2 | 9.62 | 9.56 | 20.60 | 20.02 | 0.48× | 750000 | 22.37 |
| cuckoo_remove_mem | 90.18 | 65.97 | 38.74 | 35.08 | 1.88× | 24000000 | 22.37 |
| legacy_blocked_add_l2 | 37.50 | 33.23 | — | — | — | 749025 | 12.00 |
| legacy_blocked_add_mem | 59.29 | 53.69 | — | — | — | 23968667 | 12.00 |
| legacy_blocked_hit_l2 | 13.17 | 11.95 | — | — | — | 750000 | 12.00 |
| legacy_blocked_hit_mem | 32.46 | 29.72 | — | — | — | 24000000 | 12.00 |
| legacy_blocked_miss_l2 | 20.94 | 20.46 | — | — | — | 4308 | 12.00 |
| legacy_blocked_miss_mem | 31.60 | 29.19 | — | — | — | 135887 | 12.00 |
| legacy_bloom_add_l2 | 35.45 | 35.26 | — | — | — | 749648 | 12.00 |
| legacy_bloom_add_mem | 83.54 | 75.96 | — | — | — | 23989008 | 12.00 |
| legacy_bloom_hit_l2 | 14.03 | 14.02 | — | — | — | 750000 | 12.00 |
| legacy_bloom_hit_mem | 35.18 | 30.20 | — | — | — | 24000000 | 12.00 |
| legacy_bloom_miss_l2 | 27.22 | 27.03 | — | — | — | 2369 | 12.00 |
| legacy_bloom_miss_mem | 58.86 | 50.54 | — | — | — | 75586 | 12.00 |
| quotient_add_l2 | 21.43 | 21.04 | 47.83 | 22.53 | 0.93× | 750000 | 22.37 |
| quotient_add_mem | 121.51 | 106.32 | 62.14 | 50.25 | 2.12× | 24000000 | 22.37 |
| quotient_hit_l2 | 41.84 | 41.33 | 58.26 | 38.91 | 1.06× | 750000 | 22.37 |
| quotient_hit_mem | 189.69 | 154.51 | 88.98 | 76.15 | 2.03× | 24000000 | 22.37 |
| quotient_miss_l2 | 159.32 | 34.73 | 40.29 | 33.51 | 1.04× | 67 | 22.37 |
| quotient_miss_mem | 147.10 | 107.40 | 80.15 | 53.84 | 1.99× | 2068 | 22.37 |
| quotient_remove_l2 | 26.84 | 25.25 | 32.83 | 31.63 | 0.80× | 750000 | 22.37 |
| quotient_remove_mem | 173.32 | 97.29 | 71.16 | 63.50 | 1.53× | 24000000 | 22.37 |
| xor16_build_l2 | 145.96 | 39.87 | 134.88 | 49.85 | 0.80× | 750000 | 19.68 |
| xor16_build_mem | 120.65 | 111.90 | 171.34 | 140.29 | 0.80× | 24000000 | 19.68 |
| xor16_hit_l2 | 3.84 | 3.06 | 4.75 | 4.69 | 0.65× | 750000 | 19.68 |
| xor16_hit_mem | 9.32 | 8.49 | 28.86 | 21.42 | 0.40× | 24000000 | 19.68 |
| xor16_miss_l2 | 3.12 | 3.08 | 4.69 | 4.64 | 0.66× | 10 | 19.68 |
| xor16_miss_mem | 21.54 | 9.68 | 29.67 | 22.26 | 0.44× | 392 | 19.68 |
| xor8_build_l2 | 235.25 | 40.11 | 44.11 | 43.80 | 0.92× | 750000 | 9.84 |
| xor8_build_mem | 296.50 | 252.19 | 276.54 | 237.34 | 1.06× | 24000000 | 9.84 |
| xor8_hit_l2 | 2.65 | 2.64 | 5.59 | 4.74 | 0.56× | 750000 | 9.84 |
| xor8_hit_mem | 23.22 | 15.82 | 19.07 | 14.73 | 1.07× | 24000000 | 9.84 |
| xor8_miss_l2 | 2.68 | 2.60 | 5.15 | 4.69 | 0.55× | 2940 | 9.84 |
| xor8_miss_mem | 18.31 | 8.53 | 29.41 | 16.87 | 0.51× | 93953 | 9.84 |

Measured false-positive rates from the `_miss` counts (750,000 and
24,000,000 absent keys) against the expectation: Bloom at 12 bits per key
and 8 probes 0.303% and 0.314% (theory 0.314%); blocked Bloom at 12 bits
0.418% and 0.421% (0.422%); counting Bloom 0.305% and 0.317% (0.314%);
cuckoo at 71.5% load 0.0091% and 0.0081% (0.0087%); quotient at 71.5% load
and 13 remainder bits 0.0089% and 0.0086% (0.0087%); xor8 0.392% and 0.391%
(0.391%); xor16 0.0013% and 0.0016% (0.0015%).

What the `_l2` rows say. Against the flat `filters` package at the same
bits and probes: Bloom insert 8.1 against 35.3 ns (4.4x), hit 8.3 against
14.0 ns, miss 7.6 against 27.0 ns (3.6x); blocked insert 3.5 against 33.2 ns
(9.5x), hit 3.6 against 12.0 ns, miss 3.9 against 20.5 ns (5.2x). The old
package pays a 64-bit remainder and two mixer calls per probe and, in the
counting case, a quadratic duplicate scan. Against Go the Oak side is
between 0.45x and 1.06x on every `_l2` row (minima). Xor queries are the fastest
(2.6 ns), then blocked Bloom and cuckoo (3.5 to 4.4 ns), classic Bloom
(8 ns), counting Bloom (12 ns); the quotient filter's lookups walk a
cluster through data-dependent branches and cost 35 to 41 ns at 71.5% load.

Optimizations made from measurements (the same bridge, minima over seven to
nine samples, same loaded machine, so indicative):

| Change | Workload | Before ns/key | After ns/key |
| --- | --- | ---: | ---: |
| `bloom_contains` without the early exit (all probes, no data-dependent branch) | `bloom_miss_l2` | 18.0 | 8.3 |
| | `bloom_miss_mem` | 64.2 | 19.7 |
| `blocked_add` no longer computes whether the key was new | `blocked_add_l2` | 8.0 | 4.4 |
| | `blocked_add_mem` | 70.3 | 32.5 |
| `counting_contains` by borrow accumulation instead of an early exit | `counting_miss_l2` | 21.3 | 12.7 |
| | `counting_miss_mem` | 61.3 | 36.2 |
| `counting_remove` advances the probe sequence unconditionally (the address chain no longer depends on the loaded counter) | `counting_remove_l2` | 60.7 | 15.7 |

A C microbenchmark of the blocked insert isolated the second row: with the
"was it new" result the per-key cost on a 36 MiB filter was 38 to 56 ns,
without it 16 to 22 ns; the result adds some fifteen operations that wait on
the cache miss, and the number of keys in flight falls accordingly. That is
why `bloom_add` and `blocked_add` return `.Ok(true)` unconditionally.

Batch forms (validate once; per chunk of 32 keys, first read the words each
key needs into chunk-local arrays, then probe) were built for five
operations and measured against the single-key loop with the same bridge,
minima over five to nine samples. Only the cuckoo query was kept:

| Batch form | `_l2` single / batch ns/key | `_mem` single / batch ns/key | Kept |
| --- | ---: | ---: | --- |
| `cuckoo_contains_batch`, hit | 4.05 / 3.09 | 14.6 / 23.0 (medians 48.0 / 27.5) | yes |
| `cuckoo_contains_batch`, miss | 4.15 / 3.16 | 34.0 / 11.7 | yes |
| blocked Bloom query, hit | 3.97 / 4.66 | 12.0 / 21.5 | no |
| blocked Bloom insert | 3.90 / 4.22 | 10.4 / 15.6 | no |
| Bloom query, hit | 7.55 / 9.19 | 208 / 99 (one noisy run) | no |
| xor8 query, hit | 2.77 / 3.00 | 4.78 / 6.77 | no |

The `_mem` column is from the loaded machine and is not conclusive in
either direction; the `_l2` column is stable. The single-key Bloom, blocked
and xor queries are already branch-free with independent loads, so the
processor overlaps their misses without help, and the batch form only adds
the chunk arrays and the byte per key. Oak has no prefetch primitive, so the
first pass is an early load rather than a hint. The C compiler already
vectorizes `blocked_add`, `blocked_contains` and the union loop with NEON
(checked in the arm64 assembly), so no hand-written vector form was added.

Binary fuse against xor (added after the table above; same bridge and
loaded machine, minima over five to seven samples, Oak only):

| Workload | fuse8 ns/key | xor8 ns/key | fuse8 bits per key | xor8 bits per key |
| --- | ---: | ---: | ---: | ---: |
| build, 750,000 keys | 35.6 | 40.1 | 9.09 | 9.84 |
| hit, 750,000 keys | 3.76 | 2.83 | | |
| miss, 750,000 keys | 3.77 | 2.80 | | |
| build, 24,000,000 keys | 209 | 252 | 9.00 | 9.84 |
| hit, 24,000,000 keys | 8.4 | 15.9 (4.8 in another run) | | |

fuse8 false positives: 2,923 of 750,000 (0.390%) and 94,372 of 24,000,000
(0.393%). The fuse filter is 8% smaller and builds as fast or faster; its
in-cache query is a third slower than xor's because the second and third
indices depend on the first, which itself takes two multiplies (the exact
high half of a 64 by 32 bit product; Oak's `u128` is outside the Lean
extraction's subset). The 24,000,000-key query rows are not conclusive.
No C transcription of the reference implementations was added to the
bridge, and there is no Go twin for the fuse rows.

## Concurrent Bloom filters, thread scaling, 2026-11-30

`bloom_add_shared`, `bloom_contains_shared` and `blocked_add_shared`
(`stdlib/probabilistic/filters_concurrent.oak`) on 1 to 12 threads, from
`sh benchmarks/stdlib/concurrent_filters/run.sh`. Each thread works on its
own 2,000,000 keys in one filter of 288,000,000 bits (36 MiB, 12 bits per
key at twelve threads, 8 probes), beyond the cache. Apple M4 Max (12
performance and 4 efficiency cores, 128-byte cache lines), Apple clang
21.0.0 `-O2`, Go 1.27.1. Figures are million keys per second over all
threads, the best of five samples.

**The machine was under heavy unrelated load (load average 100 to 150 on
16 cores) and the twelve threads compete with it, so read the shape of each
row, not the absolute numbers; a rerun on an idle machine should replace
them.** The Go twin (`[]atomic.Uint64` with `Or`) ends every workload with
the same number of set bits as the Oak side.

| Workload | 1 | 2 | 4 | 8 | 12 threads |
| --- | ---: | ---: | ---: | ---: | ---: |
| Oak `bloom_add_shared`, new keys | 32.0 | 57.2 | 64.3 | 70.7 | 85.2 |
| Oak, load-and-skip variant (not shipped), new keys | 25.0 | 42.7 | 38.4 | 57.3 | 62.8 |
| Oak mixed: one insert, three queries per key | 9.0 | 15.5 | 25.1 | 33.9 | 32.7 |
| Oak `blocked_add_shared`, new keys | 41.6 | 82.9 | 136.2 | 232.0 | 295.0 |
| Oak plain `bloom_add` under one pthread mutex | 29.0 | 20.0 | 13.2 | 10.5 | 10.0 |
| Oak plain `bloom_add`, one thread, no lock | 52.1 | | | | |
| Oak `bloom_add_shared`, keys already present | 34.1 | 14.7 | 39.3 | 56.6 | 55.9 |
| Oak, load-and-skip variant, keys already present | 51.2 | 103.6 | 185.5 | 356.0 | 382.4 |
| Oak `bloom_contains_shared` then add if absent, keys already present | 33.5 | 79.3 | 153.1 | 299.9 | 406.1 |
| Go `atomic.Uint64.Or`, new keys | 8.1 | 19.0 | 26.4 | 37.7 | 35.5 |
| Go, load-and-skip variant, new keys | 8.0 | 19.4 | 35.3 | 51.2 | 58.3 |
| Go mixed | 6.2 | 9.9 | 14.8 | 3.6 | 7.4 |
| Go plain filter under `sync.Mutex` | 4.0 | 4.5 | 3.7 | 3.7 | 3.6 |

What the shape says:

- The shared classic filter gains with threads but far from linearly
  (2.7x at twelve): every insert takes eight cache lines for writing, and
  the workload is bound by memory, not by the atomics. The blocked filter
  takes one block per insert and scales 7x at twelve threads; it is the
  form to use for concurrent insertion.
- A mutex around the plain filter gets slower with every thread added
  (29 down to 10). The single-thread price of the atomic form against the
  plain filter with no lock is about 1.6x (32 against 52).
- Skipping the fetch-or when a load shows the bit set was the first design
  and is not shipped. On new keys it is slower at every thread count in the
  Oak runs (the load and its branch delay the write); it wins only when the
  keys are already present (382 against 56 at twelve threads), and for that
  workload a caller who asks `bloom_contains_shared` first gets the same
  rate (406) with the unconditional insert. One form of insert, and the
  query for duplicate-heavy streams. In the Go twin the skipping form was
  faster on new keys at four threads and more; the Go rows are noisier
  (the mixed row at eight threads is an outlier) and were not used for the
  decision.
- An earlier run of the same harness, when the shipped insert still had
  the skip, gave the same ordering: unconditional 33 to 86 against skipping
  24 to 50 on new keys, and 75 against 382 on present keys at twelve
  threads.

## Shared version 7 generator, thread scaling

`sh benchmarks/stdlib/uuid_shared/run.sh` (Apple M4 Max, 12 performance and
4 efficiency cores, Apple clang `-O2`): values per second over all threads,
best of five samples of 2,000,000 values per thread at a fixed clock
reading. **The machine was heavily loaded** (load average about 350 from
other jobs), so read the shape, not the absolute rates.

| Threads | `shared_v7` Oak | `mutex_v7_monotonic` Oak | `owned_v7_monotonic` Oak | `shared_v7` Go | mutex Go | owned Go |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 288 M/s | 184 M/s | 185 M/s | 131 M/s | 111 M/s | 136 M/s |
| 2 | 235 M/s | 157 M/s | 322 M/s | 110 M/s | 45 M/s | 242 M/s |
| 4 | 85 M/s | 103 M/s | 697 M/s | 69 M/s | 27 M/s | 185 M/s |
| 8 | 72 M/s | 63 M/s | 1,162 M/s | 48 M/s | 17 M/s | 287 M/s |
| 12 | 69 M/s | 63 M/s | 1,309 M/s | 49 M/s | 15 M/s | 330 M/s |

- One shared word does not scale, and is not meant to: every value is one
  successful compare-exchange on the same cache line, so total throughput
  falls from about 290 M/s on one thread to about 70 M/s on eight or
  twelve. It stays above the 65.5 M/s at which the 16-bit counter starts
  borrowing from the next millisecond.
- Uncontended, the shared generator is faster than `uuid_v7_monotonic`
  (288 against 184 M/s) because it draws one random word, not two, and has
  no record to load and store.
- Against one generator under a mutex it is ahead at 1, 2, 8 and 12
  threads and behind at 4 in this run (85 against 103 M/s); under this load
  that difference is not established either way. What the shared form buys
  over the mutex is that no thread ever waits on a descheduled lock holder,
  not a higher rate.
- A generator per thread scales with the cores (about 7 times at 12
  threads). When per-thread order is enough, that is the one to use; the
  shared generator is for one totally ordered stream of identifiers.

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
3. **`strings/append_u64` 1.08–1.19×** (closed on 2026-11-29 by the
   two-digit table in `strconv`; see the section above) and **`percent_encode` 1.03×**:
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

## Views, 2026-11-29

Machine: Apple M4 Max (12 performance and 4 efficiency cores, 128-byte
cache lines, performance-core L1d 128 KiB and L2 16 MiB), macOS 26.3.1
arm64, Apple clang 21.0.0 `-O2`, Go 1.27.1; scale 1, medians. The
`strided` package was lifted from the ml tensor compiler's `view` package
on this date; these are its first numbers, measured here. They were taken
while the package was still named `view`, so the tables and the result
files say `view/...` where the harness now says `strided/...`; the
workloads are the same.

**Read these with the load in mind.** The machine was shared with other
builds while these ran (a load average above 200 by the second run). The
compute-bound `view/compose` medians moved between 3.5 and 16.7 ns per
operation for Oak across repeated runs, with the Go and C twins moving
with it; the memory-bound workloads were stable. The ratios between
backends within one run, and the orders of magnitude between traversal
orders, are what this section supports. The absolute numbers should be
re-measured on a quiet machine before they are quoted.

First run, seven samples (`view-2026-11-29-m4max.json`), which included an
id-addressed arena form of the operations that has since been removed:

| Workload | Oak ns/item | Go ns/item | Oak / Go time | C reference |
| --- | ---: | ---: | ---: | ---: |
| view/compose | 3.85 | 15.41 | 0.25× | c_struct 7.59 ns/item |
| view/compose_arena (removed) | 7.17 | 17.26 | 0.42× | — |
| view/index_view | 0.39 | 0.52 | 0.76× | c_loop 0.32 ns/item |
| view/index_copy | 0.75 | 1.70 | 0.44× | c_loop 0.46 ns/item |

Second run, nine samples, under heavier load, with the traversal-order
workloads (`view-walk-2026-11-29-m4max.json`; an earlier seven-sample run
of the same workloads is `view-walk-earlier-2026-11-29-m4max.json`):

| Workload | Oak ns/item | Go ns/item | Oak / Go time | C reference |
| --- | ---: | ---: | ---: | ---: |
| view/compose | 16.13 | 42.06 | 0.38× | c_struct 18.0 ns/item |
| view/index_view | 0.41 | 0.49 | 0.83× | c_loop 0.3 ns/item |
| view/index_copy | 0.70 | 1.50 | 0.47× | c_loop 0.5 ns/item |
| view/walk_view_order_64k | 0.42 | 0.54 | 0.77× | c_loop 0.3 ns/item |
| view/walk_memory_order_64k | 0.41 | 0.55 | 0.74× | c_loop 0.1 ns/item |
| view/walk_view_order_4m | 2.78 | 3.01 | 0.92× | c_loop 2.5 ns/item |
| view/walk_memory_order_4m | 0.37 | 0.95 | 0.39× | c_loop 0.1 ns/item |
| view/walk_view_order_64m | 5.36 | 9.30 | 0.58× | c_loop 5.4 ns/item |
| view/walk_memory_order_64m | 0.45 | 0.54 | 0.84× | c_loop 0.1 ns/item |

An item of `compose` is one movement operation (a chain is sixteen: four
rounds of `permute`, `shrink`, `expand`, `shrink`, every parameter a
function of the chain counter); an item of the other workloads is one
element read.

What the numbers say.

- A movement operation on a `strided.Strided` value, with its checks and the
  `Result` it returns, is a few nanoseconds, and Oak was the fastest of
  the three backends in every run: the compiler keeps the ten scalar
  fields in registers where the hand-written C struct with `s[4]`/`t[4]`
  arrays spills them.
- **Values, not ids.** The arena form cost 1.9 times the value form on the
  same chain in the one run that measured both: every operation loaded
  its source from a slot and stored its result to one. It was not faster,
  and it was a second spelling of `array_list` over `Strided` values, so
  it was removed.
- **Reading through a view beats copying it**, 1.7 to 1.9 times in both
  runs, as it must: both pay the same strided walk, and the copy pays a
  second pass.
- **Traversal order is the cost that remains.** In view order the inner
  axis of the transpose strides `n` elements. At 64 KiB the two orders
  cost the same (0.42 against 0.41 ns): everything is in the first-level
  cache. At 4 MiB view order is 7.5 times memory order (2.78 against
  0.37 ns; 3.6 times in the earlier run), and at 64 MiB twelve times
  (5.36 against 0.45; 16.6 times in the earlier run). The bare C loop
  shows the same cliff (2.5 and 5.4 ns in view order), so this is the
  memory hierarchy, not the package. Guidance: iterate with the
  smallest-stride axis innermost; when the consumer's order is fixed,
  tile.
- **The distance to the ceiling in memory order is the bounds check.** In
  memory order the unchecked C loop vectorizes and reaches 0.1 ns per
  element; Oak stays at about 0.4 because `data[strided.address(...)]`
  checks every read, and the C compiler will not vectorize across the
  check. A run-at-a-time read (one check per contiguous run, then an
  unchecked vector loop) would close that gap. It is not in the package:
  it was not built, so it was not measured.

`reshape` is not in the chain: it is the one operation with a loop, and
the C reference would need its own implementation of the regrouping walk.

## Intrusive containers, 2026-11-29

Workloads `intrusive/*` and `intrusive_layout/*` (the `intrusive` package,
`stdlib/intrusive*.oak`), run with

```sh
python3 benchmarks/stdlib/run.py --output benchmarks/stdlib/intrusive-2026-11-29-m4max.json --samples 9 --only intrusive
```

Machine: Apple M4 Max (12 performance + 4 efficiency cores, 64 GB,
128-byte cache lines, performance-core L1d 128 KiB, L2 16 MiB), macOS
26.3.1, Apple clang 21.0.0 `-O2`, Go 1.27.1, scale 1.0, nine samples per
backend. Raw data: [intrusive-2026-11-29-m4max.json](intrusive-2026-11-29-m4max.json).

**Read these numbers with the load in mind.** The machine was running four
other agents' builds, test suites and benchmarks for the whole run (load
average between 70 and 270 on 16 cores). The table therefore reports the
**minimum** of the nine samples beside the median, and ratios are of
minima. Cache-resident rows (the `_1k` rows, list push/pop/splice) repeat
to within a few percent. Rows whose data exceeds L2 (1M elements and
above) moved by a factor of two to three between runs with the memory
traffic of the other processes: the same operation, `tree_find` over the
same 1M-element tree, has a minimum of 270 ns in `intrusive/rb_find_1m`
and 782 ns in `intrusive_layout/search_1m`. Treat every 100k/1M figure as
an upper bound and rerun on a quiet machine before quoting one.

Size classes: 1k elements (24 KiB of tree hooks, fits L1; 1,000 rounds),
100k (2.4 MiB, fits L2; 10 rounds), 1M (24 MiB of tree hooks, 16 MiB of
hash hooks plus 4 MiB of buckets, exceeds L2; one round). An item is one
operation (one push and pop, one insert, one find, one insert and erase
pair for `insert_erase`, one splice, one timer event).

Backends: `oak` is the package. `c_*` are pointer-linked references in
the bridge compiled in the same translation unit: a `list_head`-style
list, a red-black tree (the same bottom-up CLRS algorithm with a header
node, in Linux's `rb_node` layout: color in the parent pointer, 24 bytes
of links plus the key, 32-byte nodes; not a port of `lib/rbtree.c`), an
`hlist`-style chained hash set, and an array binary heap with position
back-references. `go` is the same index-linked structure written by hand
in Go (the standard library has none), `go_container` is `container/list`,
`go_map` the built-in map, and the heap rows' `go` is `container/heap`
with an index back-reference. `oak_legacy` is the flat prelude's
`dlist_*` and `min_heap_*`. In `intrusive_layout` the other backends are
the variant under test and must return the same checksum as `oak`.

| Workload | Backend | min ns/item | median ns/item | min / oak min |
| --- | --- | ---: | ---: | ---: |
| intrusive/hash_find | oak | 30.71 | 32.91 | 1.00 |
| intrusive/hash_find | c_hlist | 31.16 | 33.80 | 1.01 |
| intrusive/hash_find | go | 37.04 | 39.69 | 1.21 |
| intrusive/hash_find | go_map | 30.68 | 32.36 | 1.00 |
| intrusive/hash_find_100k | oak | 14.06 | 15.01 | 1.00 |
| intrusive/hash_find_100k | c_hlist | 15.46 | 16.29 | 1.10 |
| intrusive/hash_find_1k | oak | 1.50 | 1.54 | 1.00 |
| intrusive/hash_find_1k | c_hlist | 1.41 | 1.51 | 0.94 |
| intrusive/hash_insert | oak | 9.59 | 10.43 | 1.00 |
| intrusive/hash_insert | c_hlist | 10.74 | 11.54 | 1.12 |
| intrusive/hash_insert | go | 12.99 | 15.77 | 1.35 |
| intrusive/hash_insert | go_map | 67.53 | 99.34 | 7.04 |
| intrusive/hash_insert_erase | oak | 16.00 | 16.58 | 1.00 |
| intrusive/hash_insert_erase | c_hlist | 15.92 | 16.58 | 1.00 |
| intrusive/hash_insert_erase | go | 21.33 | 22.46 | 1.33 |
| intrusive/hash_insert_erase | go_map | 192.16 | 252.77 | 12.01 |
| intrusive/heap_decrease | oak | 153.18 | 170.54 | 1.00 |
| intrusive/heap_decrease | c_heap | 153.93 | 185.85 | 1.00 |
| intrusive/heap_decrease | go | 431.85 | 497.26 | 2.82 |
| intrusive/heap_push_pop | oak | 143.91 | 160.78 | 1.00 |
| intrusive/heap_push_pop | c_heap | 148.49 | 162.27 | 1.03 |
| intrusive/heap_push_pop | go | 387.14 | 476.17 | 2.69 |
| intrusive/heap_push_pop | oak_legacy | 145.51 | 168.41 | 1.01 |
| intrusive/list_erase | oak | 19.31 | 22.16 | 1.00 |
| intrusive/list_erase | c_list_head | 36.87 | 44.64 | 1.91 |
| intrusive/list_erase | go | 19.53 | 24.55 | 1.01 |
| intrusive/list_erase | go_container | 141.98 | 148.41 | 7.35 |
| intrusive/list_erase | oak_legacy | 57.42 | 66.03 | 2.97 |
| intrusive/list_push_pop | oak | 1.99 | 2.02 | 1.00 |
| intrusive/list_push_pop | c_list_head | 3.10 | 3.47 | 1.56 |
| intrusive/list_push_pop | go | 4.58 | 4.63 | 2.30 |
| intrusive/list_push_pop | go_container | 22.02 | 29.25 | 11.07 |
| intrusive/list_push_pop | oak_legacy | 15.43 | 15.58 | 7.76 |
| intrusive/list_sort | oak | 200.83 | 216.29 | 1.00 |
| intrusive/list_sort | go | 315.55 | 321.99 | 1.57 |
| intrusive/list_splice | oak | 1.04 | 1.04 | 1.00 |
| intrusive/list_splice | c_list_head | 0.71 | 0.72 | 0.68 |
| intrusive/list_splice | go | 1.14 | 1.15 | 1.10 |
| intrusive/rb_find_100k | oak | 112.29 | 125.55 | 1.00 |
| intrusive/rb_find_100k | c_rbtree | 78.50 | 87.43 | 0.70 |
| intrusive/rb_find_100k | go | 178.74 | 276.54 | 1.59 |
| intrusive/rb_find_1k | oak | 18.91 | 19.12 | 1.00 |
| intrusive/rb_find_1k | c_rbtree | 9.82 | 10.52 | 0.52 |
| intrusive/rb_find_1k | go | 13.10 | 13.40 | 0.69 |
| intrusive/rb_find_1m | oak | 269.88 | 288.33 | 1.00 |
| intrusive/rb_find_1m | c_rbtree | 206.19 | 246.55 | 0.76 |
| intrusive/rb_find_1m | go | 607.24 | 677.82 | 2.25 |
| intrusive/rb_insert_100k | oak | 140.63 | 153.21 | 1.00 |
| intrusive/rb_insert_100k | c_rbtree | 91.09 | 97.77 | 0.65 |
| intrusive/rb_insert_100k | go | 170.67 | 283.37 | 1.21 |
| intrusive/rb_insert_1k | oak | 29.83 | 31.10 | 1.00 |
| intrusive/rb_insert_1k | c_rbtree | 14.64 | 15.88 | 0.49 |
| intrusive/rb_insert_1k | go | 21.01 | 21.10 | 0.70 |
| intrusive/rb_insert_1m | oak | 334.18 | 363.83 | 1.00 |
| intrusive/rb_insert_1m | c_rbtree | 226.07 | 254.74 | 0.68 |
| intrusive/rb_insert_1m | go | 374.62 | 412.87 | 1.12 |
| intrusive/rb_insert_erase_100k | oak | 180.47 | 197.60 | 1.00 |
| intrusive/rb_insert_erase_100k | c_rbtree | 122.24 | 136.03 | 0.68 |
| intrusive/rb_insert_erase_100k | go | 228.10 | 286.66 | 1.26 |
| intrusive/rb_insert_erase_1k | oak | 41.29 | 41.97 | 1.00 |
| intrusive/rb_insert_erase_1k | c_rbtree | 23.18 | 23.42 | 0.56 |
| intrusive/rb_insert_erase_1k | go | 32.78 | 33.99 | 0.79 |
| intrusive/rb_insert_erase_1m | oak | 412.46 | 502.98 | 1.00 |
| intrusive/rb_insert_erase_1m | c_rbtree | 295.43 | 333.57 | 0.72 |
| intrusive/rb_insert_erase_1m | go | 496.56 | 697.31 | 1.20 |
| intrusive/rb_scan_1k | oak | 7.03 | 8.55 | 1.00 |
| intrusive/rb_scan_1k | c_rbtree | 3.13 | 3.77 | 0.44 |
| intrusive/rb_scan_1k | go | 6.71 | 6.73 | 0.96 |
| intrusive/rb_scan_1m | oak | 92.33 | 101.15 | 1.00 |
| intrusive/rb_scan_1m | c_rbtree | 68.34 | 76.00 | 0.74 |
| intrusive/rb_scan_1m | go | 78.90 | 99.06 | 0.85 |
| intrusive/rb_sorted_find_1k | oak | 17.78 | 19.39 | 1.00 |
| intrusive/rb_sorted_find_1k | c_rbtree | 9.82 | 10.70 | 0.55 |
| intrusive/rb_sorted_find_1k | go | 13.15 | 13.37 | 0.74 |
| intrusive/rb_sorted_find_1m | oak | 432.57 | 460.43 | 1.00 |
| intrusive/rb_sorted_find_1m | c_rbtree | 399.10 | 434.28 | 0.92 |
| intrusive/rb_sorted_find_1m | go | 575.08 | 602.94 | 1.33 |
| intrusive/rb_sorted_insert_1k | oak | 65.85 | 72.53 | 1.00 |
| intrusive/rb_sorted_insert_1k | c_rbtree | 35.30 | 39.04 | 0.54 |
| intrusive/rb_sorted_insert_1k | go | 47.71 | 48.85 | 0.72 |
| intrusive/rb_sorted_insert_1m | oak | 283.71 | 329.47 | 1.00 |
| intrusive/rb_sorted_insert_1m | c_rbtree | 259.07 | 307.18 | 0.91 |
| intrusive/rb_sorted_insert_1m | go | 186.63 | 194.57 | 0.66 |
| intrusive_layout/hash_rehash_all | oak | 23.76 | 29.12 | 1.00 |
| intrusive_layout/heap_fill | oak | 11.82 | 11.93 | 1.00 |
| intrusive_layout/heap_fill | oak_heap_build | 8.06 | 8.34 | 0.68 |
| intrusive_layout/heap_push_pop | oak | 152.41 | 230.94 | 1.00 |
| intrusive_layout/heap_push_pop | c_heap_4ary | 120.48 | 140.71 | 0.79 |
| intrusive_layout/heap_push_pop | c_plain_heap | 79.76 | 101.76 | 0.52 |
| intrusive_layout/list_churn_p16 | oak | 4.00 | 4.26 | 1.00 |
| intrusive_layout/list_churn_p16 | oak_embedded | 5.07 | 5.83 | 1.27 |
| intrusive_layout/list_churn_p256 | oak | 3.66 | 3.79 | 1.00 |
| intrusive_layout/list_churn_p256 | oak_embedded | 12.04 | 12.52 | 3.29 |
| intrusive_layout/list_churn_p64 | oak | 3.71 | 3.98 | 1.00 |
| intrusive_layout/list_churn_p64 | oak_embedded | 9.27 | 9.92 | 2.50 |
| intrusive_layout/list_clear | oak | 0.58 | 0.64 | 1.00 |
| intrusive_layout/list_clear | oak_clear_unlink | 1.36 | 1.45 | 2.34 |
| intrusive_layout/list_traverse_p16 | oak | 24.45 | 31.82 | 1.00 |
| intrusive_layout/list_traverse_p16 | oak_embedded | 80.58 | 91.41 | 3.30 |
| intrusive_layout/list_traverse_p256 | oak | 21.66 | 28.65 | 1.00 |
| intrusive_layout/list_traverse_p256 | oak_embedded | 117.47 | 118.59 | 5.42 |
| intrusive_layout/list_traverse_p64 | oak | 18.00 | 31.01 | 1.00 |
| intrusive_layout/list_traverse_p64 | oak_embedded | 111.44 | 115.42 | 6.19 |
| intrusive_layout/list_traverse_read_p16 | oak | 51.91 | 60.93 | 1.00 |
| intrusive_layout/list_traverse_read_p16 | oak_embedded | 85.01 | 91.79 | 1.64 |
| intrusive_layout/list_traverse_read_p256 | oak | 41.46 | 59.27 | 1.00 |
| intrusive_layout/list_traverse_read_p256 | oak_embedded | 116.19 | 119.83 | 2.80 |
| intrusive_layout/list_traverse_read_p64 | oak | 44.42 | 61.49 | 1.00 |
| intrusive_layout/list_traverse_read_p64 | oak_embedded | 107.69 | 111.13 | 2.42 |
| intrusive_layout/rb_sorted_fill_1k | oak | 71.55 | 79.60 | 1.00 |
| intrusive_layout/rb_sorted_fill_1k | oak_build_sorted | 7.91 | 8.03 | 0.11 |
| intrusive_layout/rb_sorted_fill_1k | oak_insert_after | 27.76 | 31.35 | 0.39 |
| intrusive_layout/rb_sorted_fill_1m | oak | 317.46 | 350.57 | 1.00 |
| intrusive_layout/rb_sorted_fill_1m | oak_build_sorted | 7.72 | 8.48 | 0.02 |
| intrusive_layout/rb_sorted_fill_1m | oak_insert_after | 114.80 | 130.57 | 0.36 |
| intrusive_layout/search_100k | oak | 369.17 | 557.19 | 1.00 |
| intrusive_layout/search_100k | oak_eytzinger | 148.46 | 236.11 | 0.40 |
| intrusive_layout/search_100k | oak_sorted_span | 116.83 | 211.31 | 0.32 |
| intrusive_layout/search_1k | oak | 17.32 | 18.93 | 1.00 |
| intrusive_layout/search_1k | oak_eytzinger | 9.96 | 13.59 | 0.58 |
| intrusive_layout/search_1k | oak_sorted_span | 10.79 | 43.19 | 0.62 |
| intrusive_layout/search_1m | oak | 781.86 | 985.20 | 1.00 |
| intrusive_layout/search_1m | oak_eytzinger | 100.76 | 475.60 | 0.13 |
| intrusive_layout/search_1m | oak_sorted_span | 68.22 | 271.12 | 0.09 |
| intrusive_layout/timer_churn | oak | 16.47 | 17.35 | 1.00 |
| intrusive_layout/timer_churn | oak_heap | 37.45 | 38.96 | 2.27 |
| intrusive_layout/tree_find_1k_p16 | oak | 15.53 | 16.38 | 1.00 |
| intrusive_layout/tree_find_1k_p16 | c_embedded | 10.54 | 10.97 | 0.68 |
| intrusive_layout/tree_find_1k_p16 | c_soa | 10.71 | 11.43 | 0.69 |
| intrusive_layout/tree_find_1k_p256 | oak | 26.31 | 95.42 | 1.00 |
| intrusive_layout/tree_find_1k_p256 | c_embedded | 44.92 | 93.66 | 1.71 |
| intrusive_layout/tree_find_1k_p256 | c_soa | 40.50 | 79.52 | 1.54 |
| intrusive_layout/tree_find_1k_p64 | oak | 15.20 | 15.53 | 1.00 |
| intrusive_layout/tree_find_1k_p64 | c_embedded | 10.45 | 10.81 | 0.69 |
| intrusive_layout/tree_find_1k_p64 | c_soa | 10.68 | 10.84 | 0.70 |
| intrusive_layout/tree_find_1m_p16 | oak | 282.22 | 297.04 | 1.00 |
| intrusive_layout/tree_find_1m_p16 | c_embedded | 265.53 | 302.45 | 0.94 |
| intrusive_layout/tree_find_1m_p16 | c_soa | 230.11 | 260.41 | 0.82 |
| intrusive_layout/tree_find_1m_p256 | oak | 1294.85 | 1987.14 | 1.00 |
| intrusive_layout/tree_find_1m_p256 | c_embedded | 1383.48 | 2189.74 | 1.07 |
| intrusive_layout/tree_find_1m_p256 | c_soa | 1346.29 | 1626.96 | 1.04 |
| intrusive_layout/tree_find_1m_p64 | oak | 244.74 | 334.54 | 1.00 |
| intrusive_layout/tree_find_1m_p64 | c_embedded | 305.13 | 360.25 | 1.25 |
| intrusive_layout/tree_find_1m_p64 | c_soa | 219.51 | 292.90 | 0.90 |
| intrusive_layout/tree_find_batch_100k | oak | 247.71 | 451.54 | 1.00 |
| intrusive_layout/tree_find_batch_100k | oak_batch | 65.01 | 177.16 | 0.26 |
| intrusive_layout/tree_find_batch_1k | oak | 19.42 | 35.41 | 1.00 |
| intrusive_layout/tree_find_batch_1k | oak_batch | 20.52 | 48.76 | 1.06 |
| intrusive_layout/tree_find_batch_1m | oak | 392.43 | 826.49 | 1.00 |
| intrusive_layout/tree_find_batch_1m | oak_batch | 188.78 | 534.35 | 0.48 |
| intrusive_layout/tree_scan_1m_p16 | oak | 87.89 | 96.33 | 1.00 |
| intrusive_layout/tree_scan_1m_p16 | c_embedded | 88.26 | 104.73 | 1.00 |
| intrusive_layout/tree_scan_1m_p16 | c_soa | 84.67 | 97.02 | 0.96 |
| intrusive_layout/tree_scan_1m_p256 | oak | 261.43 | 428.93 | 1.00 |
| intrusive_layout/tree_scan_1m_p256 | c_embedded | 261.16 | 418.52 | 1.00 |
| intrusive_layout/tree_scan_1m_p256 | c_soa | 108.43 | 396.19 | 0.41 |
| intrusive_layout/tree_scan_1m_p64 | oak | 99.82 | 104.90 | 1.00 |
| intrusive_layout/tree_scan_1m_p64 | c_embedded | 119.27 | 123.46 | 1.19 |
| intrusive_layout/tree_scan_1m_p64 | c_soa | 97.77 | 106.81 | 0.98 |

### Variants measured and then removed

The rows below were measured in the same run on 2026-11-29 from variants
that were then removed from the package because they did not measure
faster than the form that stayed: the AVL tree and the treap (against the
red-black tree), `avl_build_sorted` / `avl_insert_after` (removed with
the AVL tree), and `hash_find_batch` (against a loop of `hash_find`).
They cannot be reproduced from the tree; the committed JSON is the raw
record. The `oak` and `oak_open_addressing` backends of the
`hash_find_batch_*` rows remain as `intrusive_layout/hash_find_open_*`.

| Workload | Backend | min ns/item | median ns/item | min / oak min |
| --- | --- | ---: | ---: | ---: |
| intrusive/avl_find_100k | oak | 130.17 | 329.71 | 1.00 |
| intrusive/avl_find_1k | oak | 17.16 | 17.79 | 1.00 |
| intrusive/avl_find_1m | oak | 319.09 | 326.93 | 1.00 |
| intrusive/avl_insert_100k | oak | 180.66 | 202.09 | 1.00 |
| intrusive/avl_insert_1k | oak | 40.26 | 40.69 | 1.00 |
| intrusive/avl_insert_1m | oak | 560.31 | 627.76 | 1.00 |
| intrusive/avl_insert_erase_100k | oak | 234.76 | 264.69 | 1.00 |
| intrusive/avl_insert_erase_1k | oak | 51.31 | 54.55 | 1.00 |
| intrusive/avl_insert_erase_1m | oak | 538.28 | 605.04 | 1.00 |
| intrusive/treap_find_100k | oak | 220.17 | 232.19 | 1.00 |
| intrusive/treap_find_1k | oak | 26.18 | 26.50 | 1.00 |
| intrusive/treap_find_1m | oak | 752.80 | 821.44 | 1.00 |
| intrusive/treap_insert_100k | oak | 224.90 | 269.84 | 1.00 |
| intrusive/treap_insert_1k | oak | 46.14 | 48.04 | 1.00 |
| intrusive/treap_insert_1m | oak | 642.18 | 788.23 | 1.00 |
| intrusive/treap_insert_erase_100k | oak | 250.16 | 271.18 | 1.00 |
| intrusive/treap_insert_erase_1k | oak | 53.94 | 54.97 | 1.00 |
| intrusive/treap_insert_erase_1m | oak | 721.97 | 817.71 | 1.00 |
| intrusive_layout/avl_sorted_fill_1k | oak | 51.52 | 53.22 | 1.00 |
| intrusive_layout/avl_sorted_fill_1k | oak_build_sorted | 7.22 | 7.92 | 0.14 |
| intrusive_layout/avl_sorted_fill_1k | oak_insert_after | 23.14 | 24.13 | 0.45 |
| intrusive_layout/avl_sorted_fill_1m | oak | 155.77 | 178.10 | 1.00 |
| intrusive_layout/avl_sorted_fill_1m | oak_build_sorted | 8.44 | 9.06 | 0.05 |
| intrusive_layout/avl_sorted_fill_1m | oak_insert_after | 47.31 | 60.49 | 0.30 |
| intrusive_layout/hash_find_batch_100k | oak | 16.11 | 18.68 | 1.00 |
| intrusive_layout/hash_find_batch_100k | oak_batch | 23.93 | 26.57 | 1.49 |
| intrusive_layout/hash_find_batch_100k | oak_open_addressing | 23.25 | 27.69 | 1.44 |
| intrusive_layout/hash_find_batch_4m | oak | 40.17 | 74.61 | 1.00 |
| intrusive_layout/hash_find_batch_4m | oak_batch | 45.66 | 88.38 | 1.14 |
| intrusive_layout/hash_find_batch_4m | oak_open_addressing | 65.32 | 142.29 | 1.63 |

### What the numbers say

Against the legacy prelude: list push/pop is 7.8x faster (1.99 against
15.43 ns), erase by handle 3.0x (19.3 against 57.4 ns; the legacy hooks
carry an owner word and re-check the cursor on every call), and the
addressable heap matches `min_heap_*` on push/pop (143.9 against 145.5 ns)
while also supporting erase and re-key by handle.

Against C with pointers: lists and the hash set are level or ahead (8-byte
hooks against 16; push/pop 1.99 against 3.10 ns, erase 19.3 against 36.9
ns, hash find 30.7 against 31.2 ns at 1M) except `list_splice`, 1.04
against 0.71 ns (the bounds checks). The heap is level (143.9 against
148.5 ns). The trees are behind: 1.9x in L1 (find 18.9 against 9.8 ns,
insert 29.8 against 14.6 ns), 1.4x at 100k and 1.3 to 1.5x at 1M, where
the 24-byte hook's density does not make up for it on this machine. The
causes, from the arm64 assembly and two experiments on the generated C:

- An index link costs a multiply by the 24-byte hook size on the
  pointer-chasing path (`mul`/`madd` in `tree_find`, `umaddl` in
  `tree_link_equal`), computed twice per level in `tree_find` because the
  key load and the child load are formed differently. Padding the hook to
  32 bytes in the generated C (so the scale is a shift) made every 1k tree
  row 15 to 25% faster (rb find 16.1 to 13.6 ns, insert 26.1 to 20.9 ns,
  insert+erase 35.5 to 27.3 ns, avl insert 37.1 to 29.8 ns). Not applied:
  it grows the hook by a third.
- Bounds checks: one per level in the descents and one per distinct index
  elsewhere (18 checks for 56 loads and stores in `rb_insert_fixup`).
  Removing the trap from the generated C made the 1k tree rows 10 to 20%
  faster (rb find 16.1 to 12.9 ns, insert 26.1 to 20.9 ns). The checks
  that the container invariant makes redundant are listed below.
- The descents are already branch-light: `tree_find`, `tree_link_equal`
  and `tree_lower_bound` select the child with `csel`; `tree_lower_bound`
  has no data-dependent branch in its loop. A flag-free `tree_find` loop
  was tried in the Oak source and was not faster (17.5 and 19.1 ns against
  16.1 and 15.4 ns in two alternating runs), so the source is unchanged.

Against Go: the hand-written index-linked Go is faster in L1 for the tree
(find 13.1 against 18.9 ns; Go's loop is branchy and the 1k rows repeat
the same queries, which the predictor learns) and slower beyond it (find
1M 607 against 270 ns); `container/list` is 7 to 11x slower than the
package, `container/heap` 2.7x, and the built-in map is level on find at
1M (30.7 ns each) but 7x slower to build and 12x on insert+erase.

Red-black against AVL against treap: AVL is not faster than red-black on
any insert or insert+erase row (1k insert 40.3 against 29.8 ns, 1M 560
against 334 ns); on find it is 9% faster at 1k (17.2 against 18.9 ns) and
slower in the two noisy large rows. The treap is slower than red-black on
every row (find 1k 26.2 against 18.9 ns, insert 1k 46.1 against 29.8 ns).

Layout (`intrusive_layout`): with the hooks in their own array, walking a
randomly ordered 1M-element list touches 8 bytes per element; with the
hook embedded in the record the same walk is 3.3x slower at 16 bytes of
payload (80.6 against 24.5 ns), 6.2x at 64 and 5.4x at 256, and still 1.6
to 2.8x slower when the walk reads a payload field. Erase-and-push churn
is 1.3x, 2.5x and 3.3x slower embedded. For the tree the descent reads
keys and links only, so the layout matters less: embedded records are
level in L1, 15% slower at 1M with 16-byte payloads and 39% with 64
(c_embedded against c_soa), and an in-order scan that reads the payload
is level at 16 bytes and 22% slower embedded at 64. The 256-byte tree
rows were dominated by noise (1.3 s setup of 280 MB under load) and
support no conclusion.

When an intrusive tree is the wrong choice: for a static key set a sorted
span with binary search (`sort_lower_bound`) or an Eytzinger array beats
`tree_find` at every size: 10.8 and 10.0 against 17.3 ns at 1k, and 3 to
11x at 100k and 1M (noisy rows). A plain binary heap of keys with no
back-references pops twice as fast as the addressable heap (79.8 against
152.4 ns); the addressable heap earns its position array only when
elements are erased or re-keyed by handle. Open addressing
(`hash_table`) was slower than the chained set on find (23.3 against 16.1
ns at 100k); it probes by `%` rather than a mask.

Bulk against a fold of singles: `rb_build_sorted` / `avl_build_sorted`
are 9x faster than n sorted inserts in L1 (7.9 against 71.6 ns, 7.2
against 51.5 ns) and far more at 1M; `rb_insert_after` with the previous
element as finger is 2.6x faster (27.8 against 71.6 ns at 1k);
`heap_build` is 1.5x faster than n pushes (8.1 against 11.8 ns);
`tree_find_batch` is not faster in L1 (20.5 against 19.4 ns) and 3.8x and
2.1x faster at 100k and 1M (65 against 248 ns, 189 against 392 ns);
`hash_find_batch` is slower than the loop at both sizes (23.9 against 16.1
ns at 100k, 45.7 against 40.2 ns at 4M): a chain is one or two loads, the
out-of-order core already overlaps consecutive lookups, and Oak has no
prefetch primitive to do better. `list_clear` is O(1) (the 0.58 ns is the
build); `list_clear_unlink` adds 0.8 ns per element. `hash_rehash_all`
moves an element in 23.8 ns.

A 4-ary addressable heap (C, same representation) was 21% faster on
push/pop at 1M (120.5 against 152.4 ns). The hierarchical timer wheel is
2.3x faster than the addressable heap on a timer workload (eight arms,
four cancels and the expiries per tick over 131,072 timers: 16.5 against
37.5 ns per event).

Redundant bounds checks the compiler cannot see through (kept; listed as
a language ask): in `list_insert_before` / `list_insert_after` the check
on the neighbor read from `links[pos]`; in `list_unlink` / `list_erase`
the checks on `node.prev` and `node.next`; in the tree descents the
per-level check on the child index, and in the rotations, `tree_unlink`
and the fixups the checks on every index loaded from a hook; in
`hash_find` the check on `hash & (len - 1)` and on each chain link; in
`heap_sift_up` the check on `pos[moved.node]`. All of them follow from
"every stored link is below the array length", an invariant of the hook
array that a refinement on the element type could carry.

Hardware counters: the repository has no performance-counter harness, and
on macOS cache-miss and branch-miss counts need Instruments or kperf with
elevated privileges, so none were taken; the size-class rows stand in for
them (red-black find 18.9 / 112 / 270 ns and hash find 1.5 / 14.1 / 30.7
ns at 1k / 100k / 1M).

Go twins exist for the list, red-black, hash and heap rows of
`intrusive/`; the 1k/100k hash rows and all `intrusive_layout/` rows are
Oak (and C) only. The AVL, treap and `hash_find_batch` figures quoted
above come from the removed-variants table.

### Order-statistic tree, 2026-11-30

`TreeNode` grew from 24 to 32 bytes to carry a subtree `count` and a
`weight`, maintained on every link, unlink and rotation. Paired runs of
the `intrusive/rb_*` workloads on the same machine, the 24-byte tree
without counts (specification at ac89732a) against this change, two
alternating rounds of five samples each, minimum ns per item, Oak backend;
the C column is the pointer tree's minimum in the two sets of runs (it did
not change, so its spread is the noise). Load average was 45 to 130 for
the whole run.

| Workload | 24 B, no count | 32 B, count | ratio | C control (base / change runs) |
| --- | ---: | ---: | ---: | --- |
| rb_find_1k | 17.75 | 14.95 | 0.84 | 9.55 / 9.31 |
| rb_sorted_find_1k | 18.45 | 14.51 | 0.79 | 9.98 / 9.16 |
| rb_scan_1k | 6.42 | 4.95 | 0.77 | 3.11 / 3.12 |
| rb_insert_1k | 29.02 | 25.48 | 0.88 | 14.02 / 13.50 |
| rb_sorted_insert_1k | 65.69 | 55.83 | 0.85 | 36.70 / 33.25 |
| rb_insert_erase_1k | 37.61 | 36.18 | 0.96 | 21.40 / 19.67 |
| rb_find_100k | 134.02 | 122.09 | 0.91 | 88.40 / 97.52 |
| rb_insert_100k | 180.07 | 164.69 | 0.91 | 121.14 / 117.04 |
| rb_insert_erase_100k | 215.85 | 261.92 | 1.21 | 146.17 / 160.59 |
| rb_find_1m | 310.41 | 265.34 | 0.85 | 273.75 / 217.96 |
| rb_insert_1m | 363.43 | 309.83 | 0.85 | 206.82 / 212.76 |
| rb_insert_erase_1m | 407.19 | 656.31 | 1.61 | 257.50 / 347.83 |
| rb_scan_1m | 88.64 | 95.89 | 1.08 | 78.16 / 76.35 |
| rb_sorted_find_1m | 425.78 | 720.56 | 1.69 | 378.51 / 422.47 |
| rb_sorted_insert_1m | 263.85 | 404.74 | 1.53 | 251.87 / 306.85 |

In L1 (the 1k rows, which repeat within a few percent) every key-ordered
workload is faster or level with the counts than without: the 32-byte hook
turns the link scale into a shift, which pays for the count updates
(insert adds one store per level on the way down; erase walks to the root
once). The 100k and 1M rows are not trustworthy under this load: the C
control, whose code did not change, moved by up to 35% between the two
sets of runs, and the rows that look worse (insert+erase and the sorted
rows at 1M) are the ones where the control was also slower. What is
certain there is the memory: 32 MB of hooks per million elements instead
of 24. A first version that added the new hook's weight with a second
walk from the leaf to the root was slower than the 24-byte tree on insert
(1k: 31.8 against 28.4 ns, insert+erase 45.8 against 37.9 ns); counting on
the way down removed that. The rest of this section's tree rows predate
the change.

## Matching 32-bit elements, 2026-11-29

Each lookup matches 32 `u32` elements at one of nine offsets in a 40-element
row. Half match, a quarter differ in the first element and a quarter in the
last. Each sample visits the same 32,768 resident rows. The C reference uses
a compile-time 128-byte `memcmp`. The Oak functions take a pattern view with
a runtime length. The Go reference calls `slices.Equal` on the selected window.

| Median per lookup, 31 samples on Apple M5 Max | ns |
| --- | ---: |
| Oak `slices.match_at(src, pat, at)` | 8.12 |
| Oak `slices.match_at(view(span_arg), pat, at)` | 6.99 |
| Go `slices.Equal` | 7.24 |
| C `memcmp` | 3.66 |

All four checksums agreed. The difference between the two Oak medians is
specific to this run on a shared host. The span projection passes the
original pointer and length. [Raw timings, compiler flags and checksums](slices-match-u32-2026-11-29-m5max.json)

## Whole-view equality, 2026-11-29

Each sample compares 32,768 pairs of separately stored `u32` views. The
left length cycles from zero through 32. Every fifth pair has unequal lengths.
The equal-length pairs include identical values and first- or last-element
mismatches. Oak, C and Go produced the same checksum.

| Whole-view comparison | Median ns per pair |
| --- | ---: |
| Oak `slices.equal(left, right)` | 5.89 |
| Oak `slices.equal(view(span_arg), right)` | 6.01 |
| Go `slices.Equal` | 7.27 |
| C length check and runtime-length `memcmp` | 4.39 |

The medians cover 31 samples on an Apple M5 Max with resident inputs and
uncontrolled core placement. The Oak and C lanes used Apple Clang 21 at
`-O2`. The Go lane used Go 1.27.3. [Raw timings and checksums](slices-equal-u32-2026-11-29-m5max.json)

## Searching 32-bit elements, 2026-11-29

Each sample searches 32,768 resident views with lengths cycling from zero
through 40. Every row has its own key. Rows cycle through a miss, a front
hit, a back hit, and a pair of hits. Each backend checksums the returned
indices, so choosing the wrong duplicate changes the result.

| Median ns per search | Oak | Oak with a u64 key and comparator | C scalar loop | Go |
| --- | ---: | ---: | ---: | ---: |
| First occurrence | 4.21 | 4.24 | 4.46 | 5.21 |
| Last occurrence | 6.16 | 5.95 | 5.95 | 4.84 |

Oak's forward search had the lowest median on these inputs. The Go reverse
loop had the lowest median for last occurrence. Go used `slices.Index` in the
forward direction. All four implementations agreed in both directions over
31 samples on the Apple M5 Max. [Raw timings, toolchains, and checksums](slices-find-u32-2026-11-29-m5max.json)

## Moving overlapping typed spans, 2026-11-29

Each sample performs 32,768 moves of 1–128 `u32` elements in one 256-word
buffer. Half of the moves shift the range by one element. The others shift it
by 128 elements, giving disjoint ranges. Each group includes both directions.
Every operation writes a new source value before the move and observes the
last destination element afterward. Each sample also checksums the final buffer.

| Build on Apple M5 Max | Oak ns/move | C `memmove` ns/move | Go `copy` ns/move |
| --- | ---: | ---: | ---: |
| Hosted, Apple Clang 21 at `-O2` | 14.71 | 14.37 | 11.16 |
| Same flags plus `OAK_PORTABLE_INTRINSICS` | 34.42 | 12.51 | 11.51 |

Medians cover 31 samples per build on a shared host. The hosted Oak path calls
the compiler's overlap-safe move after validating the two ranges. The portable
path executes the directional Oak loops. All six measurements produced the same
checksum. [Hosted samples](slices-move-u32-hosted-2026-11-29-m5max.json) and
[portable samples](slices-move-u32-portable-2026-11-29-m5max.json).

## Copying between typed buffers, 2026-11-29

Each timed batch copies 32,768 ranges of 1–128 `u32` elements between two
resident 256-word buffers. The strict Oak call writes at an offset after
checking capacity. The streaming call receives a destination window exactly
as long as the source. Each transfer contributes its count and last element
to the checksum, which also includes the final destination contents.

| Operation | Median ns/copy | Middle 50% of samples, ns/copy |
| --- | ---: | ---: |
| Oak `slices.copy_at` | 12.21 | 11.78–12.56 |
| Oak `slices.copy_prefix` | 11.78 | 11.46–13.12 |
| C `memcpy` with destination bounds check | 12.02 | 11.35–12.19 |
| Go `copy` | 11.98 | 10.96–13.33 |

All four operations produced the same checksum across 31 samples each on a
shared Apple M5 Max. Oak and C used Apple Clang 21 at `-O2`. Go used 1.27.3.
The measured ranges fit in the destination on every call. [Raw samples and build metadata](slices-copy-u32-2026-11-29-m5max.json).

## Filling typed spans, 2026-11-29

Each sample fills 32,768 ranges of 1–128 `u32` elements in a resident
256-word buffer. The fill value changes on each call. The checksum includes
a word selected after every fill and the entire final buffer. All four
implementations agreed on every sample.

| Operation | Median ns/fill | Middle 50% of samples, ns/fill |
| --- | ---: | ---: |
| Oak `slices.fill_at` with a checked range | 17.36 | 17.21–17.70 |
| Oak `slices.fill` on the requested span | 16.66 | 16.59–17.52 |
| C loop with destination bounds check | 16.94 | 16.68–17.84 |
| Go loop over a slice | 29.64 | 29.31–29.82 |

Medians cover 31 samples per operation on a shared Apple M5 Max. At
`-O2`, Apple Clang 21 vectorized both the generated Oak loop and the C
reference. The main vector loop in Oak's generated assembly fills 16 words
per iteration. Go 1.27.3 emitted one 32-bit store per loop iteration.
These measurements cover successful short fills in resident storage.
[Raw samples and build metadata](slices-fill-u32-2026-11-29-m5max.json).

## Finding the first differing element, 2026-11-29

Each sample compares 32,768 pairs of resident views of 0–32 `u32` elements.
Every fifth pair differs in length. The other cases include agreement and
differences at the first or last element. The checksum incorporates the
index on each call, including the first missing element when one view ends.

| Operation | Median ns/pair | Middle 50% of samples, ns/pair |
| --- | ---: | ---: |
| Oak `slices.first_mismatch` | 6.84 | 6.62–7.89 |
| Oak `slices.first_mismatch_by` with an equality predicate | 6.38 | 6.26–6.65 |
| C loop | 5.89 | 5.80–6.70 |
| Go loop | 8.08 | 8.07–8.13 |

All four checksums agreed across 31 samples each on a shared Apple M5 Max.
Apple Clang 21 at `-O2` emitted the same ARM64 instructions for the two Oak
benchmark entry points, including conversion of the optional index for the
checksum. The existing `equal_view`, `equal_span`, `match_view`, and
`match_span` entry points also emitted identical instructions before and
after sharing the prefix scan. The Go reference used 1.27.3.
[Raw samples and build metadata](slices-mismatch-u32-2026-11-29-m5max.json).

## Ordering typed slices, 2026-11-29

Each sample orders 32,768 pairs of resident views containing 0–32 `u32`
elements. The pairs include proper prefixes, equal views, and differences
at the first and last elements. Every comparison contributes its sign to a
rolling checksum. All four implementations agreed across 31 samples each.

| Operation | Median ns/pair | Middle 50% of samples, ns/pair |
| --- | ---: | ---: |
| Oak `slices.order` | 7.32 | 7.22–7.49 |
| Oak `slices.order_by` with a numeric comparator | 7.54 | 7.45–7.71 |
| C loop comparing unsigned words | 6.29 | 6.20–6.32 |
| Go `slices.Compare` | 14.18 | 14.18–14.19 |

On this shared Apple M5 Max, Apple Clang 21 at `-O2` inlined the explicit
comparator into the Oak benchmark entry point. The Go reference used
1.27.3. The measurements cover short keys in resident memory.
[Raw samples and build metadata](slices-order-u32-2026-11-29-m5max.json).

## Ordering validated UTF-8 strings, 2026-11-29

Each sample compares 16,384 strings against one 15-byte or 257-byte key.
Both operands contain multibyte UTF-8. The cases alternate among equal
strings, a one-byte-shorter prefix, a first-byte difference, and a
last-byte difference. Setup validates the strings before timing. All four
implementations produced the same checksum on each corpus.

| Implementation | 15-byte key, ns/pair | 257-byte key, ns/pair |
| --- | ---: | ---: |
| Oak `strings.order` | 7.39 (7.26–9.95) | 10.13 (10.07–10.25) |
| Scalar Oak baseline | 7.32 (6.77–9.19) | 107.06 (106.69–107.76) |
| C `memcmp` with length tie-break | 3.05 (2.81–3.36) | 6.53 (6.47–6.71) |
| Go `strings.Compare` | 2.33 (2.33–2.54) | 8.24 (6.85–11.42) |

Values are medians with the middle 50% of 31 samples in parentheses.
On the shared Apple M5 Max, the 16-byte scan brought the long-key
comparison down from 107.06 to 10.13 ns per pair. The short keys fit
entirely in the scalar tail. Oak and C used Apple Clang 21 at `-O2`,
and Go used 1.27.3. [Raw samples and build metadata](strings-order-2026-11-29-m5max.json).

## Short byte and string comparisons, 2026-11-30

On the Apple M5 Max, comparing validated strings against a 15-byte key
took 69.2% less CPU time after specializing `bytes.order` for common lengths
of 8 through 16 bytes. Apple Clang 21 at `-O2` compiled each bounded
eight-byte read to one unaligned load and a byte reversal. The long scan
computes the last valid block start once. The 257-byte workload used 12.9%
less CPU time across the same pairs of revisions.

| Key | Before, ns/pair | After, ns/pair | Median paired time reduction |
| --- | ---: | ---: | ---: |
| 15 bytes | 6.55 | 2.05 | 69.2% |
| 257 bytes | 10.04 | 8.68 | 12.9% |

Both revisions used the existing string ordering corpus. The generated
libraries from `e72ea75a` and `968c84dc` ran in one process, alternating
which revision ran first. After four warm-up pairs, each of 31 timed pairs
ran 32 batches of 16,384 comparisons per revision. Each batch used the
same mix of equal keys, proper prefixes, and early and late differences.
[Paired CPU times and build identifiers](strings-order-paired-2026-11-30-m5max.json).

The standard runner also measured Oak, C, and Go on the same inputs.
These are median elapsed nanoseconds per comparison over 31 samples,
with Go 1.27.3 and Apple Clang 21. [Raw samples and build metadata](strings-order-2026-11-30-m5max.json).

| Key | Oak `strings.order` | C `memcmp` with length tie-break | Go `strings.Compare` |
| --- | ---: | ---: | ---: |
| 15 bytes | 1.40 | 2.14 | 1.51 |
| 257 bytes | 8.12 | 5.31 | 5.74 |

```sh
python3 benchmarks/stdlib/run.py --only strings/order_ --samples 31 --output /tmp/oak-order.json
```
