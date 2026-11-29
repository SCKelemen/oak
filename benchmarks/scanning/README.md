# Multi-literal scanning: the third golden case

The question: which structure scans a byte stream for a set of literal
patterns fastest on today's hardware, and can Oak's portable vectors
express it at that speed with a proof? The references are Vectorscan
(Hyperscan's maintained fork, whose Teddy prefilter is the technique) and
RE2; the ceiling is a hand-written NEON Teddy in C.

## The task

Sixteen HTTP tokens (`literals.h`: `GET `, `POST `, `Content-Length`,
`Set-Cookie`, ... four to fourteen bytes, none a substring of another)
over 64 MB of random printable ASCII with the literals planted about once
per 4 KiB (`gen_input.c`, one shared generator). Every scanner counts
every occurrence of every literal and must report the same count.

## Results

Apple arm64, clang `-O2`, best of five, 2026-09-13. Taken while the Go
test suite occupied the machine; the ordering is stable across runs and
the absolute figures are upper bounds.

| Scanner | ns/byte | GB/s |
| --- | --- | --- |
| **Oak `http_count`, projected from `Http: literals = { ... }` (`literals.oak`)** | **0.10** | **10.10** |
| Hand-written Teddy, 3-byte prefilter, 64-byte steps (C, NEON) | 0.11 | 9.45 |
| Vectorscan `hs_scan`, literal database, block mode | 0.18 | 5.60 |
| Teddy, 2-byte prefilter, 16-byte steps (C, NEON) | 0.32 | 3.13 |
| RE2, alternation of the literals, `FindAndConsume` | 1.69 | 0.59 |
| libc `memmem`, one sweep per literal | 9.48 | 0.11 |

All six report 16,451 matches (16,447 planted, four accidental).

## Direct Core Wasm

With Node 22, the same 16-pattern scanner can run directly from the checked
Oak source. From the repository root, run the following commands. The generator
writes `input.bin` in its working directory.

```sh
tmp=$(mktemp -d)
cc -O2 benchmarks/scanning/gen_input.c -o "$tmp/gen_input"
(cd "$tmp" && ./gen_input)
go run . build --target core/wasm32 -o "$tmp/scanner.wasm" benchmarks/scanning/literals.oak
node benchmarks/scanning/scan_wasm.mjs "$tmp/scanner.wasm" "$tmp/input.bin"
```

The runner checks the module's self-test and the count on every scan. It times
the exported `http_count` call and reports the median of five warm scans.
Append `--stream` to also measure `http_feed` on the first 256 KiB in
16-, 64-, and 1024-byte chunks. Each pass starts with an empty carry and
must return all 64 matches in that prefix.

## Native ARM64

On macOS or Linux ARM64, use the same corpus and chunk sizes to time the
native backend. From the repository root, with `tmp` and `input.bin`
from the commands above, run:

```sh
go run . build --native --opt 2 -o "$tmp/literals.c" benchmarks/scanning/literals.oak
cp benchmarks/scanning/scan_oak.c benchmarks/scanning/timing.h "$tmp/"
(cd "$tmp" && cc -O2 scan_oak.c -o scan_oak && ./scan_oak --stream)
```

The runner checks every count and reports the best wall time per byte
across five passes. Each streaming pass starts with an empty carry.

On an Apple M5 Max, the single-load final window reduced the median CPU
time to feed the first 256 KiB in 16-byte chunks as follows. Native results
use `--native --opt 2`. Direct Wasm results use Node 22 with `--no-liftoff`.
The baseline is commit `e4387670`. Each pair alternated baseline and new
executables or modules, with 12 warm samples each. Linux ran in an ARM64 VM
on the same machine.

| 16-byte feeds | Baseline | Single-load final window |
| --- | ---: | ---: |
| macOS ARM64 native | 1.244 ms | 0.617 ms |
| Linux ARM64 native | 1.287 ms | 0.708 ms |
| macOS direct Wasm | 2.171 ms | 0.956 ms |
| Linux direct Wasm | 2.240 ms | 1.065 ms |

Every run returned 64 matches. In separate 64 MiB whole-buffer runs,
the 16-, 64-, and 256-literal results on both hosts were within 5% of
baseline and agreed on all three counts.

Replacing the final window’s lookup table with two constant byte shuffles
reduced its ARM64 body from 195 to 185 instructions and its stack frame from
400 to 384 bytes. The direct Wasm scanner shrank from 19,260 to 19,197
bytes. Against `d44d94f6`, the 16-byte streaming benchmark above took
1.311 → 1.217 ms in Node 22 on macOS and 1.433 → 1.318 ms on Linux ARM64.

## What the numbers say

- The winning structure is Hyperscan's Teddy: literals hashed into eight
  buckets; for each of the first three bytes of every literal a low-nibble
  and a high-nibble table of bucket masks; per sixteen-byte block, two
  table lookups (`tbl`) per byte position ANDed give the buckets whose
  byte 0 matches at each position, the same over the block shifted by one
  and by two bytes gives bytes 1 and 2, and the AND of the three is the
  candidate mask. Sixty-four bytes a step with the four blocks' candidates
  ORed before any is examined: a clean step is twelve loads, twenty-four
  lookups, and one test. Candidates are verified against the bucket's
  literals with a bound on the input length.
- Three bytes of prefilter beat two by three times on random text: the
  candidate rate falls from about 16/95² to 16/95³ per position, and the
  verification, a scalar loop, stops mattering.
- The `literals` declaration reaches the ceiling: the compiler computes
  the nibble tables from the declared set and projects `http_count` over
  the standard library kernel (`docs/spec/113-literals.md`), and the
  emitted C runs at the hand-written Teddy's speed.
- Oak reaches the ceiling from its portable vector vocabulary
  (`docs/spec/93-simd.md`: `load_u8x16` under the wrap-free guard,
  `tbl_u8x16`, `and`, `shr`, `or`, `any`, `store_u8x16` to a sixteen-byte
  array for the verification lanes). The emitted C is the C ceiling's
  code shape; nothing was hand-tuned after emission.
- Vectorscan is slower here because its literal database is general: it
  handles streaming, start-of-match reporting, and pattern sets far
  larger than eight buckets hold, and its callback fires per match.
  RE2's alternation runs a DFA one byte at a time.

## Scaling with the set

`scale.c` scans random sets of 16, 64, and 256 literals (4–12 bytes)
over 32 MB with three Teddy variants and Vectorscan; `scan_oak_scale.c`
times the projected `Big64` and `Big256` declarations of `scale_oak.oak`
(generated by `gen_scale_oak.py`) on the shared input. Quiet machine,
2026-09-13:

| Literals | Oak declaration | C, one group per 16 | C, two groups | C, one group | Vectorscan | candidate lanes/MB (one group per 16) |
| --- | --- | --- | --- | --- | --- | --- |
| 16 | 0.11 ns/byte | 0.10 | 0.14 | 0.10 | 0.27 | 449 |
| 64 | 0.36 | 0.30 | 0.53 | 1.35 | 0.95 | 1,259 |
| 256 | 1.45 | 1.09 | 12.4 | 18.7 | 0.95 | 3,890 |

- One group of eight buckets is the ceiling to sixteen literals and
  collapses past it: at 64 literals its prefilter leaves sixteen
  thousand candidate lanes per MB (a bucket's nibble tables admit every
  combination of its literals' nibbles) and each lane verifies against
  eight literals; at 256 it is a tenth of Vectorscan's speed.
- One group per sixteen literals keeps two literals per bucket. It costs
  twenty-four lookups per group per step and nothing else, stays three
  times ahead of Vectorscan at 64, and is near it at 256, where the
  sixteen groups' lookups are the whole cost. This is what the compiler
  emits (`groups_of` in `stdlib/literals.oak`; the declaration admits up
  to 256 literals).
- The Oak kernel trails its C twin by 0.06 ns/byte at 64 and 0.36 at
  256: the C variant keeps every group's candidate masks in registers
  across the step, the Oak kernel classifies a candidate step again out
  of line. Past 256, Hyperscan's FDR (a shift-or over wider windows) is
  the next structure to measure.

## What is proved

`spec/lean/Oak/Teddy.lean` models the tables as predicates — bucket `b` is
set in table `k` at nibble `n` exactly when some literal of bucket `b` has
that nibble at byte `k`, which is what `build_tables`' OR loop builds —
and proves the prefilter **sound** (`Oak.Teddy.sound`): a literal that
occurs at a position has its bucket's bit set in the candidate mask
there. Hence **exact** (`Oak.Teddy.exact`): verifying a literal only where
its bucket is a candidate finds exactly its occurrences, so the count the
kernel reports is the number of occurrences. `Oak/TeddyMasks.lean` takes
this to the bytes: the stored entries are OR-folds of bucket bits whose
bit `b` is the predicate, the AND of masks is bitwise, so the kernel's
`(cand & bucket_bit(j)) != 0` is exactly `cand` (`bit_candMask`), and
`Oak/TeddyCount.lean` that the sixteen-byte count steps plus the tail count
the occurrences over every position (`kernel_eq_total`);
`Oak/TeddyStream.lean` that adjacent feeds count what their union counts
and that a carry of `longest - 1` bytes suffices. The differential
checks and the six-way count agreement above cover the rest.

## Landed

The kernel is `stdlib/literals.oak` (`import("literals")`) and the
declaration `Name: literals = { ... }` projects `name_count`,
`name_find`, and `name_which` over it with the tables computed at compile
time (`docs/spec/113-literals.md`). `literals.oak` here is that
declaration over the sixteen tokens, with a scalar self-check in `main`.
