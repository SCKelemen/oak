# Literal sets: the `literals` declaration

Status: implemented (2026-09-13). The third golden case of the
performance track (`docs/checklists/performance.md`, multi-pattern
matching): a set of byte-string literals is declared once, and the
compiler projects the scanner the hardware prefers — Hyperscan's Teddy
prefilter over Oak's portable vectors — with its tables computed at
compile time and its soundness proved (`Oak.Teddy`). Measured at the
hand-written ceiling, ahead of Vectorscan and RE2
(`benchmarks/scanning/README.md`).

## 1. Declaration

```oak
Http: literals = {
  "GET ", "POST ", "PUT ", "DELETE ",
  "Host: ", "Content-Length", "Set-Cookie"
}
```

`Name: literals = { ... }` names a set of string literals separated by
commas or newlines; `literals` is a contextual keyword like `protocol`.
`pub` exports the projected functions. The literals are byte strings
(`10-syntax.md` §2a; `\xHH` admits any byte), and the set must be
scannable:

- at least one literal and at most 256 (sixteen groups of sixteen, §2);
- every literal at least three bytes — the prefilter classifies the
  first three bytes of each literal, and a shorter literal has no third
  byte to classify — and at most sixty-four, the carry a stream keeps;
- no duplicate — a duplicate would count every occurrence twice.

Each violation is `OAK-M0304`, as is a projected name the program
already declares, and a name of the scanner's kernel that the program
declares (`LiteralsCarry`): the kernel is brought into the program once,
by its first `literals` declaration, and the diagnostic stands there, with
a note that says where the program declares the name
(`15-diagnostics.md` §10). A literal may be a substring of another (`"Cookie: "`
inside `"Set-Cookie: "`): both are counted where both occur, since the
semantics is every occurrence of every literal.

## 2. Projection

The declaration projects, in the declaring package, with `pub` when the
declaration has it. What it projects are members of that package
(`83-modules.md` §6.1): an importer names an exported one through the
import's alias (`m.http_count`) or binds it by a selective or an open
import, and two packages may each declare a set of one name:

| Projected | Meaning |
| --- | --- |
| `name_count: (bytes: []u8): u32` | the number of occurrences of every literal in `bytes`, overlapping occurrences and occurrences of several literals at one position each counted |
| `name_find: (bytes: []u8, start: u32): u32` | the first position at or after `start` where some literal occurs, or `len(bytes)` when none does |
| `name_which: (bytes: []u8, pos: u32): u32` | the index (declaration order) of the first literal occurring at `pos`, or the number of literals when none does |
| `NameMatch: type = struct { at: u32, which: u32 }`, `name_match: (bytes: []u8, start: u32): NameMatch` | the first occurrence at or after `start` as one record: its position and the literal's index, `len(bytes)` and the number of literals when none |
| `name_carry: (): LiteralsCarry`, `name_feed: (c: [*]LiteralsCarry, bytes: []u8): u32` | streaming: `name_carry()` is the empty state; `name_feed` counts the occurrences ending in one more chunk — those starting in the carried bytes and completed by the chunk, and those inside it — and advances the carry to the last bytes so far (one less than the longest literal, at most sixty-three). The feeds over the chunks of an input sum to `name_count` of the whole |
| `name_literal_bytes: [N]u8`, `name_literal_starts: [K+1]u32` | the literals concatenated, and literal `j` as `bytes[starts[j] .. starts[j+1]]` |
| `name_literal_tables: [96 × G]u8` | the six nibble tables of the prefilter per group of sixteen literals (`G = ⌈K / 16⌉`), computed at compile time |

`name` is the declaration's name in snake case (`Http` → `http_count`).
The functions call the standard library's kernel (`stdlib/literals.oak`,
§3), whose functions the compiler clones into the program once under the
prefix `literals_teddy_`, so a program with a `literals` declaration is
self-contained and needs no import. A program may also use the kernel
directly on those names, as the differential tests do.

**Tables.** Literals are taken sixteen at a time into *groups*, each
with its own eight buckets and its own 96 bytes of tables: literal `j`
is in group `j / 16`, bucket `j % 8`, so a bucket holds at most two
literals. For each of the first three bytes `k` of every literal, the
group's table `k` holds sixteen bucket masks indexed by the byte's low
nibble and sixteen indexed by its high nibble: bucket `b` is set at
nibble `n` when some literal of bucket `b` has that nibble at byte `k`.
The compiler computes the `96 × G` bytes from the declaration
(`compiler/literals.go` `literalsTables`), the same way the kernel's
`build` computes them at run time. Grouping is what lets the set grow
(§4): a single group's buckets fill up, its nibble tables admit every
combination of their literals' nibbles, and verification runs through
every literal in the bucket; with two literals per bucket the prefilter
keeps its selectivity and a candidate lane verifies against two.

**Kernel.** Each vector covers sixteen possible starts. At each lane,
the scanner looks up the low and high nibbles of three consecutive bytes.
A bit survives the AND of those six lookups when all three bytes are
possible in the same bucket. Only matching buckets need full comparisons.

For `count`, the outer loop walks the groups of sixteen literals. It loads
each group's six tables once. Each 16-byte block is classified and its
flagged lanes are verified before the next block is loaded. Each literal belongs to one
group. `grouped_kernel_eq_scalar` proves that the bulk passes and the shared
tail count all occurrences, including overlaps between groups. The bulk
ends at the largest multiple of 16 that leaves the two lookahead bytes,
or zero for an input shorter than two bytes. `bulk_step_iff` proves that
the SIMD loop guard selects exactly the aligned offsets below this cutoff.
`bulk_tail_bounds` proves that at most 17 bytes remain.

When 16 or 17 bytes remain, one final SIMD load covers 14 possible starts.
The scanner computes all three lookup masks from those same bytes and
shifts the second and third masks into alignment. A table lookup one lane
past the end returns zero, so the last two lanes cannot produce candidates.
`bit_windowMask` and `window_eq_total` prove that verifying the resulting
candidates counts exactly the occurrences at the first 14 positions.
`window_remaining` proves that the advance leaves two or three bytes for
every supported 32-bit input length. Only the three-byte remainder has a
possible start. For shorter windows the scalar loop checks at most 13 starts.

For `find_from`, the outer loop advances through the input so it can stop
at the earliest match. Each 64-byte step tests four blocks. A single group reuses its masks directly. With
multiple groups, each positive step verifies the candidates by group.
The scalar tail for `find_from` covers at most 65 bytes.
A single literal is compared directly. For larger sets the scanner tests the same tables one position
at a time. A group must admit all three prefix bytes in a common bucket
before the scanner compares complete literals.

## 3. The standard library module

`import("literals")` exposes the same kernel for a set assembled at run
time: `build(patterns, starts, total, tables)` fills the 96-byte tables
(asserting every literal has at least three bytes), and `count`,
`find_from`, `which_at`, and `literal_at` take the set as `patterns`,
`starts`, `total`, and `tables`. The declaration is the compile-time
spelling of exactly this: its tables are `build`'s result, precomputed.

## 4. What is proved and measured

`spec/lean/Oak/Teddy.lean` models the tables as predicates — bucket `b`
set in table `k` at nibble `n` exactly when some literal of bucket `b`
has that nibble at byte `k` — and proves the prefilter **sound**
(`Oak.Teddy.sound`): a literal occurring at a position has its bucket's
bit set in the candidate mask there. Hence **exact** (`Oak.Teddy.exact`):
verifying a literal only where its bucket is a candidate finds exactly
its occurrences, so `name_count` is the number of occurrences and
`name_find` the first. `spec/lean/Oak/TeddyMasks.lean` closes the gap to
the bytes: the entry `build` stores — the OR of the bucket bits of the
literals whose nibble matches — has bit `b` set exactly when the
predicate holds (`bit_loEntry`, `bit_hiEntry`), the AND of masks has bit
`b` set exactly when each operand has (`bit_and`), and so the kernel's
test `(cand & bucket_bit(j)) != 0` on the stored masks is exactly
`Oak.Teddy.cand` (`bit_candMask`), with soundness restated on the masks
(`sound_mask`). The theorem `tail_possible_of_occurs` establishes that a match
has three bytes left to read and its group has a nonzero mask.
`spec/lean/Oak/TeddyCount.lean` models the stepping: a
block's verified count is the occurrence count at each of its sixteen
positions (`block_eq_total`, from `exact`), and
`k` steps plus the tail over `[16 k, n)` are the occurrences over `[0, n)`
for any `k` with `16 k ≤ n` (`kernel_eq_total`) — the guard's choice
included. `spec/lean/Oak/TeddyStream.lean` states the streaming
contract: a feed counts the occurrences *ending* in its chunk, the feeds
of two adjacent chunks count what one feed of their union counts
(`countEndsIn_split`), a chunk holding the whole input counts exactly the
occurrences (`endsIn_whole`), and an occurrence ending in a chunk starts
within `longest - 1` bytes before it (`start_in_carry`), which is why a
carry of that many bytes joined with the chunk holds it whole.
For a declared set, the compiler also computes the carry length and a
256-byte table of adjacent literal bytes. The first byte of the new chunk
selects a row. The low three bits of the last carried byte select a bit
in that row. A clear bit skips the entire crossing search.
`boundary_mask_of_crossing` proves that every crossing occurrence sets
the tested bit. Collisions can only trigger extra comparisons. The
runtime `feed` takes the same search and carry-update paths with the
length computed from its offsets. An empty set retains zero bytes.
For each literal the kernel checks only overlaps from
`max(1, length - chunkLength)` through `min(saved, length - 1)`.
`crossing_overlap` proves these bounds select every start in the carry
whose literal could end in this chunk. A first-byte comparison filters
those starts before the remaining bytes are compared across the two
views. The ARM64 native proof gate checks the result of `feed` and
both fields of the next carry, including the 64 tail bytes. Differential
tests compare the executable kernel with an independent count for each chunk,
including empty chunks, overlapping literals, and a 64-byte literal.

The theorems are per group: each group is a `LitSet` of at most sixteen
literals with its own tables, and a literal is verified against its own
group's candidate mask, so `sound` and `exact` apply to it unchanged.

Measured on sixteen HTTP tokens over 64 MB (`benchmarks/scanning/`):
the projected `http_count` runs at 0.10–0.11 ns/byte, the hand-written
NEON Teddy in C at 0.10, Vectorscan's literal database at 0.18, RE2's
alternation at 1.69, libc `memmem` per literal at 9.48; all report the
same count. Scaling with the set on the same input (`scale.c`,
`scan_oak_scale.c`, Vectorscan on random sets of the same sizes):

| Literals | Oak declaration | C, one group per sixteen | C, one group of eight buckets | Vectorscan |
| --- | --- | --- | --- | --- |
| 16 | 0.11 ns/byte | 0.10 | 0.10 | 0.27 |
| 64 | 0.36 | 0.30 | 1.35 | 0.95 |
| 256 | 1.45 | 1.09 | 18.7 | 0.95 |

One group of eight buckets collapses past sixteen literals — its
verification runs through every literal in a bucket and its nibble tables
admit every combination of the bucket's nibbles, sixteen thousand
candidate lanes per MB at 64 literals — which is why the compiler groups
by sixteen. The remaining gap at 256 is the sixteen groups' lookups per
step; Vectorscan switches to FDR there.

## 5. Direction

- Sets past 256 literals, and the gap at 256: a shift-or over wider
  windows (Hyperscan's FDR) instead of sixteen groups of lookups, and a
  rarest-byte choice of the classified bytes instead of the first three.
