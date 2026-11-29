# Integer text conversion

Status: normative. The qualified package and its reference implementation are
stabilizing. The package name, the flat compatibility names, and the
fixed-width padded forms are direction (section 9).

## 1. Scope and placement

`strconv` converts machine integers to and from ASCII text in caller-owned
byte storage. It is a freestanding pure-foundation package
(`75-standard-library.md` section 6): it imports nothing, so it depends on the
core only, and every text, codec, time, and diagnostic package above it can
share one digit engine without importing Unicode tables or re-implementing
digits.

Width, signedness, and radix are part of every name. There is no runtime
width, radix, or case value, no allocation, no effect, no global state, and no
callback. Floating-point text is not in this package; it stays in `float`.

```oak
import("strconv")

pub FormatError: type = | BufferTooSmall
pub ParseError: type = Empty | InvalidDigit: u32 | OutOfRange

pub MAX_DECIMAL_U8: u32 = 3      pub MAX_DECIMAL_I8: u32 = 4
pub MAX_DECIMAL_U16: u32 = 5     pub MAX_DECIMAL_I16: u32 = 6
pub MAX_DECIMAL_U32: u32 = 10    pub MAX_DECIMAL_I32: u32 = 11
pub MAX_DECIMAL_U64: u32 = 20    pub MAX_DECIMAL_I64: u32 = 20
pub MAX_HEX_U8: u32 = 2          pub MAX_BINARY_U8: u32 = 8
pub MAX_HEX_U16: u32 = 4         pub MAX_BINARY_U16: u32 = 16
pub MAX_HEX_U32: u32 = 8         pub MAX_BINARY_U32: u32 = 32
pub MAX_HEX_U64: u32 = 16        pub MAX_BINARY_U64: u32 = 64

pub decimal_len_u64: (value: u64): u32

pub format_u64: (dst: [*]u8, offset: u32, value: u64): Result[u32, FormatError]
pub format_i64: (dst: [*]u8, offset: u32, value: i64): Result[u32, FormatError]
pub format_hex_u64: (dst: [*]u8, offset: u32, value: u64): Result[u32, FormatError]
pub format_hex_upper_u64: (dst: [*]u8, offset: u32, value: u64): Result[u32, FormatError]
pub format_binary_u64: (dst: [*]u8, offset: u32, value: u64): Result[u32, FormatError]

pub parse_u64: (src: []u8): Result[u64, ParseError]
pub parse_i64: (src: []u8): Result[i64, ParseError]
pub parse_hex_u64: (src: []u8): Result[u64, ParseError]

pub ScanState: type = Digits | NoDigits | OutOfRange
pub Scan: type = struct { value: u64, end: u32, state: ScanState }
pub ScanSigned: type = struct { value: i64, end: u32, state: ScanState }

pub scan_u64: (src: []u8, start: u32): Scan
pub scan_i64: (src: []u8, start: u32): ScanSigned
pub scan_hex_u64: (src: []u8, start: u32): Scan
```

Every function shown at 64 bits exists with the same shape at 8, 16, and 32
bits: `format_u8` … `format_u64`, `format_i8` … `format_i64`,
`format_hex_u8` …, `format_hex_upper_u8` …, `format_binary_u8` …,
`parse_u8` …, `parse_i8` …, `parse_hex_u8` …, `scan_u8` …, `scan_i8` …,
and `scan_hex_u8` …. A formatter takes its own type; a parser returns its own
type. Hexadecimal and binary are defined for the unsigned types only: a signed
value is formatted in those radices by first naming the reinterpretation
(`u32_bits_i32`, `20-types.md` section 11.1).

## 2. Formatting

`format_uN(dst, offset, value)` writes the decimal numeral of `value` at
`dst[offset]` and returns `Ok(count)`, the number of bytes written; the count
is not the next offset. The numeral is canonical: the digits `0`–`9` (bytes
48–57), most significant first, with no sign, no leading zero, and exactly one
digit for zero. `decimal_len_u64(value)` is that count, 1 through 20.

`format_iN` writes the same numeral for a non-negative value and a `-` (byte
45) followed by the numeral of the magnitude for a negative one. The magnitude
of the minimum is formed in `u64`, where it is representable; nothing is
negated in the signed type. `+` is never written, and zero has no sign.

`format_hex_uN` and `format_hex_upper_uN` write the hexadecimal numeral with
`a`–`f` and `A`–`F` respectively, and `format_binary_uN` the binary numeral.
None writes a prefix or a leading zero; zero is the single digit `0`.

Each `MAX_*` constant is the exact maximum count of the corresponding
formatter: the bound is attained (by the type's maximum, and for the signed
types by its minimum) and never exceeded. A destination with that many bytes
after `offset` cannot fail.

### 2.1 Failure

Every formatter first computes the count and then accepts exactly when
`offset <= len(dst)` and `count <= len(dst) - offset`; the subtraction is
evaluated only after the ordering, so `offset + count` is never formed for an
unvalidated offset and the maximum `u32` offset is refused rather than wrapped
(`75-standard-library.md` section 8). A refused call returns
`Err(BufferTooSmall)` before any store: the destination is byte-for-byte
unchanged. This holds for the signed formatters as well; the sign is not
written ahead of the fit check.

A successful call writes exactly `dst[offset : offset + count]` and leaves
every other byte unchanged. No formatter traps for any argument.

## 3. Parsing

A parser reads the whole of `src` as one numeral.

- Unsigned decimal (`parse_uN`): one or more digits `0`–`9`.
- Signed decimal (`parse_iN`): an optional `-`, then one or more digits.
- Unsigned hexadecimal (`parse_hex_uN`): one or more of `0`–`9`, `a`–`f`,
  `A`–`F`, in any mixture.

Nothing else is accepted: no `+`, no whitespace, no radix prefix, no digit
separator, no trailing byte. Leading zeros are accepted and do not count
toward the range (`007` is seven and `-0` is zero), so acceptance is a
property of the denoted value, not of the numeral's length. Parsing is
therefore not injective; the formatter's output is the canonical numeral of
its value, and `parse(format(x)) = Ok(x)` for every `x` of every type.

The failure causes are disjoint and exact:

| Cause | Input |
| --- | --- |
| `Empty` | the input ends where the first digit was required: the empty input, or for a signed parser the input `-` |
| `InvalidDigit(p)` | byte `p` is not a digit of the radix; every byte before it (after an accepted sign) is, and those digits are in range |
| `OutOfRange` | the digits read so far are in range and the next digit takes the value outside the named type |

The first failure in input order is the one reported: `99999999999999999999x`
is `OutOfRange` for `parse_u64` and `1x99999999999999999999` is
`InvalidDigit(1)`. A leading `+` is `InvalidDigit(0)`.

The range of a signed type is asymmetric and exact: `parse_i8` accepts `-128`
and `127` and reports `OutOfRange` for `128` and `-129`. No parser returns a
wrapped, truncated, saturated, or sentinel value: the bound is compared before
the multiplication that would exceed it, so no intermediate wraps either.

### 3.1 Scanning

A scan is the low-level elevation (`75-standard-library.md` section 10.1): it
reads the longest numeral at a position without requiring the input to end
there, and reports where it stopped. `scan_uN(src, start)` and its signed and
hexadecimal forms return a record:

- `Digits`: at least one digit was read; `value` is the number and `end` the
  index of the first byte after it, which is the end of the input or a
  non-digit.
- `NoDigits`: there is no digit where the numeral must begin; `value` is zero
  and `end` is the index at which a digit was required (`start`, or
  `start + 1` after a `-`). A `start` at or beyond `len(src)` is `NoDigits`
  with `end = start`; no byte is read.
- `OutOfRange`: `value` is the largest in-range prefix (for a signed scan,
  with its sign) and `end` the index of the digit that left the range.

The value is carried at 64 bits and is always within the range of the type the
scan names. A whole-input parse is the completion of the scan from index 0:
`Digits` with `end = len(src)` is `Ok(value)`, `Digits` with a smaller `end`
is `InvalidDigit(end)`, `NoDigits` is `Empty` when `end >= len(src)` and
`InvalidDigit(end)` otherwise, and `OutOfRange` is `OutOfRange`. The two
elevations are one implementation (`finish` applied to the scan), not two.

## 4. Common contract

All operations are deterministic functions of the bytes, lengths, and values
visible through their arguments, identical on every target. They perform no
I/O, blocking, syscall, synchronization, target dispatch, or callback, and
none allocates. The caller supplies and retains all storage; nothing is
retained after return. Mutation is limited to the range a successful
formatter names. Concurrent use is governed only by Oak's ordinary borrowing
rules.

Work is linear in the text. A decimal formatter does one length computation
by at most five comparisons and then one division by the constant 100 per two
digits, storing each digit once in its final position; there is no reversal
or copy pass. A radix-2^k formatter does one shift per digit to measure and
one per digit to write. A parser makes one pass with one digit test, two
comparisons, and one multiply-add per byte, and no division. Auxiliary
storage is O(1).

Parsers and scanners are safe on hostile input: every index is checked
against the length before a read, lengths and offsets are `u32` and are
validated without wrapping, work is bounded by the input length, and no input
causes a trap or a write. They make no constant-time claim: time depends on
the position of the first failure and, for formatters, on the magnitude.

## 5. Portability

The package is in the freestanding profile: it builds without a heap, libc,
FPU, or wide atomics for hosted macOS and Linux, Oak OS, and STM32-class
32-bit targets (`75-standard-library.md` section 3.1).

Values are carried at 64 bits internally. On a 32-bit target this costs
64-bit additions, comparisons, and a multiplication by ten, all of which are
inline; the one operation that is not is 64-bit division. The decision is:

- parsing performs no division of any width;
- formatting a value below 2^32 performs only 32-bit divisions by a constant,
  whatever the width of the formatter's argument, so `format_u8`,
  `format_u16`, `format_u32`, their signed forms, and `format_u64` of a small
  value never execute a 64-bit division;
- formatting a value of 2^32 or more performs one 64-bit division by 100 per
  two digits until the remainder fits 32 bits, at most five. On a target
  without a 64-bit divide instruction this is the compiler runtime's division
  helper (`__aeabi_uldivmod` on ARM), which the freestanding link already
  requires for the `/` operator on `u64`.

Chunking by 10^9 to bound the 64-bit divisions at two, and a
multiply-high-only realization, are admitted only as refinements proved equal
to the extracted definition.

## 6. Realization and optimization

The reference implementation is the optimized one; there is no separate fast
path. Its performance-relevant choices are each covered by the proofs of
section 8 rather than by a benchmark:

- the digit count is computed first by a comparison tree, so the fit check
  precedes every store and digits are written once, in place;
- decimal digits are produced two at a time from a 200-byte table of the
  numerals `00`–`99`;
- division is by the constant 100 only, which the C compilers lower to a
  multiply and shift (the native backend currently emits a divide);
- a parse compares the accumulated value against the precomputed quotient and
  remainder of the type's bound instead of dividing per digit.

A backend or target realization may replace any of these (wider loads, an
eight-digit SWAR step, a different table) only after establishing equality to
the extracted definitions: the same count, bytes, frame, failure, and
terminating value for every input.

## 7. Consumers and their differences

`strings.append_u64` is `format_u64` at the builder's length inside the
builder's sticky status, and `strings.text_parse_u64` at radix 10 and 16 is
`parse_u64` and `parse_hex_u64` with the failure cause mapped
(`Empty` → `EmptyNumber`, `InvalidDigit` → `InvalidDigit`,
`OutOfRange` → `NumberOverflow`). Both are derived spellings with unchanged
behavior.

The other integer-text routines in the library are not derived, because each
differs observably or carries its own committed proofs:

| Routine | Difference from `strconv` |
| --- | --- |
| `strings.append_i64` | writes `-` before checking that the digits fit, so a refused call can leave the sign in the destination and advance the builder by one |
| `strings.text_parse_i64` | accepts a leading `+` |
| `strings.text_parse_u64`, `append_u64_radix` at other radices | runtime radix 2–36 with letters |
| `time` `put_u64`, `put_digits`, `read_digits` | unchecked or fixed-width writers and readers whose loops are the subject of the committed `Time*Laws.lean` proofs |
| `time` duration and ISO period integers | accept `+`; overflow and syntax share one error |
| `json` `json_u64_write_at`, `json_i64_write_at` | unchecked writers called by compiler-generated codecs; the checked `_encode_at` forms have the `format_u64`/`format_i64` contract |
| `json_scan_integer` | JSON grammar: no leading zero, a terminator class, sign carried beside the magnitude |
| `float` decimal digits and exponents | internal to the 800-digit decimal; zero has no digits; the exponent accepts `+` |
| `url_port_number` | bound 65535 with no error cause, on text already validated |
| `encoding`, `uuid` hexadecimal | bytes to and from pairs of digits, not integers |

Moving these onto `strconv` is separate work, each behind its own semantic
decision.

## 8. Evidence and remaining work

- **Specified:** this document.
- **Implemented:** `stdlib/strconv.oak`, importing nothing. `import(std)`
  derives every declaration under a `strconv_`, `Strconv`, or `STRCONV_`
  prefix from the same source and adds no short name to the flat namespace.
- **Tested:** `compiler/e2e_stdlib_strconv_package_test.go` runs generated
  programs through the interpreter and the C backend. Every parser and
  scanner is checked on 916 inputs (boundaries of every width, twenty-digit
  and longer overflow strings, leading zeros, signs, whitespace, every string
  of at most three bytes over `0125-+x`, and a random stream) against an
  arbitrary-precision statement of section 3 that is itself compared with
  Go's `strconv` wherever the grammars coincide. Every formatter is checked
  on 728 bit patterns per width against Go's rendering: exact bytes at an
  offset, the untouched frame, every destination too small by any amount,
  hostile offsets, the published maximum attained and not exceeded, and the
  parse and scan of what was written. Every 8- and 16-bit value is formatted
  in every radix, compared with Go by checksum, and parsed back (the
  interpreter takes every 61st 16-bit value). The flat spellings agree with
  the qualified ones and reserve none of the package's names.
  `spec/oak/stdlib_strconv` states ten laws as Oak theorems that `oak prove`
  decides over all 256 or 65 536 cases.
  `examples/testing/strconv_test.oak` adds two generated properties and a
  fuzz target comparing the parser with a division-per-digit reference.
- **Modeled:** `spec/lean/Oak/Stdlib/StrconvExtracted.lean` is generated from
  the checked package and held by the extraction drift test.
- **Proved**, over the extraction, for every input. No statement uses
  `sorry` or a declared axiom. The decimal formatter, scanner, and parsers
  rest on Lean's three standard axioms only; the signed round trips and the
  hexadecimal scanner additionally use `bv_decide` for fixed-width identities
  (four kinds: the magnitude bounds of each signed width, `0 - (0 - x) = x`,
  the narrowing of a widened value, and `(v << 4) | d = v * 16 + d`), which
  the pinned toolchain checks through native evaluation
  (`125-verification.md`).
  - `StrconvDecimalLaws.lean`: `decimal_len_u64_spec` (the count is exact);
    `format_u64_exact` (when the count fits: `Ok(count)`, exactly the digits
    at `offset`, the size and every other byte unchanged; otherwise
    `BufferTooSmall` and the input destination); `format_u64_written` (each
    written byte is an ASCII digit); the `format_u32/u16/u8_eq` reductions;
    and the maximum counts 20, 10, 5, 3.
  - `StrconvScanLaws.lean`: `scan_decimal_spec` (the scan's value is the
    exact unbounded decimal value of the digits consumed, never above the
    bound, and each state holds exactly for its input shape).
  - `StrconvParseLaws.lean`: `parse_u64_spec` and the `u32`, `u16`, `u8`
    forms (the result is `Ok` exactly for a non-empty all-digit input within
    the bound, with its exact value, and each failure cause holds exactly for
    its input shape).
  - `StrconvRoundtripLaws.lean`: `format_parse_u64/u32/u16/u8`
    (`parse(format(x)) = Ok(x)` for every value).
  - `StrconvSignedLaws.lean`: `format_i64_negative` and `format_i64_nonneg`
    (exact bytes, frame, and atomic failure for the signed formatter),
    `parse_i64_spec` and the narrower forms, and `magnitude_toInt_nonneg` /
    `magnitude_toInt_neg` (the accepted bits are the integer the text
    denotes).
  - `StrconvSignedRoundtripLaws.lean`: `format_parse_i64/i32/i16/i8`
    (`parse(format(x)) = Ok(x)` for every value including the minimum, in at
    most 20, 11, 6, and 4 bytes, with the atomic failure otherwise).
  - `StrconvRadixLaws.lean`: `radix_len_spec` and `format_radix_exact` for
    every shift from 1 to 32 (exact count, exact symbols at `offset`, frame,
    and atomic failure), from which `StrconvHexLaws.lean` reads
    `format_hex_exact`, `format_binary_exact`, the twelve entry-point
    reductions, and the maxima.
  - `StrconvHexLaws.lean`: `hex_value_spec`, `scan_hex_spec`, and
    `parse_hex_u64_spec` with the narrower forms (the hexadecimal analog of
    the decimal contracts), and `format_hex_uN_parse` /
    `format_hex_upper_uN_parse` for N = 8, 16, 32, 64
    (`parse_hex(format_hex(x)) = Ok(x)` in either case, within the published
    maximum).
  - `StrconvEntryLaws.lean`: `scan_uN_spec`, `scan_hex_uN_spec`,
    `scan_signed_spec`, and `scan_iN_spec`, which state the scan contracts
    of the exported entry points at any start.
- **Refined:** not yet, in the sense of a proved correspondence between the
  extraction and emitted code. Two partial facts: the native backend proves
  its arm64 lowering of `decimal_len_u64`, `write_decimal`, `format_u64`,
  `scan_decimal`, `finish`, and `parse_u64` equal to their Oak bodies at the
  bit level (its lowering of `format_i64` is only witnessed on concrete
  inputs); and the extraction's arrays ignore an out-of-bounds store and
  read a default for an out-of-bounds load, so the Lean proofs establish
  results, frames, and the absence of wrapping, and imply that every store
  the result depends on was in bounds, but do not state trap freedom as a
  theorem of the emitted code. Extraction-to-C correspondence is the
  project-wide boundary of `95-extraction.md` and `126-verification-chain.md`,
  and `strconv` is not yet in `compiler/lean_stdlib_faithful_test.go`.

Open:

- binary has the formatting theorems only; the package has no binary parser;
- every theorem requires the input length to be below 2^32, the range of a
  view's length;
- no eight-digit SWAR parse step is implemented, because none is proved;
- the native backend emits a hardware divide for the constant divisions and
  repeats it for the quotient; the C backends emit a multiply and shift.

## 9. Open decisions

- **Name.** `strconv` is chosen for recognition by readers of Go. It promises
  less than Go's package (no floats, quoting, or booleans); `float` could
  later join it or stay separate, and a narrower name such as `inttext` is
  possible. The decision is open until the package is frozen.
- **Padded forms.** Fixed-width zero-padded formatters and readers are not
  provided: the consumers that need them (`time`) hold proofs over their own
  loops, and `uuid` formats bytes through `encoding`. They enter with the
  first consumer that adopts them.
- **Flat names.** The `strconv_*` compatibility spellings exist only because
  `strings` is part of the flat prelude; they leave with it.
