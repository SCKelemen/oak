# stdlib-text: strings, Unicode, and the text and data-format packages

Reviewer `stdlib-text`. Snapshot `specification` @ `6152059b` (`$OAK`); every reproduction was re-run with
`$OAK_HEAD` (built at `40d236d3`). The text-package sources are byte-identical from the snapshot through
`origin/specification` @ `df791979` (`git diff 6152059b origin/specification -- stdlib` touches only
`stdlib/net/*`, `source.go`, `README.md`), and `codegen/codegen.go`'s `escapeCString` is unchanged there too.
Probe programs and scripts are under
`probes/stdlib-text/`
(`q1/` everyday programs, `t/` vector generators, `perf/`, `size/`, `lit/`, `final/` compact reproductions).

## 1. Scope covered

**Read closely:** `stdlib/strings.oak` (lines 1–140, 495–735, 836–1050 of 1,286), all of `json.oak`, `url.oak`,
`path.oak`, `uuid.oak`, `protobuf.oak`, the parsing half of `float.oak`, the percent/base64 parts of `encoding.oak`, the contract and
dispatcher of `normalize.oak`, `host.oak`, `source.go` (flat-prelude derivation), the four generator scripts,
`UNICODE-LICENSE.txt`, `STRINGS.md`, `docs/spec/70-strings.md`, `71-codecs.md` §1–§15, `75-standard-library.md`
§4–§8 and §13–§18, `STABILITY.md`, the relevant `STATUS.md` rows, `compiler/text_literals.go`,
`codegen/codegen.go:596-637`, the conformance tests for normalize/grapheme/JSON decode/float, `stdlib.yml`.

**Ran (all outputs kept in `$WORK`):**

| Area | What | Result |
| --- | --- | --- |
| UTF-8 | 478 vectors (Kuhn-style ill-formed sequences placed across 16- and 64-byte block boundaries, random corruptions) through `strings.utf8_validate`, `utf8.valid`, builtin `is_valid_utf8`, `utf8_first_error`, `utf8.locate`, `utf8_count`, `utf8_check`, against Python's strict decoder | 0 mismatches |
| `path` | 279 clean/join/dir/ext/split/is_abs and 444 `path_match` vectors against Go 1.26 `path` | 0 mismatches |
| `url` | 175 dot-segment and 316 resolution vectors (RFC 3986 §5.4 lists plus random) against an independent transliteration of §5.2; 76 parse vectors | 0 mismatches; IPv6 finding below |
| JSON | 88 JSONTestSuite-style vectors through `decode_located` on a record with ints, Bool, nested record, fixed array, `Option`, `View[u8, R]` | verdicts and offsets all correct for the supported subset |
| float | 28 hard parse cases, cross-checked with Python and Go `strconv` | 4 wrong (finding 4) |
| encoding / uuid / protobuf | 70 random inputs × 5 encoders against Python; 55 strict-decode vectors; 13 UUID texts incl. RFC 9562 A.6; 20 protobuf wire vectors; `oak test` on a copy of `examples/protobuf` | as expected, notes below |
| Generators | all four `generate_*.py` on a scratch copy | byte-identical to the checked-in `.oak` and Lean tables |
| Performance, size | timing probes (`perf/`), 11 hello-world sizes (`size/`) | findings 5, 8, 10 |
| Proofs | `oak prove` on copies of `spec/oak/stdlib_encoding`, `stdlib_varint`; inventory of `spec/lean/Oak` | section 9 |

**Not covered:** `benchmarks/json` and `benchmarks/scanning` (listed, not run), `json_lexer.md` beyond its header,
the derived binary codec (71-codecs §22), `literals.oak`, UTF-16/32 transcoders beyond the shipped examples, the
time packages beyond the RFC 3339 doc contracts (no vectors run), `derive.format`, the interpreter, Wasm. Lean was
not built; Lean claims below are from file inventory (theorem counts, no `sorry`/`axiom` in the files listed), not
from checking proofs.

## 2. What is solid

- **UTF-8 validation and error positions.** Three implementations (table-driven scalar, SIMD `utf8.valid`, the
  builtin) and both locators agree with an independent decoder on every vector, including the lead-byte position
  convention of 70-strings §4a.
- **`path`** reproduces Go's `Clean`, `Join`, `Dir`, `Ext`, `Split`, `Match` exactly, including invalid UTF-8 in
  names and `ErrBadPattern` precedence; matching is the greedy non-backtracking algorithm (polynomial).
- **`url` reference resolution and dot-segment removal** match RFC 3986 §5.2 exactly. Parsing is strict in the
  useful direction: backslashes, spaces, tabs, newlines, raw non-ASCII, a second `@`, bad percent escapes are all
  rejected; oversized ports do not overflow (`url_port_number` returns `None`).
- **Derived JSON decoding** is strict RFC 8259 for what it supports: number grammar, `-0`, overflow per width,
  lone surrogates, raw controls, duplicate and unknown keys, trailing content, escaped keys; `decode_located`
  offsets were right in all 88 cases. Nesting follows the schema, so `{` × 100,000 returns an error without
  recursion; there is no depth-driven stack use to attack.
- **`encoding`** decoders reject non-canonical trailing bits and misplaced padding; encoders match Python.
- **`float`** agrees with `strconv` on the classic hard cases (subnormals, halfway cases, range ends), and the
  repository's own differential test is thorough. One hole: finding 4.
- **Unicode conformance is wired**: all of `NormalizationTest-17.0.0.txt` and `GraphemeBreakTest-17.0.0.txt` run in
  the `e2e-stdlib-*` CI shards (non-short mode); table generation is deterministic and reproducible from the
  checked-in extracts.
- **Failure atomicity** holds where claimed for `strings`, `path`, `url` (spot-checked) — not for `normalize`
  (finding 7).

## 3. Findings

### 1. String literals are miscompiled when an escaped byte is followed by a hex digit — `critical`, CONFIRMED, reproduces at head

`codegen/codegen.go:613-637` (`escapeCString`) writes every byte below 32 or above 126 as `\xHH`. C hex escapes are
not length-limited, so a following `0-9a-fA-F` is absorbed into the escape. Two outcomes:

(a) Silent wrong bytes and an out-of-bounds read, from safe code:

```oak
import("host")
import("encoding")
main: (): i32 {
  s: []u8 = str_bytes("\0001")
  marker: []u8 = str_bytes("SECRET-ADJACENT-LITERAL")
  out: [16]u8
  n: u32 = encoding.encoding_value(encoding.hex_encode(span(&out), s, false))
  _ = host.host_write_all(host.host_stdout(), out[0:n])
  _ = host.host_write_all(host.host_stdout(), str_bytes("\n"))
  i32_bits_u32(len(marker)) - 23
}
```

```
$ $OAK build -o oob oob.oak && ./oob        # same with $OAK_HEAD, and with --native
01006f61                                     # expected 00303031
$ $OAK build --emit-c -o oob.c oob.oak; grep str_lit_1 oob.c
static const u8 str_lit_1[] = "\x00001";     # C reads one byte 0x01; Oak keeps length 4
```

The view has length 4 over a 2-byte C array: bytes 3–4 (`6f 61`, "oa") come from a neighbouring literal.
`str_bytes("\x012")` likewise yields first byte `0x12` instead of `0x01` (program returning
`len(s)*100 + s[0]` exits 218, not 201).

(b) Build failure for ordinary non-ASCII text:

```oak
main: (): i32 {
  s: []u8 = str_bytes("éa")
  i32_bits_u32(len(s))
}
```

```
program.c:56:36: error: hex escape sequence out of range
   56 | static const u8 str_lit_0[] = "\xc3\xa9a";
```

Any literal where a non-ASCII character precedes one of `0-9a-fA-F` fails this way (`"über"`, `"42€ée"`).
`text_literal(...)` is unaffected (numeric array initializer), which is why the standard library's tests do not
see it. **SUSPECTED:** with GCC the out-of-range case is a warning and a truncated byte, i.e. silent corruption
instead of an error; building case (b) with a GCC cross compiler would confirm.
**1.0:** miscompile and memory-unsafety from safe code, in the most basic text feature. Fix: emit three-digit
octal escapes or a brace initializer.

### 2. Text cannot be stored: no `string` or `[]u8` in a record, array or ADT payload — `high`, CONFIRMED, reproduces at head (known #107; this is its cost for text)

```oak
import("strings")
import("host")

// Program 6c: can a record hold a string?
Person: type = struct { name: string, age: u32 }
main: (): i32 {
  p: Person = Person { name: "Ada", age: u32(36) }
  _ = host.host_write_all(host.host_stdout(), str_bytes(p.name))
  0
}
```

```
error[OAK-B0109]: join3.oak:7:3: cannot store borrowed access in an aggregate without a proven destination lifetime
error[OAK-B0109]: join3.oak:8:58: string view conversion requires a named, tracked read-only source
```

Same for `parts: [3][]u8 = [...]` and `Option[string]`, even when every value is a literal with static lifetime.
Consequences measured in the six programs (section 5): "join a list of strings" has no natural form; every API
that selects a substring returns offsets (`TextRange`, `UrlRange`, `PathRange`, protobuf `Window`), and callers do
offset arithmetic by hand. **1.0:** a user cannot write a struct with a name in it; and the range-returning API
shape will be frozen as a workaround for a restriction that is itself slated to change (freeze risk A).

### 3. `import(std)` plus any package import breaks the text builder, and the two views define distinct types — `high`, CONFIRMED, reproduces at head

```oak
import(std)
import("host")
main: (): i32 {
  storage: [64]u8
  dst: [*]u8 = span(&storage)
  n: u32 = text_result_value(text_builder().append_text(dst, text_literal("Hello")).finish_text())
  i32_bits_u32(n)
}
```

```
fluent call .finish_text: finish_text belongs to the standard library package "strings"; add import("strings")
```

(no code, no position). Following the advice (`import("strings")` added):

```
error[OAK-T1101]: fl3.oak:7:42: [type error] argument 1: expected strings.TextBuilder, got TextBuilder
error[OAK-T1101]: fl3.oak:7:96: [type error] argument 1: expected Result[u32, TextError], got Result[u32, strings.TextError]
```

The flat prelude is a regex flattening of the package sources (`stdlib/source.go`), so `TextBuilder` and
`strings.TextBuilder` are two nominal types in one compilation, against 75-standard-library §5 ("one nominal
identity throughout a compilation"). Printing needs `import("host")`, so every program that prints and uses the
documented fluent builder hits this. **1.0:** the documented quick-start spelling (`STRINGS.md`) and the package
spelling cannot be mixed; this is open decision (c) with a concrete failure.

### 4. `float_parse` returns a wrong value when the integer part has more than 800 digits — `medium`, CONFIRMED, reproduces at head

`stdlib/float.oak` `dec_set` (≈ lines 622–668) stops storing digits at `DEC_DIGITS` = 800 but sets the decimal
point from the stored count (`dp = nd` at the `.` and at the end), so dropped integer digits are not counted.

```oak
import("float")
main: (): i32 {
  text: [806]u8
  i: u32 = 0
  while i < u32(801) { text[i] = u8(48)
    i = i + u32(1)
  }
  text[0] = u8(49)
  text[801] = u8(101)
  text[802] = u8(45)
  text[803] = u8(56)
  text[804] = u8(48)
  text[805] = u8(48)
  v: f64 = float.float_parse_value(float.float_parse(view(&text)), -1.0)
  v == 1.0 ? 0 | v == 0.1 ? 1 | 2
}
```

Exit status 1: `"1" + "0"×800 + "e-800"` (exactly 1.0) parses as 0.1. `"1" + "0"×900 + "e-900"` parses as 1e-101,
`"12345" + "0"×900 + "e-900"` as 1.2345e-101. Go's `strconv.ParseFloat` returns 1, 1 and 12345 (checked);
the package header promises agreement with it. The repository's hard-case list has long integer parts only
without a compensating exponent, where both sides overflow. **1.0:** silently wrong number from valid input;
one-line fix (count dropped pre-point digits) plus a differential case.

### 5. Quadratic work on ordinary inputs: split/fields iteration, prefix checks, substring search — `medium`, CONFIRMED, reproduces at head

Documented in `STRINGS.md`, but against 75-standard-library §15 ("bounded work" for hostile input).
Measured on darwin/arm64, `--opt 2` (sources in `perf/`):

| Operation | Input | User time |
| --- | --- | --- |
| `text_split_next` loop (`strings.oak:648`: validates the whole source on every call) | 200 KB ASCII, 100,000 fields | 0.30 s |
| same | 800 KB ASCII, 400,000 fields | 3.92 s (4× input, 13× time) |
| same | 300 KB of `é,`, 100,000 fields | 2.58 s (3.08 s at head) |
| `text_split` (one validation) | 200 KB, 100,000 fields | < 0.01 s |
| `text_fields_next` loop (`:993`) | 200 KB, 100,000 words | 0.30 s |
| `text_has_prefix(src[at:], "/")` in a strip loop (`:530`: validates all of `src` to compare one byte) | 200 KB | 0.23 s |
| `text_index` (`:540`, naive scan) | haystack `a`×200,000, needle `a`×100,000 + `b` | 4.49 s |

`text_contains`, `text_replace`, `text_split`, `text_last_index` share the naive scan. **1.0:** the iterator API is
the one a user reaches for, and it is the slow one; a 2 MB haystack with a hostile needle costs minutes. Both
fixes (validate once per cursor or take `string`; two-way or SIMD search) are compatible only if the cursor and
parameter types are settled before the freeze.

### 6. Sixteen text read operations abort the process on invalid UTF-8 — `medium`, CONFIRMED, reproduces at head

`strings.oak:499`: `pub text_require: (src: []u8): () { assert(is_valid_utf8(src)) }`, called by `text_equal`,
`text_compare`, `text_equal_ascii_fold`, `text_has_prefix`, `text_has_suffix`, `text_index`, `text_last_index`,
`text_index_byte`, `text_index_rune`, `text_trim_space`, `text_trim`, `text_equal_fold`, and through them
`text_contains`, `text_contains_rune`, `text_trim_prefix`, `text_trim_suffix`.

```oak
import("strings")
main: (): i32 {
  bad: [1]u8 = [1]u8{ 255 }
  strings.text_equal(view(&bad), str_bytes("x")) ? 1 | 0
}
```

```
oak: assertion failed at <stdlib>/strings.oak:499        (exit 133)
```

`STRINGS.md` documents the trap; 75-standard-library §8 says "invalid encodings … are recoverable values". The
same package returns `InvalidEncoding` from its transforms, so the policy differs function by function. The root
cause is that the library takes `[]u8` rather than the validated `string` type, so it must re-validate (cost,
finding 5) and has nowhere to report failure from a `Bool`. **1.0:** an equality test that kills a server on one
bad byte, and a semantic that cannot be changed after the freeze.

### 7. `normalize` writes partial output on failure and does not report how much — `medium`, CONFIRMED, reproduces at head

```oak
import("normalize")
main: (): i32 {
  out: [8]u8
  r: Result[u32, normalize.NormalizeError] = normalize.normalize_nfd(span(&out), str_bytes("abcd\xc3\xa9\xc3\xa9\xc3\xa9\xc3\xa9"))
  normalize.normalize_ok(r) ? 9 | i32(out[0]) - 97 + i32(out[4]) - 101 + i32_bits_u32(normalize.normalize_written(r))
}
```

Exit 0: the call returns `DestinationTooSmall`, `normalize_written` is 0, and `out` holds
`61 62 63 64 65 cc 81 65`. The package header documents this "streaming discipline"; `STRINGS.md` says all
transforms leave the destination unchanged, and 75-standard-library §8/§18 require either atomic failure or a
result type that reports the committed prefix. Also: text with more than 256 consecutive non-starters is
`RunTooLong` (no stream-safe mode), and **SUSPECTED** `normalize_is_nfc` answers `false` for such text even when
it is in NFC (`normalize.oak:442-445` treats any error from the compare pass as "not normalized"; a 300-mark
input that does not compose would confirm). **1.0:** the result type has to change to fix it.

### 8. Importing `strings` costs 144 KB; `import(std)` makes an empty program 398 KB; nothing is stripped — `medium`, CONFIRMED, reproduces at head

darwin/arm64, default optimization, `stat` sizes (`size/`):

| Program | Bytes |
| --- | --- |
| `main: (): i32 = 0` | 16,880 |
| hello through `host` | 35,920 |
| + `strings.text_equal` only | 180,112 |
| + `strings.text_to_lower` | 180,048 |
| `unicode.unicode_lower` only | 135,872 |
| `grapheme.grapheme_count` | 197,328 |
| `normalize.normalize_nfc` | 314,624 |
| `float.float_format` | 39,280 |
| `url.url_parse` | 38,512 |
| `import(std)` with empty `main` | 397,824 (16,617 lines of C) |
| `strings.text_equal`, `--target linux/arm64` | 1,770,216 |

`--opt 2/3` change nothing. Cause: every package function is emitted with external linkage
(`nm` shows 232 global text symbols for the `text_equal` program, e.g. `_oak_unicode__unicode_ufold`), and the
driver passes no `-dead_strip` / `--gc-sections` / `-ffunction-sections` (no match outside tests), so all five
casing tables ride along with an ASCII comparison. **1.0:** contradicts the STM32-class goal in
75-standard-library §17 and the "no text service enters every program" rule in §5; fixable after 1.0 for
qualified imports, but `strings` importing `unicode` unconditionally is a package-cut decision.

### 9. Generated Unicode tables are exported mutable globals — `medium`, CONFIRMED, reproduces at head

```oak
import("unicode")
import("strings")
main: (): i32 {
  unicode.unicode_lower_table[2] = u32(122)
  out: [4]u8
  n: u32 = strings.text_result_value(strings.text_to_lower(span(&out), str_bytes("A")))
  i32(out[0])
}
```

Exit 122: lowercase of `A` is now `z`, process-wide. The generators mark every declaration `pub`
(`generate_unicode.py` `mark_pub`); the only protection is a comment ("callers must not mutate"). Applies to
`unicode_*_table` (5), `normalize_*_table`/`normalize_pool` (6), `grapheme_table`. **1.0:** any dependency can
change case mapping, normalization or segmentation for the whole program; the Lean results about the shipped
table data (`Normalize17`) describe data the program can overwrite; and twelve table names and layouts become
public API.

### 10. Float text conversion is about 11× slower than Go, 500× at the exponent extremes — `medium`, CONFIRMED (timed at the snapshot; `float.oak` unchanged at head)

`float.oak` always takes the exact 800-digit decimal path (three zeroed 800-byte arrays per format call).
2,000,000 operations each, `--opt 2`: parse of short decimals 330 ns/op (Go `strconv` on the same inputs:
29 ns/op); shortest format 520 ns/op (Go 48 ns/op); parse of `1e-320`, `1.7976931348623157e308`,
`2.2250738585072014e-308` and a 30-digit mantissa: 15.5 µs/op. **1.0:** correctness is right, so fast paths
(Eisel–Lemire, Ryu/Schubfach) can land later with identical output; listed because performance is a stated v1
goal; at the measured rate a megabyte of `1e-320,` (about 150,000 numbers) would take about 2.3 s to parse
(estimate, not run).

### 11. `url_parse` accepts malformed IPv6 literals — `medium`, CONFIRMED, reproduces at head

`url.oak:122-145` checks an IP literal by character class only (hex digits, `:`, `.`, at least two colons).

```oak
import("url")
main: (): i32 = url.url_ok(url.url_parse(str_bytes("http://[1::2::3:99999]/"))) ? 1 | 0
```

Exit 1. Also accepted: `[::::::::::]`, `[12345::1]`, `[::ffff:999.999.999.999]`, `[1:2:3:4:5:6:7:8:9:10:11]`,
`[.::]`. The code comment says so; the package and `STATUS.md` describe each component as validated against its
grammar. Related: `UrlError` carries no offset. **1.0:** a parser that will be used as a validator in front of
allow-lists should implement the `IPv6address` production; tightening later is a behavior change.

### 12. `uuid_v4`/`uuid_v7` fix a non-cryptographic generator into their signatures — `medium`, CONFIRMED (read `uuid.oak:53-78`; unchanged at head)

`uuid_v4: (state: [*]random.Xoshiro, dst: [*]u8)`. RFC 9562 §6.9 says implementations SHOULD use a CSPRNG; the
header warns the values "must not stand in for a secret", but the standard library has `crypto/drbg` and
`entropynative` and there is no way to use them here. **1.0:** the parameter type is the freeze; take the random
bytes (`[]u8` of 16 or 10) or a source constraint instead.

### 13. `json` exports 63 names, about 45 of them scanner internals, and is not a general JSON library — `medium`, CONFIRMED (unchanged at head)

`json.oak`: `json_token_full`, `json_key_ascii`, `json_scan_integer_slow`, `json_digits_at`, `JsonIntegerScan`
("Compact internal scan ABI", line 688), `json_array_index`, `json_copy_run`, … are `pub` because derived
decoders in user packages call them (71-codecs §12: "the bootstrap namespace does not yet provide private
functions"). What a user gets: derived encode/decode for fixed-width integers, `Bool`, records, fixed arrays,
`Option`, borrowed string tokens; one-string encoder/decoder. Not available: floats, copied string fields,
`encode` of a record with a view field, top-level arrays, dynamic values, and any way to ignore unknown fields
(`{"extra":…}` is always `UnknownField`, vector 60), which rules out consuming most third-party APIs.
**1.0:** freezing the package freezes the scanner's internal ABI.

### 14. Two literal spellings with different properties — `low`, CONFIRMED; borrow part fixed at head by `2c9142b8`

At the snapshot, `greeting: []u8 = text_literal("hello\n")` followed by
`host.host_write_all(host.host_stdout(), greeting)` fails with
`OAK-B0103: owner "__oak_text_literal_0" cannot be written while read-only views are active` (the literal is a
mutable global and the extern "may write all globals"); **fixed at head** (`compiler/text_literals.go` marks
literal storage). Still true at head: `text_literal` storage is emitted non-const
(`static oak_arr_u8_6 __oak_text_literal_0 = {…}`) while `str_bytes("…")` is `static const`; and
`cond ? str_bytes("yes\n") | str_bytes("no\n")` is rejected (`OAK-B0109: string view conversion requires an
explicit new binding`), as is `str_bytes` in a match arm. `STRINGS.md` and every example teach `text_literal`;
`str_bytes("…")` is the one hit by finding 1.

### 15. `text_index_rune` returns a scalar index; its siblings return byte offsets — `low`, CONFIRMED, reproduces at head

On `"héllo"`, `text_index_rune(s, 'l')` is 2 and `text_index(s, "l")` is 3 (`strings.oak:577-590`). There is no
function from scalar index to byte offset, so the result cannot be used to slice. Go's `IndexRune` returns a byte
offset. **1.0:** a naming trap that cannot be corrected compatibly.

### 16. 43 per-package `Result` accessors with three different failure defaults — `low`, CONFIRMED (unchanged at head)

`text_result_value` and `json_result_value` return 4294967295 on `Err`; `encoding_value`, `uuid_written`,
`path_written`, `float_written`, `normalize_written`, `url_written` return 0; `url_value` returns `url_empty()`;
`text_decoded` returns a sentinel scalar. 75-standard-library §8: "APIs never turn a recoverable failure into a
plausible zero, empty value, sentinel index, or default object." `option_or[T]` shows generics can express this
once. **1.0:** 43 frozen names doing the job of three generic functions, with zero-on-error variants that turn a
failed encode into an empty write.

### 17. `70-strings.md` is marked frozen but describes types that do not exist — `low`, CONFIRMED, reproduces at head

`STABILITY.md` line 33 marks the chapter frozen. Its §2–§3 (`Str[E, Unit]`, `StrBuf`, tags `Utf16`, `Ascii`), §6
(`recode[E, F]`) and §10 are "target interfaces" (§12 says so); §9 leaves `rune` undecided, and
`r: rune = u32(65)` passes the front end and fails in C (`use of undeclared identifier 'oak_rune'`, known
decision (b)). The library represents scalars as bare `u32` with run-time `InvalidScalar`. `STATUS.md` has no row
for `strings`, `unicode` or `protobuf`.

### 18. Unicode data pipeline gaps — `low`, CONFIRMED (unchanged at head)

`stdlib.yml` regenerates and diffs `unicode.oak`, `encoding.oak`, `normalize.oak` and the Lean tables, but not
`grapheme.oak` (`generate_grapheme.py` appears in no workflow or test). `unicode17.json` (casing) has no
extraction script — `extract_grapheme.py` and `extract_normalize.py` exist, `extract_unicode.py` does not — and
its recorded source is the `unicodetools` GitHub tree rather than `unicode.org/Public/17.0.0`. `unicode_is_space`
is hand-written (it is correct for White_Space today). No public constant states the Unicode version.
`UNICODE-LICENSE.txt` carries the Unicode-3.0 text and is referenced from every generated file, which is adequate
for redistribution; its copyright line reads "2001-2024" while the data is the 2025 release (**SUSPECTED**
mismatch with the notice shipped with 17.0.0; compare with `unicode.org/license.txt`).

### 19. Smaller confirmed items — `low` (all unchanged at head; the examples were rebuilt with `$OAK_HEAD`)

- `encoding.oak` header: "exactly one encoding decodes to each input", but `base64_decode` accepts both `Zg` and
  `Zg==`, `base32_decode` both `MY` and `MY======`; there is no way to require padding.
- `protobuf.read` reports wire types 6 and 7 as `UnsupportedWireType` (they are malformed); the package has no
  zigzag or fixed-width getters, no fixed-width writers, no packed fields; its tests (`examples/protobuf`) pass
  under `oak test` but are referenced only by `lib/rpc/tools/mutations.py`, not by a workflow.
- `examples/unicode/unicode.oak` and `examples/unicode/runes/runes.oak` are pre-rewrite stubs
  (`fn is_letter(r: strings.rune) -> Bool = False`) that do not parse; `STRINGS_ENCODING_SPEC.md`,
  `STRINGS_INTEGRATION.md`, `STRINGS_UTF16_UTF32_SPEC.md` describe syntax and types that no longer exist.
- `float.oak` header says the parser accepts "`inf`, `infinity`, `is_nan`" (a rename artifact for `nan`).
- `url_resolve`'s capacity check `len(base) + len(reference) + 1` (`url.oak:433`) can wrap in `u32`; stores remain
  bounds-checked, so the effect is a trap, but §8 asks for non-wrapping validation.

### Outside my scope (evidence only)

- **Match expression as the argument of a statement-position call emits invalid C** (snapshot and head):
  `show(pick() ? | .Ok(v) => v | .Err(e) => u64(999))` where `show` has `effects { Host.Write }` →
  `oak_show( ( /* match expression */ ) )`, `error: expected expression`. The same expression in a binding
  initializer works. Repro: `lit/matcharg2.oak`.
- **Typed array literal with a qualified element type fails to parse** (snapshot and head):
  `parts: [1]strings.TextRange = [1]strings.TextRange{ strings.TextRange { start: u32(0), end: u32(3) } }` →
  `parse failed: expected next token to be ':', received .` with no position; `[ … ]` works.
- **Diagnostics without positions or with internal names**: the two parse errors above; the fluent error in
  finding 3; borrow errors naming `"$argument:0:0x3c9d04b8a1a0"` (an address, so output is not reproducible) and
  `__oak_text_literal_0`.

## 4. Freeze risks

| # | Surface | Decision needed | Recommendation |
| --- | --- | --- | --- |
| A | Substrings as offsets: `TextRange{start,end}`, `PathRange{start,end}`, `UrlRange{start,end,present}`, protobuf `Window{start,size}` and `Field{start,size,next}` — four shapes for one idea, all a consequence of #107 | Ship 1.0 range-based, or wait for view returns | Decide with #107. If views cannot land, unify on one core range type and say in the spec that view-returning forms will be added beside, not instead |
| B | Three naming styles: `strings.text_equal`, `url.url_parse`, `uuid.uuid_parse` (prefix repeated); `bytes.equal`, `utf8.valid`, `protobuf.read`; `time.format_rfc3339` | One convention | Go-shaped short names behind the qualifier (75 §4 already says this); derive any flat aliases mechanically |
| C | `Option` in 17 public signatures (strings 9, url 4, uuid 3, path 1); no `Ordering` type exists, `text_compare`/`uuid_compare`/`bytes.compare` return `i32` | 75 §5/§17 step 1 | Rename and add `Ordering` before any text package is frozen |
| D | Trap on invalid UTF-8 in 16 functions; library takes `[]u8`, not `string` | Total functions or validated parameter type | Read operations take `string` (validated once, no trap, no re-validation); byte-level variants live in `bytes` |
| E | Integers where ADTs belong: `text_bom(): u32` (0–5), `text_case_size(src, mode: u32)`, `normalize_form(…, form: u32)`, `JsonToken.kind: u32`, `TextBuilder.status: u32`, every `*_error_code` numbering; Bool flag pairs (`base64_encode(dst, src, url, pad)`, `hex_encode(…, upper)`, `percent_decode(…, plus_as_space)`) | Keep or type | Sum types for kinds, modes and alphabets; keep numeric codes out of the stable surface |
| F | Iteration end as an error (`text_split_next` → `.Err(.Empty)`); `TextError` mixes encoding errors with `Empty`/`EmptySeparator` | 75 §8 says a named outcome | `Optional[TextRange]` or a `Next`/`Done` ADT |
| G | `TextBuilder{length, status}` and `JsonEncoder{written, status}` with public fields the caller pairs with storage by convention | Opaque or not | `pub(opaque)`; consider `buffer.Builder` as the one builder |
| H | Float text format: Go's `%g` (`1e+06`, `1e-05`, `+Inf`, `NaN`); parser accepts `inf`/`infinity`/`nan` | Freeze this spelling | Freeze, and name it (`float_format` = Go shortest); leave room for a JSON/ECMAScript spelling |
| I | Unicode version: behavior of case mapping, normalization and segmentation changes with each Unicode release | What "same behavior across 1.x" means for Unicode data | State that the Unicode version may advance in a minor release, and export it as a constant |
| J | Exported tables and scanner internals (findings 9, 13) | Visibility | Not `pub`; needs package-private access for derived code |
| K | `uuid` generator type (finding 12), `normalize` result type (finding 7), `text_index_rune` unit (finding 15) | — | Change before freeze |

## 5. The string story today, and gaps against a 1.0 user's expectations

**Types.** `string` (= `Str[Utf8]`, a compiler-validated borrowed view): supports `len`, `==`/`!=`, literal `+`
folding, `str_bytes`, `str_from_utf8`; no indexing, slicing, ordering, or storage in aggregates. `[]u8`/`[*]u8`
views and spans carry all library text. There is no owned or growable string. Concatenation is `TextBuilder` over
caller storage; number formatting is `append_u64`, `append_i64`, `append_u64_radix` and, separately,
`float.float_format`/`_fixed`/`_exp` into a scratch span; comparison is `text_equal`/`text_compare` (bytes),
`text_equal_fold`; slicing is `src[a:b]` by byte, `text_slice_range` to check scalar boundaries,
`grapheme.grapheme_next` for clusters; conversion is the six UTF transcoders, UTF-16 bytes, Latin-1.
**No width, padding, precision for integers, `append_f64`, format strings, or print function.**

**Six everyday programs** (`q1/`; all built with qualified imports and `host`):

| Program | Outcome | Friction |
| --- | --- | --- |
| Greeting from a name | works, third attempt | finding 3; finding 14 at the snapshot; a `true ? { … }` block is needed to end the span borrow before the buffer can be read; write result must be discarded with `_ =` |
| Print an integer and a float | works | no `append_f64`: format into a scratch array in its own scope, then `append_text` |
| Split on commas | works (`text_split` into `[8]TextRange`, or the cursor) | end of iteration is `.Err(.Empty)`; the cursor form is quadratic (finding 5) |
| Trim and lowercase | works first time, 20 lines | none; Final_Sigma correct |
| Parse `key=value` | works | trimming a sub-slice returns offsets relative to it, re-based by hand; result must be a record of ranges; nested `?` in a match arm needs braces (parse error has no position) |
| Join a list | **blocked** as written (`[3][]u8` is `OAK-B0109`) | only as ranges over one backing buffer with `text_join`, or a builder call per named view |

**Gaps** (✔ = can be added compatibly after 1.0):

- Strings in records and collections (#107) — not compatible to defer if the range API is frozen (risk A).
- Owned strings / allocator-backed builder ✔ (75 §17 step 6).
- Formatting: padding, width, float append, format strings ✔.
- JSON: floats, owned string fields, unknown-field policy, top-level arrays, dynamic values ✔ if `json` is
  experimental at 1.0.
- Path traversal safety: `path` is lexical POSIX-style only (Go's `path`, not `filepath`); `path_join(root, "../../etc/passwd")`
  cleans to a path outside `root`; no `is_local`, no join-under-root, no NUL rejection ✔. Note for callers: URL
  dot-segment removal correctly leaves `%2e%2e` alone, so decode-then-clean order matters.
- RFC 3339: `23:59:60` is rejected (the RFC's own leap-second example); `parse_rfc3339` covers 1677–2262 only, so
  `0001-01-01T00:00:00Z` needs `parse_rfc3339_datetime`; two parallel API pairs in one package ✔ to extend.
- Grapheme reverse iteration, word/sentence breaks, NFKC_Casefold, stream-safe normalization, collation, display
  width, locale tailoring ✔.
- Error offsets outside UTF-8 and JSON (`UrlError`, `FloatError`, `EncodingError`, `UuidError`, `TextParseError`
  are bare enums) — adding a field changes the type; decide before freeze.
- UUID versions 1, 3, 5, 6, 8; monotonic v7 ✔.
- Protobuf beyond a wire reader ✔ (experimental).

**Recommended v1 cut.** In: `utf8`, `strings` (after B–F), `unicode` (functions only), `grapheme`, `normalize`
(after finding 7), `encoding`, `float`, `varint`, `path`. In after fixes: `url` (finding 11, error offsets),
`uuid` (finding 12). Experimental: `json` (derivation and scanner), `protobuf`. Remove the text packages from the
flat `import(std)` prelude, or remove the prelude.

## 6. Debt and maintainability

- Conformance suites not wired: JSONTestSuite (the applicable `n_`/`y_` subset), Kuhn's `UTF-8-test.txt` (covered
  in effect by the Go differential), protobuf conformance, WHATWG URL data (out of scope for RFC 3986, worth
  stating). My generators in `t/` (`u8.py`, `path1.py` with `gopath/main.go`, `url2.py`, `json1.py`) are
  reusable as differential tests; the repository's `path` test has fixed expectations only.
- 160 of the 199 strict-profile loop failures (OAK-D0103) are in this area (strings 55, json 30, float 20, url 19,
  encoding 18, path 18): the text packages are the main obstacle to a strict-clean standard library.
- `STATUS.md` understates evidence for `encoding`, `uuid`, `varint`, `time` (rows show S/I/T; Lean law files
  exist) and has no rows for `strings`, `unicode`, `protobuf`.
- Duplicate helpers across packages: hex digit tables in `encoding` and `json`; scalar/space predicates in
  `strings` rather than `unicode`; three `*_copy` loops; per-package result accessors (finding 16).
- Stale files: section 3 finding 19.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| TXT-01 | Emit string literals without open-ended hex escapes | Finding 1 | e2e test: for every byte pair (b1, b2), `str_bytes` of the two-byte literal equals the source bytes, under ASan, C and native lanes; `"éa"`, `"\0001"`, `"\x012"` pinned | S | P0 | — |
| TXT-02 | Decide the substring representation | Finding 2, risk A | Spec text in `70-strings.md`; either a record with a `string` field compiles and runs, or one range type replaces the four | L | P0 | #107 |
| TXT-03 | One identity for prelude and package types; fluent calls resolve under mixed imports | Finding 3 | `fl2.oak` and `fl3.oak` build and return 5; or `import(std)` no longer exposes text packages and says so with a positioned diagnostic | M | P0 | decision (c) |
| TXT-04 | Naming, `Optional`, `Ordering` pass over text packages | Risks B, C, E, F | `oak mod api` snapshot of each text package has no repeated package prefix, no `Option`, no `i32` ordering, no `u32` mode/kind parameter | M | P0 | TXT-03 |
| TXT-05 | Text read operations stop trapping | Finding 6, risk D | `final/trap.oak` returns a value; no `assert(is_valid_utf8` remains in `strings.oak` public paths | M | P0 | TXT-04 |
| TXT-06 | Make tables and scanner internals non-public | Findings 9, 13 | `final/tablewrite.oak` is rejected at compile time; `json` exports ≤ 20 names; derived decoders still build | M | P0 | package-private visibility for derived code |
| TXT-07 | `uuid` takes random bytes or a source constraint | Finding 12 | `uuid_v4` callable with `crypto/drbg` output; RFC 9562 A.6 test unchanged | S | P0 | — |
| TXT-08 | `normalize` failure contract | Finding 7 | `final/nfd_partial.oak` leaves `out` zero, or the error carries written/consumed counts and a resumption test passes | S | P0 | — |
| TXT-09 | `text_index_rune` returns a byte offset (or is renamed) | Finding 15 | test on `"héllo"` returns 3; a scalar-index function has "scalar" in its name | S | P0 | — |
| TXT-10 | Count dropped integer digits in `dec_set` | Finding 4 | `final/float800.oak` exits 0; differential generator emits > 800-digit integer parts with negative exponents | S | P0 | — |
| TXT-11 | Publish the v1 text cut | Section 5 | `STABILITY.md` and `STATUS.md` have a row per text package; `70-strings.md` separates implemented from target text | S | P0 | TXT-02 |
| TXT-12 | Linear search and validate-once iteration | Finding 5 | `perf/index_quad.oak` under 50 ms; `perf/split_quad4.oak` within 2× of `text_split` | M | P1 | TXT-05 |
| TXT-13 | Strip unreferenced package code and data | Finding 8 | hello + `strings.text_equal` ≤ 45 KB on darwin/arm64; empty `import(std)` program ≤ 20 KB | M | P1 | — |
| TXT-14 | Float fast paths with identical output | Finding 10 | existing differential tests pass; short-decimal parse ≤ 60 ns/op, shortest format ≤ 100 ns/op on the CI arm64 host | M | P1 | TXT-10 |
| TXT-15 | `IPv6address` grammar and error offsets in `url` | Finding 11 | the six literals in finding 11 are `InvalidHost`; valid forms from RFC 4291 §2.2 accepted | S | P1 | TXT-04 |
| TXT-16 | Close the data-pipeline and CI gaps | Findings 18, 19 | `stdlib.yml` diffs `grapheme.oak`; `extract_unicode.py` regenerates `unicode17.json` from `Public/17.0.0`; `oak test examples/protobuf` in a workflow; stale examples and legacy `STRINGS_*.md` removed | S | P1 | — |
| TXT-17 | Native proofs for text laws | Section 9 | `oak prove` decides the `JsonDigits` word laws and a universal varint/hex round trip without Lean; wall time reported in CI | L | P1 | prover: inductive loop reasoning |
| TXT-18 | Wire external suites | Section 6 | JSONTestSuite subset, protobuf wire conformance and the `t/` differentials run in `e2e-stdlib-*` | M | P1 | — |
| TXT-19 | Formatting basics | Section 5 | `append_f64`, padded integer append; program 2 needs no scratch array | S | P2 | TXT-04 |
| TXT-20 | JSON breadth | Finding 13 | floats, owned string fields, an ignore-unknown policy with a depth-bounded skipper | L | P2 | TXT-06 |
| TXT-21 | Path and time interop | Section 5 | `path_is_local` and a join-under-root helper with traversal tests; leap-second policy stated and tested | S | P2 | — |

## 8. Open questions for the maintainer

1. **Is the 1.0 text API offset-based or view-based?** Recommended: do not freeze `strings`, `url`, `path` until
   #107 is decided; if views slip past 1.0, unify the range types now.
2. **Does `import(std)` survive 1.0 for text?** Recommended: no; qualified packages only.
3. **Should `strings` take `string` instead of `[]u8`?** Recommended: yes for search, compare and trim; it removes
   the trap, the re-validation, and half of finding 5.
4. **Is there a `rune` type?** Recommended: decide now; either a refined `u32` before the freeze or strike
   70-strings §9 and keep `u32`.
5. **Is `json` in the v1 cut?** Recommended: experimental, with the `encode`/`decode` contextual forms marked
   stabilizing.
6. **Unicode version across 1.x?** Recommended: may advance in minor releases; exported constant; conformance
   files updated in the same change.
7. **Leap seconds and base64 padding policy**: keep rejecting `:60`, and keep accepting both padded and unpadded
   input? Recommended: document both as deliberate; add a strict-padding decode later.
8. **Float spelling**: freeze Go's `%g` forms and `+Inf`/`NaN`? Recommended: yes, named as such.

## 9. Proof status of text-package laws (coordinator update, point 1)

| Package | Native `oak prove` | Lean, about extracted Oak code | Lean, about a model (how it is tied to the Oak source was not checked beyond the tests named) | Tests only |
| --- | --- | --- | --- | --- |
| `encoding` | `spec/oak/stdlib_encoding`: hex round trip (512 cases), base64 two-byte (65,536), URL one-byte (256), by enumeration | `EncodingLaws` (hex round trip and strictness), `Base64Laws`/`Base64StrictLaws` (universal round trip), `Base32*Laws`, `Percent*Laws` | — | RFC 4648 vectors, Go differential |
| `varint` | `spec/oak/stdlib_varint`: `u16` round trip and size, `i16` zigzag (65,536 each) | `VarintLaws` (round trip for every `UInt64`, canonicity) | — | — |
| `uuid` | — | `UuidLaws` (v4/v7 fields, format/parse round trip) | — | RFC 9562 A.6 |
| time RFC 3339 | — | `TimeRFC3339Laws`, `TimeRFC3339RoundtripLaws` (`rfc3339_codec_roundtrip`) and about forty `Time*Laws` files | — | — |
| `utf8` validator | — | — | `Utf8Validity`, `Utf8Blocks.program_valid` (36 theorems), `Utf8Stream`, `Utf8Flat`, `Utf8Lookup` | differential tests tie the Oak program to the model |
| `grapheme` | — | — | `GraphemeBreak.machine_agrees` | all 766 lines of GraphemeBreakTest; 18^5 exhaustive against a Go transliteration |
| `normalize` | — | — | `Normalization` (39 theorems); `Normalize17` discharges the data hypotheses on generated tables | all 20,034 lines of NormalizationTest |
| `json` | — | — | `JsonDigits` (16 bit-blasted lemmas for the word-parallel digit scan), `BinaryCodec` | everything else |
| `strings`, `unicode`, `url`, `path`, `float` text | — | extraction only (`StringsExtracted` 2,603 lines, `UrlExtracted`, `PathExtracted`, `FloatExtracted`, `UnicodeExtracted`): 0 theorems | — | all laws |
| `protobuf` | — | — | — | `examples/protobuf` |

Measured: `oak prove` decides the three encoding theorems in 2.98 s and the four varint theorems in 2.46 s
(roughly 0.7 s per 65,536-case theorem). So today native proof for text is bounded enumeration of one- and
two-byte inputs; every universal statement rests on Lean, and the three largest packages (`strings`, `url`,
`path`) plus float text have no stated law at all.

What a native replacement needs, in order of fit:

1. **Bit-vector laws** (`JsonDigits`, the base64 24-bit word identities, UTF-8 table brackets): these are
   fixed-width facts the SAT rung already handles; restate them under `spec/oak/` and drop the Lean copies.
2. **Finite-state agreement** (`GraphemeBreak.machine_agrees`: machine versus rules over 18 symbol shapes): a
   product-automaton or inductive-invariant check; the protocol/invariant machinery is the natural home.
3. **Table-data hypotheses** (`Normalize17`: closure and inverse over about 3,000 table entries): exhaustive
   evaluation over constants, feasible with the existing decider once tables are visible to theorems and
   immutable (finding 9 undermines the claim today).
4. **Universal loop laws** (varint, hex, base64 round trips; RFC 3339 round trip; UTF-8 validator equals the
   Table 3-7 predicate on every byte list): need induction over loops with stated invariants and unbounded
   spans. `oak prove` has no such rung for library code; this is the capability that decides whether Lean can be
   retired for the standard library, and its speed is unmeasured because it does not exist.
5. **Laws that are not stated anywhere yet**: `text_split`/`text_join` inverse, `text_replace` length formula,
   `path_clean` idempotence, `url_remove_dot_segments` idempotence, parse/format round trip for integers and for
   floats (shortest output parses back). The first four are cheap to state as native theorems over bounded
   inputs now and would have a home when rung 4 exists; the float one is the highest-value target, since
   finding 4 is exactly a violated instance of "agrees with the reference on every input".
