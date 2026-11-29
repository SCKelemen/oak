# Codecs: Phantom-Typed Producers and Consumers

**Status: normative design with JSON strings and derived record codecs.**
`stdlib/json.oak` implements strict string encoding/decoding, bounded SIMD
runs, and a phantom-policy encoder cursor (§10). The compiler derives
concrete JSON encoders and decoders and lowers immediate producer/consumer
composition (§12–13). General codec interfaces, borrowed decode results,
and fusion remain design work. Prerequisites are listed in §9.

## 1. What is borrowed from weePickle, and what is not

weePickle's decomposition is right for Oak: a **producer** deconstructs a
value into operations, a **consumer** builds a result from them, and
connecting a producer directly to a consumer does not require an
intermediate document tree. That is the no-hidden-allocation doctrine
applied to serialization.

weePickle's *mechanism* is not right for Oak. Its `From[T]` / `To[R]` are
interface objects — visitor instances passed at runtime — and "the
abstraction disappears" rests on the JIT inlining through them. Oak's
abstraction never exists at runtime because it lives in the **type**: the
format, the encoding, the policy, and the validation state are phantom
type parameters, and every codec is a monomorphized generic function. There
is no visitor object to inline away.

## 2. The three phantom axes

```oak
Text[E]                   // E: Utf8 | Utf16 | Utf32 — representation
Encoder[Format, Policy]   // Format: Json | MsgPack …; Policy: Strict | Replace
Decoder[Format, Policy]
Bytes[State]              // State: Unchecked | ValidUtf8 — validation state
```

Phantom parameters select behavior during specialization and occupy no
storage unless the implementation genuinely needs runtime state:

- `Text[Utf8]` is a pointer plus a byte length; `Text[Utf16]` a pointer
  plus a `u16`-unit length. The encoding needs **no discriminator** — no
  stored tag, no pointer bits, no PAC tricks — because the compiler knows it.
- **Representation** (`Utf8` vs `Utf16`), **policy** (strict decoding vs
  replacement of malformed input), and **state** (unchecked vs validated;
  an encoder expecting a field vs expecting a value) are three distinct
  compile-time distinctions, and they compose independently.

This is the `Str[Utf8]` doctrine (`70-strings.md`) and the phantom-index
doctrine (`Idx[Thread]`, `40-records.md`) generalized: the phantom carries
*which* — which encoding, which format, which state — the way `Idx[P]`
carries *which pool*.

## 3. The surface

```oak
// value <-> bytes: T and the format are both static
encode[T, F]: (value: T, out: [*]u8): Result[u32, EncodeError]
decode[T, F]: (input: []u8, storage: [*]u8): Result[T, DecodeError]

// text: the phantom is the protocol
transcode[Utf8, Utf16]: (src: Text[Utf8], dst: [*]u16): Result[u32, TranscodeError]

// schema-less format-to-format: an event stream into a type-parameter sink
stream[F, S]: (input: []u8, sink: [*]S): Result[(), DecodeError]
```

`encode[User, Json]` monomorphizes to one straight-line function driven by
`User`'s declared fields and typed tags (§5). Encoding returns the written
length; decoding constructs the requested value into caller-provided
storage. Fluent adapter spellings (`from(x).to[Json](out)`) are surface
sugar over these functions and must lower to the same direct calls.

Schema-less format-to-format transcoding can use direct structural visitor
operations. It need not materialize an event ADT. An explicit event buffer
is an optional adapter with caller-owned storage; bulk text, byte, and
array operations must remain available to specialized implementations.

## 4. Zero cost, defined

"Zero cost" means **no additional overhead compared with equivalent
handwritten code, verified in the generated C.** Monomorphization alone
does not guarantee every wrapper disappears, and specialization can grow
code size; both are measured, not assumed.

| Feature | Runtime cost |
| --- | --- |
| Phantom format, encoding, policy, or state | no stored tag |
| Statically selected codec | direct specialized calls |
| Fluent adapters | no allocation; wrappers must vanish in emitted C |
| Caller-supplied output | the buffer and cursor state, nothing else |
| Parsing, validation, transcoding | the necessary computation |

Verification is the SIMD/intrinsics precedent (`93-simd.md`): golden and
differential tests over the emitted C, asserting the absence of wrapper
calls and the presence of the direct form.

### 4a. One bounds check per record, one validation per string

Two costs handwritten code does not pay, and derived code did: a derived
record writer preflighted the whole value once and then every field writer
measured and checked capacity again, at every nesting level; and a string
was validated as UTF-8 in one pass and scanned for escapes in another. Both
are removed the way a scheduler removes redundant work — by making the
boundary explicit — and both keep the pre-fusion form as the oracle.

- **Checked entry, unchecked interior.** For each type the derivation
  emits `__oak_json_write_unchecked_T(value, dst, offset): u32`, which
  writes a value the caller has measured into storage the caller has
  checked and returns the count, and `__oak_json_write_T`, the entry
  callers reach by name: measure once, `bytes_range_fits` once, then the
  unchecked writer. Field writes inside a record's unchecked body call the
  fields' unchecked writers; the primitives have the same pair
  (`json_u64_write_at`, `json_i64_write_at`, `json_bool_write_at`,
  `json_string_write_at` under `json_*_encode_at`). Every store the
  unchecked form makes is still a bounds-checked Oak store, so a caller that
  broke the contract traps rather than writes out of range; the contract
  that failure leaves the output unchanged holds because the checked entry
  never calls the writer unless the whole value fits. The generated C is the
  witness: the unchecked body of a record contains no capacity check, no
  size call, and no assertion, and the checked entry contains exactly one of
  each (`compiler/e2e_codec_fusion_test.go`).
- **Fused validation lane.** `json_string_scan` is the escape scan with one
  more accumulator: the same sixteen-byte loads that classify escape bytes
  OR the high bits, and the scalar tail does the same, so the run comes
  back with an ASCII verdict. `json_string_encode_size` runs the full UTF-8
  validator only when some run or escape byte was not ASCII. Every ASCII
  byte is a valid scalar, so the verdict is exact; the encoding error keeps
  its precedence over the size error because the decision is taken before
  any result is returned. `json_string_encode_size_reference` is the
  unfused form, and a differential test requires the two to agree on ASCII,
  escapes, long runs, valid multibyte, and invalid UTF-8 at every position
  class, compiled and interpreted.

Not taken from the scheduler: tile choice as semantics (byte codecs are
exact, so a block size carries no meaning), predicated zero-fill tails (no
semantic zero, no overread — section 11), and fusing the size pass into the
write pass (a single speculative pass would need rollback and break the
unchanged-on-failure contract; the two passes stay, and the redundancy
between them is what 4a removes). The remaining candidate is a
classification pass over the field list so a statically sized record skips
the size pass entirely (`docs/notes/codec-fusion-lessons-2026-09.md`).

## 5. Derivation from typed tags

`encode[T, F]` and `decode[T, F]` for a declared record are **derived**:
generated Oak code, checkable like any other, read from the record's
declared fields and typed tags (`40-records.md` §12). The generation is a
structured compiler transformation: the derivation builds typed syntax
(`compiler/synth.go`, the same nodes the parser produces) with a fresh
resolution context per generated function and a distinct position per node,
so no Oak source text is templated and reparsed, and every generated shape
is a node the checker, lowering, backend, and interpreter already know:

```oak
json: tag = { name: string, omit: Bool }

User: type = struct {
  id(json: "user_id"): u64
  score(json: { name: "score", omit: true }): u32
}
```

Derivation is a compile-time projection — the OCaml `deriving` doctrine,
never runtime reflection (the Elm rule). Codec derivation is the tags'
first consumer, and the reason tag namespaces are closed and typed: a
misspelled tag is a compile error before it can silently change wire
output.

Combinators follow weePickle: a decoded value may be mapped, an encoded
value projected, and both combined — with **fallible mapping** so decoding
an integer into a validated `UserId` returns an error. A bidirectional
codec does not imply a lossless round trip; that is a separate, stated
property.

## 6. Validated state is only as strong as its construction

`Bytes[ValidUtf8]` proves something only because:

1. the marker cannot be forged — the sole constructors are `validate`
   (performs the real check once and returns the validated type) and an
   explicit `unsafe` assumption that is recorded (`50-borrowing.md`,
   `LANGUAGE_MODEL.md` string validity); and
2. the borrow checker forbids mutation of the underlying bytes while the
   validated view lives — views are read-only, and a writable span over the
   same storage cannot coexist with it.

A freely constructible marker would prove nothing. The same rule governs
encoder typestate: `Encoder[Json, ExpectingValue]` is produced only by the
field-writing operation, so a value written without a preceding key is a
type error, not a malformed document.

Phantom types encode these distinctions; they cannot independently
establish memory safety (ownership does that) or hardware privilege
(capabilities do that), and runtime input still needs its runtime checks.

## 7. Two contracts that stay explicit

- **Borrowing.** Decoded views are tied to the input or to supplied
  storage. Escaped JSON strings must be unescaped *into* that storage; a
  decoded `Text[Utf8]` never points at memory the caller did not provide.
- **Buffering.** Streaming decode requires the discriminator first. A
  format that places it late does not get a bounded hidden buffer; it gets
  the non-streaming decode with caller-provided `[N]u8` scratch and an
  explicit overflow error. The buffering requirement is a *type* (which
  decode was called), not a runtime parameter.

## 8. What NOT to do

- Do not wrap the UTF transcoders in a per-scalar visitor. They are
  already direct span-to-span loops; a visitor would slow
  the fast path to fit an abstraction. Text stays phantom-encoded
  functions (§3).
- Do not introduce runtime codec dispatch by default. When the format is
  chosen at runtime, match the format ADT **once** at the boundary and
  dispatch into the monomorphized functions — never carry a runtime format
  tag through the codec.
- Do not begin with text. Begin with a JSON codec derived over records,
  where the composition model earns its keep.

## 9. Prerequisites and order

1. **Constrained-generics monomorphization** with method-set constraints
   (`20-types.md` §11.2 records the gap): `encode[T, F]` must require
   `F: Format` statically, and constrained templates must specialize the
   way unconstrained ones now do.
2. **Tag-driven derivation** as generated Oak code (§5).
3. **Borrowed decoded views** — **implemented** (§13a): a record with
   `View[u8, R]` fields decodes as views of its input, tied to the input's
   region by `50-borrowing.md` §8c (region-indexed returns, ADT payloads
   included). Scalar and fixed-array fields still decode into the returned
   value; a string field the program wants copied and unescaped stays a
   caller-storage `json_string_decode` on the returned view.
4. Then the first codec: JSON over declared records, verified zero-cost
   per §4.

## 10. Concrete JSON string codec

The first implementation exports:

- `json_string_encode_size(src)`, `json_string_encode(dst, src)`, and
  `json_string_encode_at(dst, offset, src)`;
- `json_string_decode_size(src)` and `json_string_decode(dst, src)`;
- `json_encoder().append_json_string(dst, src).finish_json()`.

Results are `Result[u32, JsonError]`; lengths count bytes. Decoding accepts
exactly one quoted JSON string, without surrounding whitespace. It supports
all JSON escapes and paired UTF-16 surrogate escapes, rejects lone
surrogates, unescaped controls, invalid UTF-8, and trailing content. Encoding
preserves UTF-8 and escapes controls as `\\u00xx`. Neither path adds a NUL
terminator. Input and output must obey ordinary non-aliasing borrow rules.

Both directions preflight validity and output size before writing, so errors
leave the entire destination unchanged. Explicit preflight followed by an
encode/decode repeats validation: a size result is not a validity capability.

`JsonEncoder[JsonStrict]` has only two u32 fields: written bytes and sticky
error status. The policy is phantom. This bootstrap cursor emits one string
value; empty finish and a second successful append are syntax errors. It is
not a record/object builder or protected validation proof. Public cursor
fields do not establish validity for arbitrary forged cursor values.

## 11. SIMD, locality, and fusion

The concrete string scanner classifies 16 contiguous bytes per full block
using portable SIMD operations; the AArch64 backend supplies NEON lowering.
Unescaped runs copy with vector loads/stores and a scalar tail. Every vector
load fits within the actual view; no hidden input padding or cache-line-size
assumption exists. UTF-8 validation is a separate existing runtime pass.
There is no claim of fused UTF-8 validation or simdjson-equivalent parsing.

The steady-state working set is input/output spans plus scalar cursors and
vectors. No document tree, per-character event allocation, or token array is
required. Two-pass atomic output trades additional reads for unchanged output
on failure. Future incremental sinks must name their partial-write contract.

Future structural scanning should retain block classification, reductions,
prefix scans, and index compaction in compiler IR until fusion decisions are
made. Futhark's vertical/horizontal and scan-scatter fusion are useful models:
remove temporary arrays and combine compatible passes, subject to effects,
error ordering, bounds, and ownership. Monomorphization alone does not provide
these transformations. Scratch indexes remain explicit where materializing
them is beneficial; the IR must not mandate an event object per byte/token.

Futhark's uniqueness/consumption model also makes an operation's cost part
of its contract: an update must not silently copy an entire array. Oak uses
its own view/span ownership model, and must preserve source/result alias
relationships and consumption effects across codec composition. A generic
fluent wrapper cannot erase those facts or silently insert a copy to resolve
an ownership error.

CPU SIMD and multicore/GPU parallel execution are separate choices. The kernel
and hypervisor codec path must not implicitly launch workers or GPU work.
Physical cache tuning, kernel SIMD-context eligibility, native M-series
throughput, and code-size claims require target-specific verification.

Tests exercise strict escape semantics against Go's JSON decoder, malformed
inputs, exact/tiny buffers, and boundaries around 16/32/64 bytes. Generated C
checks cover allocation absence and the presence of NEON load/store paths;
these are not an assembly-level proof that all fluent wrappers disappear.

References: [weePickle](https://github.com/rallyhealth/weePickle),
[Futhark scan-scatter fusion](https://futhark-lang.org/blog/2026-03-24-scan-scatter-fusion.html),
[Futhark uniqueness and updates](https://futhark-lang.org/blog/2022-06-13-uniqueness-types.html).


## 12. Derived JSON encoding (implemented subset)

With `import(std)`:

```oak
json: tag = { name: string }
Point: type = struct { x: i32, y: i32 }
Sample: type = struct {
  id(json: "sample_id"): u64
  active: Bool
  position: Point
}

// value: Sample; output: [*]u8
encoded_size[Sample, Json](value)
encode[Sample, Json](value, output)
from[Sample](value).to[Json](output)
```

All three operations return `Result[u32, JsonError]`; lengths are bytes.
`Json` is a compile-time format marker. The fluent form emits identical C
to the direct form and evaluates the source expression once. `from` is an
immediate producer expression, not a storable codec object or borrowed
aggregate. The codec words (`from`, `encode`, `encoded_size`, `decode`,
`decode_located`) are contextual forms: an ordinary declaration keeps its
name, including a generic function called with explicit type arguments.
`import(std)` does not reserve those names as exports. An undeclared codec
word must appear in an immediately consumed, explicitly typed codec call;
no implicit codec search or runtime format dispatch occurs.

Supported values are all fixed-width signed/unsigned integers, `Bool`,
top-level `string`, and closed concrete records recursively containing
supported integer, boolean, or record fields. Fields emit in declaration
order. Integers use exact decimal text, including i64 minimum and u64
maximum; they never pass through floating point. JSON string encoding
uses the bounded SIMD implementation in §10.

A declared `json` tag schema can rename a field with a string literal,
either the bare first `name` property or `{ name: "wire_name" }`. Duplicate
wire names and unimplemented projection properties (including `omit`)
are errors. Ordinary type checking still validates the tag schema and all
generated field accesses. Unknown tags are not silently accepted.

The compiler generates ordinary Oak size, write, and encode functions;
they pass the same type, borrow, resource, and discipline checks as source
functions. Full size preflight precedes output mutation. Insufficient
space leaves output unchanged. Generated helpers retain capacity checks
because the bootstrap namespace does not yet provide private functions.
The input record follows Oak's existing value-passing ABI; this feature
does not introduce a borrowed-record ABI or claim that native compilers
eliminate every aggregate copy or repeated measurement.

This first projection requires explicit concrete names at expansion time.
Type aliases, generic record applications, codec calls depending on an
unspecialized type variable, top-level arrays, floats, ADT variants, and borrowed
record fields are not yet derived. `FromTo[T]`, generic visitor dictionaries, custom format implementations,
and derivation-time omission policies are not implemented by this subset.
Derived decoding is specified in §13. Failures are compile
errors, not serialization fallbacks or runtime reflection.

## 13. Derived JSON decoding (implemented subset)

```oak
// input: []u8
direct: Result[Sample, JsonDecodeError] = decode[Sample, Json](input)
fluent: Result[Sample, JsonDecodeError] = from[Json](input).to[Sample]()
located: Result[Sample, JsonFault] = decode_located[Sample, Json](input)
```

The first two spellings lower to identical C; the third is the same read
with the failure's byte offset kept ("Positions", below). Decoding returns a concrete value inside
`Result`; no boxed value, generic document tree, token array, or allocator
is required. For this fixed-size subset the destination is the returned
value, so there is no separate output-storage argument. Input is borrowed
read-only; no reference to its bytes escapes in the result unless the
record declares a view field (§13a), in which case the result borrows the
input for as long as it lives and the borrow checker says so.

### 13a. Borrowed decoded views

```oak
Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
r: Result[Frame, JsonDecodeError] = decode[Frame, Json](input)
r ? | .Ok(f) => json_string_decode(dst, f.payload) | .Err(e) => ...
```

A record may declare a region parameter and use it in `View[u8, R]` fields
(`50-borrowing.md` §8c). Such a field decodes as **the JSON string token
itself, quotes included**: the bytes between the surrounding quotes in the
input, escape sequences untouched, validated by the tokenizer as a
well-formed string. Nothing is copied. Unescaping is the caller's, on
demand, with `json_string_decode(dst, f.payload)` into storage the caller
sizes — or never, when the bytes are only compared or forwarded. A
non-string value in that position is `TypeMismatch`.

The derived reader and decoder carry the region: `__oak_json_decode_Frame`
takes `View[u8, R]` and returns `Result[Frame[R], JsonDecodeError]`, so at
the call the bound `Result` is a reborrow of the input's owner and the
`.Ok(f)` binding in a match reborrows it for the arm; writing the input
while either lives is `OAK-B0103`. A result that is matched directly or
unwrapped with `try` is held the same way without a binding
(`50-borrowing.md` §8c, increment 7). Because the viewed bytes are handed back
without decoding, a borrowed record's decoder validates the whole input as
UTF-8 on success as well as on failure, so a successful decode still
establishes the input's encoding. Views are the sound zero-copy form for
the frame scan a storage engine wants to hand back; the reader assembles
the record once, at the end, from the fields it collected, so no zero
record holding views ever exists.

Limits: one region per record; a borrowed record is not encodable by
derivation (`encode` reports why — the view is a token, not a value to
re-escape); nested borrowed records are not derived; the fixed-array and
nullable forms of a view field are not derived.

Supported targets are fixed-width integers, Bool, and closed concrete
records recursively containing those types, including fixed-size array fields
(§14). Record fields may appear in
any order. All declared fields are required; duplicate and unknown fields
are errors. The `json` name tag from §12 governs both directions. Matching
compares decoded Unicode scalars: an escaped spelling of a field name is
the same field, including surrogate-pair spellings. No normalization or
case folding is implied. Plain ASCII keys use direct byte comparison;
escaped and non-ASCII keys use Unicode-scalar comparison. Tokenization uses
bounded SIMD string runs and fixed local schema-key arrays; no
unescaped key buffer is constructed. Field dispatch is currently linear
in the number of declared fields, not a hash lookup or a fused scan.

The root decoder validates UTF-8, consumes one value, and permits only
JSON whitespace before and after it. It rejects trailing values/content,
malformed number grammar, unescaped string controls, invalid escapes,
and unpaired surrogates. Integer targets accept integer lexical forms;
fractions and exponents are `TypeMismatch`, even if mathematically integral.
Unsigned targets reject a minus sign, including `-0`; signed targets accept
`-0` as zero. Decimal accumulation and target-width checks report overflow
before conversion; no number passes through floating point.

`JsonDecodeError` distinguishes `InvalidEncoding`, `InvalidSyntax`,
`TypeMismatch`, `NumericOverflow`, `MissingField`, `DuplicateField`, and
`UnknownField`, plus `LengthMismatch` for fixed arrays. InvalidEncoding takes precedence over all other errors. Other errors are fail-fast:
unknown/duplicate fields can be reported before their values are parsed.
Errors do not contain a partly constructed output record. The decoder does
not mutate caller storage. Returning `Result[T, JsonDecodeError]` still uses
Oak's existing value ABI; no claim is made that all aggregate copies vanish.

**Positions.** `decode_located[T, Json](input): Result[T, JsonFault]`
reports every failure with the byte offset it was detected at:
`JsonFault { error: JsonDecodeError, at: u32 }`. The offset is the start of
the offending token after whitespace — a value that is malformed, of the
wrong type, or out of range; the opening quote of an unknown or duplicate
key; the byte where a separator or colon was expected; the byte past the
value where trailing content begins; the first byte after the object when
a field is missing; the element or closing bracket that makes a fixed
array's length wrong — and, for `InvalidEncoding`, the first ill-formed
UTF-8 byte (`strings.utf8_first_error`, `70-strings.md` §4a). Nested
readers pass their fault up unchanged, so a failure deep in a record
names its own byte. `decode[T, Json]` is `decode_located` with the offset
dropped; the two report the same error code on every input. The position
costs nothing on the success path: the derived readers keep the scanner's
one-call hot path (§18, §19) and compute `json_skip_space` for the offset
only when an error is being built. `compiler/e2e_json_located_test.go`
pins sixteen offsets, one per error class and site, under the sanitizers.

Each helper returns `JsonDecoded[T]` (a concrete value and next byte offset). Nesting follows the finite schema: no runtime-depth stack allocation or
unbounded recursive JSON-tree traversal is introduced. Read helpers use
ordinary bounds checks, and out-of-range explicit helper offsets trap.
The root wrapper is the whole-document validation boundary; offset helpers
are not independently validated-input capabilities.

Borrowed strings, top-level arrays, general ADTs, floats, dynamic schemas, and aliases
are not derived yet. `decode[string, Json]` fails with guidance to use the
existing `json_string_decode` into a caller-provided span. Relaxing that
restriction requires explicit storage/lifetime contracts, not boxing.

Tests cover integer limits in every width, nested and reordered records,
escaped Unicode keys, malformed inputs, missing/duplicate/unknown fields,
trailing content, and C address/undefined-behavior sanitizers. Fluent/direct
C equality and allocator absence are checked alongside encoder regressions.

## 14. Fixed-size array fields (implemented subset)

```oak
Sample: type = struct { readings: [4]i32, flags: [2]Bool }
// input: []u8; output: [*]u8
value: Result[Sample, JsonDecodeError] = decode[Sample, Json](input)
// encode[Sample, Json](sample, output) and both fluent spellings also work.
```

Closed records may contain nonempty `[N]T` fields where T is a supported
integer, Bool, or concrete record. Records inside arrays may themselves
contain array fields. Arrays remain inline in the owning record and concrete
Result payload. No box, heap allocation, token tree, or separate array buffer
is introduced. Generated bounded loops have code size independent of N.
The ordinary record layout and borrow checks still apply.

JSON uses ordinary arrays, including for `[N]u8` (numbers, not base64).
Decoding requires exactly N elements; shorter or longer arrays report
`LengthMismatch`. Trailing commas, missing separators, and truncation are
syntax errors. Element errors propagate unchanged. Error reporting remains
fail-fast: an excess element can trigger a length error before its contents
are validated. No partial output is returned. Encoding measures the entire
record before writing, retaining destination-too-small atomicity.

Array lengths must be positive integer literals representable by u32 and
fit the backend's supported record layout. Zero-length arrays, slices,
spans, direct multidimensional array fields, and top-level array codec
arguments are not part of this subset. Use a named record around each
array level. Borrowed string elements still require explicit storage and
lifetime work. Record passing/returning may copy the inline arrays under
the existing value ABI; large arrays therefore have real stack and copy
costs. These loops do not introduce numeric SIMD parsing or guarantee
vectorization; bounded SIMD string scanning remains available to keys.

Sanitizer tests cover nested record arrays, scalar boundaries, length and
syntax errors, round trips, and unchanged short destinations. Fluent/direct
C equality (excluding source-location comments) and allocator absence are
checked for array-bearing records.

## 15. Nullable record fields (implemented subset)

A field `id: Option[u64]` encodes `.Some(n)` as a JSON integer and `.None`
as `null`. The same rule applies to Bool and supported concrete records,
including records with fixed array fields or other nullable fields. These
are required nullable fields: an absent key is still `MissingField`, and
null is distinct from an absent key. No omission/defaulting policy is
inferred. Duplicate and unknown field rules remain unchanged.

The concrete Option tag and payload live inline in their owning record;
no boxing, heap storage, or pointer tagging is introduced. The backend
places the tag and single-payload union with checked layout arithmetic
and C size/alignment/offset assertions. Aggregate copies remain possible.
Nested Option applications, Option of a bare array or borrowed string,
and arrays of Option are outside this initial derivation subset. A named
record can wrap an array. Nullable values do not weaken input validation
or encoding's complete preflight before modifying the output buffer.

## 16. Two API levels and the simdjson performance target

Oak offers a typed convenience layer and explicit lower-level operations.
The intended producer/consumer split follows
[weePickle](https://github.com/rallyhealth/weePickle), with static concrete
composition in Oak. High-level `decode[T, Json]`, `encode[T, Json]`, and
immediate `from[...](...).to[...]` calls derive typed operations; they must
not require an intermediate document tree or erased visitor allocation.

Low-level users control input views, output spans, offsets, and reusable
storage. Current building blocks include `json_token`, `json_read_integer`,
`json_string_decode`, and `JsonEncoder[JsonStrict]`. These helpers are not
interchangeable with complete-document validation: token and offset helpers
do not establish that a whole input is valid JSON. A general streaming
reader/writer and public typed visitor protocol are still design work.
Future streaming APIs must state chunk boundaries, incomplete-input
behavior, output exhaustion, lifetime rules, and validation coverage.
Both API levels should share scanning/conversion kernels; high-level
convenience must not force scalar processing or hidden allocations.

Matching simdjson on Apple M-series is a target, not a measured result.
Key scanning uses bounded SIMD runs; integer conversion uses scalar and
word-parallel operations, and field lookup remains linear. Successful typed
parsing establishes UTF-8 validity; failure paths retain a full validation
pass to preserve error precedence. Removing abstraction overhead alone
does not establish parity across JSON workloads. Investigate fused structural/UTF-8
scanning, faster checked numeric conversion, schema-specialized field
matching, and reusable bounded work buffers based on profiles. Any padded
input fast path requires an explicit verified readable-capacity contract;
the ordinary view API must retain bounded reads at its tail.

Follow [simdjson's performance guidance](https://github.com/simdjson/simdjson/blob/master/doc/performance.md)
when comparing: reuse parser/work buffers, distinguish setup from steady
state, and report number-heavy workloads separately. Measure on the same
M-series machine, compiler settings, and core configuration. Record exact
versions, bytes/s, time/document, allocations, and scratch/output capacity;
use consumed checksums and both warm-cache and streaming-sized workloads.
Compare full validated typed materialization with equivalent work; selective
extraction is a separate benchmark with its validation coverage stated.
No general parity claim accompanies this implementation. The native [typed JSON comparison](../../benchmarks/json/README.md)
now implements a first integer/Bool/fixed-array workload against pinned
simdjson On-Demand, with preflight validation and consumed checksums.
Its CI includes native ARM64 execution on hosted virtual Apple M1 machines;
these are not controlled dedicated-hardware results.
Allocation instrumentation and additional schemas remain future work.

## 17. Measured decoder fast paths

The common integer path validates and accumulates decimal digits in one
scan. Target-width checking remains in the concrete derived reader. For
`M = UINT64_MAX = 10q + 5`, multiplying magnitude `m` by ten and adding digit
`d` is safe exactly when `m < q` or (`m == q` and `d <= 5`). The implementation
uses `q = 1844674407370955161`. The first 19 digits need no overflow
check because `10^19 - 1 < UINT64_MAX`; subsequent digits multiply only
after the cutoff check. Overflow is sticky while the rest of the digit sequence is scanned.
Leading zeros, decimals, exponents, non-number tokens, and malformed suffixes
fall back to the original reader, preserving syntax/type/overflow precedence.
The original implementation remains available as `json_read_integer_slow`
for differential checks, not as a separate relaxed parsing policy.

Fixed-array lookahead now checks only for a closing bracket after whitespace;
it no longer parses an element token before the element reader parses it.
Punctuation has a small token wrapper; other tokens retain the full parser.
ASCII keys avoid per-scalar Unicode decoding, while escapes and non-ASCII
keys retain the existing semantic comparison.

The standalone UTF-8 validator has a bounded 16-byte SIMD ASCII fast path. An entirely
ASCII input is valid UTF-8; any high bit delegates to the original complete
validator. Incomplete tails use scalar reads. This does not fuse UTF-8 with
JSON syntax checking, relax JSON control-character rules, or assume readable
padding. The portable SIMD fallback remains available when NEON is disabled.

Differential sanitizer tests compare values, signs, offsets, and exact error
categories against the original integer reader. Tests cover every one-byte
input, u64 bounds, signed forms, malformed suffixes, long overflow sequences,
and deterministic random integers. Key tests compare escaped and Unicode
spellings against the original semantic matcher. UTF-8 tests sweep every byte
value at every position of a 65-byte buffer and valid/invalid sequences across
vector boundaries. These checks accompany the arithmetic argument above;
no new machine-checked proof of the complete parser is claimed.

The benchmark workflow now compares a pinned pre-optimization Oak revision
with the candidate on the same Linux and ARM64 macOS runner, using five
samples of 1,024,000 documents per backend. Paired reports check compatible
metadata and report simdjson timing drift as a noise indicator. Raw samples
remain in workflow artifacts. See [recorded measurements](../../benchmarks/json/RESULTS.md).
Field dispatch remains linear, numeric accumulation now includes word-parallel batches, and
aggregate copy elimination is not guaranteed. These results support specific
improvements on this schema, not universal parser or language superiority.

## 18. Schema matching and compact integer scans

Derived records compare bounded literal key spellings directly when the wire
name contains at most 32 printable ASCII bytes without quotes or backslashes.
The comparison includes both quotes and verifies the readable length before
indexing. Other spellings fall back to the full tokenizer and Unicode matcher,
including escaped equivalents of known fields. Duplicate, unknown, missing,
and malformed-key behavior remains unchanged. This is linear schema dispatch,
not a structural index or a general SIMD JSON parser.

Empty-object and post-comma array lookahead inspect only the relevant closing
byte after whitespace. Colons and separators use direct bounded checks where
every other token must produce InvalidSyntax. Positions requiring distinctions
between malformed syntax and a valid value of the wrong type retain token
classification. Successful typed decoding establishes UTF-8 validity as described
below; failures retain a complete validation pass.

The implementation-only JsonIntegerScan contains magnitude:u64, next:u32, and
status:u32. Status 0/1 denotes positive/negative success; larger values encode
json_decode_error_code + 1. Its 16-byte C layout permits register returns on
AArch64, avoiding the indirect aggregate return of Result[JsonInteger,
JsonDecodeError] in the hot scanner. Derived readers perform target-width
checks on this concrete value. The public json_read_integer API still returns
Result[JsonInteger, JsonDecodeError]; no pointer encoding, boxing, allocator,
or change to public error categories is involved. This layout is an internal
optimization, not a stable public wire format or a promise for every backend.

The native benchmark can retain generated C and assembly with --inspect.
Sanitizer coverage includes every truncated prefix of a representative record,
escaped key aliases and duplicates, malformed separators, and numeric error
precedence. Updated measurements and their scope are in the benchmark results.

## 19. Word-parallel scanning and successful-parse validation

Record fallback key matching lives in a separate derived helper, keeping its
fixed key storage out of the common reader's live state. Plain literal keys
and Boolean spellings use bounded little-endian word comparisons plus scalar
tails. Array lookahead classifies an initial closing bracket as LengthMismatch
and a closing bracket after a comma as InvalidSyntax, without a second scan.
Whitespace scanning tests the byte in the loop condition.

The integer scanner processes eight ASCII decimal digits at a time when eight
bytes remain within the first-19-digit bound. A word mask validates every byte
before combining adjacent digits into pairs, four-digit groups, and an
eight-digit number. The aggregate update is magnitude * 100000000 + group.
At most 19 accumulated digits fit u64, so this update cannot overflow. The
existing cutoff handles subsequent digits, and the original slow reader
preserves leading-zero, suffix, type, and overflow error precedence. This is
word-parallel arithmetic (SWAR), not eight heap values or a padded overread.

The C backend recognizes complete 4/8-byte little-endian packs written as
ORs of unsigned widened bytes shifted by 0, 8, ... bits. Recognition requires
the same u8 view identifier, the same side-effect-free offset identifier,
consecutive offset additions, and the matching unsigned result width. It
emits a helper with one overflow-safe range check and ordinary unsigned byte
loads from a common pointer. C optimization can combine those into one word
load; unaligned access, strict aliasing and byte order remain portable. Other
expressions retain their existing lowering. Out-of-range access still traps.
This compiler optimization applies to ordinary Oak expressions, not JSON names.

For the current derivation subset (integers, Bool, records, fixed arrays and
required nullable fields), a successful complete parse establishes valid UTF-8:
all value tokens, delimiters and whitespace are ASCII; direct key matches are
ASCII; other successful key matches validate UTF-8 or JSON Unicode escapes.
Nested readers satisfy the same property, and the root consumes the full
input. The success path therefore needs no additional UTF-8 pass. On any
failure, including trailing content, the root validates the entire input
before returning the error, preserving InvalidEncoding precedence even for
invalid bytes beyond the first syntax error. Extending the derivation subset
requires preserving this property or reinstating an explicit validity check.
The public standalone token and offset readers do not gain a whole-document
validity guarantee.

Sanitizer regressions sweep every byte value through digit lanes and through
every position of a representative record, check unaligned 32/64-bit loads
against a scalar oracle, and verify traps at short and extreme offsets.
Escaped-key, nullable, numeric-boundary and truncation tests remain in place.
These are executable checks and an algorithmic argument, not a machine-checked
proof of the complete compiler transformation or parser.

## 20. Inline scalar decoding, decode-once keys, proven digit arithmetic

Measured against a hand-written decoder for the benchmark schema — the
ceiling a schema-specialized decoder can reach, 47 ns per document where
simdjson On-Demand takes 68 and the derived decoder took 78 on the same
machine — the derived reader's cost was in its shape, not its arithmetic:
a `Result[JsonDecoded[T], JsonDecodeError]` round trip per scalar field
(an aggregate return through memory for `u64`, the error code mapped to a
variant and back), a full tokenizer call for every opening brace and
bracket, a byte-at-a-time tail after each word of digits, three Unicode
comparisons for every escaped key, and an out-of-line scanner.

The record reader now decodes integer and Boolean fields in place: the
compact `JsonIntegerScan` status and the width check set the reader's
status, a success stores the value and advances. Array elements scan from
the lookahead position the closing-bracket test already moved past the
whitespace. The opening brace and bracket are one byte after whitespace;
only a mismatch calls the tokenizer, to pick between InvalidSyntax and
TypeMismatch as before. The per-type readers `__oak_json_read_T` and
decoders remain the public per-type API and are unchanged.

The integer scanner takes every word: eight digits when the word is all
digits and within the nineteen that never overflow (as before), and
otherwise the run of digits at the word's front, counted with no branch
and no count-trailing-zeros instruction — the lowest set bit of the
non-digit mask, isolated and turned into `256^k`, times the constant whose
byte `j` holds `7 - j`, leaves `k` in the top byte — and combined by the
same three multiply-and-add steps after being moved to the high bytes
over ASCII zeros. The byte loop takes only the twentieth digit on and the
last seven bytes of the input. `Oak.JsonDigits` decides each of these
facts by bit-blasting the 64-bit word: the non-digit mask leaves a lane
clear only for a digit, whatever the neighbouring lanes carry into it
(`non_digit_mask_sound`); the run count is the index of the lowest marked
lane (`digit_run`); an all-digit word reads as its eight digits
(`word_value`); and the partial word of a run of `k` reads as those `k`
digits, for every `k` from one to seven (`partial_value_k`).

An escaped or non-ASCII key reaches the classifier as before, which now
decodes it once into sixty-four bytes of stack (`json_key_decode`) and
compares bytes against each field's spelling (`json_key_decoded_equal`) —
the verdict of the Unicode comparison, since code points compare equal
exactly when their canonical UTF-8 does — and keeps the per-field Unicode
comparison for a key that does not fit. `json_skip_space` is total (an
offset at or past the end is returned unchanged) and `json_scan_integer`
leaves its offset check to the slow reader, so neither asserts on the hot
path; `json_space` decides the common case with one comparison.

The C backend forces the scanner, its word arithmetic, whitespace
skipping, the value boundary test and the decoded-key comparison inline
wherever they are compiled in (`codegen/codegen.go`, `codecHotHelpers`):
they are exported and some contain loops, so the leaf-helper shape rule
would not pick them, and a call inside every derived reader's loop costs
more than their bodies.

A second pass, guided by a program-counter profile of the emitted reader
(lldb sampling; Instruments is not installed on the benchmark machine):
the value-boundary test is one table load on a masked index
(`json_boundary_table`, proven in range) instead of seven comparisons; the
run at a word's front is taken up to the nineteenth digit and a tail of
four to seven bytes goes through one four-byte word with the same three
functions (`Oak.JsonDigits`, the 32-bit theorems), so the byte loop is
left the twentieth digit and fewer than four bytes; the deriver's
remaining-bytes guard is the wrap-free `len(src) >= n && at <= len(src) - n`,
under which every key and Boolean byte read is proven, and the backend's
byte-pack coalescer accepts a literal base offset and emits the `_proven`
twin without a range check when the checker proved every byte
(`codegen/byte_pack.go`); eight-byte key spellings compare as one word;
separators after values and elements are one byte read under its guard,
no token record; the whitespace after the opening brace is skipped once.

String tokens are validated where they are scanned: `json_string_scan`
takes a run sixteen bytes at a time with the escape lanes and the high
bits of each block as two `movemask` masks, locates the first escape byte
with `ctz` and folds in the high bits of the lanes before it, takes the
tail through a block ending at the input's end with its earlier lanes
shifted off, and reports whether the run was all ASCII; `json_token_full`
validates a run with a byte above ASCII with `is_valid_utf8` (the SIMD
validator) before accepting the token. Every other byte a successful
decode consumed is ASCII by construction, so the borrowed-record success
path no longer validates the whole input; failures keep the whole-input
pass for InvalidEncoding precedence.

The scanner also hands the reader the byte that ended the number: the
compact status's low byte is the code as before, and when a word saw the
terminator, bit 9 is set with that byte in bits 10 to 17. The record
reader and the array loop take a comma or a closing bracket or brace from
it without a whitespace skip or a load, and an element after such a comma
goes straight to the scanner when the byte after the comma starts a
number; a closing bracket or whitespace there still takes the lookahead,
so `[1,]` stays InvalidSyntax at the bracket. The public
`json_read_integer` masks the code.

On the local harness (`benchmarks/json/run.py --samples 9`, Apple arm64,
the machine otherwise idle, the simdjson control in every run) the fourth
pass took the derived decoder from 1.20 times simdjson's time to 1.00 —
75.5 ns per document against 63.0 before, 64.5 against 64.6 after; the
profile-guided pass then took it to 0.93 on the record workload and, on
the new event workload of about 880 bytes with two borrowed strings and a
sixty-four element array, from 1.72 to 1.40 (seven paired samples each,
under load; `benchmarks/json/RESULTS.md`). The remaining gap on the large
document is the per-number dependency chain of the array and the reader's
per-element bookkeeping, and is the next target.

## 21. A structural index for fixed integer arrays

A program-counter profile of the event reader after section 20 put every
hot line on one dependency chain: a number's word load waited on the
previous number's run count, so the sixty-four elements of a `[64]u32`
parsed strictly one after another, and simdjson — whose first stage
finds every structural character of the input at once — stayed ahead on
the workload by a quarter.

The derived reader of a fixed array whose element type is an integer now
opens with a local structural index. `json_array_index` takes one pass
over the array's span sixteen bytes at a time: the comma and
closing-bracket lanes of each block as `movemask` masks, the position of
each set lane by `ctz`, the last block overlapping what the loop covered
with its earlier lanes shifted off, a byte loop only for an input shorter
than a block; it stops at the first closing bracket or when the marks
array — the declared length, on the stack — is full, and returns the
count. When the count is the length and the last mark is a closing
bracket, every element's extent is known, and each is parsed from its own
bytes by `json_digits_at`: whitespace before it skipped, a sign noted,
then one word for up to eight digits (the partial word of section 20) or
two words for up to sixteen (a whole word times `10^k` plus the partial
word of the remaining `k`), the words loaded from the input's last eight
or sixteen bytes and shifted when the number lies that close to the end,
so the loads are proven and no byte past the input is read. No run count
is taken and no element depends on the one before it, so the parses
overlap as far as the machine allows; the marks the index recorded are
the separators, and a mark that is not where a number ends shows up as a
byte that is not a digit.

The index is an accelerator, never an authority. A sign on an unsigned
type, a leading zero on more than one digit, a byte that is not a digit
anywhere in the extent (a space before the separator included), more
than sixteen digits, a magnitude past the width, or a count other than
the declared length leaves `at` and the count where they were, and the
sequential loop of section 14 reads the array with the same error codes
and the same fault offsets as before; the fast path stores into the
result only on its own success, and the sequential loop then overwrites
nothing it did not itself read. For other element types the statement is
empty.

`Oak.JsonDigits` licenses the arithmetic: `partial_value_k` gives the
value of a partial word of `k` digits (`json_digits_at` builds exactly
`partialWord`), `word_value_bound` shows a word of eight digits reads
below `10^8`, and `two_words_fit` that a whole word times `10^k`, `k ≤ 8`,
plus a partial word stays below `2^64`, so the 64-bit combination never
wraps. The tests pin the emitted shape (the index call, the extent call,
the `_proven` packs) and the verdicts: the fast path and the sequential
loop agree on whitespace around elements, signs, sixteen-digit values and
the width boundaries, and every shape the index does not cover reaches
the loop's code (`compiler/e2e_json_array_test.go`).

A per-line count profile of the record reader (`llvm-cov` over an
instrumented build, section 17's method) then found the residue between
it and the hand-written ceiling: seventeen range-checked byte reads per
document whose guards the checker could not see — the sign and
leading-zero tests of the indexed elements guarded by the separator
rather than the length, the closing bracket read through an array
element, the colon test spelled as a disjunction, the scanner's first
digit read outside its own guard, and the escape decoder's hex digits —
and two and a half unproven word loads per document in the scanner's
word loop, whose guard `len(src) - at >= 8` was not the wrap-free form.
Each is now spelled under the guard the checker recognizes (a local for
the last mark, `!(at < len && src[at] == ':')` for the colon, the whole
scan under the first digit's guard, literal offsets for the hex digits),
so the emitted reader, scanner and key path carry no range check. The
scanner also takes the twentieth digit — the one that can overflow — from
the register when the count capped the run, with the same overflow test
the byte loop applies, and reads the byte after it as the terminator, so
a full `u64` costs no byte-loop step and no separate load; the value
arithmetic is unchanged and the earlier theorems apply as before.

What the count profile left was the escaped key: one document in four
spells a key with a `\u` escape, and that document took the general
tokenizer, then a decode of the key into a stack buffer and a byte
comparison against each field — about thirty nanoseconds, eight
amortized over the corpus, the whole residue against the hand-written
ceiling. The classifier built every field's spelling as a local byte
array with a store per byte on each call; a spelling of plain printable
ASCII is now a view of a string literal, static storage in the emitted C
(`str_bytes`), and only a spelling with other bytes is built byte by byte.
The key decoder stores each byte under its own `out < len(dst)` guard, so
the store is proven, and an escape whose scalar is ASCII — `\u0061`, the
common case — is one byte stored directly, the general UTF-8 encoder kept
for the rest. Those two changes measured neutral: the cost was the two
passes themselves. So a key the spellings miss is now decoded in one pass
when it is plain ASCII with escapes to ASCII scalars (`json_key_ascii`):
a byte loop from the opening quote copies printable bytes and resolves
escapes through the same `json_escape`, reports the offset after the
closing quote and the decoded length, and answers "not this shape" for a
byte above ASCII or below space, DEL, an escape to a non-ASCII or invalid
scalar, a missing quote or a key past sixty-four bytes — whereupon the
reader takes the tokenizer and the general classifier exactly as before,
so every verdict and fault position is the tokenizer's. The decoded bytes
go to a compare-only classifier (`__oak_json_keydecoded_T`) that the
general classifier also ends in. The inline test pins the classifier's
literal spellings, the fused path in the reader, and the decoders'
range-check-free bodies.

Measured on the local harness with the simdjson control in every run
(`benchmarks/json/RESULTS.md`, eighth pass, load average 55 to 135): the
event workload from 1.23 times simdjson's time to 0.91 in two repeats,
the record workload from 0.91 to 0.81 and 0.95 to 0.82 — the derived
decoder below simdjson On-Demand on both workloads. A first version that
indexed the array and then ran the sequential scanner from each recorded
start, verifying each separator with a whitespace skip, measured 1.42×:
the index pays only when each element parses from its own bytes.

## 22. Derived binary codec (implemented subset)

With `import(std)`:

```oak
bin: tag = { endian: string }
Inner: type = struct { a: u16, b(bin: "be"): u16 }
Header: type = struct {
  magic(bin: "be"): u32
  version: u16
  flags: [4]u8
  count(bin: { endian: "be" }): u64
  ok: Bool
  inner: Inner
  lanes: [2]Inner
}

encoded_size[Header, Binary](value)        // Result[u32, BinaryError]: the constant
encode[Header, Binary](value, output)      // Result[u32, BinaryError]
decode[Header, Binary](input)              // Result[Header, BinaryDecodeError]
from[Header](value).to[Binary](output)
from[Binary](input).to[Header]()
```

`Binary` is a compile-time format marker beside `Json`. A closed record of
fixed-width integers (`u8`–`u128`, `i8`–`i64`), `Bool`, nested records, and
fixed arrays `[N]T` is a **fixed layout**: fields packed in declaration order with no padding, each
integer at its width in its own endianness, `Bool` one byte (`1`/`0`),
records and arrays inline. Endianness is per field through the `bin` tag
— the bare string or `{ endian: "le" | "be" }` — and little-endian
otherwise; the tag applies to integer fields of two bytes or more (a
record's fields carry their own, a byte has none). Signed integers travel
as their two's-complement bits. Two more shapes keep the layout fixed:

- **Presence fields.** `count: Option[u32]` is one presence byte — `1`
  present, `0` absent — followed by the payload's bytes, zeros when absent
  (`Oak.BinaryCodec.opt_none_payload`: nothing of a value leaks). Decoding
  rejects a presence byte above one (`InvalidPresence`) and validates the
  payload only when present. An array of `Option` has no derived layout;
  wrap the element in a record.
- **Byte runs into the input.** A record with a region parameter may
  declare `payload(bin: { bytes: 16 }): View[u8, R]`: exactly that many
  bytes, decoded **zero-copy** as a subslice of the input — the derived
  functions carry the region, so `decode[Frame, Binary]` takes
  `View[u8, R]` and returns `Result[Frame[R], BinaryDecodeError]`, and the
  borrow checker ties the decoded record to its input as for the JSON
  views of §13a. Encoding copies the view's bytes and refuses a view of any
  other length (`LengthMismatch`, checked before the destination, bytes
  unchanged). One region per record; a nested record with view fields is
  not derived.

Strings and recursive records have no fixed layout and are refused with
the reason.

The size is a compile-time constant, so encoding checks its destination
**once**, as the literal comparison `len(output) >= SIZE`, and then stores
every byte at a constant offset — `i * stride + K` inside a fixed array's
loop — under that fact; the extents prover discharges each store
(`Oak.Extents.constant_under_min_length`, `scaled_under_bound`), so the
emitted C is one length test and straight-line direct stores: no byte
helper, no bounds-check helper, no call for a nested record (its fields
are inlined). A short destination is refused with the bytes unchanged.
Decoding checks its input once the same way (`InputTooShort` below the
layout's size; longer input is read at its front, the header-of-a-page
case), reads every byte directly, validates every `Bool` byte
(`InvalidBool` above one, reported after the whole record is read), and
constructs the value. There is no positioned form: a fixed layout fails
as a whole, and `decode_located` names the JSON operation. The fluent
spellings lower to the same C as the direct calls
(`compiler/e2e_binary_codec_test.go` holds the witness — the derived
bodies contain no checked access and exactly one length test — the exact
bytes of a mixed-endian header, a `u128` in both orders, and the round
trip in both realizations).

**The layout report.** Every derived layout is reported as information
(`OAK-C0101`, listed by `oak vet` and never rejecting): one line per
record with its size and each field's offset, size, shape, and
endianness — `derived Binary layout Header: 36 bytes — magic@0:4 u32 be,
version@4:2 u16 le, flags@6:4 [4]u8, …`. The report is computed from the
same field walk the encoder and decoder are built from, so it cannot
drift from the bytes (`compiler/e2e_binary_codec_test.go`).

`Oak.BinaryCodec` states the byte laws: reading the `w` bytes written for
a value gives the value modulo `256^w`, exactly within the width
(`fromLE_toLE`, `fromBE_toBE`, and the `_of_lt` forms); big-endian is
little-endian reversed; a record's bytes are its fields' in order, its size
their widths' sum, and decoding the encoding returns every field
(`decodeFields_encodeFields`, `_exact`); with presence fields and byte
runs as items, `decodeItems_encodeItems` says the same of the whole
layout; a valid Bool byte decodes to the Bool that wrote it. The qualified
`endian` package (`endian.read_u32_be` and kin) remains for hand-written
formats; a header that is a record no longer needs it.
