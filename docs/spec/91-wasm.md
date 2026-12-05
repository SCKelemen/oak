# Experimental Core Wasm profiles

Status: implemented experimental subset with execution tests; not formally
verified. Design: [Wasm/WASI/browser roadmap](../notes/wasm-wasi-browser-2026-09.md).
Coverage: [target matrix](../targets.md).

## 1. Target and artifact

`core/wasm32` emits one import-free Core Wasm module directly from checked
structured OptIR bound to its canonical CFG projection. The target uses 32-bit
pointer/data-model metadata. The scalar profiles use no linear memory. The memory profiles below add checked views, storage, and byte SIMD. The target has no C fallback, host imports, start
function, WASI ABI or Component Model output. By default the module exports every checked function by name.
Use `--wasm-exports` with a comma-separated list of checked function names to
choose the host API. For example, a package can expose `valid_text` over
`strings.utf8_validate` with this command.

```sh
oak build --target core/wasm32 --wasm-exports valid_text -o text.wasm ./text
```

The compiler checks the whole source program and its top-level declarations.
It lowers the named functions and follows calls in their checked OptIR, including
implicit calls to the UTF-8 validator. Callees outside the export list are private.
The function limit applies to that entire call graph. The corresponding compiler
API is `comp.WithWasmExports("valid_text").EmitWasm()`. Memory profiles retain
their standard memory exports and entry guards.

`oak build --target core/wasm32 -o program.wasm program.oak` writes binary bytes.
Without `-o`, the single-package output is `out.wasm`. `Compilation.EmitWasm()`
selects this profile and returns bytes, typed export metadata, a profile identity
and `TranslationVerified=false`. `ByteValidation` records successful independent
decoding/type validation of the final bytes and their SHA-256; it is diagnostic,
not a certificate. Native/assembly/CPU options are incompatible;
the CLI also rejects native/C/link/optimization/extraction switches for this
target. `--verified` is unavailable and must fail, never fall back.

`EmitWasmWithReport()` additionally returns diagnostic target and artifact-DAG
provenance. A checked target description and owned structured-function and CFG
snapshots feed a materialization node; exact reprojection must match before the
structure can guide lowering. A separately revisioned admission node validates
actual bytes/manifest before anything is returned. `wasm.EncodeCandidate` and
`wasm.EncodeStructuredCandidate` are explicitly untrusted encoding APIs;
ordinary callers use the corresponding combined emit API. Neither a recipe key nor this graph grants
translation-verification authority. See the
[target pipeline boundary](../notes/target-pipeline-2026-09.md).

## 2. Admitted subset

- Concrete function declarations with direct calls; one Oak result, which may be
  a flattened record or sum (§2.4).
- `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`, `Bool`, and Unit
  results/locals, plus records and non-recursive sums of them (§2.4). Unit
  parameters are not admitted. Exported Bool inputs outside 0/1, narrow integer
  inputs outside their range and sum tags naming no variant trap.
- Constants, copies, negation, wrapping addition/subtraction/multiplication,
  unsigned bitwise AND/OR/XOR and complement, Bool not, equality and
  signed/unsigned comparisons.
- Signed/unsigned division and remainder at every admitted width, with the trap
  and overflow behavior specified below.
- Checked logical shifts, value-preserving widening and the `trunc`,
  `saturating`, `bits` and `checked` named conversions (§2.3).
- CFG branches, conditionals, loops, `break`, bare/`order`/`unsafe` blocks,
  zero-initialized typed locals, `assert`, and matches over Bool, integer and
  sum values (§2.2, §2.4).
- Type, record and tag declarations, and top-level bindings whose storage needs
  no code, read as folded constants when no statement writes them (§2.1).

Global writes, mutable or measured globals read at run time, linker-section
placement, load-time initializers, external bodies, dispatch, methods, function
values, strings, recursive or indexed (GADT) sums,
aggregate equality, unresolved generics, `u128`, float, and unknown
operations/effects refuse the whole emission. No partial successful
module may hide a refused function. Calls must resolve within the emitted module
and match exact Oak parameter/result types, not just erased Wasm carrier types.

A refusal of the lane is a diagnostic, `OAK-C0305` (`15-diagnostics.md`
§2.1), in the lane's words:

```text
error[OAK-C0305]: scan.oak:3:33: wasm: pick: variant Some payload does not match its declaration
```

It stands at the most exact place the refusal holds: the form the lowering
stopped at; for a call in code the compiler generated, the clause that asked
for the code (`15-diagnostics.md` §10); else the declaration the lane was
lowering, a function or a top-level declaration; else the file alone, for a
refusal about the module as a whole (the number of its functions) and for
the emitter's own limits, which it meets in a function it knows by name.
The lane said these in words of its own, with no code, no file and no line,
and some under the name and digest of an artifact of the optimizer. The
build for this target is not held to the checks of the compiled lanes
(`90-backend.md` §5b names the C backend and the native lanes): a program
`oak vet` refuses under them reaches the lane, which lowers it or refuses it
here. Whether it should is not settled.

Integer exports use Wasm's signed JS carriers; hosts interpret the returned bits
using the retained Oak type. The playground displays unsigned results accordingly.
Execution resources are finite; no total-termination guarantee is made.

The extended source forms of §2.1–§2.4 are an OptIR lowering profile that only
the Wasm emitter requests. The native candidate search and the public `OptIR`
inspection API keep the established subset, so their candidates and reports do
not move. Every extended form lowers to the closed OptIR vocabulary, extended by
`control.assert`, `integer.trunc`, `integer.saturate` and `integer.bits`, and
multi-result direct calls.

### Byte views in linear memory

A module that only needs read-only byte access uses `oak.wasm.memory.v1`.
The host writes bytes into the exported, initially one-page `memory` and
passes the byte offset and length as consecutive i32 arguments. The host can
grow the memory between calls. Entry checks use the exclusive end at 64 bits.
Indexing checks the full Oak index against the view length before loading a
byte. An empty view may start at the end of memory. Modules containing only
scalar operations keep their existing profiles.

### Checked storage and SIMD

The direct emitter selects `oak.wasm.storage.v1` for programs that borrow
fixed arrays, slice views, write spans, or use the supported byte-vector
operations. The module owns one growable, unshared wasm32 memory. Its active
data segment holds folded integer tables and shared byte-array initializers.
Its immutable `__heap_base` export gives the first byte available to the host.

Hosts place inputs and outputs at or above `__heap_base.value`. A slice or
span takes two i32 arguments, the byte offset and the **element count**.
The entry checks the entire extent at 64 bits. Nonempty external arguments
that overlap reserved storage trap. The host must respect Oak's borrow rules
for overlapping buffers and preserve the reserved bytes. A fixed array or
naturally laid out named struct takes one address and has by-value semantics.
An owned result is an address valid until the next call into the instance.
Copy the result into host-owned storage before retaining it or passing it back.
For example, `http_count(base, n)` scans `n` bytes of host input, and
`http_feed(carry, 1, base, n)` updates one caller-owned carry struct.

Arrays are contiguous. Named structs use declaration order, natural alignment,
and trailing padding. The supported elements are fixed-width integers up to
64 bits, fixed arrays, and nested structs of these types. Local objects occupy
fixed per-function slots. Declarations initialize their storage on each
execution. Large constant byte-array declarations copy from a shared template
or fill an all-zero array in place. For medium templates, the emitter can use
16-byte moves within the known source and destination bounds. Each declaration
owns its writable bytes. Fixed-size copies of 1, 2, 4 and 8 bytes can use a
single integer load and store. A 16-byte copy can use one vector load and
store within the module size budget. Each move reads the full source before
writing and accepts unaligned addresses.
The emitter rejects call cycles that would reenter a function
with live slots. Each object is limited to 1 MiB and total reserved storage
to 16 MiB. Structs with explicit layout attributes are outside this profile.

A variant can carry a naturally laid out named struct whose fields are all
fixed-width integers up to 64 bits. Within a sum the record travels by
value, one Wasm scalar per field in declaration order. Constructing the
variant takes a snapshot. Later writes to the original record or calls that
reuse its storage do not change the payload. Matching the variant binds an
owned record with the original field layout. The tag and inactive payloads
follow §2.4, including the limits on flattened values and function results.
Array, view, span, SIMD and nested record fields are outside this payload
representation.

The byte scanner uses `simd.U8x16` load, store, splat, lane equality, bitwise AND/OR, table
lookup, logical right shift, and any-nonzero. Wasm swizzle zeroes lanes whose
index exceeds 15. A vector load or store checks all 16 bytes before accessing
memory. Shifts by 8 or more trap. The direct emitter can inline small
register-only SIMD helpers when their arguments have already been evaluated.
A shift qualifies only if its count is a constant below eight. The size
budget limits expansion across the module.

The storage profile lowers `simd.movemask_u8x16` to `i8x16.bitmask`, `simd.ctz_u32` to
`i32.ctz`, and `simd.popcount_u32` to `i32.popcnt`. The first byte in
memory contributes bit zero of the mask. Counting trailing zeros in a
zero word returns 32. All three operations return a `u32`.

The storage profile also supports byte-wise XOR, unsigned saturating subtraction
and `simd.prev_u8x16(prev, cur, n)`. A count in 0..16 selects the 16 bytes
of `prev ++ cur` starting at lane `16 - n`. A larger count traps. Literal
in-range counts lower to one immediate shuffle. Runtime counts use two
swizzles after the bounds check. The lane equations for both sequences are
proved in `Oak.Simd`.

A package can import `utf8` and call `utf8.valid` or `utf8.locate` on a byte
view. The `is_valid_utf8` builtin in a package build resolves to the same
standard-library validator. `TestWasmDirectUTF8` checks verdicts and first
error offsets against Go at vector boundaries and at the end of memory.
The `grapheme` package can call the standard UTF-8 decoder through its
`Result[TextScalar, TextError]` return type. `TestWasmGraphemeConformance`
checks count, next boundary and every byte offset against Unicode 17.0.0.
Each module passes the independent `oak.wasm.check.storage.v3` byte validator. The full stdlib literal scanner
is exercised against an independent host oracle and across streaming chunk
boundaries by `TestWasmDirectLiteralsScanner`.

The `strings.utf8_to_utf16_size`
and `strings.utf8_to_utf16_bytes_size` entry points accept the same byte-view
ABI and return checked unit and byte counts respectively.
`strings.utf8_to_utf16` and `strings.utf8_to_utf32` write to typed
destination spans. `strings.utf8_to_utf16_bytes` writes the caller’s chosen
byte order. Each converter validates the full input and checks capacity
before writing. `TestWasmUTF8Transcoding` exercises exact-size, short,
and malformed inputs through exported Wasm functions.

### 2.1 Top-level declarations

Type, record and tag declarations are compile-time declarations with no code; a
type the profile cannot represent refuses where a signature or expression needs
it. A `static_assert` is decided before the module is lowered
([layout introspection](40-records.md#6b-layout-introspection-and-static_assert)):
a false claim is `OAK-R0302`, as on every lane, and a claim that holds is
removed, so it is no declaration and no code. A claim that stays in a body,
because it ends a block whose value it supplies, refuses its function. A
top-level binding is static storage initialized before any code runs
([static storage](60-effects-allocation.md#10a-static-storage-initializers)).
Initializers must fold at compile time. The storage profile may place immutable integer tables in its data segment. A binding whose initializer is not a compile-time constant
(`OAK-T0501`, which the C backend also rejects) or that is placed in a linker
section refuses the whole module, even when no function reads it.

A scalar read lowers to a constant for a typed scalar binding that no statement
assigns, index-assigns, borrows or addresses, whose constant initializer folds
at its checked width ([constant globals](90-backend.md#8a-constant-globals)), or
which is declared without an initializer (zero, or `false`). Other scalar reads
refuse with the corresponding reason: a written global (no mutable static
storage), a measured constant (its value is the load's, and there is no hook), a
target constant (a foreign header's), or storage of a type that needs memory.

An initialized, immutable fixed array of 1–64 scalar integers or booleans
can also be read as a lookup table. Its initializer may use earlier immutable
scalar constants. The compiler evaluates each element at its declared width,
emits the values as SSA constants and applies the ordinary full-width bounds
check to dynamic indexes. Copying the table into a local produces an owned
array. Taking the address of the global, borrowing it or writing an element
requires the appropriate storage profile. Mutable globals remain unsupported.

### 2.2 Statements, break and assert

A bare block is a scope whose bindings end with it; `order` blocks only select
the checker's reduction rewrite, and `unsafe` changes neither typing nor
evaluation. The parser has already moved deferred statements to where they run,
including before each `break` ([deferred statements](10-syntax.md#4b-deferred-statements)).
A typed declaration without an initializer denotes the zero of its type
(numeric zero, `false`, zero leaves for an aggregate); Oak performs no
definite-assignment analysis, so there is nothing else to respect.

The declaration of a generic function inside a body lowers to nothing: the
checker has made each call of it a call of an instance, which is a function
of the program ([generic functions](20-types.md#112-generic-functions-monomorphize)).
The function around the declaration used to be outside the subset for the
statement. A function declared in a body that is no template is outside it.

`break` lowers through a fresh loop-carried `Bool` flag: the break sets it, every
statement a break may skip runs under `!flag`, and the loop condition becomes
`!flag && condition`, so the condition is not evaluated again after a break,
exactly as when control leaves the loop. Only statement contexts of the loop
body may break: its blocks, bare blocks and the arms of a Unit-typed
statement-position Bool match. A break inside a value refuses. Because the
parser lowers `return` inside a loop to a flag, a value cell and `break`, such
returns are admitted too.

`assert(c)` is the always-on builtin of [assertions](85-discipline.md#5-assertions):
`control.assert` carries exactly `Control.Trap`, and Wasm emits `i32.eqz; if;
unreachable; end`. The core profile has no host stderr, so a failed assertion is
the bare trap a freestanding build keeps. A program function named `assert` is
never confused with the builtin.

### 2.3 Narrow integers, shifts and conversions

`u8`, `u16`, `i8` and `i16` travel in an `i32` carrier in canonical form:
zero-extended for unsigned and sign-extended for signed types. Oak's `+`, `-`,
`*` and unary minus wrap in the operand's own width at the expression itself
([integer semantics](20-types.md#111-explicit-integer-conversions)), so each
re-establishes the carrier: unsigned results keep the low N bits (`i32.and`),
signed results sign-extend from bit N-1 as `((x & mask) ^ bias) - bias`, using
only scalar-v1 opcodes. Comparisons, equality, bitwise operations, remainder
and logical right shift preserve canonical carriers. Narrow signed division
cannot overflow `i32.div_s`; `MIN / -1` yields `2^(N-1)`, which normalization
wraps back to `MIN` as Oak specifies, and a zero divisor still traps.

Shifts take two operands of one unsigned type, shift logically, and trap when a
variable count reaches the width ([shift operators](10-syntax.md#3b-bitwise-and-shift-operators)).
Wasm reduces shift counts modulo the carrier width
([Core numerics](https://webassembly.github.io/spec/core/exec/numerics.html#op-ishl)),
so the emitter checks a dynamic count against the Oak width before executing
`shl` or `shr_u`. A single-use unsigned literal in the same block can go
directly on the operand stack when its value is below the width. Other counts
stay in locals so the guard evaluates their definitions once. A narrow left
shift drops the bits shifted past its declared width. Prefix `^` is exclusive-or with the
width's all-ones value; signed bitwise operators remain outside Oak.

Widening (`u32(x)`, `i64(x)`, unsigned into a strictly wider signed type) is the
identity on canonical carriers within `i32` and `i64.extend_i32_s`/`_u` by the
source's signedness into 64 bits. `trunc` keeps the low bits (`i32.wrap_i64`
first from 64 bits) and renormalizes; `bits` reinterprets the pattern and
renormalizes; `saturating` compares in the source width and selects the bound or
the value. `checked` returns the program's `Result[target, Overflow]` as a
flattened sum (§2.4): `Ok` exactly when the source lies in the target range.
It requires `Ok`/`Err` variants and an `Overflow` with exactly one payload-free
variant; any other declaration refuses. `round` and float rows refuse.

### 2.4 Flattened aggregates (W3-lite)

Records and non-recursive sums whose fields and payloads are admitted types
are held as a fixed sequence of scalar leaves, never in memory. A record
flattens to its fields in declaration order; a sum to a `u32` tag (the variant's
declaration index) followed by every variant's payload leaves in declaration
order, with zero leaves for variants that are not active. That is also an
aggregate's zero value: tag 0 with zero payloads. Constructor literals are
metadata, never discriminants ([metadata separation](30-adts-patterns.md#11-metadata-separation)).
At most 64 leaves fit one value. Open, refined, Unit-carrying, recursive and
indexed (GADT) aggregates refuse.

Fixed-size owned arrays with 1 to 64 scalar leaves flatten in increasing
index order. Literal elements evaluate from left to right. Reading by an
integer index checks the full index width and traps outside the array.
In-range literal indices select the element directly. A variable read uses
a balanced decision tree over the scalar leaves. Stores check the full index width as well. They update only the selected
element of an owned local, including a field or fixed array nested inside it.
Each index evaluates once in source order. The final bounds check follows
evaluation of the stored value. `len` evaluates its owned-array argument
once before returning its declared element count. Array parameters
and results use the scalar ABI; narrow leaves receive the same entry checks
as scalar arguments.

Record literals evaluate their initializers in source order. Field reads,
field assignment through a local path and whole-value assignment rebind leaves;
a field of a call result runs the call once. Aggregate parameters flatten into
consecutive Wasm parameters; at entry every sum tag in them, active or not, must
name a variant, or the function traps (`control.assert`, like the Bool guard).
Aggregate results return as Wasm multi-value results, at most 16, and a call
stores each result in its own local. The export manifest lists the flattened
leaf types: `result` for one result, `results` for several.

A match evaluates its scrutinee once and tests arms in source order; only the
selected arm runs. Sum matches use variant, wildcard and binding patterns, with
an optional binding or wildcard payload, and must cover every variant; an arm
for an already covered variant never runs. Integer matches use literal arms and
need a wildcard or binding default. Matches produce scalars or aggregates, in
value or statement position, including inside loops.

### Division and remainder (scalar v1)

Both operators trap on a zero divisor. Quotients truncate toward zero; signed
remainders have the dividend's sign. Oak defines `MIN / -1` as `MIN` and
`MIN % -1` as zero ([integer semantics](20-types.md#111-explicit-integer-conversions)).
The emitter uses Wasm's unsigned divide/remainder and signed remainder directly.
For signed division, it emits a typed `if`: when the divisor is `-1`, wrapping
`0 - dividend`; otherwise `div_s`. This avoids Wasm's signed-overflow trap
without suppressing the zero-divisor trap. See the
[Core numeric rules](https://webassembly.github.io/spec/core/exec/numerics.html#op-idiv).

Operands are already evaluated SSA locals: the guard neither duplicates nor
skips source calls. Division/remainder operations must carry exactly the
`Control.Trap` effect; absent, duplicate or unrelated effects and attributes
refuse emission. Unused results still execute; guarded/untaken branches and
zero-trip loops retain their source trap domain. No proof fact or SCCP result
is used to erase a trap or select an optimized CFG in this increment.

The division increment's vocabulary was `oak.wasm.scalar.v1`, paired with
`oak.wasm.check.v1`. The vocabulary of §2.1–§2.4 is
`oak.wasm.scalar.v2`, paired with `oak.wasm.check.v2` (§4). The encoder uses
`oak.wasm.scalar.v3` and `oak.wasm.check.v3` for modules that use direct
`return_call`. Both profiles use the same Core Wasm binary-version header.

### Recursive tail calls

When checked source returns a direct call's result, the compiler follows the
returned scalar leaves through final conditional arms and copies. If the call
can lead back to the caller through other tail calls, encoding recipe
`oak.wasm.encode.v12` emits `return_call`. The engine evaluates the arguments
and then replaces the caller's frame. Self recursion and mutual recursion
therefore use bounded call stack on these edges, including calls returning
Unit or multiple leaves. A call with a pending assertion, computation or
result rearrangement keeps its continuation. Programs without these cycles
retain the v2 vocabulary and bytes. The raw CFG entry point uses v2.

## 3. Implementation and verification status

The emitter checks CFG/SSA structure and the existing closed scalar operation
typing rules, applies profile limits, and emits deterministic type/function/
export/code sections. A single-block CFG ending in return emits directly,
without a program-counter local or dispatch loop. The four-block loop and
conditional shapes below also emit directly. Other acyclic CFGs of at most 127
blocks use forward labels. A single pre-test loop may compose the same lowering
for an acyclic body of at most 124 blocks. When those raw-CFG paths do not match,
compiler-owned structured OptIR recursively lowers nested reducible loops and
conditionals. Raw CFGs without matching structure and irreducible cycles retain
dispatch.
Edge values are pushed before any phi local is
overwritten. These are bounded lowering improvements, not a mature
throughput-optimized backend. Shape recognition stays inside versioned
materialization; blocks do not become separate artifact-DAG nodes. Lookup,
operation admission, edge copies and return emission are shared across paths.
All paths emit eligible pure single-use SSA expressions directly on Wasm's
operand stack and remove their result locals.

### Direct returning-block emission

The direct path depends only on checked raw CFG shape: exactly one block, ending
in return. A one-block backedge still uses the dispatcher. It does not use SCCP
reachability, consume an optimized candidate, or remove effects and traps. Pure,
total definitions with exactly one static use in their defining block may move
to that use and emit as a stack expression. Shared values, cross-block values,
calls, memory-tagged operations, effectful operations, division/remainder and
values consumed by division/remainder remain locals. Bool argument checks remain
before the body, including for unused arguments; Unit results do not suppress
calls or traps. Returning a parameter does not skip preceding operations. The
function's final `end` returns its declared result.

Through the stack-expression recipe `oak.wasm.encode.v9`, scalar/check profiles
remained v1 because neither the accepted vocabulary nor the byte-validation
rules changed. Recipe `oak.wasm.encode.v10` extended stack expressions to nested
structured regions. Recipe `oak.wasm.encode.v11` added the v2 vocabulary of §2 to structured and
raw-CFG materialization; programs inside the v1
subset keep their v10 bytes. Independent final-byte admission is unchanged, and
translation verification remains false.

`TestWasmDirectEmissionSize` retains executable baseline bytes from specification
`ea3c3793` and gates the measured result. `TestWasmDirectEmissionExecution`
independently instantiates both versions and checks arithmetic, calls, Bool
guards, signed division overflow/traps, branches and loops against reference
results. Sizes below are whole modules; instruction counts include structural
Wasm instructions, not native JIT instructions or dynamic execution counts.

| Fixture | Module bytes, before → after | Wasm instructions, before → after |
| --- | ---: | ---: |
| i64 identity | 58 → 38 | 14 → 2 |
| u32 add | 68 → 42 | 18 → 4 |
| shared u64 multiply result | 77 → 51 | 22 → 8 |
| unused Bool argument with guard | 73 → 47 | 22 → 8 |
| Unit return | 60 → 34 | 15 → 1 |
| signed i64 division | 82 → 62 | 27 → 15 |
| caller plus add callee | 126 → 68 | 40 → 10 |

These are deterministic code-size gates, not a measured wall-clock speedup or
formal equivalence proof. The loop increment below adds a first, narrow runtime
comparison. General structurization, broader local allocation and representative
runtime benchmarks remain open.

### Four-block structured loops

The emitter recognizes exactly four distinct blocks: entry branches to header;
header conditionally branches to body or exit; body branches back to header;
exit returns. Either condition polarity and any block ordering/IDs work. It emits
`loop`/`if`/`else`, a direct backedge and a returning exit arm. No PC local,
dispatch comparison or dispatch update remains. The recognizer covers the whole
CFG and never uses constant reachability to discard blocks or operations.

Entry operations run once; header operations run on every test (including the
initial and final test); body operations run only on the selected body edge;
exit operations run on exit. All edge values are pushed before any destination
local is set, preserving cyclic phi assignments. Bool argument guards and all
operation/effect admission gates are shared with the other emission paths.
The compact recognizer still covers exactly this shape. Conditional bodies may
instead use the composed region-loop lowering below. Nested loops use recursive
structured-region lowering when the checked frontend retained their exact
structure; raw CFGs and irreducible bodies keep the dispatcher. A one-block
self-loop is not this shape.

Engine tests compare retained dispatcher bytes with current output and reference
results for sum, swap and GCD, including zero trips, u32 wraparound and full-width
u64 remainders. Additional tests exercise inverted polarity, shuffled block order,
header-parameter swap cycles, malformed effects in every region, header/body/exit
call traps, Unit returns and the raw-CFG nested-loop fallback.

| Loop fixture | Module bytes, before → after | Wasm instructions, before → after |
| --- | ---: | ---: |
| counter | 166 → 79 | 65 → 23 |
| sum | 203 → 104 | 79 → 33 |
| swap | 246 → 129 | 95 → 43 |
| GCD | 183 → 108 | 71 → 33 |

An opt-in warmed sum benchmark compares the exact old/new binaries, alternates
timing order and checks results. Four local Deno/V8 processes measured median
structured/dispatcher time ratios of 0.151–0.436. The shared Darwin/arm64 host
was noisy; this is one microbenchmark, not a browser/application performance
guarantee. [Raw samples and reproduction](../../benchmarks/wasm/README.md) retain
the engine version, protocol and limits. Timing is not a CI pass/fail threshold.
This lowering remains untrusted and execution-tested, not formally refined.

### Pre-test loops with acyclic bodies

The general loop path composes the target-independent region scheduler with
Wasm's structured `block`/`loop`/`if`. It recognizes one entry → header pre-test
loop, a common returning exit, and a body region whose remaining edges are
forward except for explicit transfers to the header or exit. The body may have
nested/sequential branches, shared joins, multiple latches, breaks and early
returns. Entry, header, body and exit must exhaust the whole checked CFG. Nested
or irreducible cycles do not match and retain dispatch.

`optir.AcyclicRegionOrder` validates the entire CFG before treating boundaries
as traversal stops. It returns no partial schedule for a residual cycle and does
not mutate the CFG or consult constant reachability. Wasm emits each body block
once; transfers use existing parallel phi copies and branch to explicit loop/
exit labels. A 124-body-block cap reserves the independent validator's control
depth for the function, exit block, loop, condition and operation-level `if`.
The 125-block boundary is executed through the dispatcher in tests.

| Region-loop fixture | Module bytes, before → after | Wasm instructions, before → after |
| --- | ---: | ---: |
| conditional loop body | 342 → 153 | 144 → 61 |
| nested-conditional loop body | 436 → 192 | 191 → 82 |

Executable baseline/current tests cover zero trips, wrapping results, lazy
traps, Unit calls, header/entry/tail operations, signed `MIN/-1`, Bool guards,
multiple latches, breaks, early returns, polarity, shuffled block storage and
the raw-CFG nested-loop fallback. Unsupported effects are checked in every region,
including a constant-zero-trip body. Stack-expression planning is shared with
the other raw-CFG paths and does not change the recognized control shape.

Six local warmed Deno/V8 runs of the nested-body kernel all favored the new
lowering, with median new/old ratios from 0.021 to 0.121, but individual samples
were extremely noisy. [All samples and protocol](../../benchmarks/wasm/README.md#pre-test-loops-with-acyclic-bodies)
are retained. They establish neither a general speedup nor Chrome behavior.

### Recursive structured-region lowering

Production materialization now retains the checked structured OptIR function as
well as its canonical CFG. Before structure can guide emission, the encoder
validates and snapshots both, independently reprojects the structured function,
and compares every canonical CFG field directly. Structured and CFG fingerprints
independently enter the typed artifact-DAG recipe. A mismatched pair fails
before byte materialization; neither representation is independent authority.

The recursive emitter is selected only after the established direct, compact
loop/diamond, forward-CFG and region-loop paths decline the CFG. It emits
structured `if/else` recursively and
pre-test loops as an exit `block` containing a `loop`; false conditions branch
to the exit and completed bodies branch back. Loop initial values, body yields
and conditional yields use parallel local copies: every source is pushed before
any destination is overwritten. Lexical condition/body arguments alias the
current carried-result locals, so retaining structure does not add unused Wasm
locals to functions handled by older paths.

The structured tree is bounded before recursive copying or projection. Shared
or cyclic Go control-node pointers, excessive node counts and excessive control
depth refuse. The independent final-byte checker still enforces its own module,
instruction, local, stack and 128-frame limits. Operations, calls, traps, Unit
values and Bool guards pass through the same admission helpers as raw CFG paths.

| Nested-loop fixture | Raw dispatcher, bytes / instructions | Structured v9, bytes / instructions | Structured v10, bytes / instructions |
| --- | ---: | ---: | ---: |
| Nested counters | 271 / 118 | 203 / 66 | 135 / 44 |
| Conditional inner body | 341 / 157 | 255 / 88 | 157 / 56 |

Engine tests execute all three modules against independent reference loops
through zero-trip, ordinary and larger inputs. Additional tests cover dependent
`i64` loop updates across signed overflow, lazy in-module calls, division
traps, Unit results and invalid Bool arguments. [Measurements and reproduction
commands](../../benchmarks/wasm/README.md#stack-expressions-in-nested-loops).

### Four-block conditionals with a join

A second four-block shape is entry → true/false arms → common merge → return.
Entry must conditionally branch; each arm must unconditionally branch to the
same returning merge block. All four blocks must be distinct and exhaust the
CFG. Arbitrary block IDs/order work. Shared arms, cross edges, backedges,
returning arms, conditional arms and extra blocks do not match.

Entry operations and the condition execute once. Wasm `if/else` evaluates only
the selected arm, with its incoming edge copies, operations and outgoing join
copies. The merge executes once after the conditional and returns. No eager
evaluation of untaken calls/division is introduced, and no operation is removed
because a constant condition predicts it will not execute. Unsupported effects
in a constant-untaken arm still refuse the whole module. This is not SSA
optimization-candidate admission and carries no new proof authority.

Tests cover retained dispatcher binaries versus reference results, both branch
polarities, shuffled blocks, multiple arm/join parameters, mixed i32/i64 locals,
Bool guards (including unused arguments), Unit calls, short-circuit operators,
condition/arm/merge traps, constant selectors and nested conditionals (now using
the general acyclic path below).

| Conditional fixture | Module bytes, before → after | Wasm instructions, before → after |
| --- | ---: | ---: |
| simple choice | 133 → 65 | 55 → 16 |
| guarded division | 154 → 68 | 61 → 16 |
| i64 arithmetic after join | 157 → 71 | 65 → 20 |
| loop plus conditional helper | 327 → 161 | 127 → 56 |

The opt-in helper-call benchmark retains a structured caller loop in both
versions. The initial noisy Deno/V8 process measured a median new/old time ratio
of 0.073; three repeated processes measured 0.134–0.136. [All raw samples and the
method](../../benchmarks/wasm/README.md#four-block-conditionals) are retained.
This single-kernel result is not a general browser/application speed claim, a
CI timing threshold or a formal translation proof.

### Acyclic forward-CFG lowering

Beyond the compact special cases, the emitter now handles arbitrary acyclic
CFGs with forward Wasm labels, including nested/sequential branches, shared
cross-joins, early returns and duplicate destinations with different arguments.
The target-independent `optir.AcyclicOrder` validates the CFG, reuses iterative
reverse postorder, and accepts an order only if every edge goes forward. Cycles
return no schedule; malformed CFGs return an error. Numeric block IDs and slice
order have no semantic significance. No constant-reachability pruning occurs.

Wasm nests empty `block` scopes around the scheduled blocks, emits each source
block once, and branches out to its destination label. Only unconditional
adjacent edges fall through. Conditional edges keep lazy `if/else` transfers;
all incoming phi values are captured before any destination local is written.
Calls, dead-result traps, signed division overflow behavior, and all entry Bool
guards remain. A 127-block cap reserves the byte validator's 128 control frames
for forward labels, the function, and an internal `if`. The emitter admits up to 256 CFG blocks per function. Larger
forward graphs within this limit and unmatched loops use dispatch. Existing direct/loop/diamond fixtures are unchanged.

This is generic bounded lowering, not a new optimization candidate or DAG node
per block. The raw compatibility API consumes checked CFGs; production
materialization also retains exact structured identity. Both still gate actual
bytes with independent admission. Neither consumes optimized OptIR nor grants
formal translation verification.

| Forward fixture | Module bytes, before → after | Wasm instructions, before → after |
| --- | ---: | ---: |
| nested conditionals | 253 → 129 | 114 → 54 |
| sequential i64 conditionals | 248 → 130 | 112 → 54 |
| loop plus nested conditional helper | 421 → 214 | 174 → 86 |

Tests execute retained pre-change bytes and current output against reference
results. Another 64 generated graphs exercise 2,304 input pairs with shared
joins, edge arguments, early returns, inverted polarity and shuffled blocks.
Boundary tests execute the 127-block forward path and the 128- and
256-block dispatcher paths, including unused trapping signed division at maximum nesting.
Nested Unit calls also exposed a shared projection bug: structured DFS collected
memory metadata in a different order from CFG scanning. The projector now sorts
metadata by exact operation site before the unchanged authority comparison; it
does not move operations or weaken identity/effect checks.

Three local warmed Deno/V8 runs of the nested-helper kernel measured median
new/old execution ratios of 0.387–0.438. The caller loop is structured in both
versions. [Raw samples and method](../../benchmarks/wasm/README.md#acyclic-forward-cfgs)
are retained; this is not a representative browser performance claim.

### Pure single-use stack expressions

The backend records SSA definitions and runtime uses in the checked CFG before
emitting a function. A one-result definition may be deferred to its sole use only when
both are in the same block and the operation is total, pure, and carries no
memory access/call identity. Calls, division/remainder, effectful operations,
shared values and cross-block values remain explicit locals. Operands consumed
by division/remainder also remain locals because signed-division overflow
lowering may read them more than once.

Deferred definitions recursively emit through the same operation/type/effect
checks as ordinary definitions. Cycle and duplicate-consumption guards fail
closed. Edge copies evaluate all expression sources before writing any target
phi local. Local compaction preserves parameter indices and remaps every
retained SSA or structured lexical alias through its old physical local. CFG
projection preserves operation result IDs and maps loop arguments to block
parameters. When emitting the structured tree, the backend uses those same
eligibility decisions and reads the original lexical operands. For a Unit
return, the emitter checks the deferred expression and discards its instructions.
Calls, traps and effects execute in their original positions.

`TestWasmStackExpressionExecution` retains executable recipe-v8 bytes for a
loop and conditional helper, independently executes both lanes, and checks
ordinary, boundary and large inputs. Recipe v9 shrinks that complete module
from 258 to 161 bytes and from 88 to 56 Wasm instructions. Three longer local
Deno/V8 timing processes were too variable to establish a runtime improvement:
their ratios of medians were 0.884, 0.937 and 1.519, with extreme outliers in
both lanes. The [raw record](../../benchmarks/wasm/stack-expression-2026-09-18.json)
therefore claims only deterministic static reduction, not faster execution.
Final bytes still pass independent admission and translation verification
remains false.

### Execution and proof coverage

Independent runtime tests decode, validate and execute final bytes, including
loop-carried swaps, zero-trip loops, overflow, signedness, Bool guards and calls.
Division tests compare actual engine results with independent BigInt arithmetic
on boundary and deterministic input pairs, including `MIN/-1`, zero divisors,
mixed signs, calls, branch guards, dead results and remainder-carrying loops.
An independent Go byte decoder/validator now runs before emission returns and
cross-checks the export names and carrier signatures against the manifest.
Malformed bytes are also checked by the runtime. These are implementations and
tests, not universal proofs or an independently **verified** Oak decoder.

Formal coverage includes LEB grammar/encoding laws and complete scalar-v1
instruction/sequence encode-decode model theorems. The seven v2 opcodes and
v3 direct tail call remain outside that model. The
[assembler proof contract](91-wasm-assembler-proofs.md) describes the production
Go decoder/encoder, bootstrap Oak assembler, universal model claims and finite
correspondence gates. `Oak.Target` includes Core Wasm registration, data-model
metadata and C-driver refusal. Wasm execution, source-to-output refinement,
authoritative certificates and a verified browser runtime remain open.

## 4. Independent byte-validation boundary

`wasm/check.Validate(bytes)` depends only on Go's standard library, not OptIR or
the emitter. It validates scalar v2. `wasm/check.ValidateProfile(bytes, profile)`
selects the corresponding v2 or v3 rules for a module manifest. Both snapshot input, consume the
entire file and return the exact byte hash, decoded exports, function count and
instruction count. Callers must not mutate input concurrently with snapshotting.
No external runtime or guest code is invoked by validation.

The reviewed Core rules are pinned to [WebAssembly/spec revision
779957d81feca2ec6a372c40a9130e28ef390645](https://github.com/WebAssembly/spec/tree/779957d81feca2ec6a372c40a9130e28ef390645).
This is a rules/reference pin, not a formal correspondence theorem.

The bounded binary profile requires type, function, export and code sections,
once each in that order. Other sections (including custom sections) are refused.
Types/functions number 1..128; exports number 0..128 with unique, nonempty UTF-8
names of at most 256 bytes. Signatures have at most 64 i32/i64 parameters and
at most 16 results. Section/body lengths, indices and exact byte coverage are checked.
LEB32/64 decoding accepts legal padding but rejects overlong encodings and
incorrect unsigned/sign-extension bits.

`Oak.WasmLEB` models the pinned integer prefix grammar independently of the
Go accumulator, using mathematical signed integers. `decode_sound` and
`decode_complete` establish agreement between the executable model decoder and
that grammar. `Encoding.range`, `Encoding.nonempty`, `Encoding.byte_budget`,
and `decode_append` prove numeric range, nonempty/bounded consumption and
preservation of trailing bytes. Legal nonminimal encodings remain admitted.
`decodeWord` projects a successful value to its sign-extended 64-bit word and
consumed length, matching the production reader's observable success interface.

`TestWasmLEBMatchesLean` generates kernel-checked `by decide` examples from
actual Go reader outcomes: all one-byte inputs; every final byte at the
32-/64-bit length boundary with zero/all-one preceding payloads; signed extrema,
padding, truncation, overlong inputs and suffixes. Formal CI requires this oracle
with `OAK_REQUIRE_WASM_LEAN=1`. These are **finite production correspondence
checks**, not a universal proof of the Go OR/shift accumulator, cursor/slice
mutation, failure offsets or module/type validation. The inductive theorems are
universal for the Lean prefix model only.

Instruction validation uses iterative operand/control stacks. It admits integer
constants, the emitter's arithmetic/comparison vocabulary, locals get/set/tee,
direct calls, nop/drop/unreachable, block/loop/if/else/end, br/br_if and return.
Blocks have no parameters and zero or one i32/i64 result; type-indexed blocks
and all unlisted opcodes are outside the profile. Unreachable code retains
concrete-type, index and syntax checks. Loop labels take inputs, not results;
branch depths, arm result agreement, frame-local stack heights and function
returns are checked independently of the emitter's dispatch-loop strategy.
The v1 additions are `i32/i64.div_s`, `div_u`, `rem_s`, and `rem_u`; each pops
two same-width integers and pushes one of that width. Type validation does not
prove a nonzero divisor or the presence of Oak's signed-overflow guard. A
well-typed division that will trap is still a structurally valid module.

The v2 additions are `i32.shl`, `i32.shr_u`, `i64.shl` and `i64.shr_u` (two
same-width operands, one result), `i32.wrap_i64` (i64 to i32) and
`i64.extend_i32_s`/`_u` (i32 to i64), plus multi-value function types: the
function frame, `return` and branches to the function label pop every declared
result in order, and `call` pushes all of the callee's results. Blocks keep zero
or one result and no type indices. Arithmetic shifts, rotations, the
sign-extension operators and every other opcode stay outside the profile, even
though they are valid Core Wasm. Type validation cannot see Oak's shift-count
guard, narrow-carrier normalization or tag guards; a shift whose count will trap
is still a valid module. The engine cross-check
(`TestWasmEngineValidation`) covers each new opcode, its ill-typed variants,
the excluded neighbors and multi-value calls/returns; Oak acceptance implies
engine acceptance on every case, and the two agree exactly on the profile cases.
These opcodes are emitted directly; the `wasm/encoding` assembler, its Oak twin
and the Lean instruction model still describe the v1 vocabulary
([assembler proof boundary](91-wasm-assembler-proofs.md)).

The sole v3 addition is direct `return_call` (opcode `0x12`). Admission checks
the target index, argument types and exact ordered result types of the caller
and callee, including in unreachable code. A successful transfer makes the
following instructions unreachable. These rules follow the [Core tail-call
validation rule](https://webassembly.github.io/spec/core/valid/instructions.html#valid-return-call).

Operational limits: 1 MiB module, 16,449 locals and local declaration groups per
function (locals include parameters), 65,536 locals across the module, 262,144
instructions, 128 control frames including the function frame, and 16,384
operand stack entries. These bound validation work, not guest runtime resources.

`Module.ValidateBytes()` rechecks bytes and carrier-level metadata; a saved
report cannot authorize modified bytes. Carrier validation cannot distinguish
Bool/u32/i32 or signed/unsigned i64, establish Bool guards, or associate an
export with the correct Oak body. Those remain source/translation obligations.
The browser still independently engine-validates output. There is no formally
refined decoder, source-to-Wasm proof, certificate authority, or separately
deployed small browser checker yet. Thus milestone W1 is **partial**, not closed.
