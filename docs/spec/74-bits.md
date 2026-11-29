# Bit operations on fixed-width integers

Status: normative. The qualified package and its portable definitions are
stabilizing. The C backend realizes the counts, the carry and borrow, and
the 64-bit product through compiler builtins proved equal to the
definitions (section 3.1); the native AArch64 lane emits the instruction
for each count, reversal, rotation, and the 64-bit product, each admitted
by a per-function proof (section 3.3), and not yet the carry and borrow.

## 1. Scope and API

`bits` counts, rotates, and reverses the bits of fixed-width unsigned
integers and provides the carry, borrow, and double-width product that
multiword arithmetic is built from. It is the leaf of the standard library
(`75-standard-library.md` §6, pure foundation): it imports nothing, uses only
the core prelude's `Result` and `Overflow`, touches no storage, and has no
effects.

```oak
import("bits")

pub count_ones_u32: (x: u32): u32
pub leading_zeros_u32: (x: u32): u32
pub trailing_zeros_u32: (x: u32): u32
pub bit_len_u32: (x: u32): u32

pub rotate_left_u32: (x: u32, count: u32): u32
pub rotate_right_u32: (x: u32, count: u32): u32

pub reverse_bits_u32: (x: u32): u32
pub reverse_bytes_u32: (x: u32): u32

pub is_power_of_two_u32: (x: u32): Bool
pub next_power_of_two_u32: (x: u32): Result[u32, Overflow]

pub SumU32: type = struct { sum: u32, carry: Bool }
pub DifferenceU32: type = struct { difference: u32, borrow: Bool }
pub ProductU32: type = struct { high: u32, low: u32 }

pub add_carry_u32: (a: u32, b: u32, carry: Bool): SumU32
pub sub_borrow_u32: (a: u32, b: u32, borrow: Bool): DifferenceU32
pub mul_wide_u32: (a: u32, b: u32): ProductU32
```

The counting, rotation, reversal, and power-of-two operations exist for
`u8`, `u16`, `u32`, and `u64`; `reverse_bytes` for `u16`, `u32`, and `u64`;
the multiword operations and their records for `u32` and `u64`. That is 45
functions and 6 records. There is no generic entry point and no runtime
width value: a call names its width and specializes to straight-line code.

### 1.1 Names

- **Width suffix.** `_u8` … `_u64` follows `endian.read_u16_le` and the
  core `{type}_checked_add` and `{target}_{op}_{source}` families
  (`20-types.md` §11.1): the width is read at the call, never inferred from
  a value.
- **`count_ones`** is the name `bitset.count_ones` already gives the same
  count; `leading_zeros` and `trailing_zeros` say what is counted and from
  which end. The instruction mnemonics (`popcount`, `clz`, `ctz`) remain the
  vocabulary of the target and `simd` layers.
- **`bit_len`** is the number of bits a value occupies, as `len` is the
  number of elements a view holds.
- **`rotate_left` / `rotate_right`** are two functions because a count is
  unsigned; a signed count selecting a direction would need a conversion at
  every call.
- **`reverse_bits` / `reverse_bytes`** name the unit that changes places.
- **`next_power_of_two`** returns `Result[T, Overflow]`, the core type the
  checked arithmetic returns, so its failure is spelled once across the
  language.
- **`add_carry`, `sub_borrow`, `mul_wide`** return named records
  (`75-standard-library.md` §5: no tuple stands in for a second result).
  The carry and the borrow are `Bool`: the type admits exactly the two
  meaningful values, so there is no out-of-range carry to define.
- Every count is a `u32`, the type of `len` and of every length in the
  library, for every operand width.

## 2. Semantics and failure

Let `W` be the operand width.

| Operation | Result |
| --- | --- |
| `count_ones_uW(x)` | the number of one bits, in `0..=W` |
| `leading_zeros_uW(x)` | the number of zero bits above the highest one bit; `W` when `x` is 0 |
| `trailing_zeros_uW(x)` | the number of zero bits below the lowest one bit; `W` when `x` is 0 |
| `bit_len_uW(x)` | `W - leading_zeros_uW(x)`: the least `n` with `x < 2^n`; 0 when `x` is 0 |
| `rotate_left_uW(x, count)` | `x` rotated toward the high end by `count mod W` positions |
| `rotate_right_uW(x, count)` | `x` rotated toward the low end by `count mod W` positions |
| `reverse_bits_uW(x)` | bit `i` of the result is bit `W - 1 - i` of `x` |
| `reverse_bytes_uW(x)` | byte `i` of the result is byte `W/8 - 1 - i` of `x` |
| `is_power_of_two_uW(x)` | `true` exactly when one bit of `x` is set; `false` for 0 |
| `next_power_of_two_uW(x)` | `Ok(p)` for the least power of two `p >= x` (`Ok(1)` for 0, `Ok(x)` for a power of two); `Err(Overflow)` exactly when `x > 2^(W-1)` |
| `add_carry_uW(a, b, carry)` | `sum + 2^W * carry_out = a + b + carry_in` over the integers |
| `sub_borrow_uW(a, b, borrow)` | `difference + b + borrow_in = a + 2^W * borrow_out` over the integers |
| `mul_wide_uW(a, b)` | `high * 2^W + low = a * b` over the integers |

**Every operation is total.** The package contains no division, no loop, no
recursion, no indexing, and no shift whose count can reach the operand width
(`10-syntax.md` §3b): constant counts are below the width, and the two
variable counts of a rotation are masked to `0..W-1` before they are used. A
rotation therefore accepts every `u32` count, including 0, `W`, and
`4294967295`, and a rotation by a multiple of `W` returns its operand. Zero
is an ordinary operand of every function. Nothing traps and nothing is
undefined.

**Failure.** `next_power_of_two` is the only fallible operation and
`Overflow` its only cause; it never returns a wrapped 0. No operation has
state, so failure atomicity is vacuous.

**The rest of the contract** (`75-standard-library.md` §7):

| Dimension | Statement |
| --- | --- |
| Storage | None. Arguments and results are values; the records are plain values with no pointer, borrow, or padding-dependent meaning. |
| Effects | None, transitively: no allocation, I/O, global, or callback. |
| Cost | Constant work and no auxiliary storage per call, whatever the operand: no loop, no recursion, no call outside the package. |
| Determinism | A function of the arguments alone on every target and backend. |
| Concurrency | Pure; callable from any context. |
| Security | No input is rejected and none can exhaust a resource. No constant-time claim is made: a backend may select any equivalent instruction sequence, including a branch for a conditional the source writes as a selection, and the 64-bit product's cost follows the target's multiplier. |
| Evidence | Section 4. |

## 3. Portability and optimization

The definitions use only fixed-width wrapping arithmetic, masks, and constant
or masked shifts, so they have one meaning on little- and big-endian
machines, with 32- or 64-bit pointers, without a heap, libc, FPU, or
128-bit integer. `mul_wide_u64` is the schoolbook product over 32-bit
halves: no intermediate exceeds 64 bits. The package is freestanding on
hosted macOS/Linux, Oak OS, and STM32-class targets; `reverse_bytes` is a
value permutation and says nothing about how a value is stored (`endian`
owns that).

**The portable body is the definition.** It is what the interpreter runs,
what the Lean extraction contains, and what `oak prove` sees. The package
itself calls no instruction function, no builtin, and names no
architecture. A backend may replace a body only under
`75-standard-library.md` §11 and §18: the same value for every operand,
established by a machine-checked equality with the definition.

### 3.1 The C backend's builtin forms

Whether a C compiler turns a shift-and-mask body into the processor's
instruction is the optimizer's decision, and it was measured not to be
reliable: the population count is not recognized at `-O1`, the `oak build`
default, and the by-parts 64-bit product is recognized by LLVM 23 but not
by Apple clang 21. For 21 operations the C backend therefore emits the
compiler's builtin beside the Oak body and selects it by target
(`codegen/bits_realization.go`):

```c
u32 oak_bits__leading_uzeros_uu8( u8 x ) {
#if defined(OAK_BITS_COUNT_ZEROS)
    return x == 0u ? 8u : (u32)__builtin_clz( (u32)x ) - 24u;
#else
    return oak_sub_u32( oak_bits__leading_uzeros_uu32( ((u32)( x )) ), 24 )  ;
#endif
}
```

| Operations | Builtin form | Gate: the builtin is an instruction of the target |
| --- | --- | --- |
| `count_ones_u8`..`u64` | `__builtin_popcount` / `ll` on the operand widened to `u32` | `OAK_BITS_COUNT_ONES`: AArch64 with NEON, x86 with POPCNT, RV64 with Zbb |
| `leading_zeros_*`, `trailing_zeros_*`, `bit_len_*` | `__builtin_clz` / `ctz` / `ll`, never evaluated at zero: a `x == 0u` selection supplies the width (or 0), and the narrow trailing count ORs in a sentinel bit at the operand's width | `OAK_BITS_COUNT_ZEROS`: AArch64, x86-64, RV64 with Zbb, 32-bit Arm with CLZ under clang |
| `add_carry_u32/u64`, `sub_borrow_u32/u64` | two `__builtin_add_overflow` / `sub` steps, the outgoing bit their disjunction | `OAK_BITS_CARRY`: every GNU-compatible compiler (the builtins are inline arithmetic) |
| `mul_wide_u64` | `(unsigned __int128)a * b`, split into its two words | `OAK_BITS_MUL_WIDE`: `__int128` on AArch64, x86-64, and RV64 with M |

Reversal, rotation, the powers of two, and `mul_wide_u32` have no builtin
form: GCC has no bit-reverse or rotate builtin, and both clang releases
select `rbit`, `rev`, `ror`, and `umull` from the Oak body at `-O1`.

**The gates are about instructions, not availability.** A builtin the
target cannot do in an instruction becomes a call into the compiler's
runtime library (`__clzsi2`, `__popcountdi2`, `__multi3`), which is slower
than the Oak body and absent from a minimal freestanding link. So
Cortex-M0+ (no CLZ), baseline RV64 (no Zbb), baseline x86-64 population
count (no POPCNT), and wasm32's product (`__SIZEOF_INT128__` is defined
there, but the multiply is `__multi3`) all compile the Oak body. The gates
also require `unsigned int` to be 32 bits and `unsigned long long` 64, the
operand types the builtins are specified at. `-DOAK_PORTABLE_INTRINSICS`
turns every gate off, so one emitted file is both forms and the tests run
both.

**Keyed to the proved body, failing closed.** A function gets its builtin
form only when (1) its tokens carry the context the module loader stamps on
the embedded `stdlib/bits.oak` loaded as package `bits`, which no user file
can carry; (2) the embedded source at the function's token range is that
function's declaration; and (3) the SHA-256 of that declaration (comments
and whitespace aside) and of its printed syntax tree, together with those
of every `bits` function it is defined through, equals the fingerprint
pinned in `codegen/bits_realization.go`. Otherwise the Oak body alone is
emitted. Editing a realized body, or a function it calls, therefore
withdraws the builtin form from it and from its dependents, and
`stdlib/bits_realization_key_test.go` fails until the extraction is
regenerated, `BitsRealization.lean` builds against it, and the pin is
replaced; the same test edits one body at a time in a copy of the source
and checks that exactly the affected operations fall back. A user package
named `bits`, the library source under another path, and a `replace`
alias keep their Oak bodies.

**Machine-checked.** `spec/lean/Oak/Stdlib/BitsRealization.lean` states the
builtins' documented contract — the count of one bits; the count of leading
or trailing zero bits, *undefined at zero*; the infinite-precision result
wrapped, with a report of whether it fit; arithmetic modulo `2^128` —
transliterates each of the 21 emitted bodies over it, with `none` for a
builtin evaluated where it is undefined, and proves each equal to the
extracted Oak definition for every operand (21 theorems, `*_eq`). Since the
extracted definitions are total, each equality also says the undefined case
is never reached. The count theorems go through `BitsLaws`' `*_spec`
theorems and `bv_decide`; the carry, borrow, and product theorems are
arithmetic over `Nat` and use only Lean's standard axioms (the product
through `mul_wide_u64_exact`). `codegen/bits_realization_test.go` requires
every emitted statement to be the C quoted in that module and every
realized operation to have its theorem.

**Trust base of the C builtin forms.**

- **Proved** (`BitsRealization.lean`, for every operand, against
  `BitsExtracted.lean`), with the builtin each theorem licenses:
  `count_ones_u8_eq`, `_u16_eq`, `_u32_eq` — `__builtin_popcount`;
  `count_ones_u64_eq` — `__builtin_popcountll`;
  `leading_zeros_u8_eq`, `_u16_eq`, `_u32_eq`, `bit_len_u8_eq`, `_u16_eq`,
  `_u32_eq` — `__builtin_clz`; `leading_zeros_u64_eq`, `bit_len_u64_eq` —
  `__builtin_clzll`; `trailing_zeros_u8_eq`, `_u16_eq`, `_u32_eq` —
  `__builtin_ctz`; `trailing_zeros_u64_eq` — `__builtin_ctzll`;
  `add_carry_u32_eq`, `_u64_eq` — `__builtin_add_overflow`;
  `sub_borrow_u32_eq`, `_u64_eq` — `__builtin_sub_overflow`;
  `mul_wide_u64_eq` — the `unsigned __int128` product.
- **Excluded by proof:** the undefined operand. `__builtin_clz` and
  `__builtin_ctz` are modeled as undefined at 0; in the emitted C the
  operand is nonzero either under `x == 0u ? W : …` (the 32- and 64-bit
  counts, every `bit_len`, the narrow leading counts) or by a sentinel bit
  (`(u32)x | 0x100u`, `| 0x10000u` for the narrow trailing counts), and
  each theorem shows the builtin is not reached at 0.
- **Checked mechanically, not proved:** that the emitter writes the
  builtin the theorem names for the function it names — the emitted
  statements are compared with the C quoted in the Lean module
  (`codegen/bits_realization_test.go`) and the function is identified by
  the pinned fingerprint of its body (above).
- **Trusted:** that the C compiler's builtins have their documented
  semantics (tested, at zero and at the maximum of every width among
  others, section 4); that `unsigned int` is 32 bits and `unsigned long
  long` 64 (tested by the gate) and `Bool` is 0 or 1; the extractor's
  correspondence between `stdlib/bits.oak` and `BitsExtracted.lean`
  (`95-extraction.md`); the C emission of the function around the
  builtin; and `bv_decide`'s native-evaluation axiom under the sixteen
  count theorems (the carry, borrow, and product theorems use only Lean's
  standard axioms).

The Oak theorems of `spec/oak/stdlib_bits` remain the same fact stated
against the AArch64 instruction functions (`92-ffi.md` §3): each body
equals `CNT`, `CLZ`, `CLZ` of `RBIT`, `RBIT`, or `REV` for every operand.

### 3.2 What is selected

AArch64, emitted C, by function (instruction counts include the return;
pinned by `TestStdlibBitsArm64InstructionSelection` for Apple clang 21 and
LLVM 23, which agree except where noted):

| Operation | `-O1` (the default) and `-O2` | `-O0` |
| --- | --- | --- |
| `count_ones` | `fmov`, `cnt`, `addv`, `fmov` (AArch64 has no scalar population count; one `and` first for `u8`/`u16`) | `cnt`, `uaddlv` among the spills |
| `leading_zeros` | `clz` (`and`, `clz`, `sub` for `u8`/`u16`) | `clz` behind the zero test |
| `trailing_zeros` | `rbit`, `clz` (`mov`, `bfxil` first for `u8`/`u16`) | `rbit`, `clz` |
| `bit_len` | `mov`, `clz`, `sub` | `clz` behind the zero test |
| `add_carry_u64` | `cmp`, `cset`, `cmp`, `adcs`, `cset` | `adds` and `cset` per step, `orr` |
| `sub_borrow_u64` | `cmp`, `cset`, `cmp`, `sbcs`, `cset` | `subs` and `cset` per step, `orr` |
| `mul_wide_u64` | `mul`, `umulh`, `mov` | `umulh` and three `mul` |
| `mul_wide_u32` | `umull`, `ror` | the Oak body, unoptimized |
| `reverse_bits` | `rbit` (`rbit`, `lsr` for `u8`/`u16`) | the Oak body, unoptimized |
| `reverse_bytes` | `rev16` / `rev` | the Oak body, unoptimized |
| `rotate_right_u32/u64` | `ror` | the Oak body, unoptimized |
| `rotate_left_u32/u64` | `neg`, `ror` | the Oak body, unoptimized |
| `rotate_*_u8/u16` | two shifts and an `orr` (there is no narrow rotate) | the Oak body, unoptimized |

The Oak bodies alone (`-DOAK_PORTABLE_INTRINSICS`) compile at `-O1` to
shift-and-mask sequences of 13 to 18 instructions for the four 64-bit
counting operations, to two flag-setting subtractions with no `sbcs` for
`sub_borrow_u64` (`subs`, `ccmp`, `sub`, `cset` on Apple clang 21), and — on Apple clang 21 at every level, on LLVM 23 at
`-O1` — to 14 instructions with four widening multiplies for
`mul_wide_u64`.

Other targets (`TestStdlibBitsX8664InstructionSelection`,
`TestE2EStdlibBitsPackageFreestanding32`, `TestStdlibBitsGccRiscv64`):

| Target | Selected |
| --- | --- |
| x86-64 baseline (Oak passes no `-march` unless `--cpu` names a processor) | `bsr`, `bsf`, `adc`, `sbb`, the widening `mul`, `bswap`, `rol`/`ror`; `count_ones` is the Oak body (no POPCNT at the baseline), which clang leaves as shift-and-mask at `-O1` and x86 has no bit-reverse instruction |
| x86-64 with POPCNT enabled in the C compiler (`-mpopcnt`, or a processor that has it) | additionally `popcnt` |
| Cortex-M4 (clang) | `clz` at every level (`rbit`, `clz` for the trailing count) |
| Cortex-M0+ | the Oak bodies (no CLZ); the carry chain is the overflow builtins |
| RV64GC (gcc 16) | the Oak bodies for the counts; `mulhu`, `mul` for the product; no runtime-library call |
| RV64GC with Zbb (gcc 16) | `cpop`, `clz`, `ctz`, `mulhu` |

Limits, recorded rather than hidden:

- **The remaining recognition.** Reversal, rotation, and `mul_wide_u32`
  still depend on the C compiler recognizing the Oak body. Both pinned
  releases do so from `-O1`; at `-O0` they are the unoptimized body.
- **The optimizer still acts on the Oak body where a gate is off.** On
  Cortex-M0+ at `-Os` and `-O2`, clang recognizes the Oak `leading_zeros`
  body as a leading-zero count and calls `__clzsi2` from the Arm runtime
  the 64-bit multiply already links. That choice is the C compiler's, with
  or without the builtin forms.
- **GCC** is exercised only as the RV64 cross compiler, compile-only; no
  gcc that targets the host was available, so no gcc-built program was run.
- **Loop shape is not instruction selection.** At `-O1` clang neither
  vectorizes nor reassociates for parallelism, so a loop that accumulates
  three counts per word runs as a dependent chain whatever computes the
  counts (`benchmarks/stdlib/RESULTS.md`, `bits/zeros`); the same loop over
  the C builtins measures the same.
- **The native backend** (`nativegen/`) lowers every Oak body and proves
  each emitted AArch64 unit equal to it. Where a body is natively lowered
  the C definition, builtin form included, is compiled only off that lane.
  The lane selects `cnt`/`addv`, `clz`, `rbit`+`clz`, `rbit`, `rev`, `ror`,
  and `umulh` itself, by a per-unit proof against the Oak body (section
  3.3): `arm64.umulh` and `arm64.rorv32`/`rorv64` exist (`92-ffi.md` §3.2),
  and the product's equality is `mul_wide_u64_exact`'s arithmetic, restated
  as `mul_wide_u64_high_is_umulh`, not a decided one. It still lacks `adcs`
  and `sbcs`: a carry flag is not a value an instruction function can
  return, so `add_carry` and `sub_borrow` lower as written there. Nothing
  in the C realization changes the Oak bodies the native lane consumes.
- **Core Wasm** has `i32.popcnt`, `i32.clz`, and `i32.ctz`; no realization
  selects them, and a C-to-Wasm build compiles the Oak bodies (the gates
  name no Wasm target).

Compiler-known integer intrinsics in the language — one set of
`count_ones`/`leading_zeros`/high-multiply builtins that every backend
implements — were considered and not added: the bodies would then call
them, so the interpreter, the Lean extraction, the Oak prover, the native
lane, and Core Wasm would each need the new operations before the package
compiled anywhere, and the definition would move from Oak source that all
of them already read into five implementations to be kept equal. Keeping
the body as the definition and proving one backend's substitution against
it changes nothing any other realization consumes.

### 3.3 The native AArch64 lane's instruction realizations

The native lane selects by proof, not by shape (`94-assembler.md` §9.as), and independently of the C backend's builtin forms: where a body is natively lowered, the C definition is compiled only off that lane.
From a function's signature it proposes the instruction expressions the
function could equal, lowers one, and keeps it only when the verifier
proves that one lowered body equal both to the Oak body as written and to
the expression, for every operand. The function is then lowered from the
expression — and still judged against its written body — and a call to it
is the expression in the caller, so the call disappears. Nothing names the
`bits` package: a user function that computes the same value in another
spelling is realized the same way, and a body one constant away from an
idiom equals no instruction and lowers as written
(`TestNativeShapesIdiomsAndNearMisses`).

Emitted per operation, the return aside (pinned by
`TestNativeShapesBitsInstructionSelection`). The last column counts the
instructions one `u32` call executes, returns and callees included, as
written and now; a call from natively lowered code no longer executes the
call and return either.

| Operation | `u8` | `u16` | `u32` | `u64` | Executed, `u32` |
| --- | --- | --- | --- | --- | ---: |
| `count_ones` | `and`, then as `u32` | as `u8` | `fmov`, `cnt`, `addv`, `umov` | as `u32` | 14 → 5 |
| `leading_zeros` | `and`, `clz`, `sub` | as `u8` | `clz` | `clz`, `mov` | 57 → 2 |
| `trailing_zeros` | `and`, `orr`, `rbit`, `clz` | as `u8` | `rbit`, `clz` | `rbit`, `clz`, `mov` | 23 → 3 |
| `bit_len` | `and`, `movz`, `clz`, `sub` | as `u8` | `movz`, `clz`, `sub` | as `u32` | 68 → 4 |
| `reverse_bits` | `and`, `rbit`, `lsr`, `and` | as `u8` | `rbit` | `rbit` | 27 → 2 |
| `reverse_bytes` | — | `and`, `rev`, `lsr`, `and` | `rev` | `rev` | 9 → 2 |
| `rotate_right` | `and`, three `orr`, `ror`, `and` | `and`, `orr`, `ror`, `and`, `mov` | `ror` | `mov`, `ror` | 12 → 2 |
| `rotate_left` | as right, with `neg` | as right, with `neg` | `neg`, `ror` | `neg`, `ror` | 12 → 3 |
| `mul_wide` | — | — | as written | `umulh`, `mul`, `mov` between an unused frame's `sub` and `add` | 18 → 6 (`u64`) |

A narrow operand is masked on entry, since the ABI leaves its upper bits
unspecified. AArch64 has no scalar population count, so `count_ones` is
the four instructions through a vector register that a C compiler selects.
A narrow rotation has no instruction: the operand is repeated across a
32-bit word, whose period is then the operand's width, and that word is
rotated. Each of these 32 bodies keeps a verdict of "proven equal to its
Oak body": the counts, reversals, and rotations by a bit-level decision
(or term for term, where the body calls an operation already realized),
and the product term for term, its by-parts high word being spelled
`umulh` by the verifier under the Lean theorem above
(`asm/high_product.go`).

A caller holds the instruction where the call was, and is compared with
its own Oak body with the callee taken at the proved expression. A
realization never costs a caller its proof: a caller the verifier does not
prove in that form is lowered again with the call left a call and its
callee as written, and keeps the verdict it had
(`TestNativeRealizationKeepsCallersProven`). That happens to a narrow count
or a 64-bit rotation placed beside arithmetic no diagram decides, such as a
product of two unknown words.

**Trust base of the native realizations.**

- **Proved**, by the native verifier, in every compilation, for every
  operand (`94-assembler.md` §8): each of the 45 emitted units equals its
  Oak body as written, the 32 that are instructions included; and for each
  of the 28 realized functions, that the instruction expression it stands
  as equals that body — two verdicts about one lowered body, both proven,
  never witness-checked (`TestNativeWitnessedEqualityDoesNotRealize`).
  By `oak prove` (`spec/oak/stdlib_bits`, 80 theorems): each count and
  reversal equals `CNT`, `CLZ`, `CLZ` of `RBIT`, `RBIT`, or `REV`, and each
  rotation `RORV`, at every width. In Lean (`BitsInstructions.lean`):
  `mul_wide_u64_high_is_umulh` and `by_parts_high_is_umulh` — the 64-bit
  product is `UMULH` and `MUL` — with Lean's standard axioms only, and
  the 32- and 64-bit rotations as `RORV` (`rotate_right_u32_is_rorv`,
  `rotate_left_u32_is_rorv`, and the `u64` pair).
- **Checked mechanically, not proved:** the verifier's spelling rules a
  verdict used, which the verdict names (`94-assembler.md` §8 "Spelling
  rules"). Their algebra is machine-checked; their Go matchers are not.
  `popcount_of_word` and the mask rules are identities the bit-level
  decider confirms. `high_product` — the by-parts high word as `umulh` —
  is not: a 64-bit multiplier is beyond the decider, so `mul_wide_u64`'s
  proof, and that of every body that reaches it, rests on that matcher.
  It is the same code run exhaustively at 8 bits (all 65,536 operand pairs
  for each of its 64 accepted spellings, 22,464 mutated sums refused) and
  densely at 16, and each use at 64 bits is evaluated on 233 operand pairs
  before the rule fires; that is evidence, not proof. The Oak prover does
  not decide the product's equality with `UMULH` for every operand, only
  on boundary operands and all byte pairs spread across the two words.
- **Trusted:** the verifier itself — its term semantics of `clz`, `rbit`,
  `rev`, `cnt`, `ror`, and `umulh` and its decision procedures, as for
  every native body; the 250 lines of compiler code that ask the two
  questions and substitute the expression for the callee
  (`compiler/native_realize.go`), with the verdict cache keyed by the
  compiler's digest, the lowered assembly, the text of the body judged
  against, and the realizations in force
  (`TestNativeRealizationCacheFollowsTheBody`); the extractor's
  correspondence for the Lean statements (`95-extraction.md`); and
  `bv_decide`'s native-evaluation axiom under the rotation theorems.
- **Tested:** `TestNativeShapesBitsInstructionSelection` pins the native
  lane's instruction sequence and expression per operation and width
  (`TestStdlibBitsArm64InstructionSelection` is the C lane's pin, of what
  a C compiler selects); `TestNativeShapesBitsCallsDisappear`,
  `TestNativeShapesIdiomsAndNearMisses`, and
  `TestE2EStdlibBitsPackageNativeDifferential`, the boundary, exhaustive
  `u8`/`u16`, and random differential program run with the bodies and
  their callers lowered natively.

Statically the 45 bodies fall from 726 instructions to 446, and the six
`benchmarks/stdlib` bits loops, lowered natively, from 243 to 170 with no
call left to a realized operation; those counts do not depend on the
machine. Timed on a heavily loaded machine (`benchmarks/native/README.md`,
"Bits: instruction realizations"; nanoseconds a word, median with the
minimum in parentheses, 155 samples): `count_ones` 1.32 (1.29) to 0.41
(0.38), the zero counts and bit length 11.0 (9.54) to 0.98 (0.97), the
reversals 6.68 (5.69) to 0.97 (0.97), the rotations 1.96 (1.81) to 0.98
(0.91), the 64-bit product 11.0 (7.84) to 6.28 (6.00); the carry chain is
unchanged. The reversals and rotations are then at the C backend's `-O2`
speed and `count_ones` at Go's; the zero counts are 2.4 times behind the C
backend and the product 3.7 times, for reasons that are not instruction
selection (a repeated `clz`, and the record a product is returned in), and
the carry chain ten times, which is.

Not selected, and why:

- **`add_carry`, `sub_borrow`.** The instruction is `ADCS`/`SBCS`, which
  reads and writes the carry flag. An instruction function has no flags
  (`92-ffi.md` §3.2), so there is no expression for the search to propose,
  and the bodies lower as written: two additions, two compares, and a
  conditional branch. The C lane has these through
  `__builtin_add_overflow` and `__builtin_sub_overflow` (section 3.1); the
  native lane does not.
- **`mul_wide_u32`.** The body is already one widening multiply and a
  shift; what remains of its ten instructions is the record's trip through
  the frame, which is the lowering of small records and not a selection.
- **`is_power_of_two`, `next_power_of_two`.** No single instruction
  computes either.
- **RV64.** The lane's assembler has the base ISA and M, not Zbb, so only
  `mulhu` is available to it. The by-parts high word is spelled `umulh` on
  that lane's verifier too, but the search is not run there: the
  instruction expressions are `arm64` functions. The bodies lower as
  written, proven, except `mul_wide_u32`, which the RV64 verifier leaves at
  "agrees on every witness input" (a node budget), as it did before.

## 4. Evidence and remaining work

- **Implemented:** `stdlib/bits.oak`, importing nothing. It has no flat
  `import(std)` spelling: the prelude never carried these names.
- **Tested:** `compiler/e2e_stdlib_bits_package_test.go` holds the package to
  Go's `math/bits`: located assertions at the boundary values of every
  width (0, 1, the top bit and its neighbors, all ones, alternating bits)
  and at seventeen rotation counts from 0 through `2^32 - 1`; every `u8`
  operand through the interpreter; and, compiled, every `u8` and `u16`
  operand and 100,000 structured random samples per run (uniform words,
  random bit lengths, and the neighbors of random powers of two), compared
  by checksum with an independent Go computation. Every compiled check
  runs in both C forms — the builtin forms and, with
  `-DOAK_PORTABLE_INTRINSICS`, the Oak bodies — at `-O0`, `-O1`, and `-O2`
  with the system compiler and, where installed, an upstream LLVM clang
  (Apple clang 21 and LLVM 23 here), and once more under ASan and UBSan,
  whose `builtin` check reports a count-zeros builtin evaluated at zero.
  The same file builds the package for Cortex-M4 and Cortex-M0+
  freestanding, checks allocator and unrelated-package absence and
  namespace isolation, runs the natively lowered program, pins the
  instruction selection of section 3.2 (AArch64 at `-O0`, `-O1`, `-O2`
  per clang; x86-64 at the baseline and with POPCNT; Cortex-M; RV64 with
  gcc 16, with and without Zbb), and runs the committed Lean extraction on
  148 cases against `math/bits`. `codegen/bits_realization_test.go` pins
  the emitted builtin forms to their Lean transliteration and the keying
  to the embedded package. `benchmarks/stdlib` (`bits/*`) refuses to time a
  workload whose Oak and Go checksums differ. Against Go's `math/bits` at
  `-O1`, the build default, five of the six workloads measured 0.92× to
  1.15× of Go's time with Apple clang 21 and LLVM 23 (before the builtin
  forms: `count_ones` 1.8×, `mul_wide` 1.8× to 1.9×, `carry` 1.2×); the
  sixth, `zeros`, measured 2.1× to 2.4× (before: 2.6× to 3.1×) and is then
  the same code as a C loop over the builtins — the remainder is a
  dependent accumulation chain that clang leaves at `-O1`, not the count.
  At `-O2` all six measured 0.33× to 1.06×. The machine was loaded and
  differences under about 10% are noise (`benchmarks/stdlib/RESULTS.md`).
  The native lane's selection has its own tests
  (`compiler/e2e_stdlib_bits_native_selection_test.go`,
  `compiler/native_realization_trust_test.go`; section 3.3) and its own
  timing of the same six workloads (`benchmarks/native/run_bits.py`,
  `benchmarks/native/README.md`).
- **Modeled:** `spec/lean/Oak/Stdlib/BitsExtracted.lean` is generated from the
  checked Oak package and held by the extraction drift test.
- **Proved:** `BitsLaws.lean` proves 133 theorems, each for every operand:
  `count_ones` is `BitVec.cpop`, `leading_zeros` is `clz`, `trailing_zeros`
  is `ctz`, `reverse_bits` is `BitVec.reverse`, and `rotate_left` /
  `rotate_right` are `BitVec.rotateLeft` / `rotateRight` at the count, for
  all four widths; the count of a word and of its complement sum to the
  width; the zero counts are the width exactly at zero and bounded
  otherwise; `bit_len` locates the highest one bit; rotations invert each
  other, compose additively, and fix their operand at multiples of the
  width; both reversals are involutions and exchange or preserve the
  counts; `is_power_of_two` is "exactly one bit"; `next_power_of_two`
  returns the least power at or above its operand and overflows exactly
  above `2^(W-1)`; and `add_carry`, `sub_borrow`, and `mul_wide` equal the
  sum, difference, and product over the natural numbers at 32 and 64 bits.
  The bit-level theorems use `bv_decide` and so rest on its
  native-evaluation axiom; the six arithmetic theorems use only Lean's
  standard axioms. `spec/oak/stdlib_bits` decides 80 Oak theorems with the
  built-in prover, including the instruction equalities of section 3.1 at
  every width, the rotations as `RORV`, and the laws of `RORV`.
  `BitsInstructions.lean` proves 6 theorems: `mul_wide_u64` is `UMULH` and
  `MUL`, and the 32- and 64-bit rotations are `RORV` (section 3.3 states
  the trust base).
  `BitsRealization.lean` proves 21 theorems: each builtin form the C
  backend emits equals the extracted definition for every operand, over
  the builtins' documented contract, and never evaluates a count-zeros
  builtin at zero (section 3.1 states the trust base).
- **Refined:** partially. The native AArch64 lane proves each of the 45
  emitted units equal to its Oak body
  (`TestE2EStdlibBitsPackageNative`), the 32 it emits as instructions
  included; `mul_wide_u64`'s proof rests on a verifier rule whose matcher
  is checked, not proved, and says so (section 3.3). On the C path, the 21 builtin forms
  are proved equal to the definitions and their emitted text is pinned to
  the proof; the C backend's emission of the Oak bodies and of the
  surrounding functions, the C compiler's implementation of the builtins,
  and its instruction selection (pinned, not proved) have no
  machine-checked correspondence, and the RV64 native lane lowers the
  bodies as written.

Not proved, and why: that rotation preserves the population count at 32 and
64 bits, and the additive composition of right rotations (the left form is
proved at every width) — the SAT problems did not finish in a reasonable
budget and no arithmetic proof was written. Remaining work: `adcs` and
`sbcs` in the native backend (section 3.3: a carry flag is not a value an
instruction function returns), a proof of the `high_product` matcher or
its generation from the Lean statement, the product's equality with
`UMULH` in the Oak prover, and Zbb and `mulhu` realizations on the RV64
native lane; builtin or instruction forms for
reversal and rotation where a compiler does not recognize the body; a
gcc that targets the host, to run and not only compile the gcc path; a
Core Wasm realization; execution evidence on a big-endian and on a 32-bit
target, where the package is so far built but not run.
