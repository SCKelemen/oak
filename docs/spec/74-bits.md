# Bit operations on fixed-width integers

Status: normative. The qualified package and its portable definitions are
stabilizing; a `umulh` realization of the 64-bit product on compilers that do
not select it themselves is future work.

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
what the Lean extraction contains, and what `oak prove` sees. The bodies are
also written in the shapes an optimizing C compiler recognizes, and the
equality that recognition relies on is decided, not assumed:
`spec/oak/stdlib_bits` proves each body equal to the AArch64 instruction
function (`92-ffi.md` §3) it is selected as — `count_ones` to `CNT`,
`leading_zeros` to `CLZ`, `trailing_zeros` to `CLZ` of `RBIT`,
`reverse_bits` to `RBIT`, `reverse_bytes` to `REV` — for every operand. The
package itself calls no instruction function and names no architecture.

Measured on AArch64 (Apple clang 21, emitted C compiled at `-O2`; pinned by
`TestStdlibBitsArm64InstructionSelection`):

| Operation | Instructions selected at `-O2` |
| --- | --- |
| `count_ones` | `fmov`, `cnt`, `addv`, `fmov` (AArch64 has no scalar population count) |
| `leading_zeros` | `clz` (`clz`, `sub` for `u8`/`u16`) |
| `trailing_zeros` | `rbit`, `clz` (preceded by one `orr` for `u8`/`u16`) |
| `bit_len` | `clz`, `mov`, `sub` |
| `rotate_right_u32/u64` | `ror` |
| `rotate_left_u32/u64` | `neg`, `ror` |
| `rotate_*_u8/u16` | two shifts and an `orr` (there is no narrow rotate) |
| `reverse_bits` | `rbit` (`rbit`, `lsr` for `u8`/`u16`) |
| `reverse_bytes` | `rev16` / `rev` |
| `add_carry_u64` | `adcs`, `cset` after materializing the incoming flag |
| `sub_borrow_u64` | `subs`, `sub`, `ccmp`, `cset` |
| `mul_wide_u32` | `umull` |
| `mul_wide_u64` | Apple clang 21: four widening multiplies and `mul` (15 instructions). LLVM 23: `umulh`, `mul` |

Three limits are recorded rather than hidden:

- **`-O1`**, the build default (`oak build --opt`), does not run the pass
  that recognizes the population count, so `count_ones` and the two zero
  counts and `bit_len` built on it stay 13- to 19-instruction shift-and-mask
  sequences there; reversal, rotation, carry, and `mul_wide_u32` are selected at
  `-O1` as at `-O2`.
- **`mul_wide_u64`** reaches `umulh` only on a C compiler that recognizes
  the by-parts product (LLVM 23 does; Apple clang 21 does not). On the
  older compiler a dependent chain of 64-bit products measured about twice
  as slow as `umulh` (`benchmarks/stdlib/RESULTS.md`).
- **The native backend** (`nativegen/`) lowers every body and proves each
  emitted AArch64 unit equal to its Oak body, but performs no idiom
  recognition: it emits the shift-and-mask sequence as written.

A backend may replace a body with a target instruction only under
`75-standard-library.md` §11 and §18: the same value for every operand,
established by a machine-checked equality with the definition. The decided
instruction equalities above are that fact for `CNT`, `CLZ`, `RBIT`, and
`REV`; there is no `umulh` instruction function yet, so no such fact exists
for the 64-bit product and no realization is admitted for it.

## 4. Evidence and remaining work

- **Implemented:** `stdlib/bits.oak`, importing nothing. It has no flat
  `import(std)` spelling: the prelude never carried these names.
- **Tested:** `compiler/e2e_stdlib_bits_package_test.go` holds the package to
  Go's `math/bits`: located assertions at the boundary values of every
  width (0, 1, the top bit and its neighbors, all ones, alternating bits)
  and at seventeen rotation counts from 0 through `2^32 - 1`; every `u8`
  operand through the interpreter and the C backend at `-O0`, `-O1`, and
  `-O2`; every `u8` and `u16` operand and 100,000 structured random samples
  per run (uniform words, random bit lengths, and the neighbors of random
  powers of two) compiled at `-O1` and `-O2`, compared by checksum with an
  independent Go computation. The same file builds the package for
  Cortex-M4 and Cortex-M0+ freestanding, checks allocator and
  unrelated-package absence and namespace isolation, runs the natively
  lowered program, pins the AArch64 instruction selection, and runs the
  committed Lean extraction on 148 cases against `math/bits`.
  `benchmarks/stdlib` (`bits/*`) refuses to time a workload whose Oak and Go
  checksums differ; against Go's `math/bits` the six workloads measured
  0.33× to 1.24× of Go's time with Apple clang 21 at `-O2`, except the
  64-bit product at 1.96× (0.92× with LLVM 23).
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
  standard axioms. `spec/oak/stdlib_bits` decides 61 Oak theorems with the
  built-in prover, including the instruction equalities of section 3.
- **Refined:** partially. The native AArch64 lane proves each of the 45
  emitted units equal to its Oak body
  (`TestE2EStdlibBitsPackageNative`). The C path is tested, not proved:
  neither the C backend's emission of these bodies nor the C compiler's
  instruction selection has a machine-checked correspondence, and the RV64
  native lane is not exercised.

Not proved, and why: that rotation preserves the population count at 32 and
64 bits, and the additive composition of right rotations (the left form is
proved at every width) — the SAT problems did not finish in a reasonable
budget and no arithmetic proof was written. Remaining work: a `umulh`
instruction function with a decided equality, so the 64-bit product has a
realization on every AArch64 compiler; idiom selection in the native
backend from the same decided equalities; execution evidence on a
big-endian and on a 32-bit target, where the package is so far built but
not run.
