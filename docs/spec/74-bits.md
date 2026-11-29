# Bit operations on fixed-width integers

Status: normative. The qualified package and its portable definitions are
stabilizing. The native AArch64 lane emits the instruction for each
operation that has one, under a proof (section 3.1); through the C backend
the selection is the C compiler's.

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
- **The native backend** (`nativegen/`) does not depend on either limit:
  section 3.1.

A backend may replace a body with a target instruction only under
`75-standard-library.md` §11 and §18: the same value for every operand,
established by a machine-checked equality with the definition. The decided
instruction equalities above are that fact for `CNT`, `CLZ`, `RBIT`, `REV`,
and `RORV`. For `UMULH` (`arm64.umulh`, `92-ffi.md` §3.2) the fact is the
Lean theorem `Oak.Stdlib.Bits.mul_wide_u64_high_is_umulh`: a 64-bit
multiplier is beyond the bit-level decider, which decides that equality
only on boundary operands and on every pair of bytes spread across the two
words.

### 3.1 The native AArch64 lane

The native lane selects by proof, not by shape (`94-assembler.md` §9.as).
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
follow in that form is lowered again with the call left a call and its
callee as written, and keeps the verdict it had
(`TestNativeRealizationKeepsCallersProven`, `94-assembler.md` §9.as). That
happens to a narrow count or a 64-bit rotation placed beside arithmetic no
diagram decides, such as a product of two unknown words.

Measured on the six `benchmarks/stdlib` bits workloads with the Oak side
lowered natively (`benchmarks/native/README.md`, "Bits: instruction
realizations"; a shared and heavily loaded machine, medians of 217
samples): `count_ones` 1.53 to 0.45 ns a word, the zero counts and bit
length 15.2 to 1.15, the reversals 7.61 to 1.15, the rotations 2.15 to
1.15, the 64-bit product 12.8 to 7.12; the carry chain is unchanged. The
reversals and rotations are then at the C backend's `-O2` speed and
`count_ones` at Go's; the zero counts are 2.4 times behind the C backend
and the product 1.8 times, for reasons that are not instruction selection
(a repeated `clz`, and the record a product is returned in).

Not selected, and why:

- **`add_carry`, `sub_borrow`.** The instruction is `ADCS`/`SBCS`, which
  reads and writes the carry flag. An instruction function has no flags
  (`92-ffi.md` §3.2), so there is no expression for the search to propose,
  and the bodies lower as written: two additions, two compares, and a
  conditional branch.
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
  `compiler/e2e_stdlib_bits_native_selection_test.go` holds the native
  lane: the instruction sequence of each realized operation at each width
  and the expression it was proved equal to, the absence of a call to any
  of them in a caller, idioms in other spellings against bodies one
  constant away, and the boundary, exhaustive `u8`/`u16`, and random
  differential program run with the bodies and their callers lowered
  natively. `benchmarks/native/run_bits.py` times the six workloads
  through the native lane with and without realizations
  (`benchmarks/native/README.md`).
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
  standard axioms. `BitsInstructions.lean` restates the two-operand
  families against the instruction functions of `Oak.Intrinsics`:
  `mul_wide_u64` is `UMULH` and `MUL` (standard axioms only) and the 32-
  and 64-bit rotations are `RORV` at the count and at its negation.
  `spec/oak/stdlib_bits` decides 80 Oak theorems with the built-in prover,
  including the instruction equalities of section 3 at every width, the
  rotations as `RORV`, and the laws of `RORV` itself; the product's
  equality with `UMULH` is decided there on boundary operands and byte
  pairs only.
- **Refined:** partially. The native AArch64 lane proves each of the 45
  emitted units equal to its Oak body
  (`TestE2EStdlibBitsPackageNative`), the 32 that are now instructions
  included: a realization is admitted only by that proof, and no verdict in
  the package is weaker than one. The proof's trust base is the verifier's
  term semantics of the instructions, its decision procedures, and the
  spelling rules a verdict names (`94-assembler.md` §8 "Spelling rules").
  One of them, `high_product` — the by-parts high word as `umulh` — is a
  rule no decider confirms: Lean proves its algebra, its Go matcher is
  unproved, checked exhaustively at 8 bits and on sampled operands at each
  use, and `mul_wide_u64` and every body that reaches it say so in their
  verdicts. The C path is tested, not proved:
  neither the C backend's emission of these bodies nor the C compiler's
  instruction selection has a machine-checked correspondence. The RV64
  native lane lowers the bodies as written.

Not proved, and why: that rotation preserves the population count at 32 and
64 bits, and the additive composition of right rotations (the left form is
proved at every width) — the SAT problems did not finish in a reasonable
budget and no arithmetic proof was written. Nor is the 64-bit product's
equality with `UMULH` decided by the Oak prover for every operand: the
by-parts identity exceeds its node budget already at 16 bits, and treating
`umulh` as an uninterpreted operation there, as division is, needs the
solver written in Oak to carry it too. Remaining work: a `umulh`
realization through the C backend, so the 64-bit product is one
instruction on every AArch64 C compiler; a carry instruction for
`add_carry` and `sub_borrow`, which needs an instruction form that returns
the flag as a value; Zbb and `mulhu` realizations on the RV64 lane;
execution evidence on a big-endian and on a 32-bit target, where the
package is so far built but not run.
