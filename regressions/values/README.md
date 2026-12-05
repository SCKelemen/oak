# The value differential

One question, asked of every builtin operation on scalars at the edges of
its operand types: **does every lane give the same value, or the same
trap?**

Oak has one semantics and several things that compute with it: the compiled
program at each optimization level and for each target, the native
backend, the compiler itself when it evaluates the constant initializer of
a global, the interpreter behind the REPL, and the provers, which settle
theorems about the same operations. Gate G10 of the road map
(`docs/notes/v1-roadmap-2026-11.md` section 3) says that they agree. The
corpus (`../cases/`) states what one program must do, and the result
differential (`../differential/`) records what the compiler does with one.
Neither compares one lane with another, input by input, so neither finds a
lane that computes a builtin differently at an edge.

That is what happened. An integer converted to `f32` was rounded twice,
through `f64`, in the interpreter and in both provers, and once in the
compiled program, so `oak prove` decided a false theorem on its default
path. The battery of false theorems compared `f64` and the ties, which
agree; the result differential ran compiled programs, and the compiled
program was right. The review found four defects of the same kind by hand:
shifts at the width, signed division, a comparison at a narrower type, a
float truncation.

The suite is the first generated differential of three rows of the road
map: A18, "a lane differential on values"; B4, one lowering from Oak to
terms that is "held to the interpreter and the C lane by A18"; and N-03 of
`docs/notes/v1-roadmap-2026-12/backends-native.md`, the native validator's
model held to the language by a generated suite. It covers the builtins,
one operation at a time ("What it does not do" says what is left of each
row).

Seven of the disagreements it found are repaired, six of them before it
landed, and each is the suite's evidence that it finds what it is for: the
suite shows each with a compiler built from before the repair, and with
the repair every one of its rows agrees.

| Found | Rows | Repaired by |
| --- | ---: | --- |
| An integer to `f32` is rounded twice in the interpreter, in a constant initializer and in all three modes of `oak prove`. | 93 | #1221 |
| The native lane does not widen the `f32` operand of an operator of an `f32` and an `f64`, and its validator calls the lowered bodies proven. | 560 | #1229 |
| The prover written in Oak makes the same error, and `oak prove --solver self` decides the false statement. | 857 | #1231 |
| The interpreter cannot convert a `u128` to a float: the REPL stops, a constant initializer does not build, `oak prove` leaves the theorem open. | 2,643 | #1240 |
| The Oak prover's lexer reads an `f32` decimal literal through `f64`. | 2 | #1252 |
| `oak prove` in its default mode refutes the true `is_normal(1e-40)` and its negation: the one wrong verdict of the default mode, on a row no cross-check looks at. | 1 | #1256 |
| `oak prove` at its defaults and with `--solver go` settles which NaN the widening of an `f32` intrinsic argument yields, from the one the interpreter computes, where the compiled program computes another (found by the family `float-intrinsics-mixed`). | 13 | #1270 |

One class it did not find, because every operation in it had all its
arguments at one type: the prover written in Oak read an `f32` argument of
a float intrinsic beside an `f64` as its bits (#1262, found through the
bodies generated for the native validator). The family
`float-intrinsics-mixed` was added for it, and "Every combination of
argument types" below says how. With a compiler built from before that
repair the family's lanes disagree on 2,281 of its 4,124 rows, in each of
its 18 operations.

What it found and is still open is in `findings.txt`.

A row is one operation at one input. A pass says that on every row, every
lane that has an outcome for the row has the same one, except on the rows
of the ledger, which are the known disagreements.

## Running

```sh
go test ./regressions -run TestValue
OAK_REGRESSIONS_VALUES=1 go test ./regressions -run TestValues -count=1 -timeout 90m
```

The first command is part of `go test ./regressions` and needs no compiler
executable: it holds the recorded table of operations to the type checker,
the classes of inputs to this page, the generated texts to the checker and
the recorded files to each other. It takes a few seconds.

The second runs the lanes. A pass is about twenty-three minutes of
processor time. At the default four jobs on a 16-core darwin/arm64 host
it took thirteen to nineteen minutes while the host was busy with other
work, and it takes less on a host it has to itself. So it runs on request:
without the variable `TestValues` is skipped.

| Variable | Effect |
| --- | --- |
| `OAK_REGRESSIONS_VALUES=1` | Run every row through every lane and hold the lanes to each other, to `ledger.tsv` and to `coverage.tsv`. |
| `OAK_REGRESSIONS_VALUES=update` | The same, and write `ledger.tsv` and `coverage.tsv` again instead of failing on a difference. `TestValueOperations` writes `operations.tsv` and `TestValuesFiles` the ledger's judgments. |
| `OAK_REGRESSIONS_VALUES_SEED=N` | Take the random rows from another seed (the recorded one is 20261201). The rows of the classes and of the ledger are the same; `update` refuses another seed. |
| `OAK_REGRESSIONS_JOBS=N` | Parts run at a time (default 4; `-parallel` bounds it too). |
| `OAK_REGRESSIONS_OAK=path` | Test this `oak` executable instead of building one, as for the corpus. |
| `OAK_REGRESSIONS_KEEP=dir` | Keep each part's directory there: the generated programs, the theorem files, the session given to the REPL and what it answered, and what each build printed (`oak-build.txt`). |

A subtest is a part of a family: the operations one generated program
holds.

```sh
OAK_REGRESSIONS_VALUES=1 go test ./regressions -run '^TestValues$/^float-conversions$' -count=1
OAK_REGRESSIONS_VALUES=1 go test ./regressions -run '^TestValues$/^integer-operators$/^03$' -count=1
```

The subtest `claims` is not a family: it holds the claims of
`open-claims.txt` and the theorems of `findings.txt` ("The recorded
files").

With `-v` the last lines of the log give the number of operations and rows,
how many rows each lane had an outcome for, on how many rows the lanes
that compute gave two results the specification allows, and the
disagreements grouped by operation and by which lanes stood together, each
group with its first row and what the lanes said about it. The first line
gives the seed.

## The operations

The operations are the type checker's, not a list kept here. The checker
has no table of its builtin operations on scalars: the operators are a
switch, the conversions and the checked arithmetic a grammar of names
(`typechecker.CallBuiltinName`), the intrinsics a map, the instruction
functions another. So the suite asks it (`../values_operations_test.go`).
It collects every string literal of the checker's own sources that is
spelled like an operator or like a name, and tries each where an operation
can stand: an operator before one operand and between two operands of
every pair of scalar types; a name as a call of one, two and three
operands; every three of the checker's words as a name
`{target}_{op}_{source}`; every member of a library the compiler knows
(`arm64`, `simd`, `c`). What the checker accepts with a scalar result is an
operation.

**Every combination of argument types.** A callee of two or three
operands is not only asked for with one type for all its arguments. Every
callee the checker accepted with two or three operands, and every name it
calls a builtin or knows as the member of a library, is asked with every
combination of the scalar types: 407 callees, 108,032 combinations,
104,056 of them beyond the calls of one type above. The checker accepts
107 with a scalar result: the 89 that give every argument one type, which
those calls had found, and 18 that are an intrinsic with an `f32` beside
an `f64`, where the narrower argument widens (`copysign(f64, f32)`,
`fma(f32, f64, f64)`). Those are the family `float-intrinsics-mixed`.
Nothing else is off that diagonal: the members of the libraries, the
instruction functions among them, and the checked arithmetic take exactly
the types they declare. The operators are asked for between every two
types above, and the count of a shift or of a rotation has the type of
the value it moves.

`operations.tsv` records the answer: 863 operations today, and after them
the 75 literals of "The literals" below.

| Family | Operations | What |
| --- | ---: | --- |
| `bool` | 5 | `!`, `&&`, `\|\|`, `==`, `!=` on `Bool`. |
| `integer-operators` | 138 | `+ - * / %`, the comparisons and unary `-` at each of the nine integer types; `& \| ^ << >>` and unary `^` at the five unsigned ones (`docs/spec/20-types.md` section 11.1, `10-syntax.md` section 3b). |
| `integer-operators-mixed` | 352 | The arithmetic operators and the comparisons between two widths of one signedness, where the narrower operand widens. |
| `float-operators` | 42 | `+ - * /`, the comparisons and unary `-` at `f32` and `f64`, and between the two (section 11.3.3). |
| `constructors` | 38 | `T(x)`: the widenings within one signedness, from unsigned to a wider signed type, between the floating-point types, from each storage format to `f32`, and each type at itself (sections 11.1, 11.3.1, 11.3.4). |
| `integer-conversions` | 56 | `{target}_{trunc,saturating,checked,bits}_{source}` between integers (section 11.1). |
| `float-conversions` | 91 | `round` from every integer and from a wider format, `trunc`, `saturating` and `checked` from a float to an integer, `bits` between a format and its carrier, and the saturating narrowings of the 8-bit formats (section 11.3.4). |
| `checked-arithmetic` | 72 | `{type}_{checked,saturating,trapping}_{add,sub,mul}` (section 11.1a). |
| `float-intrinsics` | 36 | The eighteen intrinsics of section 11.3.5 at `f32` and at `f64`. |
| `float-intrinsics-mixed` | 18 | The intrinsics of two and three operands with an `f32` beside an `f64`: `copysign`, `min`, `max`, `min_num`, `max_num` and `total_order` in both orders, and `fma` in its six. |
| `machine-intrinsics` | 15 | The scalar instruction functions of `arm64` (`rev`, `rbit`, `clz`, `cnt`, `rorv`, `umulh`) and `simd.ctz` and `simd.popcount` (`92-ffi.md` section 3.2, `93-simd.md` section 1.2). |

`TestValueOperations` (no compiler executable) asks the checker again and
fails when the answer is not the file. A builtin that is added is spelled
in the checker's sources, so it is tried, and the test fails until the
suite has been run on it:

```sh
OAK_REGRESSIONS_VALUES=update go test ./regressions -run 'TestValueOperations|TestValues' -count=1 -timeout 90m
```

The suite makes the rows of an operation from its operand types, so a new
operation needs no code here unless it takes or yields a type the suite
does not have. `TestValueTypesAreTheCheckers` fails for a scalar type the
checker knows and the suite neither covers nor leaves out with a reason,
and `TestValueOperations` for an operation whose result the suite cannot
read.

Left out, each for the reason its test gives:

- **The target-width types** `int`, `uint`, `ptr`, `uptr` and the aliases
  `byte` and `rune` (22 constructors the checker accepts). Their widths are
  the target's, and road map decision Q4 is open.
- **The C boundary types** (`c.Int32(x)` and the others, 15 conversions;
  `92-ffi.md` section 2.2).
- **Vectors** (`simd.splat_*`, `simd.active_*`: the result is not a
  scalar). The atomic operations act on a cell and are not found at all;
  `compiler/differential_atomic_*_test.go` hold them.
- **What is not builtin.** The `bits`, `math` and `wide` packages are Oak
  source built from these operations.
## The inputs

An operand takes its values from classes. Each class is a rule in
`../values_inputs.go` and a sentence here; `TestValueClasses` holds the two
together, and holds that every operand of every operation is given a value
and that the rows of an operation are the same each time they are made.

| Class | Holds |
| --- | --- |
| `zero-one` | Zero, one, and minus one, which is the pattern with every bit set. |
| `extremes` | The smallest and the largest value of the type read as a signed integer; read as unsigned they are the values on both sides of the sign bit. |
| `beside-extremes` | The value beside each extreme: two, the largest unsigned value less one, the signed minimum plus one and the signed maximum less one. |
| `powers` | Each power of two with the value below it and the value above it, and the negation of each power of two. |
| `shift-counts` | For the count of a shift or a rotation: zero, one, the width less one, the width, the width plus one, twice the width less one, twice the width, and the largest count the type holds. |
| `each-count` | For the count of a shift or a rotation: every count below the width. |
| `float-specials` | Both zeros and both infinities; a format without infinities gives its largest finite value of both signs in their place. |
| `nans` | The quiet NaN without a payload and a signaling NaN with one. |
| `nan-payloads` | Quiet and signaling NaNs with payloads, of both signs. |
| `float-ones` | One and minus one. |
| `float-ends` | The largest normal value and the smallest subnormal value. |
| `beside-wider` | For a floating-point argument beside one of a wider type, where widening it and reading its bits as the wider type differ most plainly: a negative value with a fraction, a quiet NaN with a payload of each sign, the largest subnormal value and the negative smallest one. |
| `float-bounds` | The smallest and the largest subnormal value and the smallest and the largest normal value, of both signs. |
| `float-halves` | A half, one and a half, two, two and a half and three and a half, of both signs, the values beside one, and the largest value below a half: the ties of the rounding intrinsics and the values that round across them. |
| `float-integers` | Where the format stops holding fractions and where it stops holding every integer, and the powers of two at the bounds of the integer types (2^7, 2^8, 2^15, 2^16, 2^31, 2^32, 2^63, 2^64) where the format reaches them: each with the value below it and the value above it, of both signs. |
| `every-pattern` | Every pattern of an 8-bit storage format. |
| `ties` | For a conversion to a floating-point format: in each binade where the source holds more digits than the format, the tie that rounds down to even, the tie that rounds up to even and the last tie, which rounds into the next binade, each with the source's value just below it and just above it. Below the format's normal values, the ties between its subnormal values the same way. |
| `bounds` | For a conversion from a floating-point type to an integer: at the smallest value of the target, at its largest value and at one past each, the source's values at, just below and just above the bound, and those a half and a whole below and above it. |
| `booleans` | False and true. |

The rows of an operation (`valueRows`):

- **One operand:** every value of every class, then 16 random patterns.
- **Two operands:** every pair of the values of the classes marked as
  corners (`zero-one`, `extremes`, `shift-counts`, `float-specials`,
  `nans`, `float-ones`, `float-ends`, `beside-wider`, `booleans`), so a division has a
  divisor of zero and of minus one against the minimum and a shift every
  count at and past the width; then 72 seeded pairs of the values of all
  the classes; then 16 pairs of random patterns. An operation of two
  different types takes 16 and 4.
- **Three operands** (`fma`): every triple of the first six corner values,
  then 96 seeded triples of class values and 32 random ones. The narrower
  of two floating-point arguments gives up two of its six for the five
  values of `beside-wider`.

A random pattern is drawn by a generator written in the suite (SplitMix64),
seeded with the seed and the operation's name, so a seed gives the same
rows on every host and an operation's rows do not depend on which other
operations there are. One draw in three takes every bit at random; the
others take what that rarely gives: a small integer or the negation of
one, a float with an exponent near that of one, a shift count below twice
the width. The seed is printed first in the log, and another seed
(`OAK_REGRESSIONS_VALUES_SEED`) explores other rows.

The inputs the ledger names are rows of every run, whatever the seed.

One input is left out because the specification does not settle it:
`min_num` and `max_num` of a signaling NaN beside a number yield the number
or some NaN (section 11.3.5). A row whose result reads the NaN of a
widened argument is a row, compared as "Two results the specification
allows" says.

That is 97,338 rows with the recorded seed.

### The literals

The operands above are bit patterns, which is right for comparing
operations and says nothing about how a lane **reads a literal**. So each
literal of the list `valueLiterals` is an operation of its own, without
operands: `f32(8.46465253829956)`, observed through its bits like any
other result, on every lane. A literal is converted to its type by one
correct rounding of its exact value (section 11.3.2). The last two
classes are an intrinsic called on literals alone, which the checker types
at `f64` whatever `f32` would make of the literal. These are the family
`float-literals`, 75 operations of one row each; they are the suite's
list, not the checker's, and the checker is asked to read each one.

| Class | Holds |
| --- | --- |
| `literal-double-rounding` | Decimals that are not ties of binary32 and whose rounding to binary64 is one: read through binary64, they round twice and to the other neighbor. |
| `literal-beside-ties` | The tie above one at each precision (1 + 2^-24 and 1 + 2^-53), written out in full, and the decimals one digit below it and one digit above it. |
| `literal-bounds-f32` | The shortest decimal of the largest and the smallest normal value and of the largest and the smallest subnormal value of binary32. |
| `literal-bounds-f64` | The same four of binary64; read at f32 the three small ones underflow to zero. |
| `literal-largest-f64` | The shortest decimal of the largest value of binary64, which binary32 does not hold. |
| `literal-long` | Decimals with more digits than either width holds: fifty digits of pi, and the exact value of the binary64 nearest to a tenth. |
| `literal-underflow` | Decimals below the smallest subnormal value: one that underflows to zero at both widths, and at each width one just below and one just above half the smallest subnormal value. |
| `literal-negative-zero` | Zero and its negation, which a constructor reads as one literal. |
| `literal-hexadecimal` | Hexadecimal literals: values both widths hold, the tie above one of binary32, and that tie with one more bit set beyond what binary64 holds, which rounds up once and down when it is rounded twice. |
| `literal-arguments-bool` | A classification called on a literal alone, which is a call at f64 (section 11.3.5): of values that are subnormal or infinite at f32 and normal at f64, and of the two zeros in the total order. |
| `literal-arguments-f64` | An intrinsic called on literals alone, whose result is an f64: a square root, an absolute value, a minimum, a rounding and a fused multiply-add of decimals that are not exact. |

A literal that overflows its type is refused by the checker (`OAK-T1501`),
on every lane alike, and is not a row.

## The lanes

| Lane | What runs | Its outcome for a row |
| --- | --- | --- |
| `build` | `oak build` at its defaults of the part's program, then the program. | What the program prints for the row, or a trap. |
| `build-opt0`, `build-opt2` | The same program with `--opt 0` and with `--opt 2`. | The same. |
| `native` | `oak build --native` of the same rows, on an AArch64 host. | The same, for the operations whose body the native backend lowers; it has nothing to say about a body it leaves to C. |
| `wasip1` | `oak build --target wasip1/wasm32` of the program, then the module under Node (`wasi.mjs`). | The same; a trap is the module's `unreachable`. |
| `constant` | `oak build` of a program in which each row is the constant initializer of a global, `g: T = op(literals)`, then the program. | What the global holds; a trap when the compiler says that the initializer does not fold. Nothing to say about an operation that is not a constant initializer. |
| `repl` | `oak repl` with one expression for each word of each row on its standard input. | The number it answers, or a trap when the interpreter stops with an error. |
| `prove` | `oak prove` at its defaults on theorems that state the row. | See below. |
| `prove-go`, `prove-self` | The same theorems with `--solver go`, and with `--solver self --cross none`. | The same. |

**What is compared.** Every lane is asked for the result as one or two
64-bit words: its bits; for a `u128` its two halves; for a checked result
the value and whether it is `Err`. The operands are built from their bit
patterns the same way in every lane (`i8_bits_u8(u8(0x80))`,
`f32_bits_u32(u32(0x7fa00000))`), which is a copy of the pattern
(section 11.3.3), so a signed minimum, an infinity and a signaling NaN
with a payload are operands like any other. No literal reaches past 64
bits, so a `u128` operand above that is `(u128(hi) << u128(64)) |
u128(lo)`.

**A NaN.** Which NaN an operation yields is unspecified (section 11.3.3),
so the NaN result of an operation is the outcome `NaN` and two lanes agree
when both give one. A copy keeps the whole pattern, and its result is
compared bit for bit: the `bits` conversions, the constructor at a value's
own width, unary minus, `abs` and `copysign`. So are the 8-bit storage
formats, whose conversions yield a NaN the specification defines
(section 11.3.1).

**Two results the specification allows.** Which NaN an operation yields,
its sign, its quiet bit and its payload, is the implementation's
(`docs/spec/20-types.md` section 11.3.3), so where two lanes that compute
give two results that differ only in that NaN, neither disagrees with the
other. A prover that settles either does: a theorem is a claim about every
conforming lane, and one that holds for one NaN the rule allows and fails
for another is `open` (`125-verification.md`, "The NaN of an operation is
some NaN, in every rung").

The rule is about the NaN of an operation and about nothing else. It
applies in three places; every other row, and every other result on these
rows, is compared bit for bit.

| Where | What the lanes that compute are held to |
| --- | --- |
| The NaN result of an operation: the arithmetic, `sqrt`, `fma`, the roundings, `min` and `max`, `min_num` and `max_num`, a conversion between formats. | Each gives a NaN: the outcome `NaN`. |
| `copysign(x, y)` with `x` narrower than `y`. The argument widens, which is a conversion between formats, and `copysign` then sets its sign. | Each gives a NaN with the sign of `y`: the outcome `+NaN` or `-NaN`. |
| A result that reads the NaN a widened argument yields: `total_order` with a narrower argument that is a NaN, which orders that NaN ("at one of the two ends, which end and where within it unspecified"), and `copysign(x, y)` with `y` narrower than `x` and a NaN, which takes that NaN's sign. | Each gives a result the specification allows, false or true for `total_order` and `x` with either sign for `copysign`: the outcome `unspecified`. |

With the recorded seed the second place is 22 rows and the third 63, all
of them in the family `float-intrinsics-mixed`.

**A trap is a value.** A lane that traps on a row where another gives a
number disagrees with it.

**The compiled lanes** take their operands at run time. Each operation is a
function; its inputs are a table of the program, read at an index the
program computes from a row number it is given on its command line, so no
compiler can evaluate a row before the program runs. The program prints a
line for each row through the host's write, which is not buffered. When it
stops in Oak's trap (`SIGTRAP`, or `SIGILL` on x86), the row after the last
line is the one that trapped, and the program is run again from the row
after that.

The C lanes are given the program as a user would write it, and the
compiler puts each operation's body where it is called
(`docs/spec/90-backend.md` section 9). The native lane is given the same
rows with each operation kept a function, so that the native backend
lowers the operation by itself and checks the lowered body against the Oak
body. A body the check refuses is left out of the program, and the
operation is recorded as refused.

**The census reads the native lane's programs.** `ValuePrograms`
(`../values_native.go`) makes the program of each part in the form the
native lane is given, each operation kept a function, and with no operation
left out, from `operations.tsv`, the rows of the recorded seed and the
inputs of the ledger; `TestValuePrograms` (no compiler executable) holds it
to the parts `TestValues` makes. The census of instruction forms lowers
those programs and lists the forms the builtin operations emit that its
other lists do not hold (`asm/census/README.md`, "The builtin operations").
It holds what it lowers to the native lane's entries of `coverage.tsv`: an
operation without an entry whose body the lane does not lower, and one
recorded as `left-to-c` whose body it lowers, fail its `TestValues`. So
when the native backend learns an operation, or leaves one, the change is
recorded here first ("When a line changes") and the census's lists follow.

**The `wasip1` lane** is the same C compiled by another C compiler for a
32-bit target. It needs Zig, which compiles against wasi-libc, and a Node
that starts, which is the engine `tools/lanes` runs Wasm with; without
them the lane does not run, and says so (with
`OAK_REQUIRE_REGRESSION_LANES=1` that is a failure). `wasi.mjs` is the
minimal host of `tools/lanes/run.mjs` with the program's argument and its
standard output added, and it runs the module again after a trap in one
process.

**The constant lane** is the compiler computing: it evaluates every
initializer of a global with the interpreter and writes the result into
the C as a literal, but one the program wrote as a literal, or as a
constructor of a fixed-width integer type over a literal, which is written
as it stands (`docs/spec/90-backend.md` section 8a). It refuses a program
for the initializers it cannot evaluate, each at its line. So a row on
which the `build` lane trapped is given to the compiler by itself, and
when the program of the other rows does not build, the rows at fault are
taken out: by the lines the compiler names, and otherwise by asking for
the C of each operation's rows and then of each row.

**A program the C compiler refuses.** The emitted C of a program Oak
accepts compiles (road map gate G12). When a part's program does not, the
operations at fault are found by halving and left out, the others run,
and `coverage.tsv` records the operation as `refused-by-cc` on the lanes
of that C compiler.

**The provers** are given, for each row, the outcome the lanes that compute
gave it, as a theorem and as its negation:

```oak
t0: theorem () { u64(u32_bits_f32((f32_round_u64(u64(0x8000008000000001))))) == u64(0x5f000001) }
n1: theorem () { !(u64(u32_bits_f32((f32_round_u64(u64(0x8000008000000001))))) == u64(0x5f000001)) }
```

Where those lanes gave two outcomes, each is stated and denied. A row that
trapped everywhere states zero. A prover's outcome for the row is read from
what it does with the pairs (`proverOutcome`):

| It | Its outcome |
| --- | --- |
| settles one statement, and not that statement's negation | that value |
| settles a statement and its negation, or two statements, or refutes a statement and its negation without saying that the body traps | `inconsistent` |
| settles every negation and no statement | `another-value`: it computes a value no other lane gave |
| settles nothing and says that the body traps | `trap` |
| otherwise | nothing: it left the row open |

A theorem whose body traps is never settled (road map decision Q2), so on
a row that traps everywhere a prover that settles the statement or its
negation has given a value, and disagrees.

Where the lanes that compute gave two results the specification allows
("Two results the specification allows": two patterns of one NaN, false
and true where the result is `unspecified`), each of the two is stated and
denied as well. A prover is to settle that the result is a NaN and to
leave open which: one that settles a pattern has that pattern as its
outcome, whatever else it settled, one that settles the negation of a
pattern has `another-value`, and either disagrees with the lanes that
compute. On an `unspecified` row where those lanes all gave one result,
that result is stated, and a prover that settles it stands with them: no
lane says otherwise there.

So a row shows a prover that says more than the specification only where
two lanes that compute differ. Where they give one result, the claim can
be written down: `open-claims.txt` lists closed claims that the
specification leaves open, and every mode of `oak prove` is held to
leaving each of them, and its negation, open.

The theorem files are small. When the suite was written, `oak prove` in
its default mode took time that grew with the square of the theorems of a
file (2,000 closed theorems took a hundred times what 200 took), and
`--solver self` reported the first 4,096 theorems of a file and said
nothing about the rest (repaired by #1232). So a file of the default mode
holds 50 rows and one of the other modes 400. A mode that refuses a whole
file for one theorem's syntax ("the file is outside the Oak parser's
subset") is given the rows in halves, and has nothing to say about a row
it refuses alone.

## The recorded files

| File | Holds | Written by |
| --- | --- | --- |
| `operations.tsv` | The operations the type checker accepts: family, operation, result type. | `OAK_REGRESSIONS_VALUES=update go test ./regressions -run TestValueOperations` |
| `ledger.tsv` | The rows on which the lanes disagree, with what each lane gave and what the specification says is right. | `OAK_REGRESSIONS_VALUES=update go test ./regressions -run TestValues`; the judgments also by `-run TestValuesFiles` |
| `coverage.tsv` | For a lane and an operation, how many of the operation's rows the lane has nothing to say about, and why. | The same run of `TestValues`. |
| `findings.txt` | What the specification says about the lines of the ledger. | **By hand.** |
| `open-claims.txt` | Closed claims that the specification leaves open, which every mode of `oak prove` is to leave open. | **By hand.** A line that is not a comment is a claim. |

A line of the ledger has seven fields separated by tabs. One of them, as
it stood when the suite landed:

```
is_normal(0x1p-130)	-	build,build-opt0,build-opt2,wasip1,repl,prove-go=true prove-self=another-value	true	docs/spec/20-types.md section 11.3.5	the Oak prover's lowering (the owner of the prover)	oak-prover-reads-literal-argument-at-f32
```

| Field | Value |
| --- | --- |
| operation | The operation with its operand types, as `operations.tsv` names it. |
| input | The bit pattern of each operand in hexadecimal, separated by commas (`0x0000000000000000,0x3f800000`). A signed operand is read in two's complement and a float in its format. `-` for a literal, which has no operand. |
| lanes | What each lane gave: the lanes that gave the same outcome together. An outcome is a value in the result's type (`0x5f000001`, `true`, `Ok(0x2c)`, `Err`), `NaN`, `+NaN` or `-NaN` for a NaN whose sign `copysign` set, `unspecified` for a result the specification leaves to the lane, `trap`, `another-value`, `inconsistent`, or `refused-by-cc` for a constant initializer the C compiler refused. A lane with nothing to say is not named. |
| right | The outcome the specification gives, or `undecided` and what will decide it (`undecided: Q55`, a decision of the road map). |
| where | The section that says so, or the sections that leave it open. |
| owner | Who the line goes to. |
| finding | The block of `findings.txt` the three come from. |

A block of `findings.txt`:

```
finding: oak-prover-reads-literal-argument-at-f32
operation: is_normal(0x1p-130)
operation: is_finite(0x1p1000)
wrong: prove-self
right: build
where: docs/spec/20-types.md section 11.3.5
owner: the Oak prover's lowering (the owner of the prover)
The account of the finding, in sentences.
```

`right` names a lane whose outcome is the right one on every line of the
finding, or is `trap`, or is `undecided` where the specification does not
say which lane is right, with what will decide it. No lane is wrong on an
undecided line: it records what each does until the decision is made. A line belongs to the first finding that names its
operation and whose `wrong` lanes hold every lane that differs from the
right outcome; without `wrong`, to the first that names its operation.

A block can also hold `theorem:` lines, each a closed claim:

```
theorem: total_order(f32_bits_u32(u32(0x7fc00000)), f64_bits_u64(u64(0x3ff0000000000000)))
```

A theorem shows the finding where no line of the ledger does. The
specification leaves the claim open, every lane that computes gives one
result for it today, so no row disagrees, and the provers among `wrong`
settle it all the same. `TestValues` states and denies each theorem in
every mode of `oak prove` (the subtest `claims`), and fails, with
`update` too, when a prover the finding calls wrong leaves one open or
another prover gives one a verdict. When the finding is repaired its
theorems go to `open-claims.txt`, where the same subtest holds every
prover to leaving them open: they guard the repair where no row does.

`TestValuesFiles` (no compiler executable) holds every line to its finding
and fails for a line no finding claims and for a finding that claims no
line and has no theorem.

An entry of `coverage.tsv` is a lane, an operation and a reason with a
count: `left-to-c 113/113` (the native backend left the body to C),
`refused` (its check of the lowered body failed), `refused-by-cc` (the C
compiler refused what was emitted for the operation), `not-constant` (the
compiler does not take the operation in a constant initializer), `open
12/344` (a prover left that many of the operation's rows open). An
operation every row of which has an outcome on a lane has no entry there.
The counts are those of the recorded seed, and a run with another seed
does not compare them.

## When the lanes disagree

`TestValues` fails for a row on which two lanes give different outcomes
and that the ledger does not hold. It shows the row, what each lane gave,
and what a lane said about it.

1. **It is a finding.** Report it: the interpreter and the provers to the
   owner of the prover, emitted code to the owner of the backend. Do not
   change a lane in the change that finds it, and never change the suite
   to make a row agree.
2. **Say what is right.** Work out from the specification which outcome is
   the right one, and add a block to `findings.txt` with the section. If
   the specification does not say, the finding is `undecided`, and the pull
   request lists it under "Decisions for the maintainer".
3. **Record the rows:**

   ```sh
   OAK_REGRESSIONS_VALUES=update go test ./regressions -run '^TestValues$/^float-conversions$' -count=1
   ```

   With a `-run` pattern the lines of the operations that ran are replaced
   and the others are kept.

The ledger only shrinks, except for new findings. A line is never added to
quiet a lane that used to agree: that row found a regression.

## When a line changes

`TestValues` also fails for a line whose row no longer disagrees, for a
line whose lanes give other outcomes than it records, and for an operation
a lane does not run or decide as `coverage.tsv` says.

- **A repair.** The change that makes the lanes agree runs the suite with
  `update`, the lines leave the ledger in that change, and when a finding
  has no line left its block leaves `findings.txt`. A theorem of the block
  goes to `open-claims.txt` when `TestValues` says that no prover settles
  it any more, and a block that keeps one stays. From then on the rows
  guard the repair, and the claims do: the rows are the classes' rows, and
  they must agree.
- **Another change of a line or of the coverage.** A lane that gives a
  different wrong value, a body the native backend now lowers or no longer
  lowers, a theorem a prover now leaves open: record it with `update` and
  say in the pull request, operation by operation, why it changed. If the
  change is not about that operation, it has a defect.

The files are never edited by hand, `findings.txt` and `open-claims.txt`
apart.

## Another host

The files were recorded on darwin/arm64, the only host the suite has run
on. On another host a line can differ with no change of the compiler:

- The `native` lane runs on an AArch64 host, and the `wasip1` lane where
  Zig and Node are. Where a lane is not run, a line recorded here still
  names it, and the test says that the line changed.
- The instruction functions of `arm64` have a portable realization on
  other targets, which this host does not run.
- A trap is `SIGTRAP` on AArch64 and `SIGILL` on x86; both are a trap.

So `update` on another host refuses to replace some of the lines: record
every operation there and compare a change against that, without
committing it, as `../differential/README.md` describes for its file.

## What it does not do

- **It finds disagreements and does not say which lane is right.** That is
  `findings.txt`, by hand. A defect that every lane shares is not found.
- **One operation at a time, and no composition.** The suite does not
  put operations together, and two classes of defect found while it was
  written need that: a conditional typed by its context (`v: u16 = -(b ?
  a | a)` over `u8` values) and a saturating or trapping arithmetic call
  inside a larger body. Both came from a generator of typed expressions
  run against the native validator. An expression of several operations
  is also the differential fuzz's (`compiler/differential_float_test.go`,
  `compiler/differential_integer_test.go`), which compares the
  interpreter with the C lane.
- **A prover that says more than the specification** is found by a row
  only where two lanes that compute give two results for it. A prover that
  settles which NaN an operation yields where every lane computes the same
  one is seen only through a claim of `open-claims.txt` or a theorem of
  `findings.txt`, which someone wrote.
- **Closed theorems.** A prover is asked about an operation at given
  operands, which its exhaustive rung settles by evaluating. A theorem
  with a parameter, which the bit-level rung decides, is not asked, so
  the lowering from Oak to terms (road map row B4) is compared only where
  a closed theorem reaches it.
- **The native validator's model is not a lane.** The native lane compares
  what the lowered code computes. What the validator's model of the Oak
  body says is seen only through the build: a body it refuses is recorded
  as `refused` in `coverage.tsv`, and a wrong lowering it calls proven
  shows as a wrong value, as the operators of an `f32` and an `f64` did.
  A model that is wrong where the lowering is right, and proves it by
  another error, is not seen; that is the rest of row N-03.
- **Lanes that are left.** `--verified` and `--link oak`: every body must
  be lowered and proven, the one that prints included, and a `main` that
  compared two operations against a table took a minute to be refused as
  witnessed. Oak's own WebAssembly emitter (`core/wasm32`), which takes the
  integer operations and refuses a float. The `sat` and `wasm` modes of
  `oak prove`.
- **Types that are left**, listed under "The operations".
