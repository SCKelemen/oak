# Oak performance, measured again at `98c4b0fb3` (2026-11-30 / 12-01)

Second measurement by the `performance` reviewer of the v1 review. First measurement: snapshot
`6152059b`, 2026-11-28 (`R/reports/performance.md`). Compiler now:
`scratchpad/bin/oak-perf2`, built from `specification` @ `98c4b0fb3`; tree `scratchpad/perf2/snapshot`.
Same probes, same generator, same machine (Apple M4 Max, 16 cores).

**How to read the numbers.**

- Everything is **instructions retired** by the measured process (M = 10^6, G = 10^9) and **peak
  resident memory**, from `/usr/bin/time -l` under `nice -n 10`, one command at a time, each with a
  time limit and a 4 GB watchdog (`scratchpad/perf2/bin/m2`). No wall time and no CPU seconds appear:
  the machine ran at load 20 to 290 with 13 to 19 GB of swap in use.
- `time -l` counts the process itself, not its children, so an `oak` row is the front end alone. The
  C compiler is counted separately by running clang in-process on the emitted C
  (`clang -fintegrated-cc1 -isysroot <SDK> -c`), which the first measurement could not do (it had CPU
  seconds only); the old emitted C is still on disk, so both sides of that comparison were run tonight.
- Load inflates the counts a little. The same five probes measured at load 250 and again at load 25
  differed by 4 to 10 percent (more for programs under 0.3 G). "Now" is the calmer run. The 2026-11-28
  numbers were taken at load 97 to 252, so a few points of every ratio below may be load, not code.
  No conclusion here rests on a difference that small.
- The standard library grew between the two measurements (the C emitted for an empty `import(std)`
  program went from 16,617 to 21,780 lines), so "same probe" means more library now than then.
- Raw lines: `scratchpad/perf2/raw.log`. Probe copies: `scratchpad/perf2/work/`.

## 1. Summary

**The front end is two to twelve times cheaper than on 2026-11-28, generated code is exactly where it
was, and native validation of library code is worse.** Three costs found tonight (two of them new
since the review) account for most of what the front end still spends; three small changes that
remove them were measured and are listed first in section 9.

### Faster

| What | 2026-11-28 | Now | |
| --- | ---: | ---: | --- |
| Start-up of any command (`oak version`) | 1,827 M | 110 M | 16.5× less |
| Rebuild of an unchanged program (the four importing probes) | 5.2 to 28.6 G | 118 M each | 44× to 242× less |
| Cold front end, hello world | 5.13 G | 2.79 G | 0.54 |
| Cold front end, one call into `strings` / `json` | 12.7 / 16.5 G | 6.6 / 8.3 G | 0.52 / 0.50 |
| Cold front end, empty program with `import(std)` | 28.6 G | 16.8 G | 0.59, with a third more library |
| Check of 8,000 functions (three shapes) | 134 to 254 G | 19.4 to 20.6 G | 7× to 12× less; linear now |
| Emit of 8,000 functions | 150 to 242 G | 30 to 33 G | 4.5× to 8× less; linear now |
| C compiler on the emitted C (probes) | 0.36 to 7.9 G | 0.20 to 1.7 G | 0.22 to 0.57 |
| Binary of an empty `import(std)` program | 397,840 bytes | 16,848 bytes | unused code is gone |
| `oak test`, three tests | 3.13 G | 0.79 G | 0.25 |
| Native build of a call chain of 60 (against `712782a3`, the same day) | 527.7 G, 1,562 MB | 23.8 G, 97 MB | 22× less; 50 → 60 grows 1.23×, was 7.9× |
| Byte-scan probe at the default level | 17.1 G | 8.7 G | `bytes.equal` is vectorized; `bytes.find` is not |

### Slower or worse

| What | 2026-11-28 | Now | |
| --- | ---: | ---: | --- |
| Fresh native build of a 20-line program that calls the library | 186 G, 1.6 GB, 11× its C build | 327 G, 3.6 GB, 40× its C build | 1.75× the instructions, 2.2× the memory |
| Fresh native build of `examples/stdlib_strings.oak` | 1,003 G, 2.75 GB, finished | stopped at 1,620 G and 4.28 GB resident | does not finish under the 4 GB limit |
| Peak memory of emitting the flat library | 244 MB | 277 MB | the only front-end memory number that rose |
| Check of 8,000 functions **with** 8,000 package-level constants | not measured | 112 G (221 G to emit) | quadratic: 9.85× per 4×. This shape was not in the first report; it is the shape of real code |
| A program with 8,000 generic instantiations | not measured | refused | a cap of 2,048 per program |

### Did not move

- **The default optimization level** is still 1: 3.9 times the instructions of `--opt 2` on the
  repository's `sum` kernel, 5.5 times on the byte scan. `oak test` still has no `--opt`.
- **Generated code**: at `--opt 2` equal to C within 0.2 percent on four of five programs, as before;
  native 1.0× to 1.9× C on four and 7.3× on the byte scan, as before.
- **An edit costs the whole front end.** The new cache is all or nothing: a comment appended to an
  `import(std)` program costs 16.9 G again.
- **The REPL's 200 KB line**: 385 G instructions, quadratic; the function is
  `typechecker.IsLiteralOnlyExpression` (92 percent of samples).
- No performance gate in CI; `BENCHMARKS.md` untouched; `Bool` is four bytes; `bytes.find` is scalar.

### Where a build's instructions and bytes go now (section 4)

- **Real package** (`./prove/solver`, 52.8 G to emit, 2.8 GiB allocated): one loop in the type
  checker's capture analysis is 25 percent of CPU samples and 60 percent of bytes
  (`typechecker/generalization.go:380`), and the build type-checks twice. The C compiler then costs
  as much again (51.5 G at `-O1`).
- **Hello world** (2.8 G): four fifths is parsing every standard-library package to build an index
  that only an error message reads (`compiler/stdlib.go:374`).
- **A megabyte of source in one file**: two thirds of all bytes are token arrays, allocated about
  five times over and built twice (`layout/layout.go:47`, `internal/pkgargs/pkgargs.go:216`).
- **Tokens** are 37 to 67 percent of the bytes a check allocates and 32 to 42 percent of what it
  keeps. A 72-byte token would save an estimated 9 to 16 percent of the former; three other layout
  facts are worth more (section 5).

### The five changes, in order (section 9)

1. **Capture facts without copying the bound-name set** (S): solver build 52.8 → 32.6 G measured;
   removes the new quadratic.
2. **No standard-library export index on every compile** (S): hello world 2,786 → 476 M measured.
3. **`--opt 2` by default, and `oak test --opt`** (S, decision Q14): generated code 3.9× to 5.5×
   fewer instructions on loops the C compiler vectorizes; free for unused library code, +21 percent
   on a real package's cold build.
4. **Type-check once per build** (M): a build is 2.2 times a check today.
5. **Do not re-check library code a program did not change** (M to L): what remains of a small
   program's build after 1 and 2.

Of the road map's section F: F2 and F3 are done; F1 is done for programs without package-level
bindings and not otherwise; F5 is done for call chains and has regressed for library code; F4, F7
and F8 are open; F9 (the token) is not worth doing first.

The five tables of the first report's Appendix A follow (A1 to A5), then the brief's items 2 to 7.

## A1. Compiler latency

Median instructions of the `oak` process, three to seven runs. "cold" is `OAKCACHE=off oak build`,
"emit" is `oak build --emit-c`, "check" is `oak vet`. Commands are spelled as on 2026-11-28.

| Program | Command | 2026-11-28 | Now | Now / then | Peak RSS then → now |
| --- | --- | ---: | ---: | ---: | --- |
| any | `oak version` (start-up) | 1,827 M | 110 M | 0.060 | 32.5 → 27.6 MB |
| `main` only | cold | 1,838 M | 127 M | 0.069 | 42 → 42 MB |
| | check | 1,836 M | 112 M | 0.061 | 34 → 29 MB |
| | emit | 1,824 M | 114 M | 0.062 | 35 → 31 MB |
| hello, `import("host")` | cold | 5,232 M | 2,800 M | 0.54 | 123 → 87 MB |
| | check | 5,036 M | 2,683 M | 0.53 | 128 → 82 MB |
| | emit | 5,126 M | 2,786 M | 0.54 | 125 → 81 MB |
| `import("strings")`, one call | cold | 14,076 M | 6,534 M | 0.46 | 139 → 105 MB |
| | check | 10,661 M | 4,771 M | 0.45 | 142 → 105 MB |
| | emit | 12,667 M | 6,584 M | 0.52 | 141 → 106 MB |
| `import("json")`, one call | cold | 18,202 M | 8,381 M | 0.46 | 158 → 139 MB |
| | check | 12,197 M | 5,329 M | 0.44 | 135 → 108 MB |
| | emit | 16,522 M | 8,331 M | 0.50 | 135 → 137 MB |
| `import(std)`, empty `main` | cold | 28,776 M | 17,052 M | 0.59 | 247 → 297 MB |
| | check | 18,760 M | 9,376 M | 0.50 | 224 → 154 MB |
| | emit | 28,604 M | 16,818 M | 0.59 | 244 → 277 MB |

The C compiler on the emitted C (`clang -O1`, compile only, in-process; both columns run tonight):

| Program | C emitted then (lines, bytes) | C emitted now | clang on the old C | clang on the new C | Ratio |
| --- | --- | --- | ---: | ---: | ---: |
| `main` only | 489, 21 KB | 499, 22 KB | 153 M | 166 M | 1.09 |
| hello | 1,573, 68 KB | 1,650, 65 KB | 357 M | 204 M | 0.57 |
| `strings` | 5,729, 400 KB | 8,218, 493 KB | 3,118 M | 1,138 M | 0.37 |
| `json` | 7,762, 514 KB | 10,240, 600 KB | 4,000 M | 1,141 M | 0.29 |
| `import(std)` | 16,617, 1.12 MB | 21,780, 1.34 MB | 7,880 M | 1,700 M | 0.22 |

The new C is longer and compiles in a fraction of the instructions because every function a program
build does not export is now `static` (`OAK_PRIVATE`), so clang parses the unused ones and drops them
before optimizing. For the empty `import(std)` program the count is the same at `-O0`, `-O1` and `-O2`
(1,706 / 1,700 / 1,699 M): nothing is left to optimize. On the old C `-O2` cost 9,794 M.

What changed, in one line each:

- **Start-up fell 16.5×** (1,827 → 110 M). `73e74e6f1` made the flattening of the standard library
  lazy; `GODEBUG=inittrace=1` now shows the `stdlib` initializer at 0.16 ms where it was 164 ms.
- **The front end is about half of what it was** for every importing program, although the library
  grew by a third. The 1.7 G of start-up accounts for part of it (it was inside every number); the
  rest is the generalization early return (#858) and the cached syntax walks of `73e74e6f1`.
- **Peak memory rose for the one program that emits the whole flat library** (244 → 277 MB on emit,
  247 → 297 MB cold) while its check fell (224 → 154 MB). Emission holds more than it did.
- For these small programs the front end is nine tenths of a cold build: 16.8 G of front end against
  1.7 G of clang for `import(std)`; 6.6 G against 1.1 G for `strings`. For a real package the two are
  equal (section 4: 52.8 G and 51.5 G for the solver).

## A2. Scaling

The generated programs of 2026-11-28 (`scratchpad/agents/performance/scale/`), unchanged. "check" is
`oak vet`, "emit" is `oak build --emit-c`; "after the check" is emit minus check. Medians of two or
three runs. Growth is net of start-up (1.82 G then, 0.11 G now).

| Shape | Functions | Check then | Check now | Now / then | Growth per 4× then → now | After the check, then | now | Growth per 4× then → now | Check peak RSS then → now |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: | --- | --- |
| chain | 500 | 5.33 G | 1.43 G | 0.27 | | 0.74 G | 0.79 G | | 96 → 68 MB |
| | 2,000 | 19.57 G | 5.26 G | 0.27 | 5.06× → 3.91× | 3.10 G | 3.21 G | 4.2× → 4.04× | 242 → 144 MB |
| | 8,000 | 137.5 G | 20.58 G | 0.15 | 7.65× → 3.97× | 12.1 G | 12.37 G | 3.9× → 3.86× | 958 → 480 MB |
| flat | 500 | 5.22 G | 1.38 G | 0.27 | | 1.73 G | 0.68 G | | 80 → 69 MB |
| | 2,000 | 19.03 G | 5.11 G | 0.27 | 5.06× → 3.92× | 11.07 G | 2.50 G | 6.4× → 3.67× | 244 → 134 MB |
| | 8,000 | 134.1 G | 19.40 G | 0.14 | 7.69× → 3.85× | 107.8 G | 10.87 G | 9.7× → 4.36× | 761 → 428 MB |
| span | 500 | 5.85 G | 1.47 G | 0.25 | | 2.24 G | 0.66 G | | 89 → 69 MB |
| | 2,000 | 27.02 G | 5.33 G | 0.20 | 6.25× → 3.83× | 18.48 G | 2.54 G | 8.3× → 3.86× | 210 → 131 MB |
| | 8,000 | 253.5 G | 20.58 G | 0.081 | 9.99× → 3.92× | not run | 10.60 G | → 4.17× | 894 → 431 MB |

Whole `--emit-c` runs at 8,000 functions now: chain 32.9 G and 793 MB, flat 30.3 G and 602 MB, span
31.2 G and 702 MB (then: 149.6 G / 923 MB, 241.9 G / 806 MB, not run).

**Check and emission are linear now** on all three shapes, up to 8,000 functions (72,000 lines): every
step is between 3.67× and 4.36× per 4×, inside the 4.4× the first report proposed as the test. A
check costs about 2.6 M instructions a function where the linear term alone was 6.2 M, and the
quadratic term (1,300 to 3,100 instructions per pair of functions) is gone. The change is #858 (a
type without variables returns before the environment is walked, `typechecker/hm.go`); the emission
side is `73e74e6f1` (cached syntax walks) and #924.

Two further shapes, written tonight because the landed log says "types with variables and forward
call chains are still quadratic" (`scratchpad/perf2/bin/gen2.py`):

| Shape | Functions | Check | Growth per 4× | After the check | Growth per 4× |
| --- | ---: | ---: | --- | ---: | --- |
| fwd (each function calls the one declared after it) | 500 | 1.44 G | | 1.14 G | |
| | 2,000 | 5.28 G | 3.89× | 4.63 G | 4.05× |
| | 8,000 | 20.63 G | 3.97× | 18.63 G | 4.02× |
| generic (`gx[T]` with two locals of type `T`, each instantiated once) | 500 | 0.89 G | | 0.16 G | |
| | 2,000 | 3.10 G | 3.82× | 0.64 G | 3.98× |
| | 8,000 | refused | | | |

- Forward call chains are linear too; emitting them costs 45 percent more than backward ones (18.6 G
  against 12.4 G after the check at 8,000). The landed log's caveat is out of date for this shape.
- The generic shape is linear to 2,000 instantiations. **At 8,000 the program is refused**: "generic
  instantiation limit (2048) exceeded" (`typechecker/recursive_types.go:14`,
  `maxFunctionInstantiations = 2048`, from `0fb7e7e33`), two error lines per instantiation, 9.1 G
  instructions to say so. It is a cap on the whole program, not on depth (depth has its own, 32). I
  did not find it in `docs/spec/20-types.md` or `25-type-inference.md`. A 100,000-line program that
  uses generic helpers at many types will meet it.
- I did not construct a binding whose type still holds a variable when it is generalized, so the
  path `freeTypeVarBinders` still walks in full was not exercised.

The C compiler on the generated C (`clang -O1`, compile only, in-process, run tonight on both):

| Program | clang on the 2026-11-28 C | clang on tonight's C | Ratio |
| --- | ---: | ---: | ---: |
| chain, 500 | 7,150 M | 1,637 M | 0.23 |
| chain, 2,000 | 28,048 M | 6,060 M | 0.22 |
| chain, 8,000 | (old file gone) | 24,502 M | |
| flat, 2,000 | 11,183 M | 855 M | 0.076 |
| flat, 8,000 | (old file gone) | 2,925 M | |
| span, 2,000 | 12,389 M | 878 M | 0.071 |

With functions `static`, the flat and span programs (two functions reachable from `main`) cost clang
almost nothing, and the chain (everything reachable) a fifth of what it did. Front end plus clang for
the 2,000-function chain: 50.7 G then, 14.5 G now.

**A shape that is still quadratic: package-level bindings.** The profile of the solver package
(section 4) pointed at a cost that grows with functions × package-level value bindings, which none of
the shapes above have. `consts` is the chain shape plus one package-level constant per function
(`K7: u64 = u64(…)`), read by that function:

| Shape | Functions and constants | Check | Growth per 4× | After the check | Growth per 4× | Whole `--emit-c` | Peak RSS (emit) |
| --- | ---: | ---: | --- | ---: | --- | ---: | ---: |
| consts | 500 | 1.90 G | | 1.28 G | | 3.18 G | 92 MB |
| | 2,000 | 11.47 G | 6.33× | 9.25 G | 7.25× | 20.72 G | 254 MB |
| | 8,000 | 112.0 G | 9.85× | 109.0 G | 11.8× | 221.0 G | 861 MB |

A two-term fit to the first two points (`2.89 M·N + 1,395·N²` for the check) predicted the third at
112 G before it was run. With 8,000 functions and 8,000 constants the front end needs 221 G
instructions, about what the flat shape needed on 2026-11-28. The cause is one loop,
`typechecker/generalization.go:380-390`: the walk that computes each function's capture facts copies
the whole set of bound names, package-level bindings included, into a new map **for every block of
every function** (`resolveTemplateBarriers` → `resolveCaptureSummaries` →
`functionCaptureFactsWithBound`, `walkBlock`). It is paid twice in a build, because the inliner's
admission check runs the type checker a second time on a clone of the tree
(`compiler/inline_validation.go:30-80`), which is why the cost after the check grows the same way.
So finding F1 is fixed for the shapes it was measured on and **has moved** to this one, which is the
shape of real code: the solver package has 673 functions and 848 package-level bindings.

## A3. Run time of generated code

The five programs of 2026-11-28, rebuilt by the new compiler. Instructions of the program itself,
median of three (spread under 0.2 percent). Exit codes agree with the C references in every row. The C
columns are the same binaries as on 2026-11-28, run again tonight.

| Benchmark | Default (`-O1`) then → now | `--opt 2` then → now | `--opt 3` now | `--native` then → now | C `-O2` | Default / `--opt 2` now | Native / C `-O2` now |
| --- | --- | --- | ---: | --- | ---: | ---: | ---: |
| Collatz steps to 3,000,000 | 3,032 → 3,032 M | 3,036 → 3,032 M | 3,032 M | 3,903 → 3,894 M | 3,032 M | 1.00 | 1.28 |
| `sum += (i*i) ^ (i>>3)` | 2,413 → 2,413 M | 1,912 → 1,911 M | 1,912 M | 3,613 → 3,612 M | 1,912 M | 1.26 | 1.89 |
| FNV-1a over a view | 2,379 → 2,372 M | 2,373 → 2,373 M | 2,374 M | 2,376 → 2,373 M | 2,372 M | 1.00 | 1.00 |
| `bytes.find` + `bytes.equal`, 64 KiB × 20,000 | 17,065 → **8,697 M** | 1,650 → **1,568 M** | 1,569 M | 19,683 → **11,976 M** | 1,651 M | 5.5 | 7.3 |
| `sum` over 8,192 `u64` | 2,470 → 2,470 M | 626 → 627 M | 627 M | 750 → 750 M | 628 M | 3.9 | 1.19 |

Other references for the byte-scan row, unchanged binaries: the same loops in C at `-O2` kept out of
line 17,059 M; libc `memchr` + `memcmp` 1,242 M.

- **Nothing moved except the byte scan**, and that moved because the library changed, not the
  compiler: `bytes.equal` now compares sixteen bytes a step through the portable vector vocabulary
  (`stdlib/bytes.oak:26-47`, `block_equal`, `prefix_len`), with a proven native verdict. `bytes.find`
  is the same one-byte loop as before (`stdlib/bytes.oak:60-67`) and is now nearly all of the row:
  8.5 G of the 8.7 G at the default level. `find_last`, new, is vectorized; `find` was not.
- At `--opt 2` the Oak program is now 5 percent *under* the plain C loops (1,568 against 1,651 M) and
  1.26× libc.
- **The default level is where it was**: 3.9× behind `--opt 2` on `sum`, 5.5× on the byte scan, 1.26×
  on the integer reduction. `oak help build` still says "default 1"; `oak test` still has no `--opt`.
- **The native lane's code is where it was**: 1.28× C on Collatz, 1.89× on the integer reduction,
  7.3× on the byte scan (it does not vectorize `find`), 1.19× on `sum`.

Cost of building these natively, cold (`OAKCACHE=off`, which now also turns the verdict cache off):

| Program | `oak build --native` then | now | Ratio |
| --- | ---: | ---: | ---: |
| Collatz | 2,686 M | 1,022 M | 0.38 |
| integer reduction | 2,189 M | 443 M | 0.20 |
| FNV-1a | 6,776 M | 5,070 M | 0.75 |
| byte scan | 15,043 M | 13,943 M | 0.93 |
| `sum` | not measured | 8,795 M | |

The drop is the 1.7 G of start-up; validation itself is about what it was for these bodies.

## A4. Binary size

`oak build` at the default level, darwin/arm64. Bytes of the executable, text symbols in parentheses.

| Program | 2026-11-28 | Now | Now / then |
| --- | ---: | ---: | ---: |
| `main` only | 16,888 (3) | 16,840 (2) | 1.00 |
| hello, `import("host")` | 52,456 (48) | 50,232 (3) | 0.96 |
| `import("unicode")`, one call | 135,408 (52) | 16,896 (2) | 0.12 |
| `import("strings")`, one call | 196,128 (225) | 33,536 (3) | 0.17 |
| `import("json")`, one call | 200,376 (288) | 16,888 (2) | 0.084 |
| `import(std)`, empty `main` | 397,840 (614) | 16,848 (2) | 0.042 |
| `import(std)` with a derived JSON decoder | 415,344 (629) | 51,616 (25) | 0.12 |

Unused code is gone: an empty program that imports the whole library is 8 bytes larger than one that
imports nothing. `cbuild.go:224-230` passes `-Wl,-dead_strip` on Darwin and
`-ffunction-sections -fdata-sections -Wl,--gc-sections` elsewhere, and the emitted C declares every
unexported function `static` (`73e74e6f1`). Every number matches what the first report obtained by
adding the linker flag by hand. I did not build for linux/arm64 or a freestanding target.

## A5. `oak test`

`examples/testing/arithmetic.oak` with its test file (one unit test, one property of 100 cases, one
fuzz target of 4), as on 2026-11-28. Instructions of the `oak` process.

| Command | 2026-11-28 | Now | Now / then | Peak RSS then → now |
| --- | ---: | ---: | ---: | --- |
| `oak test` | 3,127 M | 791 M | 0.25 | 47 → 59 MB |
| `oak test --run '^TestClamp$'` | 2,945 M | 611 M | 0.21 | 47 → 47 MB |
| `oak test --list` | 1,829 M | 113 M | 0.062 | 33 → 29 MB |

With `OAKCACHE=off` the first row is 799 M: the test command does not take the new fast path, and at
this size it does not need to. Net of start-up the work is 1.30 G then and 0.68 G now.

## 2. The findings of 2026-11-28, one by one

| Finding (2026-11-28) | State at `98c4b0fb3` | The number that says so | What moved it |
| --- | --- | --- | --- |
| **F1** Type checking is quadratic in top-level declarations | **Fixed for the shapes measured then; moved** to functions × package-level bindings | 8,000 functions: 137.5 → 20.6 G, growth 7.65× → 3.97× per 4×. With 8,000 constants added: 112.0 G, growth 9.85× (section A2) | #858 (early return in `freeTypeVarBinders`). The new quadratic is `functionCaptureFactsWithBound`, `typechecker/generalization.go:380` |
| **F2** Emission is superlinear for leaf-function programs | **Fixed** for those programs; the cost after the check grows with the square again when F1's new shape is present, because a build checks twice | flat, 8,000: 107.8 → 10.9 G after the check, growth 9.7× → 4.36×. consts, 8,000: 109 G after the check | `73e74e6f1` (cached syntax walks), #924 |
| **F3** Every command spends 1.8 G before `main` | **Fixed** | `oak version` 1,827 → 110 M; the `stdlib` initializer 164 ms → 0.16 ms | `73e74e6f1` (lazy flattening). Programs that write `import(std)` now pay the flattening inside the compile: 6.7% of its samples |
| **F4** A warm build re-runs the front end; importing the library costs up to 27 G a build | **Fixed for an unchanged input; halved otherwise; the structure is unchanged** | Unchanged rebuild 5.2 to 28.6 G → 118 M for every probe. Cold front end 0.50 to 0.59 of what it was. Any edit, a comment included, costs it all again: 16.9 G for `import(std)` (section 3) | `81674d9c`, `0ce65789` (manifest of hashed inputs in front of the front end); #858; `73e74e6f1` |
| **F5** Nothing unused is eliminated | **Fixed** (darwin measured) | Empty `import(std)` program 397,840 → 16,848 bytes, 614 → 2 text symbols | `73e74e6f1`: `-Wl,-dead_strip` / `--gc-sections` (`cbuild.go:224-230`), unexported functions `static` |
| **F6** The default level leaves 4× to 10× behind `--opt 2`; nothing published is measured at it | **Unchanged** | Default still `-O1`; `sum` 3.9× behind `--opt 2`; byte scan 5.5× (it was 10.3×: the library changed, not the default); `oak test` has no `--opt`; harness flags unchanged | Waits on Q14 |
| **F7** A native build of a 20-line program costs 11× to 35× the C path; the verdict cache lives in the temporary directory | **Moved in both directions** | Cache: under `OAKCACHE` (`OAKPROOFCACHE`, #849). Call chain of 60: 527.7 → 23.8 G (`211de423e`). Library probe: 186 → 327 G and 1.6 → 3.6 GB, 40× the C path; the trillion-instruction example no longer finishes under 4 GB; `--verified` never uses the cache (section 6) | #849; `211de423e`; cause of the growth not determined |
| **F8** `bytes.find` and `bytes.equal` are scalar loops | **Half fixed** | `bytes.equal` is vectorized and proven; `bytes.find` is the same loop. Byte-scan probe at the default level 17.1 → 8.7 G, of which `find` is 8.5 G; out of line it is still about 14× `memchr` | "Add allocation-free … SIMD" library commits (`find_last`, `block_equal`) |
| **F9** No benchmark gates anything | **Unchanged**, with one seed | `ci.yml` has no performance step; the three workflows are as they were. New: a counter (`generalizationWalks`) and `typechecker/generalization_linear_test.go`, the first deterministic scaling test in the tree | #858 |
| **F10** Published claims are stale | **Unchanged** | `BENCHMARKS.md` has no commit since the review: the JSON table still says "the latest" 1.13× / 1.40×, the native paragraph still says 3.2 to 3.4×, "What is not measured yet" still lists kernels the file measures | |
| **F11** Two thirds of the library's indexed accesses are checked and nothing says which | **Unchanged in kind** | Emitted C of `import(std)`: 772 checked against 509 unchecked accesses (60%; then 685 against 301, 69%; the library grew). `oak vet` has no report. New: `oak build --sanitize=elision` keeps every check the compiler removed, an audit of the elisions rather than a list of what remains | |
| **F12** Generated-code details | **One of four fixed** | External linkage: fixed (`static`). `Bool` is still `typedef enum` (4 bytes). An unproven access still traps without a location. No `restrict`, `cold` or `noreturn` is emitted | `73e74e6f1` |

Found tonight and not in the first report:

- **Functions × package-level bindings** (above, and section A2): the largest cost of a real package.
  The pass that hands the package's bindings to the capture analysis, `resolveTemplateBarriers`,
  entered on 2026-11-29 with #915 (`1eadceef6`), after the review's snapshot.
- **The export index** (sections 4 and 8): 2.3 G instructions and 327 MiB on every compile of a
  program that imports a library package. `loadStdlibExports` entered on 2026-11-29 with #893
  (`5f4dd4070`), also after the snapshot: without it hello world's front end would have gone from
  5.1 G to 0.48 G, not to 2.8 G.
- **A cap of 2,048 generic instantiations per program** (`typechecker/recursive_types.go:14`), with
  two error lines per instantiation past it.
- **A single-file build parses its file twice** (`internal/pkgargs/pkgargs.go:216`).
- **Peak memory of emission rose** for the flat-library program (244 → 277 MB) while everything else
  fell.

## 3. The new cache in front of the front end (`81674d9c`, `0ce65789`)

`OAKCACHE` on (a private, empty cache), `OAK_CC` pointed at a wrapper that logs each call so that
"did the C compiler run" is a count, not an inference. Instructions of the `oak` process.

| Program | First build (miss) | Unchanged rebuild | 2026-11-28 "cache hit" | Rebuild now / then | After appending a comment line | After changing one line of code |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `main` only | 250 M | 118 M | 1,833 M | 0.064 | 132 M, cc not run | 143 M, cc run |
| hello | 2,767 M | 119 M | 5,196 M | 0.023 | 2,754 M, cc not run | 2,906 M, cc run |
| `strings` | 6,562 M | 118 M | 14,031 M | 0.0084 | 6,466 M, cc not run | 6,657 M, cc run |
| `json` | 8,266 M | 118 M | 18,010 M | 0.0065 | 8,299 M, cc not run | 8,311 M, cc run |
| `import(std)` | 16,928 M | 118 M | 28,593 M | 0.0041 | 16,912 M, cc not run | 16,922 M, cc run |

- **An unchanged rebuild costs 118 M instructions whatever the program**, 8 M above start-up, at
  28.5 MB. Five rebuilds in a row started the C compiler zero times. This is PERF-4 done: the budget
  proposed on 2026-11-28 was 500 M.
- **Any edit costs the whole front end again.** A comment appended to the last line of a program that
  imports `std` costs 16.9 G, the same as the first build; only the C compiler is saved, because the C
  text did not change. The cache is all or nothing: there is no reuse below the whole program, and in
  particular none of the standard library's check.
- The rebuild after an edit is a hit again (117 to 119 M).
- The fast path is documented as not taken for `--native`, `--verified` and `--verify-fresh` (road map,
  landed log F2); section 6 measures those.

## 4. Where the front end's instructions and bytes go now

**Method.** A profiling build of the same commit: the snapshot's command with `main.go` replaced
through `go build -overlay` by one that starts `runtime/pprof` (`scratchpad/perf2/harness/`; the
snapshot is not modified, and the profiling binary emits byte-identical C for the solver and retires
the same instructions, 52.6 G against 52.8 G). CPU profiles at 250 to 1,000 Hz; allocation profiles
with a 4 KB sampling rate; `go tool pprof` with focused queries so that a function called from two
phases is counted in each. Command profiled: `oak build --emit-c`. Profiles:
`scratchpad/perf2/prof/*.cpu`, `*.mem`.

Shares of CPU are shares of **samples**, that is of time, taken under memory pressure; they are the
one place in this report where time enters. Bytes are exact to the sampling rate.

| Input | Instructions, emit (check alone) | Peak RSS, emit (check) | Bytes allocated, emit | Still reachable after the check |
| --- | ---: | ---: | ---: | ---: |
| `./prove/solver` (18 files, 25,260 lines, 673 functions, 848 package-level bindings) | 52.8 G (23.9 G) | 619 MB (287 MB) | 2,814 MiB | 105 MiB |
| empty `main` beginning `import(std)` | 16.8 G (9.4 G) | 277 MB (154 MB) | 545 MiB | 43 MiB |
| `scale/flat_8000.oak` (72,004 lines) | 30.3 G (19.4 G) | 602 MB (428 MB) | 1,370 MiB | 227 MiB |
| hello, `import("host")` (for contrast) | 2.8 G (2.7 G) | 81 MB | 333 MiB | |

Per line of Oak the solver costs 0.94 M instructions to check and 2.1 M to emit; the generated
program 0.27 M and 0.42 M. Real code is three to five times dearer per line than the generated shapes.

For scale, the C compiler on the solver's 2.5 MB of emitted C (44,370 lines, all reachable):
51.5 G instructions at `-O1`, 73.4 G at `-O2`. A cold build of a real package is half front end and
half C compiler; for the small programs that import a library it is nine tenths front end (A1).

### 4.1 CPU: the top of each profile, by phase

Percent of all CPU samples of the process. "Pipeline" is everything under `Compilation.emitC` on the
main goroutine; the collector's mark workers and `madvise` run beside it.

**`./prove/solver`** (pipeline 50.3 percent)

| Share | Where |
| ---: | --- |
| 24.8% | Capture facts of functions, `typechecker.functionCaptureFactsWithBound` (`generalization.go:220`, the per-block copy at `:380`): 15.5% in the check, 9.3% again in the inliner's second check |
| 21.1% | The collector's background mark workers |
| 8.3% | The rest of type checking, both runs (5.7% and 2.6%) |
| 5.9% | `runtime.madvise`: returning pages to the system and taking them back |
| 2.6% | Building an index of every standard-library package's exports (`compiler.loadStdlibExports`, reached from `unqualifiedTypeDiagnostics`), by parsing them all |
| 2.4% | Parsing the package's own files |
| 2.1% | C generation (`codegen.Generate`) |
| 2.0% | Cloning the syntax tree by reflection (`compiler.cloneSyntaxGraph`), for the inliner |
| 1.5% | The inliner itself (candidates, hoisting, rewriting) |
| 1.3% | Borrow check (0.9% discipline analysis after it) |

Allocator calls made by the pipeline are 19.8 percent of all samples: two fifths of the pipeline's own
time is `mallocgc`. `memclrNoHeapPointers`, clearing new map tables, is the hottest single function
(14.0 percent), nearly all of it under the capture facts.

**`import(std)`, empty `main`** (pipeline 51.4 percent)

| Share | Where |
| ---: | --- |
| 21.9% | `runtime.madvise` |
| 12.4% | Type checking other than capture facts (4.5% of it in the inliner's second check) |
| 11.9% | The collector's mark workers |
| 7.2% | Tokenizing and parsing the flat library text |
| 6.7% | Deriving the flat library text with regular expressions (`stdlib.FlatSource`): the 1.7 G that used to run at start-up, now paid by programs that write `import(std)` |
| 6.7% | Capture facts of functions |
| 5.9% | The parse stage outside the library load |
| 4.5% | C generation |
| 3.9% | Cloning the tree by reflection |
| 2.1% | Borrow check |

**`scale/flat_8000.oak`** (pipeline 39.0 percent, plus 5.5 percent before it)

| Share | Where |
| ---: | --- |
| 34.3% | `runtime.madvise` |
| 10.6% | The collector's mark workers |
| 8.4% | C generation |
| 8.1% | Type checking (capture facts 0.9%: the program has no package-level bindings) |
| 7.5% | Cloning the tree by reflection |
| 5.5% | The command line parsing the whole file once to see whether it imports a package (`internal/pkgargs.importsPackages`, `pkgargs.go:216`), before the compile parses it again |
| 4.0% | Parse (2.9% of it materializing the token stream, `layout.New`) |
| 1.3% | Discipline analysis |

**hello** (2.8 G): 30.4 percent of samples, and 78 percent of the pipeline, is
`loadStdlibExports`; type checking, lowering and C generation of the program together are under 4
percent. Section 8 measures a build without it.

### 4.2 Bytes: the top of each allocation profile

Percent of all bytes allocated by `oak build --emit-c`.

**`./prove/solver`**, 2,814 MiB

| Share | Bytes | What |
| ---: | ---: | --- |
| 60.2% | 1,695 MiB | Capture facts: a fresh map of every bound name for each block of each function (`generalization.go:380-390`), in both type checks |
| 15.6% | 439 MiB | Token arrays (`layout.New`; 467 MiB with what it calls): 282 MiB for the standard-library packages parsed for the export index, 186 MiB for the package's own megabyte of source |
| 6.4% | 180 MiB | The reflective clone of the tree the inliner checks against (`reflect.unsafe_New` under `cloneSyntaxPointer`) |
| 5.4% | 153 MiB | Applying type substitutions (`typechecker.(*substitutionApplication).applyChildren`) |
| 3.8% | 108 MiB | Syntax nodes built by the parser, both parses |
| 3.7% | 103 MiB | A closure in `checkExpressionContext` that records each expression's type |
| 1.0% | 29 MiB | Type environments (`TypeEnvironment.SetType`) |
| 0.8% | 23 MiB | The C text (`bytes.Buffer.grow`) |

The tree and types that survive the check are 105 MiB, 7.6 percent of the 1,377 MiB the check
allocates; the other 92 percent is garbage, and three fifths of that is one loop.

**`import(std)`, empty `main`**, 545 MiB

| Share | Bytes | What |
| ---: | ---: | --- |
| 33.1% | 180 MiB | Token arrays for the flat library text (`layout.New`) |
| 25.4% | 139 MiB | Capture facts, both checks |
| 13.9% | 76 MiB | The reflective clone for the inliner |
| 10.3% | 56 MiB | The expression-type closure in `checkExpressionContext` |
| 5.5% | 30 MiB | Syntax nodes built by the parser (a third of them integer literals: the Unicode tables) |
| 2.4% | 13 MiB | Deriving the flat text |
| 1.8% | 10 MiB | Type environments |
| 1.5% | 8 MiB | The scanner's trivia and literals |
| 1.3% | 7 MiB | The C text |

**`scale/flat_8000.oak`**, 1,370 MiB

| Share | Bytes | What |
| ---: | ---: | --- |
| 65.2% | 893 MiB | Token arrays (`layout.New`), built twice: once for the command line's import scan (41.1 percent of all bytes with the nodes of that parse), once for the compile |
| 13.7% | 187 MiB | Syntax nodes built by the parser, both parses |
| 6.6% | 91 MiB | The reflective clone for the inliner |
| 4.1% | 56 MiB | The expression-type closure |
| 3.4% | 46 MiB | The scanner |
| 3.0% | 41 MiB | The C text |
| 1.8% | 25 MiB | Capture facts |
| 1.2% | 17 MiB | Type environments |

**hello**, 333 MiB: 98.3 percent (327 MiB) is `loadStdlibExports`, of which 270 MiB token arrays and
61 MiB the nodes of library packages the program does not import.

### 4.3 What the profiles say

1. **Token arrays are the largest single consumer of memory in three of four profiles**, and they are
   garbage as soon as the parser has run. `layout.New` (`layout/layout.go:30-62`) reserves at most
   8,192 tokens and then appends; Go grows a large slice by a quarter at a time, so the arrays
   allocated on the way add up to several times the final one, and `normalize` builds another when it
   inserts a token. A megabyte of source therefore costs 186 MiB (solver) to about 300 MiB
   (the 1.6 MB generated file: 470 MiB) of allocation for a stream of tens of megabytes.
2. **`madvise` is probably a symptom of the same arrays.** Blocks of tens of megabytes are obtained,
   dropped and returned to the system over and over; under tonight's memory pressure `madvise` was a
   third of the CPU time of the generated file's compile and a fifth of the `import(std)` program's.
   It is time, not instructions: section 8 shows the arrays are cheap in instructions.
3. **One loop is 60 percent of the bytes and a quarter of the time of a real package** (the capture
   facts), and it is the quadratic of section A2.
4. **Every program that imports a library package parses the whole standard library** to build an
   index that only an error message uses (`compiler/unqualified.go:282-340`: the index is consulted
   before the cheaper tests that would rule the identifier out, and nothing is reported). It is four
   fifths of hello world's pipeline and 98 percent of its bytes.
5. **A build type-checks the program twice** once any helper is inlined: the inliner clones the tree by
   reflection and checks the clone (`compiler/inline_validation.go:30-80`). That is the difference
   between `oak vet` and `oak build --emit-c` (23.9 G against 52.8 G on the solver).
6. **A single-file build parses the file twice**, the first time only to read its imports.
7. C generation, the borrow checker, discipline analysis and lowering together are under 5 percent of
   any profile. Nothing is to be gained there yet.

## 5. The token

`token.Token` is 96 bytes: two strings (`SemanticContext`, `Literal`, 32 bytes), an `int` kind (8),
six `int` positions (48) and a `bool` padded to 8 (`token/token.go:11-24`). With 32-bit positions it
is 72 bytes; with a 32-bit kind as well it is 64, which is exactly a Go size class.

**Method.** A census of the object graph reachable from the result of the check stage
(`SemanticModel`), by Go type, walking it with reflection in the profiling build
(`scratchpad/perf2/harness/census.go`; output in `scratchpad/perf2/census/`). Every heap object is
counted once at its size-class size; tokens are counted where they sit. Map sizes are approximate.
Bytes allocated over the whole stage come from `runtime.MemStats`; bytes of the token arrays from the
allocation profiles of section 4.

| | `./prove/solver` | `import(std)`, empty `main` | `scale/flat_8000.oak` |
| --- | ---: | ---: | ---: |
| Bytes the check allocates | 1,377 MiB | 346 MiB | 848 MiB |
| Still reachable when it ends | 105.4 MiB (576,049 objects) | 43.4 MiB (182,095) | 227.3 MiB (1,312,141) |
| Syntax nodes, share of what is reachable | 76.6% | 57.2% | 80.0% |
| **Tokens inside nodes, by value** | 43.1 MiB: 40.9% of what is reachable, 53.2% of node bytes | 13.9 MiB: 32.1%, 55.9% | 95.2 MiB: 41.9%, 52.3% |
| **Tokens outside nodes**: the token arrays of `layout.New` | 467 MiB, none reachable at the end | 189 MiB, none reachable | about 470 MiB a tokenization, none reachable |
| Tokens in `[]token.Token` reachable from the result (trivia) | 0 | 0 | 0 |
| Tokens, share of the bytes the check allocates | about 37% | about 59% | about 67% |
| 72-byte token: what is reachable shrinks by | 8.5 MiB (8.1%) | 2.6 MiB (6.0%) | 18.6 MiB (8.2%) |
| 64-byte token: what is reachable shrinks by | 14.4 MiB (13.7%) | 4.7 MiB (10.7%) | 32.2 MiB (14.2%) |
| **72-byte token: estimated saving in bytes the check allocates** | 125 MiB, 9% | 50 MiB, 14% | 136 MiB, 16% |

**The estimate and its reasoning.** A 72-byte token takes a quarter off every token array (117, 47
and 118 MiB) and 24 bytes off every node before the allocator rounds the node up to its size class,
which the census computes object by object (an identifier goes from 176 to 160 bytes, not to 152; an
integer literal from 160 to 144). Sum: 9, 14 and 16 percent of the bytes a check allocates. This
agrees with the measurement in the road map: one pointer more cost 3.3 to 5.9 percent, so three
words fewer should save 10 to 18 percent. On what stays in memory after the check the saving is 6 to
8 percent, and 11 to 14 percent for a 64-byte token.

**Whether to do it.** It is the fourth-best change of its kind, not the first:

1. **The token arrays are allocated several times over** (section 4.3, item 1). Sizing the array once,
   from the sampled bytes per token without the 8,192 cap or from a counting pass, removes roughly
   four fifths of 189 to 470 MiB per megabyte-sized input: three to four times what the smaller token
   saves, without touching a type that every package reads.
2. **Every syntax node carries 48 bytes that a compile never fills.** `ast.BaseNode` is two slices of
   trivia tokens (`ast/ast.go`, `leadingTrivia_`, `trailingTrivia_`), embedded in every node. In all
   three checked graphs not one token array is reachable: the slices are empty everywhere. That is 48
   of an identifier's 176 bytes and 48 of an integer literal's 160: 20 percent of what the check of
   the solver leaves reachable (466,000 nodes), 21 percent for the generated file (1.02 million
   nodes), 16 percent for `import(std)`. One pointer to
   an optional trivia record would return 40 of them per node: twice the saving of the 72-byte token
   on retained memory, from one struct.
3. **Identifiers.** `*ast.Identifier` alone is 33 percent of what the solver's check leaves reachable
   (208,777 objects of 176 bytes) and 31 percent for the generated file. Besides the token and the
   two trivia slices it holds `Value string`, a second copy of the header of the token's own
   `Literal` (16 bytes). With a 72-byte token, a trivia pointer and no second string an identifier is
   96 bytes instead of 176.
4. The 72-byte token (this item).
5. **Two tables hold the type of every expression**: `map[typechecker.tokenKey]Type`, whose key is a
   48-byte record of two strings and two integers, and `map[ast.Expression]Type`. Together they are
   about 17 percent of what the solver's check leaves reachable and 33 percent for `import(std)`
   (approximate: map overhead is estimated). One table keyed by the node would do.
6. **Padding.** 5.4 percent of the reachable bytes are alignment holes inside objects: 25 of a
   `VariableDeclaration`'s 240 bytes, 14 of a `FunctionParameter`'s 128 and of an identifier's 176,
   15 percent of a `typechecker.FunctionType`. Booleans and one-byte enumerations sit between
   eight-byte fields. Reordering fields is free and worth a size class on several node types once
   the other changes have brought them near a boundary.
7. **A record copied where a pointer would do**: none found in the syntax tree by this census (nodes
   are held by pointer; no boxed tokens; 0 bytes of struct values boxed into interfaces above the
   reporting threshold). The copies that matter are whole-graph ones: the reflective clone for the
   inliner (76 to 180 MiB per build) and the per-block name sets (section 4).

Most numerous objects after the check of the solver, for reference:

| Type | Objects | Bytes each | Share of reachable bytes | Of which token | Padding |
| --- | ---: | ---: | ---: | ---: | ---: |
| `*ast.Identifier` | 208,777 | 176 | 33.2% | 54.5% | 8.0% |
| `map[tokenKey]Type` (approx.) | 1 | 11.9 MB | 10.8% | | |
| `*ast.InvocationExpression` | 48,281 | 208 | 9.1% | 46.2% | 6.2% |
| `map[ast.Expression]Type` (approx.) | 1 | 6.4 MB | 5.8% | | |
| `*ast.InfixExpression` | 27,935 | 192 | 4.9% | 50.0% | 3.6% |
| `*ast.IntegerLiteral` | 29,447 | 160 | 4.3% | 60.0% | 8.1% |
| `*ast.BlockStatement` | 17,314 | 216 (224) | 3.5% | 42.9% | 3.1% |
| `*ast.IndexExpression` | 16,301 | 184 (192) | 2.8% | 50.0% | 4.7% |
| `*ast.ExpressionStatement` | 17,417 | 168 (176) | 2.8% | 54.5% | 8.0% |
| `*ast.VariableDeclaration` | 11,073 | 240 | 2.4% | 40.0% | 10.4% |

In the `import(std)` program the first row is `*ast.IntegerLiteral`: 70,116 objects, 24.7 percent of
what is reachable. The Unicode tables are held as one 160-byte node per integer.

## 6. Native validation: one data point, two directions

One build at a time, each under the 4 GB watchdog. "Fresh" means every body is validated in this
run: `--verify-fresh` with `OAKCACHE=off` for the library probes (as on 2026-11-28), and
`OAK_VERIFY_CACHE=0` for the call chains (as the backends verifier ran them).

### 6.1 Call chains: the compositional summaries (`211de423e`) work

The pipeline reviewer's generator (`probes/compiler-pipeline/scale/gen.py`): `g0 … gN-1`, each
three lines, each calling its predecessor. "Before" is the backends verifier's table of 2026-11-30
14:50 at `712782a3` (`scratchpad/reverify2/backends/table.md`), the last measurement before the
change; "now" is `98c4b0fb3`. `oak build --native`, instructions and peak RSS of the `oak` process.

| Chain | Before (`712782a3`) | Now | Instructions now / before | Memory now / before |
| ---: | --- | --- | ---: | ---: |
| 20 | 9.0 G, 409 MB | 6.08 G, 85 MB | 0.68 | 0.21 |
| 40 | 39.3 G, 1,198 MB | 14.92 G, 95 MB | 0.38 | 0.08 |
| 50 | 67.1 G, 1,411 MB | 19.37 G, 98 MB | 0.29 | 0.07 |
| 60 | 527.7 G, 1,562 MB | 23.75 G, 97 MB | 0.045 | 0.06 |
| 80 | not run (judged too large) | 33.35 G, 174 MB | | |
| 160 | not run | 71.64 G, 133 MB | | |

**From 50 to 60 functions the cost rose 7.9× before and rises 1.23× now.** The chain of 60 is 22
times cheaper and its memory is flat at about 100 MB; 80 to 160 is 2.15× for twice the functions.
Every body of the chain of 60 is reported proven (53 verdicts) and the native and C binaries return
the same status. This is the before-and-after for `211de423e` that the native-validation session
says nobody had.

It is still not cheap: the same chain of 60 builds through C in 0.34 G. Validating a three-line
function costs about 0.4 G instructions, seventy times its whole C-path build.

### 6.2 Programs that call the library: worse than on 2026-11-28

My F7 probes, unchanged.

| Program | Route | 2026-11-28 | Now | Now / then |
| --- | --- | --- | --- | ---: |
| `natmix.oak` (20 lines: `utf8_validate`, `text_parse_u64`, `crc32c`, `sha256`) | C path, cache off | 16.8 G, 141 MB | 8.1 G, 127 MB | 0.48 |
| | `--native --verify-fresh` | 186.1 G, 1,637 MB | **326.5 G, 3,615 MB** | **1.75**, memory 2.2 |
| | `--native`, proof cache cold | 189.0 G | 328.1 G, 3,918 MB | 1.74 |
| | `--native`, verdicts cached | 57.4 G | 44.3 G and 62.4 G (two runs), 1,388 MB | 0.77 to 1.09 |
| | `--verified` (verdicts on disk) | not run | 327.6 G, 3,733 MB, then refused: "13 bodies are not proven" | |
| `examples/stdlib_strings.oak` (22 lines) | C path, cache off | 28.7 G, 243 MB | 16.9 G, 285 MB | 0.59 |
| | `--native --verify-fresh` | 1,002.8 G, 2,751 MB, finished | **stopped by me at 1,619.9 G**, 4,084 MiB resident (4.28 GB; peak footprint 3,964 MiB), not finished | above 1.6 |
| `examples/stdlib_builder.oak` (11 lines) | C path, cache off | 28.7 G, 245 MB | 17.0 G, 285 MB | 0.59 |
| | `--native --verify-fresh` | 36.0 G, 247 MB | 22.1 G, 305 MB | 0.61 |

- **A fresh native build of the 20-line program now costs 40 times its C-path build** (it was 11
  times) and comes within 100 MB of the 4 GB limit. The one that cost a trillion instructions on
  2026-11-28 did not finish inside the limit tonight. That is the run I stopped.
- With every verdict cached the native build still costs 5.5 to 7.7 times the C path (3.4 times
  then) and 1.4 GB.
- **`--verified` does not use the cache** (as the landed log says): it validated everything again,
  327.6 G, and then refused the program for 13 bodies it cannot prove.
- The validator's report for `natmix` is 26 proven, 2 witness-checked, 1 trusted. The SHA-256 bodies
  appear in it up to nine times each: one line per optimized form tried and "judged trusted" before
  the plain form is kept (`hash__sha256_ufinal` 9, `_uupdate` 8, `_ucompress_uview` 7,
  `_ublock` 4). This is what the native-validation session reports from CI logs: about nine tenths
  of validation time goes to candidates that are never proven, several per function.
- Why it is dearer than on 2026-11-28 I did not determine. Candidates: the library's bodies changed
  (the vector paths in `bytes`, `utf8`, `strconv`), and the validator proves more per body than it
  did (trap domains, ordered effects, page probes: the session's list). A profile of the `natmix`
  build would say; it needs 3.6 GB and I did not take it.

What the witnesses add (`roadmap-2026-12/the native-validation session's input` section 3,
the prover session's input section 3): no budget covers canonicalization (one CI shard spent five
hours in it); `witness_fold` costs twenty minutes a candidate; the verdict cache's key is the
executable's digest, so every `go test` starts cold; native validation at escalated budgets is one of
the prover's three slowest things. My numbers agree with all of it and add the two above: the chain
case is fixed, the library case has grown.

## 7. The REPL's long line, and a large file of string literals

### 7.1 One line of additions

The tooling verifier's input (`scratchpad/reverify3/prover-tooling/work/own/cli7/big.txt`): one line
`1+1+…+1` of 100,001 terms (200,001 bytes), then `2+2`, on standard input of `oak repl`. Shorter
lines of the same shape for the exponent. Instructions and peak RSS of the `oak` process.

| Additions on the line | Bytes | Instructions | Growth per 2× | Peak RSS |
| ---: | ---: | ---: | ---: | ---: |
| 12,500 | 25 KB | 7.09 G | | 102 MB |
| 25,000 | 50 KB | 25.96 G | 3.66× | 185 MB |
| 50,000 | 100 KB | 98.69 G | 3.80× | 319 MB |
| 100,000 | 200 KB | **385.1 G** | 3.90× | 588 MB |

The answers are right (100001, then 4). The cost is quadratic in the length of the expression.

**The function is `typechecker.IsLiteralOnlyExpression`** (`typechecker/typechecker.go:2406-2419`):
**91.8 percent of CPU samples** at 25,000 additions (profile `scratchpad/perf2/prof/repl25000.cpu`).
It answers "is this expression built only from literals and arithmetic" by walking the whole
subtree, and `checkInfixExpression` asks it of both operands of every `+`
(`typechecker.go:2247`). A chain of n additions parses as a left-deep tree, so the walks add up to
n²/2 nodes. Everything else in the session, including parsing, the check proper and evaluation, is
under 4 percent. The same predicate is called from `codegen/codegen.go:4467`, `:4536`, `:4767`,
`codegen/globals.go:504`, `compiler/static_assert.go:470-514` and `typechecker/floats.go:403-423`,
so `oak build` of a file with such an expression pays it too. What the fix needs: the answer per
node computed once, bottom-up (a child's answer is known when its parent is checked) or memoized.

### 7.2 A 1.5 MB file of empty string literals

I did not find the probe that measured 692 MB, so I wrote one to the description: `main` with
300,000 statements `""` (1,500,022 bytes; `scratchpad/perf2/work/repl/strlits.oak`).

| Command | Instructions | Peak RSS | Bytes allocated |
| --- | ---: | ---: | ---: |
| `oak vet strlits.oak` | 16.2 G | 363 MB | 847 MiB |
| `oak vet` on a tenth of it (30,000 literals) | 1.80 G | 69 MB | |

It is linear, and it is the token arrays again:

- `layout.New` (`layout/layout.go:30-62`) allocates **67 percent of the bytes** (568 MiB; 606 MiB
  with the scanner under it). One token stream of this file is 58 MB when finished (the amount still
  in use at exit); 284 MiB are allocated to build each one, 4.9 times its size, because the array
  starts at 8,192 tokens and is grown by appending.
- **Half of all bytes (431 MiB, 50.9 percent) are allocated before the check starts**, in
  `internal/pkgargs.importsPackages` (`pkgargs.go:216`), which parses the whole file to read its
  import statements; the check then parses it again.
- The rest is the parser's nodes: 184 MiB for the 300,000 statements and literals (about 300 bytes
  for each `""`: an expression statement of 176 bytes and a string literal node).

With 500,000 shorter lines the same file size holds two thirds more tokens, which would account for
the 692 MB the brief quotes; I did not run that variant.

## 8. Three of the costs, measured by removing them

To turn three shares of a profile into instruction counts I built one more variant of the same
commit with three small changes behind an environment switch, again through `go build -overlay`
(`scratchpad/perf2/harness/whatif/`, binary `scratchpad/perf2/bin/oak-whatif`; with the switch off
it retires what `oak-perf2` does). **Nothing was changed in any repository; these are measurements,
not patches offered for merging.** In every row below the emitted C is byte-identical to the
unmodified compiler's.

- **(a) The export index costs nothing.** `importableSpellings` returns no suggestion
  (`compiler/unqualified.go:74`), which is what it returns for every correct program. A first
  attempt, testing the type-parameter and bound-name exclusions before consulting the index, saved
  nothing: some identifier of the core prelude still reaches the index. The index has to become
  cheap, not rarer.
- **(b) No copy of the bound-name set per block.** `walkBlock` in
  `typechecker/generalization.go:380` keeps one set and an undo log (the names a block binds are
  removed when it ends), as the match-arm code a few lines above it already does. The copy made
  once per function at entry is left in.
- **(c) The token array is reserved once**, from the sampled bytes per token without the 8,192 cap
  plus an eighth (`layout/layout.go:47-52`, and the same headroom in `normalize`).

`oak build --emit-c` unless marked; instructions of the `oak` process.

| Input | Now | With the change | Ratio | Peak RSS now → with |
| --- | ---: | ---: | ---: | --- |
| **(a)** hello, `import("host")` | 2,786 M | **476 M** | 0.17 | 81 → 42 MB |
| (a) hello, `oak vet` | 2,683 M | 370 M | 0.14 | 82 → 37 MB |
| (a) `import("strings")` | 6,584 M | 4,350 M | 0.66 | 106 → 108 MB |
| (a) `import("json")` | 8,331 M | 6,076 M | 0.73 | 137 → 137 MB |
| **(b)** `./prove/solver` | 52.8 G | **32.6 G** | 0.62 | 619 → 538 MB |
| (b) `./prove/solver`, `oak vet` | 23.9 G | 17.3 G | 0.72 | 287 → 267 MB |
| (b) consts, 2,000, `oak vet` | 11.47 G | 7.53 G | 0.66 | 162 → 162 MB |
| (b) consts, 8,000, `oak vet` | 112.0 G | 54.0 G | 0.48 | 592 → 593 MB |
| **(c)** `flat_8000.oak` | 30.3 G | 27.5 G | 0.91 | 602 → 650 MB |
| (c) `flat_8000.oak`, `oak vet` | 19.4 G | 17.0 G | 0.88 | 428 → 496 MB |
| (c) 1.5 MB of string literals, `oak vet` | 16.2 G | 14.9 G | 0.92 | 363 → 366 MB |
| (c) `import(std)`, empty `main` | 16.82 G | 16.80 G | 1.00 | 277 → 287 MB |
| **(a)+(b)+(c)** hello | 2,786 M | 471 M | 0.17 | 81 → 42 MB |
| (a)+(b)+(c) `import("strings")` | 6,584 M | 4,200 M | 0.64 | 106 → 103 MB |
| (a)+(b)+(c) `import("json")` | 8,331 M | 5,742 M | 0.69 | 137 → 132 MB |
| (a)+(b)+(c) `import(std)` | 16.82 G | 15.36 G | 0.91 | 277 → 276 MB |
| (a)+(b)+(c) `./prove/solver` | 52.8 G | **32.0 G** | 0.61 | 619 → 518 MB |
| (a)+(b)+(c) `./prove/solver`, `oak vet` | 23.9 G | 15.2 G | 0.64 | 287 → 231 MB |
| (a)+(b)+(c) `flat_8000.oak` | 30.3 G | 27.5 G | 0.91 | 602 → 613 MB |

Bytes allocated by the solver's build (`runtime.MemStats`): 3,218 MB → 1,318 MB (0.41), 7.2 → 5.8
million objects, 28 → 16 collections.

What the three say:

- **(a) is worth 2.3 G instructions on every compile that imports a library package**: five sixths
  of hello world, a third of a `strings` program.
- **(b) is worth three eighths of a real package's build and three fifths of its allocation.** With
  the per-block copy gone the constants shape still grows 7.2× per 4× from 2,000 to 8,000: the copy
  at function entry is the rest of the quadratic, and the complete change is a set that is never
  copied (look in the function's own names, then in the enclosing ones).
- **(c) is worth a tenth on megabyte files and nothing on the library**, and as written it raises
  peak memory because it reserves more than the stream needs. The token arrays are most of the
  *bytes* (section 4) but those bytes are cheap in instructions; their cost tonight was `madvise`
  time, which instructions do not show. It is a smaller change than its share of the profile
  suggests. It changed nothing for the `import(std)` program; I did not find out why (the estimate
  is taken only when the source carries a file, which the flat library text may not).

## 9. The five changes that would buy the most, in order

Each has a measurement behind it. Sizes: S up to two days, M up to two weeks, L more.

### 1. Compute a function's capture facts without copying the set of bound names (S)

- **Measurement.** With the per-block copy replaced by an undo log, byte-identical C: the solver
  package builds in 32.6 G instructions instead of 52.8 G (0.62) and checks in 17.3 G instead of
  23.9 G; its build allocates 1.3 GB instead of 3.2 GB (with changes 2 and the array sizing);
  the constants shape at 8,000 checks in 54 G instead of 112 G (section 8). In the profile it is
  24.8 percent of CPU samples and 60 percent of bytes (section 4).
- **Where it came from.** The copy is older, but it was cheap until #915 (`1eadceef6`,
  2026-11-29) added a pass that starts the walk with every package-level binding bound.
- **What it touches.** One function, `functionCaptureFactsWithBound`
  (`typechecker/generalization.go:220-402`): `walkBlock` at `:380`, and the copy of the enclosing
  set at entry (`:225-235`), which is the rest of the quadratic. The complete form looks a name up
  in the function's own scope and then in the enclosing one and copies nothing.
- **What could go wrong.** The function decides which generic functions may be generalized. A
  mistake changes which programs type-check, quietly. Hold it with byte-identical C over the corpus
  (as here), and put the `consts` shape into `typechecker/generalization_linear_test.go` with a
  counter, so the square cannot come back.

### 2. Stop parsing the standard library to build an index that only an error message reads (S)

- **Measurement.** With the index free, byte-identical C: hello world's front end is 476 M
  instructions instead of 2,786 M (0.17) and 42 MB instead of 81 MB; a `strings` program 0.66, a
  `json` program 0.73 (section 8). It is 98 percent of the bytes hello world allocates.
- **Where it came from.** #893 (`5f4dd4070`, 2026-11-29), which added the suggestion.
- **What it touches.** `compiler/stdlib.go:374` (`loadStdlibExports`) and its one caller chain
  (`compiler/unqualified.go:74`, `:282-340`). Either generate the table of exported names when the
  compiler is built, with a test that it matches the library sources, or build it only after a
  check has failed on a name nothing declares.
- **What could go wrong.** The suggestion "add this import" (`OAK-M0117`) must keep firing for a
  program that names an unimported library type; a generated table can go stale, which is what the
  test is for. The language server may read the same index.

### 3. Make `--opt 2` the default and give `oak test` the flag (S, after decision Q14)

- **Measurement.** At the default level the generated code retires 3.9 times the instructions of
  `--opt 2` on the repository's own `sum` kernel and 5.5 times on the byte scan; at `--opt 2` it is
  within 0.2 percent of C on four of five programs and 5 percent under it on the fifth (section A3).
  **The compile-time price is now paid only for code that is used**: clang at `-O2` against `-O1`
  on tonight's C is 1,699 against 1,700 M for the `import(std)` program, 1,160 against 1,138 M for
  the `strings` program and 3,308 against 3,326 M for the derived JSON decoder, because unused
  functions are dropped before optimization (section A1); on 2026-11-28 it was 22 to 25 percent
  more for those programs. For a program whose code is all reachable it is real: 6,613 against
  6,060 M (+9 percent) for the 2,000-function chain, and 73.4 G against 51.5 G (+43 percent of the
  C compile, +21 percent of the whole cold build) for the solver package.
- **What it touches.** `cbuild.go` (`defaultOptLevel`), `testrunner/native.go:196` (the fixed
  `-O1 -g`), `docs/spec/115-tooling.md`, and the paragraph of `05-ergonomics-and-cost.md` that
  defends level 1.
- **What could go wrong.** A program that only behaves at `-O1` is a compiler bug today hidden by
  the default; the lanes must agree at every level first (gate G10, optimizer F10). Debugging at
  `-O2` is worse, so `oak run` and `oak test` may want to keep 1 by default while accepting `--opt`.

### 4. Type-check once per build (M)

- **Measurement.** A build costs 2.2 times a check on the solver (52.8 G against 23.9 G), 1.9
  times with change 1. The difference is not code generation (2 percent of samples): once any helper
  is inlined the inliner clones the syntax tree by reflection and runs the type checker and the
  borrow checker on the clone (`compiler/inline_validation.go:30-80`). In the solver's profile the
  second check, its loans and the clone are 13.7 percent of all samples and the clone is 180 MiB;
  in the generated file's profile the clone alone is 7.5 percent. Estimate: 15 to 25 percent of a
  build after change 1.
- **What it touches.** `inlineCheckedCalls` and `cloneSyntaxGraph`. The inliner asks one question of
  the second check (which calls resolve to package-level bindings); the first check knows the
  answer. After splicing, re-check the functions that received an expansion, not the program.
- **What could go wrong.** This re-check is what keeps an inlining from changing a program's
  meaning; the optimizer review's F1 was exactly that. Narrow it only behind G10's differential
  corpus.

### 5. Do not re-check library code a program did not change (M for the first step, L for the whole)

- **Measurement.** After changes 1 and 2 a hello world builds in 0.47 G, a program with one call
  into `strings` in 4.2 G, into `json` in 5.7 G, and an empty program that writes `import(std)` in
  15.4 G (section 8): the difference is library code. The new cache does not help between two
  edits: appending a comment costs the whole 16.9 G again (section 3). The retained result of
  checking the flat library is 43 MiB, a quarter of it one node per integer of the Unicode tables
  (section 5).
- **What it touches.** In increasing size: check and emit only the library declarations a program
  reaches (the module loader and `CheckProgram`'s driver); then a cache of checked packages keyed
  like the front-end manifest (`buildcache/frontend.go`).
- **What could go wrong.** Diagnostics in library code nobody calls stop appearing in user builds,
  so the library needs its own full check in CI. A cache of checked results needs a serialized
  model and the same adversarial treatment the front-end cache got (35 edits, none believed).

### After the five

- **Native validation** is the largest number in this report (327 G and 3.6 GB for a 20-line
  program, 40 times its C build; the next example did not finish under 4 GB) and it moved the wrong
  way for library code while the call-chain case was fixed (section 6). Its budgets belong to the
  prover's plan; from the performance side the requirement is a stated budget per body, no
  validation of candidates after one of a body's forms has exhausted its budget, and `--verified`
  able to reuse re-checkable results.
- **`bytes.find`** is the one scalar primitive left on the hot path of every parser (8.5 G of the
  byte-scan probe's 8.7 G); `find_last` beside it shows the vector form. M, as PERF-14.
- **`typechecker.IsLiteralOnlyExpression`** makes any long literal expression quadratic (section 7).
  S; another agent has it.
- **Parse a single file once** (`internal/pkgargs/pkgargs.go:216`) and **reserve the token array
  once** (`layout/layout.go:47`): together a tenth of a megabyte-sized file's build and most of its
  bytes. S each.

### The road map's section F, row by row

| Row | State at `98c4b0fb3` | Remark |
| --- | --- | --- |
| F1 Check and emission linear in program size | **Partly.** Done for programs without package-level bindings (3.7× to 4.4× per 4× up to 8,000 functions). Not done with them: 9.85× (change 1) | Also: a cap of 2,048 generic instantiations per program refuses the generic shape at 8,000 |
| F2 Start-up and rebuild | **Done** as stated: start-up 110 M (was 1,827 M), unchanged rebuild 118 M. The library text is prepared lazily, not at build time, so `import(std)` programs pay 6.7 percent for it | What F2 does not cover is the edit: change 5 |
| F3 Unused code eliminated on tier-1 targets | **Done** on darwin/arm64 (measured). The linux flags are in `cbuild.go`; not measured here | |
| F4 The default level decided and available everywhere | **Open** (Q14). Change 3; its compile-time cost is now nil | |
| F5 Native validation cost | **Partly.** Compositional call summaries: done and measured (22× on a chain of 60). Library code: worse than at the review | Prover's plan |
| F6 The prover's budgets | Not measured here | Prover's plan |
| F7 A deterministic gate and a nightly run | **Open.** One seed: the generalization walk counter and its test | Counters first; this report's probes are the candidate set |
| F8 Trap timing; `Bool` | **Open.** `Bool` is still a four-byte enum | |
| F9 The size of a token | **Not worth doing first.** A 72-byte token would save an estimated 9 to 16 percent of the bytes a check allocates and 6 to 8 percent of what it retains (section 5). Change 1 saves 59 percent of the solver's bytes; the two empty trivia slices in every node are 20 percent of what a check retains | Do it with the trivia pointer and the identifier's second string, as one change to the node layout, after changes 1 and 2 |

## 10. What I could not measure, and why

- **Wall time and CPU seconds**, anywhere: the load average was 20 to 290 and the machine was
  swapping. The CPU profiles of section 4 are the one place where time enters, and their `madvise`
  share in particular reflects tonight's memory pressure.
- **A back-to-back run of the 2026-11-28 compiler.** Its binary is gone from `scratchpad/bin`, so the
  "then" column is the first report's numbers, taken at a load of 97 to 252. The same probes read 4
  to 10 percent higher at load 250 than at load 25 tonight, so a few points of each ratio may be
  load. The C-compiler comparison is the exception: both old and new C were compiled tonight; the
  old C of the 8,000-function programs had been deleted, so those rows have no "then".
- **Linux, a freestanding target, x86.** Dead-code elimination was verified on darwin/arm64 only.
- **`examples/stdlib_strings.oak --native --verify-fresh` to the end.** I stopped it at 4,084 MiB
  resident (4.28 GB) after 1,620 G instructions; on 2026-11-28 it finished at 1,003 G and 2,751 MiB.
- **Why native validation of library code grew.** A profile of the `natmix` build needs 3.6 GB; I did
  not take it.
- **The original probe behind "692 MB for a 1.5 MB file of empty string literals".** I did not find
  it and wrote one to the description (363 MB with 300,000 literals of five bytes each).
- **A binding whose type still holds a variable when it is generalized.** `freeTypeVarBinders` still
  walks every scope for such a type; my generic shape did not reach that path, and at 8,000
  instantiations it is refused by the instantiation cap before it could show anything.
- **The cause of the 244 → 277 MB rise in emission's peak memory** for the flat-library program.
- **The repository's own harnesses** (`benchmarks/*/run.py`), the Go benchmarks, and anything in CI:
  not run, by instruction. `BENCHMARKS.md` was only read.
- **Peak memory, strictly.** "Peak RSS" is what `time -l` reports; on macOS a Go process's resident
  size includes pages it has already handed back as reusable. Where it mattered (the stopped native
  build) the peak footprint is given beside it.

