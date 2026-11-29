# Oak v1.0.0 readiness review: compiler and generated-code performance, and gate G9

Reviewer: `performance`. Snapshot `6152059b`; every reproduction marked "head" was re-run with the
compiler built from `40d236d3`. None of the files behind the findings changed between the two
(`git diff --stat 6152059b 40d236d3` is empty for `typechecker/hm.go`, `typechecker/generalization.go`,
`stdlib/source.go`, `cbuild.go`, `toolchain/`, `compiler/verdict_cache.go`, `compiler/inline.go`,
`buildcache/`, `codegen/codegen.go`, `benchmarks/`, `BENCHMARKS.md`, the performance checklist and the
three workflows).

**Terms.** *C path*: `oak build` lowers Oak to one C file and runs the system C compiler. *Native*:
`oak build --native` lowers function bodies with Oak's own ARM64 backend and validates each body
against its source. *Front end*: everything the `oak` process does itself (parse, check, lower, emit
C). *Instructions*: "instructions retired" as reported by `/usr/bin/time -l`; G = 10^9, M = 10^6.

**Measurement conditions, and what they do and do not support.** Apple M4 Max (16 cores, 64 GB),
macOS 26.3.1, Apple clang 21.0.0. The load average was 16 when I started, 97 to 255 for almost every
measurement, and above 300 at the end; the machine was swapping for the last half hour.

- `/usr/bin/time -l` counts instructions for the timed process only, not its children. I checked this:
  a 0.42 s C loop reports 818 M instructions when timed directly and 26 M when run under `sh -c`. So
  every `oak` row below is the front end alone, and the C compiler is measured by timing `cc` on the
  emitted C (CPU seconds, which do include children).
- Instruction counts of the generated programs repeated within 0.5 percent at any load. Those of the
  compiler differed by 0.7 to 9 percent between the fastest and slowest of five runs, because the Go
  garbage collector's share varies with scheduling: with `GOGC=off` the spread for the hello-world
  front end falls to 0.5 percent (3,701 to 3,721 M, against 5,100 to 5,359 M with the collector on,
  measured back to back). Tables give medians. Peak memory, byte sizes and symbol counts are exact.
  **These carry the conclusions**; every ratio the findings rest on is far outside that spread.
- CPU seconds (user + system) are inflated by contention by an unknown factor and are given as
  indication only. Ratios of CPU seconds between two sub-second runs are rough (0.01 s resolution).
- **Wall-clock numbers are not usable.** I list ranges with the load beside them only because the
  assignment asks for them. No statement of the form "hello world takes X ms" is supported by this
  review. Nothing here says anything about Linux, x86, or a quiet machine.

---

## 1. Scope covered

**Read.** `BENCHMARKS.md`; `docs/checklists/performance.md` (sections 9, 12, 13 in full, the rest by
heading); `docs/notes/production-arm64-wasm-2026-11.md` (the bar, P8); workflows `json-benchmark.yml`,
`stdlib-benchmark.yml`, `checkpoint.yml`, and `examples/checkpoint/qualify-reactor.mjs:79-81`;
benchmark READMEs for kernels, json, stdlib, checkpoint, scanning, rings (top), native (the solver
build and byte-scan sections; the remaining 2,500 lines by heading only); `benchmarks/stdlib/RESULTS.md`
and `benchmarks/json/RESULTS.md` (first sections), `benchmarks/kernels/RESULTS.md` (headings and the
2026-09-17 table); notes `selfhost-performance-2026-10.md`, `syntax-walk-performance-2026-10.md`,
`native-optimization-2026-09.md` in full, `mojo-futhark-optimization-2026-09.md` by heading only;
spec `05-ergonomics-and-cost.md` (the mechanical backend), `10-syntax.md` section 3d, `20-types.md`
sections 11.1 and 11.3.3, `83-modules.md` (whole-program rule), `90-backend.md` sections 15 and 16;
code `cbuild.go:60-200`, `stdlib/source.go:380-651`, `typechecker/hm.go:240-400`,
`typechecker/generalization.go:60-100`, `compiler/inline.go:150-215`, `compiler/verdict_cache.go:1-140`,
`benchmarks/kernels/run.py:80-132`, `benchmarks/json/compare.py`.

**Ran.** Compiler latency for six small programs (cold, warm, `vet`, `--emit-c`, `cc` alone);
scaling on generated programs of 500, 2,000 and 8,000 functions in three shapes; five
micro-benchmarks in Oak (default, `--opt 2`, `--opt 3`, `--native`) against equivalent C; binary sizes
with and without linker dead-stripping; `oak test` on a three-test package; native build cost on three
small programs; `GODEBUG=inittrace=1`; two `sample` profiles of the compiler; read-only `gh run list`
and `gh run view --log` for the three benchmark workflows.

**Did not get to.** I did not run the repository's own harnesses (`benchmarks/*/run.py`): they build
the compiler with `go run`, the Go on this machine is 1.26.0 and `go.mod` needs 1.27.1 (a toolchain
download, which the rules forbid), and the machine was saturated. I did not profile the emission
slowdown of finding F2 (cause unconfirmed), did not finish the 8,000-function emission run for the
third shape, and stopped the native measurements after three programs at the coordinator's request.
Not covered: the prover and solver benchmarks (owned by `prover-performance`), Wasm, RV64, the
language server's latency, x86, Linux.

---

## 2. What is solid

Only things I checked.

- **The C path adds no overhead over hand-written C.** On five micro-benchmarks, Oak at `--opt N`
  retires the same number of instructions as equivalent C at `-ON`, to within 0.2 percent, at every
  level (Appendix A, table A3). Exit codes (the low bits of each checksum) agree.
- **Bounds-check elision works on the canonical loop.** `while at < len(src) { ... src[at] ... }` is
  emitted as a raw `( src ).base[ at ]`, and the native lane reports the guard elided and the body
  proven equal to its source.
- **The native backend's code for a simple hot loop is clean** (see "Generated code for one hot
  function" at the end of section 3): six instructions per byte, arguments in registers, bottom-tested
  loop. On the kernel harness's `sum` shape it vectorizes
  the reduction under a proven verdict and matches `-O2` (750 M against 627 M instructions, equal CPU).
- **The C compile step scales linearly** with program size (3.7× to 4.0× CPU per 4× functions), and
  the build cache does skip it on a hit.
- **Harness hygiene is good where harnesses exist**: checksums are verified before timing, samples are
  interleaved with rotating order, raw samples and toolchain metadata are checked in, and the READMEs
  state their limits plainly. The emitted C carries `#pragma STDC FP_CONTRACT OFF`
  (`codegen/codegen.go:692`), so the harnesses' own `cc` lines do not change floating-point results.
- **A deterministic gate is feasible.** Under a load average above 200, where wall time varied by 2×,
  the compiler's instruction count with the collector off repeated within 0.5 percent, and those of
  generated programs within 0.5 percent.
- **The evaluation-order rule does not preclude optimization**: `10-syntax.md` section 3d fixes
  left-to-right order for observable behavior only ("an implementation may evaluate an effect-free
  operand whenever it likes").

---

## 3. Findings

### F1. Type checking is quadratic in the number of top-level declarations

**Severity: high. CONFIRMED. Reproduces at head.**

Every local variable declaration and every function is generalized, and generalization walks every
scheme in every enclosing scope, including all top-level declarations.

`typechecker/hm.go:363-398` (`freeTypeVarBinders`): for each scope up to the global one, for each
scheme, it allocates a map and calls `typeVarsIn(scheme.Type)` once or twice. It is called
unconditionally from `Generalize` (`hm.go:249-258`) and `makeMonomorphicSchemeInEnv` (`hm.go:318`),
which `GeneralizeWithFacts` (`generalization.go:77-84`) reaches from `checkVariableDeclaration` and
`checkFunctionStatement`. There is no early exit when the type being generalized has no type
variables, which is the case for `acc: u64 = x`.

Reproduction (generator shape "chain"; the full script with all three shapes is
`probes/performance/bin/gen.py`):

```python
# gen.py N OUT : N functions, no imports
import sys
n = int(sys.argv[1]); L = ["fx0: (x: u64): u64 = x * u64(3) + u64(1)\n"]
for i in range(1, n):
    k = 6364136223846793005 + 2 * i
    L.append(f"""fx{i}: (x: u64): u64 {{
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {{
    acc = acc * u64({k}) + u64(i)
    i = i + u32(1)
  }}
  acc > u64({i}) ? acc ^ fx{i-1}(x) | acc + u64({i})
}}
""")
L.append(f"main: (): i32 {{\n  r: u64 = fx{n-1}(u64(7))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}}\n")
open(sys.argv[2], "w").write("".join(L))
```

```
$ for n in 500 2000 8000; do python3 gen.py $n chain_$n.oak; /usr/bin/time -l $OAK vet chain_$n.oak; done
```

`oak vet`, median of three runs (an import-free program of three lines costs 1.82 G, the fixed start-up
of finding F3; "net" subtracts it):

| Shape | Functions | Lines | Instructions | Net | Growth per 4× | CPU s | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| chain (each calls its predecessor) | 500 | 4,496 | 5.33 G | 3.51 G | | 0.44 | 96 MB |
| | 2,000 | 17,996 | 19.57 G | 17.75 G | 5.06× | 1.78 | 242 MB |
| | 8,000 | 71,996 | 137.5 G | 135.7 G | 7.65× | 16.5 | 958 MB |
| flat (independent functions) | 500 | 4,504 | 5.22 G | 3.40 G | | 0.40 | 80 MB |
| | 2,000 | 18,004 | 19.03 G | 17.21 G | 5.06× | 1.79 | 244 MB |
| | 8,000 | 72,004 | 134.1 G | 132.3 G | 7.69× | 16.7 | 761 MB |
| span (view and record parameters) | 500 | 4,508 | 5.85 G | 4.03 G | | 0.42 | 89 MB |
| | 2,000 | 18,008 | 27.02 G | 25.20 G | 6.25× | 2.27 | 210 MB |
| | 8,000 | 72,008 | 253.5 G | 251.7 G | 9.99× | 29.6 | 894 MB |

A two-term model fitted to the 500 and 8,000 points predicts the 2,000 point within 2 percent:
chain `6.15 M·N + 1,300·N²` instructions, span `6.5 M·N + 3,120·N²`. The quadratic term overtakes the
linear one near 4,700 functions (about 42,000 lines of this shape).

Where the time goes at 8,000 functions (`sample <pid> 6 2` during `oak vet flat_8000.oak`; counts are
top-of-stack samples, blocked threads excluded):

```
typechecker.walkTypeVariables        1033
internal/runtime/maps.(*Iter).Next    969
runtime.rand                          234     (map iteration start)
typechecker.freeTypeVarBinders        173
internal/chacha8rand.block             38
runtime.mapIterNext                    26
typechecker.typeVarsIn                 21
... everything else                   < 80 in total
```

About 95 percent of the checker's on-CPU samples are in this one path; the call graph shows
`checkVariableDeclaration → GeneralizeWithFacts → Generalize / makeMonomorphicSchemeInEnv →
freeTypeVarBinders → maps.(*Iter).Next`.

Head: `chain_500` 5.26 G, `chain_2000` 19.78 G (5.2× net).

**Why it matters.** `oak vet` on a 72,000-line program takes 134 to 254 G instructions (17 to 30 CPU
seconds as measured) and close to 1 GB. Extrapolating the fit to 100,000 lines of the simplest shape
gives about 230 G instructions for the check alone (extrapolated, not measured). No "100k lines under
N seconds" promise is possible while the cost grows with the square of the size. Because the build is
one flat program (`docs/spec/83-modules.md:42`), the walk should also cover every imported
declaration, so a small program pays for the size of what it imports; the 13 percent share seen in the
`import(std)` profile of F4 is consistent with that, but I did not isolate it. The
semantics-preserving first step is three lines: return early when `typeVarsIn(typ)` is empty.

### F2. Lowering and C emission are superlinear for programs made of leaf functions

**Severity: high. Growth CONFIRMED (two shapes, reproduces at head); cause SUSPECTED.**

"Emit minus vet" is the instruction count of `oak build --emit-c` less that of `oak vet` on the same
file:

| Shape | 500 | 2,000 | 8,000 | Growth per 4× |
| --- | ---: | ---: | ---: | --- |
| chain (no leaf functions) | 0.74 G | 3.10 G | 12.1 G | 4.2×, 3.9× (linear) |
| flat (all leaf functions) | 1.73 G | 11.07 G | 107.8 G | 6.4×, 9.7× |
| span (all leaf functions) | 2.24 G | 18.48 G | not run | 8.3× |

`oak build --emit-c flat_8000.oak` costs 241.9 G instructions and 30.5 CPU seconds, of which 108 G is
after the check. Head: `flat_500` 7.20 G, `flat_2000` 31.2 G in total.

The two slow shapes differ from the linear one in two ways at once: their functions call nothing (so
they are candidates of the source inliner, `compiler/inline.go:156-165`, which runs up to eight rounds
over the program) and `main` reaches only two of them. I did not separate the two or profile it. A CPU
profile of `oak build --emit-c flat_8000.oak` would confirm the cause.

**Why it matters.** A standard library is mostly small leaf functions. Together with F1, the front end
needs 242 G instructions for 72,000 lines, six to seven times the C compiler's cost at `-O1` on the
output (4.6 CPU seconds against 30.5).

### F3. Every `oak` invocation spends about 1.8 G instructions before `main` runs

**Severity: medium. CONFIRMED. Reproduces at head.**

`stdlib/source.go:385` builds the flat `import(std)` text in a package-level `var Source = ...`,
applying ten regular expressions and a 41-pair string replacer to about 1 MB of embedded source at
process start, whatever the command.

```
$ GODEBUG=inittrace=1 $OAK version 2>&1 | grep oak/stdlib
init github.com/SCKelemen/oak/stdlib @7.5 ms, 164 ms clock, 6834016 bytes, 3888 allocs
$ GODEBUG=inittrace=1 $OAK_HEAD version 2>&1 | grep oak/stdlib
init github.com/SCKelemen/oak/stdlib @1.4 ms, 195 ms clock, 6853432 bytes, 3849 allocs
```

| Command | Instructions (min / median / max of 3 to 5) | CPU s | Peak RSS |
| --- | --- | ---: | ---: |
| `oak version` | 1,818 / 1,827 / 1,829 M | 0.11 | 32.5 MB |
| `oak help` | 1,816 / 1,821 / 1,826 M | 0.11 | 32.4 MB |
| `oak fmt chain_2000.oak` (18,000 lines) | 1,829 / 1,842 / 1,845 M | 0.12 | 33.5 MB |
| `oak test --list` | 1,827 / 1,829 / 1,854 M | 0.12 | 33.3 MB |
| `oak-head version` | 1,817 / 1,822 / 1,826 M | 0.12 | 32.6 MB |

Formatting 18,000 lines costs 20 M instructions; starting the process costs ninety times that.

**Why it matters.** A 1.0 latency promise for `oak fmt` on save, shell completion, the language
server's start, or hello world starts 1.8 G instructions in debt (0.11 CPU seconds as measured here;
the initializer's clock time under load was 164 and 195 ms). Computing `Source` lazily, or at build
time with `go generate`, removes it.

### F4. A warm build re-runs the whole front end, and importing the standard library costs up to 27 G instructions per build

**Severity: high. CONFIRMED (measured; `cbuild.go:175`). Reproduces at head by inspection.**

The build cache is keyed on the emitted C text (`buildcache.Key("oak-exe-v2", ..., code, ...)`), so a
cache hit skips only the C compiler. Nothing caches the checked standard library; the whole program is
resolved "into one flat program before type checking" (`docs/spec/83-modules.md:42`).

Median of five runs each (full table in Appendix A, A1):

| Program (lines of user code) | Front end, `--emit-c` | `oak build`, cache off | `oak build`, cache hit | Front-end CPU s | `cc -O1` CPU s | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `main` only (3) | 1.82 G | 1.84 G | 1.83 G | 0.12 | 0.08 | 35 MB |
| hello, `import("host")` (6) | 5.13 G | 5.23 G | 5.20 G | 0.47 | 0.11 | 125 MB |
| `import("strings")`, one call (6) | 12.67 G | 14.08 G | 14.03 G | 1.08 | 0.46 | 141 MB |
| `import("json")`, one call (6) | 16.52 G | 18.20 G | 18.01 G | 1.31 | 0.55 | 135 MB |
| `import(std)`, empty `main` (5) | 28.60 G | 28.78 G | 28.59 G | 2.45 | 1.19 | 244 MB |

Checking alone (`oak vet`) is 5.04, 10.66, 12.20 and 18.76 G for the four importing programs. The
repository's own quiet-machine numbers agree in magnitude: 0.88 s and 1.34 s to emit C for a
`strings`-importing and a `json`-importing program on an EPYC 9V74
(`docs/notes/syntax-walk-performance-2026-10.md`).

A one-second `sample` window in the middle of the `import(std)` compile put about 70 percent of
on-CPU top-of-stack samples in the reflection-based syntax walker and its metadata lookups
(`compiler.walkSyntax` at `compiler/inline.go:861`, `reflect.Value.Field`, and
`sync.HashTrieMap.Load`, which is the `sync.Map` field-plan cache added in October at
`compiler/inline.go:843-847` and the single hottest symbol),
and about 13 percent in the generalization path of F1. That is one window and top-of-stack only, so
the split over the whole compile is SUSPECTED.

Garbage collection is a measurable part of it. With `GOGC=off` the hello-world front end retires
3,706 M instructions instead of 5,156 M (28 percent fewer) and peaks at 553 MB instead of 125 MB: the
compiler allocates more than half a gigabyte to compile six lines that import `host`.

**Why it matters.** The front end, not the C compiler, is the largest compile-time cost today: twice
the C compiler's CPU for every program above. An unchanged program that imports `std` costs 2.3 to 2.5
CPU seconds on every `oak build`, `oak run` and `oak test`. "Hello world under 300 ms warm" cannot be
met while the warm path does everything except invoke `cc`.

### F5. Nothing unused is eliminated; one linker flag removes 96 percent of an empty `import(std)` binary

**Severity: medium (high for small targets). CONFIRMED. Reproduces at head.**

The flat standard library is emitted as 460 function definitions with external linkage, plus 36
`extern inline` helpers (`OAK_INLINE`); the binary has 498 global and 116 local text symbols. The link
line carries no dead-stripping flag (`cbuild.go:96`; `toolchain/toolchain.go` has none either).

```
$ cat emptystd.oak
import(std)

main: (): i32 {
  0
}
$ OAKCACHE=off $OAK build -o emptystd.bin emptystd.oak; stat -f %z emptystd.bin; nm emptystd.bin | grep -c ' [Tt] '
397840
614
$ OAKCACHE=off $OAK build --emit-c -o emptystd.c emptystd.oak
$ cc -std=c99 -ffp-contract=off -Wno-parentheses-equality -O1 -Wl,-dead_strip -o emptystd.ds emptystd.c
$ stat -f %z emptystd.ds; nm emptystd.ds | grep -c ' [Tt] '
16840
2
```

| Program | `oak build` (bytes, text symbols) | Same C with `-Wl,-dead_strip` |
| --- | ---: | ---: |
| `main` only | 16,888 (3) | |
| hello, `import("host")` | 52,456 (48) | 50,200 (3) |
| `import("unicode")`, one call | 135,408 (52) | 16,888 (2) |
| `import("strings")`, one call | 196,128 (225) | 33,592 (3) |
| `import("json")`, one call | 200,376 (288) | 16,888 (2) |
| `import(std)`, empty `main` | 397,840 (614) | 16,840 (2) |
| `import(std)` with a derived JSON decoder | 415,344 (629) | 51,496 (23) |

In the 398 KB binary, constant tables (`__const`, the Unicode data) are 242 KB and code is 97 KB. Head:
397,840 bytes and 614 symbols; 16,848 with the flag.

**Why it matters.** It confirms the `stdlib-text` and `targets-rv64-cross` observations and gives the
cause and the cheapest fix. On ELF targets the equivalent is `-ffunction-sections -fdata-sections
-Wl,--gc-sections`.

### F6. The default optimization level leaves 4× to 10× on the table, and no published number is measured at it

**Severity: high (a CLI default that will be frozen). CONFIRMED. Reproduces at head.**

This verifies `optimizer.md` F10 with different kernels. `oak help build`: "`--opt` C compiler
optimization level 0..3 (env OAKOPT; default 1)". Every harness overrides it:
`benchmarks/kernels/run.py:90` and `benchmarks/json/run.py:62` use `-O3 -DNDEBUG`,
`benchmarks/stdlib/run.py:65` uses `-O2`. `oak test` has no `--opt` flag at all
(`testrunner/native.go:196` fixes `-O1 -g`).

The repository's own `sum` kernel shape (`benchmarks/kernels/oak/kernels.oak:29-37`), 8,192 elements,
60,000 rounds, one element rewritten per round so the call cannot be hoisted:

```
bench_sum: (v: []u64): u64 {
  total: u64 = 0
  i: u32 = 0
  while i < len(v) {
    total = total + v[i]
    i = i + u32(1)
  }
  total
}

main: (): i32 {
  data: [8192]u64
  acc: u64 = u64(0)
  round: u32 = u32(0)
  while round < u32(60000) {
    true ? {
      dst: [*]u64 = span(&data)
      dst[round & u32(8191)] = u64(round) * u64(2654435761)
    }
    true ? {
      src: []u64 = view(&data)
      acc = acc + bench_sum(src)
    }
    round = round + u32(1)
  }
  i32_bits_u32(u32_trunc_u64(acc & u64(127)))
}
```

| Benchmark | Default (`-O1`) | `--opt 2` | Default / `--opt 2`, instructions | CPU s, default → `--opt 2` |
| --- | ---: | ---: | ---: | --- |
| `sum` (above) | 2,470 M | 626 M | 3.9× | 0.19 → 0.04 |
| byte scan (`bytes.find` + `bytes.equal`, F8) | 17,065 M | 1,650 M | 10.3× | 1.00 → 0.06 |
| integer reduction (`sum += (i*i) ^ (i >> 3)`) | 2,413 M | 1,912 M | 1.26× | 0.20 → 0.09 |
| Collatz step count (branchy) | 3,032 M | 3,036 M | 1.00× | 0.48 → 0.49 |
| FNV-1a over a view | 2,379 M | 2,373 M | 1.00× | 0.57 → 0.58 |

Head: byte scan 17,063 M against 1,652 M. What `-O2` costs at compile time: the C compiler's CPU on
the emitted flat standard library (16,617 lines) is 0.37 s at `-O0`, 1.20 s at `-O1`, 1.50 s at `-O2`
and 1.66 s at `-O3`; on the `strings` program 0.21, 0.49, 0.60 and 0.64 s. That is 22 to 25 percent
more C-compile time, about 8 percent of the whole build.

**Why it matters.** `BENCHMARKS.md` reports `sum` at 1.02× of Rust; a user who runs `oak build` gets a
binary about four times slower than that row. The spec defends the default on principle
(`05-ergonomics-and-cost.md:197-199`: autovectorization "is not something a program may depend on"),
but the published evidence for "very good performance" rests entirely on levels the default does not
use. The default is part of the CLI surface the freeze covers.

### F7. A native build of a 20-line program costs 11× to 35× the C path's instructions and 1.6 to 2.75 GB, and the verdict cache lives in the temporary directory

**Severity: high if native is to be a default or recommended path, medium as an opt-in. CONFIRMED at
the snapshot; not re-run at head (the coordinator asked for no further native builds under memory
pressure; `compiler/verdict_cache.go` is unchanged at head).**

```
import("hash")
import("strings")

parsed_or_zero: (result: Result[u64, strings.TextParseError]): u64 = result ? | .Ok(v) => v | .Err(e) => u64(0)

main: (): i32 {
  data: [64]u8
  digest: [32]u8
  src: []u8 = text_literal("12345678901234567890")
  ok: Bool = strings.utf8_validate(src)
  n: u64 = parsed_or_zero(strings.text_parse_u64(src, u32(10)))
  crc: u32 = hash.crc32c(src)
  true ? {
    out: [*]u8 = span(&digest)
    hash.sha256(src, out) ? { n = n + u64(1) }
  }
  ok ? i32_bits_u32(crc & u32(63)) + i32_bits_u32(u32_trunc_u64(n & u64(63))) | 1
}
```

```
$ OAKCACHE=off /usr/bin/time -l $OAK build -o natmix.c.bin natmix.oak
$ OAKCACHE=off /usr/bin/time -l $OAK build --native --verify-fresh -o natmix.nat.bin natmix.oak
$ OAKCACHE=off /usr/bin/time -l $OAK build --native -o natmix.nat.bin natmix.oak     # twice
```

| Program | C path | `--native --verify-fresh` | `--native`, verdicts cached |
| --- | --- | --- | --- |
| `natmix.oak` above (48 native bodies) | 16.8 G instr, 2.0 CPU s, 141 MB | 186.1 G, 27.7 CPU s, 1,637 MB (footprint 1,618 MB) | 57.4 G on the second cached run |
| `examples/stdlib_strings.oak` (22 lines) | 28.7 G, 3.7 CPU s, 243 MB | 1,002.8 G, 255 CPU s, 2,751 MB (footprint 2,633 MB) | not run |
| `examples/stdlib_builder.oak` (11 lines) | 28.7 G, 3.6 CPU s, 245 MB | 36.0 G, 4.6 CPU s, 247 MB | 34.9 G |

So: 11× instructions and 12× memory for the first program, 35× and 11× for the second, and 3.4× even
when every verdict is cached. The first non-fresh run after `--verify-fresh` cost 189 G again, so a
`--verify-fresh` build does not populate the cache. Both binaries return the same exit code (76).

The verdict cache is `filepath.Join(os.TempDir(), "oak-verify-cache")`
(`compiler/verdict_cache.go:59`), outside `OAKCACHE`, keyed on the compiler executable's size and
modification time rather than its contents (`verdict_cache.go:71-77`). The operating system clears
that directory on its own schedule, at which point the cold cost returns.

**Why it matters.** The teammate's digest reports 43 minutes for 964 bodies of the solver. This shows
the same multiplier at the scale of a first program: a trillion instructions (255 CPU seconds as
measured) and 2.75 GB to build a shipped 22-line example. `prover-performance` owns the validator; what a user needs from
1.0 is a stated budget and a cache that survives.

### F8. `bytes.find` and `bytes.equal` are scalar byte loops, about 14× the instructions of `memchr`/`memcmp`, at every optimization level once out of line

**Severity: medium. CONFIRMED. Reproduces at head.**

The driver (`scan2.oak`, in full) rewrites one byte of two 64 KiB buffers per round, then runs
`bytes.find` (needle in the last position) and `bytes.equal`, 20,000 rounds:

```
import("bytes")

found_at: (r: Option[u32]): u32 = r ? | .Some(i) => i | .None => u32(0)

main: (): i32 {
  a: [65536]u8
  b: [65536]u8
  true ? {
    da: [*]u8 = span(&a)
    db: [*]u8 = span(&b)
    i: u32 = u32(0)
    while i < len(da) {
      da[i] = u8_trunc_u32((i * u32(131) + u32(7)) & u32(127))
      db[i] = u8_trunc_u32((i * u32(131) + u32(7)) & u32(127))
      i = i + u32(1)
    }
    da[u32(65535)] = u8(200)
    db[u32(65535)] = u8(200)
  }
  total: u64 = u64(0)
  round: u32 = u32(0)
  while round < u32(20000) {
    true ? {
      da: [*]u8 = span(&a)
      db: [*]u8 = span(&b)
      k: u32 = round & u32(32767)
      da[k] = u8_trunc_u32(round & u32(127))
      db[k] = u8_trunc_u32(round & u32(127))
    }
    true ? {
      va: []u8 = view(&a)
      vb: []u8 = view(&b)
      total = total + u64(found_at(bytes.find(va, u8(200))))
      bytes.equal(va, vb) ? { total = total + u64(1) }
    }
    round = round + u32(1)
  }
  i32_bits_u32(u32_trunc_u64(total & u64(127)))
}
```

| Variant | Instructions | CPU s |
| --- | ---: | ---: |
| Oak default (`-O1`) | 17,065 M | 1.00 |
| Oak `--opt 2` / `--opt 3` | 1,650 M | 0.06 |
| Oak `--native` | 19,683 M | 1.02 |
| C, same loops, `-O1` | 17,064 M | 0.99 |
| C, same loops, `-O2`, inlinable | 1,651 M | 0.06 |
| C, same loops, `-O2`, `noinline` | 17,064 M | 0.99 |
| C, libc `memchr` + `memcmp`, `-O2` | 1,242 M | 0.06 |

The `-O2` speed exists only because clang inlines the scan into a caller that owns a fixed-size array
and can then vectorize an early-exit loop (`_oak_main` at `-O2` contains `cmeq.16b` and `umaxv.16b`;
at `-O1` it contains no vector instruction). The out-of-line function, which is what any caller
holding a view of unknown origin gets, is the same six-instruction-per-byte loop at `-O2` as at `-O1`:

```
_oak_bytes__find:            ; clang -O2
	cbz	w1, LBB19_5
	mov	x8, #0
	mov	w9, w1
LBB19_2:
	ldrb	w10, [x0, x8]
	cmp	w10, w2
	b.eq	LBB19_6
	add	x8, x8, #1
	cmp	x9, x8
	b.ne	LBB19_2
```

`benchmarks/native/README.md` ("Byte search and equality on ARM64") reports 982 ns for a 4,096-byte
miss, about one byte per cycle, and validates each result against `memchr`/`memcmp` without ever
reporting their time. The performance checklist's first rule is to name the golden implementation.

**Why it matters.** These are the primitives under `strings`, `json` and every parser. The API can
stay; the bodies need the portable vector vocabulary the scanning benchmark already uses.

### F9. Gate G9 is unmet: no benchmark gates anything, and the one threshold in CI measures Node start-up

**Severity: high. CONFIRMED.**

- `json-benchmark.yml` and `stdlib-benchmark.yml` upload artifacts and compare nothing against a
  limit. `benchmarks/json/compare.py` prints a ratio and exits 0; the stdlib workflow says "never gate
  a merge"; the checklist says "explicitly not a gate" (`docs/checklists/performance.md:829-834`).
  G9 asks for "regression thresholds in CI".
- The one threshold is `examples/checkpoint/qualify-reactor.mjs:79-81`: the repeated WASI read p50
  must be at most a quarter of a fresh Node process's p50. The recorded values are 0.124 ms against
  80.9 ms on macOS and 0.043 ms against 56.2 ms on Linux (`benchmarks/checkpoint/README.md`), a margin
  of 650× to 1,300×. It would pass if Oak's generated code became a hundred times slower.
- No workflow runs any of the 36 Go benchmark functions in the tree: no workflow passes `-bench`, and
  outside the two benchmark workflows the only mention of a benchmark under `.github/workflows` is
  `testing.yml:22-23`, which runs unit tests of one harness.
- Hosted macOS runners are too noisy for wall-clock thresholds. In run 46186445169 (2026-11-28), on
  `macos-15` simdjson, whose code did not change, was 1.44× slower in the second process than in the
  first, and the nine paired Oak/simdjson ratios in one process ranged from 0.58 to 1.01. On
  `ubuntu-latest` in the same run the nine ratios were 1.016 to 1.030 and the drift 1.017.
- The queue. That run's macOS job waited 73 minutes for a runner and then ran for two. Of the last 200
  runs of each workflow, pushes to `specification` were cancelled before finishing 18 of 62 times
  (JSON), 17 of 62 (stdlib) and 38 of 48 (checkpoint, which holds the only threshold).
- The JSON workflow's "paired baseline" is pinned to `661e614e` from 2026-09-09, so its `oak_speedup`
  compares against a compiler eleven weeks old and cannot detect a regression introduced by a pull
  request.

**Why it matters.** Compile time, binary size and compiler memory are measured nowhere (the checklist
marks "Code size and compile time tracked" as "not stated"). F1 to F5 are regressions-in-waiting that
no check would have caught. Appendix C proposes the gate.

### F10. Published performance claims are stale, and one section contradicts another

**Severity: medium. CONFIRMED.**

- `BENCHMARKS.md` calls the JSON table "the latest": 1.13× of simdjson on M1 and 1.40× on EPYC, after
  "three optimization passes". `benchmarks/json/RESULTS.md` records a tenth pass at 0.76× (record) and
  0.885× (event) on 2026-09-13, and CI on 2026-11-28 measured 1.03× on EPYC.
- Its native-backend paragraph (2026-09-14: 1.1× to 1.9× behind, reductions 3.2× to 3.4× behind) was
  superseded three days later by `benchmarks/kernels/RESULTS.md` ("every kernel is within a fifth of
  the C backend").
- "What is not measured yet" lists the page-probe, dispatch, bitmap and tiled kernels that the
  "Workload shapes" table in the same file measures.
- The kernel tables date from 2026-09-11 and 12; the file's tables last changed on 2026-09-14, and
  497 commits have landed since 2026-09-18. The Rust column cannot be regenerated on the maintainer's
  machine: the 2026-09-17 results note that `rustc` aborts at start-up and the harness "reports and
  skips" its rows, so a comparison can disappear without failing anything.
- The stdlib harness covers 9 of the 56 importable packages (`benchmarks/stdlib/run.py:18`): no
  `float`, `bytes`, `unicode`, `path`, `url`, `grapheme`, and JSON only through one decode schema.
  `stdlib-text.md` found float conversion about 11× slower than Go; no harness would show it.
- All kernel and JSON rows are at `-O3`, which `oak build` never uses by default (F6).

The scripts do exist and record revision, flags and host, so a reader can rerun them; I did not.

### F11. Two thirds of the standard library's indexed accesses still carry a run-time check, and nothing tells a user which

**Severity: medium. CONFIRMED (counts identical at head).**

In the C emitted for `import(std)`: 685 checked accesses (calls to `oak_view_index_*`,
`oak_span_index_*`, `oak_span_store_*` and `oak_text_index_*`, counted with `grep -o`; the largest
groups are `oak_view_index_u8` with 249 and `oak_span_store_u8` with 190) against 301 unchecked
`.base[ ` accesses. `oak vet` lists discipline warnings but not the accesses that stay checked; no
flag or attribute asserts that a function is free of them; a search of the spec for a guaranteed
elision set or for trap timing finds nothing (`docs/spec/50-borrowing.md:1147`: "elision is the
reward", `STATUS.md:108`: "implemented subset"). A small probe shows how open-ended the set is:
`src[at / u32(2)]` under `while at < len(src)` stays checked.

**Why it matters.** The performance of a 1.x program depends on an unspecified, growing set of facts.
A checker change that loses one silently makes programs slower, and neither the user nor the gate can
see it. Issue #171 (hoisting) cannot be designed until the spec says whether a trap may be raised
earlier than the access that fails.

### F12. Generated-code details that will be awkward to keep (low)

**CONFIRMED by reading the emitted C.** `Bool` is a C `enum`, four bytes, including in arrays and
record fields (`docs/spec/94-assembler.md:2818` says so explicitly). Unproven accesses trap through
`oak_view_index_u8` with no source location, unlike assertions. Every Oak function that is not a
forced-inline helper is emitted with external linkage (460 in the flat standard library), which is
what defeats F5 and forces an out-of-line copy of each. No `restrict`,
`cold` or `noreturn` reaches the C compiler although the borrow checker knows spans do not alias.
`buildcache.CompilerIdentity` hashes the C compiler's executable on every build.

### Generated code for one hot function (question 3)

`fnv1a: (src: []u8, seed: u64): u64` with the loop `acc = (acc ^ u64(src[at])) * u64(1099511628211)`.

Emitted C:

```c
u64 oak_fnv1a( oak_view_u8 src, u64 seed ) {
    u64 acc   = seed  ;
    u32 at   = ((u32)( 0 ))  ;
    while ( at < ((u32)( src ).len)   ) {
      acc     = oak_mul_u64( ( acc ^ ((u64)( ( src ).base[ at ] )) ), ((u64)( 1099511628211 )) )    ;
      at     = oak_add_u32( at, ((u32)( 1 )) )    ;
    }
    return acc  ;
}
```

Native lane (`OAK_NATIVE_DUMP=1`), "1 element guard(s) elided", "proven equal to its Oak body":

```
  bind x0, w1 = src
  bind x2 = seed
head_1:
  movz x15, #435
  mov x3, x2
  mov w4, wzr
  movk x15, #256, lsl #32
  cmp w4, w1
  b.hs done_5
loop_4:
  ldrb w9, [x0, w4, uxtw]
  add w4, w4, #1
  eor x10, x3, x9
  mul x3, x10, x15
  cmp w4, w1
  b.lo loop_4
```

clang `-O2` on the emitted C: `ldrb w10, [x0], #1; eor; mul; subs x8, x8, #1; b.ne` (five instructions,
post-indexed load, count-down).

- **Bounds checks**: elided in both lanes from the loop guard. Good.
- **Calling convention**: the view travels as pointer and 32-bit length in two registers; an
  `Option[u32]` returns packed in `x0`. Good. External linkage on everything is the weak point (F12).
- **Arithmetic**: wrapping `+` and `*` go through `static inline` helpers that compute in unsigned
  64-bit and truncate; they vanish at `-O1`. Shifts and division carry a trap test that folds away for
  constant counts.
- **Inlining**: private leaf helpers are forced inline (`OAK_INLINE`); the rest is left to the C
  compiler, which at the default `-O1` inlines little. There is no author-level control.
- **Vectorization**: none is expressed by Oak on the C path; it happens only if clang does it at
  `-O2` or above, and then only where it can prove the whole range readable (F8). The native lane
  vectorizes integer reductions it can prove (`sum`), not early-exit scans.
- **Native against C at `-O2`, instructions**: FNV 1.00×, `sum` 1.20×, Collatz 1.29× (1.67× in CPU
  seconds), integer reduction 1.89×, byte scan 11.9×.

---

## 4. Freeze risks

| Surface | Today | Why it is painful to keep | Decision needed | Recommendation |
| --- | --- | --- | --- | --- |
| Default `--opt` / `OAKOPT` | 1 for `build`, `run`, `install`; `oak test` fixed at `-O1 -g`, no flag | 4× to 10× behind `--opt 2` on loops the C compiler would vectorize (F6); published numbers use `-O3` | What the default build is, and what the mode vocabulary is, before the CLI freezes | Default `--opt 2` for `build` and `install`; keep 1 for `run` and `test`; add `--opt` to `oak test`; say in the spec that `--opt` is an abstract level so it can mean something on the native lane (`90-backend.md` section 16 rule 5 currently pins it to "the C compiler's level, never Oak's") |
| Bounds-check contract | Unproven access traps; proven access is unchecked; the proven set is "the implemented subset" | No guaranteed set, no report, no assertion (F11); performance is an implementation accident | Whether any elision is normative, and how a program observes or requires it | Make a small set normative (the canonical counted loop, constant-offset windows under a wrap-free guard, masked index); add `oak vet --checks`; reserve an attribute or `forbids` spelling for "no run-time checks in this function" now (issue #113 covers attribute syntax stability) |
| Trap timing | Unspecified | If traps are precise, checks can never be hoisted out of loops or loops with checks vectorized (#171); loosening later changes observable behavior | Whether a trap may fire earlier than the failing access | Specify that a trap may be raised early provided no extern call, volatile or device write, or I/O effect that precedes the failing access in source order is skipped. Tightening later is compatible; loosening is not |
| Integer semantics | `+ - *` wrap, `/ %` trap on zero, shifts trap at count ≥ width (`20-types.md` section 11.1) | Fine for speed (unsigned C arithmetic; helpers vanish). Variable shifts carry a compare and branch and block vectorization unless the count is proven in range | Confirm, and say that a proven count elides the test | Keep as specified; treat shift-count and divisor proofs like extent facts |
| Layout | `Bool` is a 4-byte C enum; views and spans are pointer plus `u32` length; lengths and indices are `u32` | `[N]Bool` is four times larger than needed; changing size later breaks `size_of`, FFI and stored layouts. A single view cannot exceed 2^32 − 1 elements | `Bool`'s size; whether `u32` lengths are final (the type-system and standard-library reviewers own the second) | Make `Bool` one byte before the freeze, or state that its size is unspecified outside declared representations |
| Floating point | No reassociation, no contraction, grouping is the parse tree (`20-types.md` section 11.3.3) | Float reductions can never be auto-vectorized | None; this is deliberate and has an escape (declared laws, explicit vectors) | Keep; make sure the `laws { associative }` consumer exists on the C path before promising it |
| Whole-program, one translation unit (`83-modules.md:42`) | Stated as a design principle | Read as a guarantee, it rules out separate compilation and per-package caching, the only durable fix for F4 | Whether it is normative | Reword as an implementation note; keep "privacy is static" as the normative part |
| Flat `import(std)` | 27 G instructions, 245 MB and 398 KB for an empty program | If the flat surface is in the v1 cut, every user of it pays this until per-package caching exists | Already an open decision (c) | From the performance side: do not freeze it as a supported import; keep it as a deprecated compatibility spelling |
| `utf8_decode` and similar per-item `Result` APIs | `Result[TextScalar, TextError]` by value per scalar | `benchmarks/stdlib/RESULTS.md` attributes the 1.6× gap to Go to this shape | Whether batch or sentinel variants belong in the v1 cut | They can be added later (additions, not changes); no need to gate on them |

---

## 5. Gaps against a 1.0 user's expectations

| Gap | Can it be added compatibly after 1.0? |
| --- | --- |
| Any reuse of front-end work between builds: an unchanged program, the standard library, or a package (F4) | Yes, it is not a language change. A whole-program source-hash cache is needed before 1.0 for the latency promise; per-package caching can follow |
| Build modes (debug and release), and `oak test` at release level | Flags can be added; the default cannot be changed quietly, so decide it now |
| Dead-code elimination and a size-oriented build (F5) | Yes, and it is a one-line change today |
| A way to see where compile time goes (`--timings` or an `OAK_STATS` line like the solver's `OAK_SOLVER_STATS`) | Yes; the gate in Appendix C needs it |
| A report of residual run-time checks and a way to forbid them (F11) | Yes if the attribute syntax is reserved before the freeze |
| Vectorized byte primitives (F8) | Yes, same API |
| Non-aliasing, `cold` and branch hints passed to the C compiler; link-time and profile-guided optimization | Yes |
| Parallel front end (not measured: under this load, CPU and wall time cannot show how many cores the front end uses) | Yes |
| Benchmarks for the 47 unmeasured packages, JSON encoding, float conversion, and against the golden implementations the checklist names (simdutf for UTF-8, `memchr` for search, the reference BLAKE3) | Yes, but measure the v1 package cut before freezing its API |
| Native build cost a user can live with, and a persistent verdict cache (F7) | Yes; until then native should stay opt-in |
| x86 hardware hash units (CI on EPYC, 2026-11-28: `crc32c` 45× and `sha256` 6.5× of Go's) | Yes; x86 is not tier 1 |

---

## 6. Debt and maintainability

- **Reflection on the hot path.** `compiler/inline.go:845-887` walks syntax trees with `reflect`; a
  `sync.Map` of field plans added in October is now the hottest symbol in an `import(std)` compile.
  Generated visitors would remove both.
- **Two spellings of the standard library.** Real packages plus a flat prelude derived by regular
  expressions at process start (`stdlib/source.go:385-560`): start-up cost (F3), double compile cost,
  and a rename table to keep in step.
- **Three harnesses, three flag sets, none the product's.** Kernels and JSON at `-O3`, stdlib at
  `-O2`, `oak build` at `-O1`. Each `run.py` has its own schema.
- **`benchmarks/native/README.md` is a 2,669-line lab notebook** in reverse-chronological fragments;
  current and superseded results are not distinguishable without reading all of it.
- **`BENCHMARKS.md` is maintained by hand** and lags its own data (F10). `docs_tables_test.go` checks
  spec tables only.
- **Benchmark workflows trigger on every push touching `compiler/`, `codegen/` or `stdlib/`** and are
  cancelled in the queue a quarter of the time; the JSON baseline SHA is stale (F9).
- **36 Go benchmarks that nothing runs**, including `BenchmarkCompileWithSyntaxWalk`, the only
  compile-time benchmark.
- **A benchmark-design trap worth a guard**: my first byte-scan reference in C ran in 12 M
  instructions because clang hoisted a pure call out of the loop. Each harness should perturb its
  input between rounds or pass results through a sink; I did not check whether `runner.c` does.

---

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| PERF-1 | Make generalization independent of scope size | F1 | On the chain, flat and span generators, `oak vet` instructions net of start-up (or a counter of schemes visited) satisfy `cost(2000) ≤ 4.4 × cost(500)` and `cost(8000) ≤ 4.4 × cost(2000)`; first step is an early return in `freeTypeVarBinders` when the type has no variables, then level-based generalization | S | P0 | |
| PERF-2 | Find and remove the superlinear step in lowering and emission | F2 | Profile `oak build --emit-c flat_8000.oak`; "emit minus vet" at 8,000 leaf functions ≤ 4.4× that at 2,000 | S to M | P0 | PERF-1 |
| PERF-3 | Compute the flat standard library text lazily or at build time | F3 | `GODEBUG=inittrace=1 oak version` shows no initializer above 1 ms; `oak version` ≤ 150 M instructions | S | P0 | |
| PERF-4 | Skip the front end when nothing changed | F4 | Second `oak build` of an unchanged hello world retires ≤ 500 M instructions and never parses the standard library; key covers every input file, the compiler's identity, target and flags; `OAKCACHE=off` disables it | S to M | P0 | PERF-3 |
| PERF-5 | Cache the checked standard library per compiler build | F4 | Front end for `import("strings")` hello ≤ 3 G instructions after the first build; then per-package results | L | P1 | PERF-4 |
| PERF-6 | Eliminate unused code | F5 | On darwin/arm64 and linux/arm64, an empty `import(std)` program is within 1 KB of an empty program; a `link_cli_test.go` case asserts the text-symbol count; freestanding objects get function and data sections | S | P0 | |
| PERF-7 | Decide the default optimization level and expose it everywhere | F6 | Decision recorded in `115-tooling.md`; `oak test --opt N` exists; every harness records the level and carries one row at the default | S | P0 | maintainer decision |
| PERF-8 | Deterministic performance gate in `ci.yml` (Appendix C, tier A) | F9 | A checked-in baseline; CI fails when a start-up, hello-world, scaling-ratio, binary-size, symbol-count or residual-check metric exceeds it without a baseline change in the same pull request | M | P0 | PERF-1, 3, 6 land first so the baseline is not born red |
| PERF-9 | Nightly wall-clock run on tier-1 hardware with a public results page (tier B) | F9, G9 | One scheduled workflow, never cancelled; results appended to a data branch; a page shows each metric over time; push and pull-request triggers removed from the two benchmark workflows | M | P0 | PERF-8 |
| PERF-10 | Generate `BENCHMARKS.md` from result files | F10 | A test fails when the document's tables differ from the newest results JSON; the stale sections are gone; a missing Rust or Go twin fails the harness instead of dropping rows | S | P1 | |
| PERF-11 | Budget and cache for native validation | F7 | Verdict cache under `OAKCACHE`, keyed on compiler content, removed by `oak clean`, written by `--verify-fresh`; a stated per-body budget; `examples/stdlib_strings.oak --native` cold ≤ 5× the C path's CPU | S (cache), L (cost) | P1 | `prover-performance` |
| PERF-12 | Residual-check report and assertion | F11 | `oak vet --checks` lists every access emitted with a run-time check, with position; a per-function assertion rejects any; the count for the standard library (685) is a ratcheted gate metric | M | P1 | attribute syntax (#113) |
| PERF-13 | Specify trap timing | F11, #171 | A paragraph in `50-borrowing.md` or `10-syntax.md` section 3d, with an end-to-end test of what may and may not be reordered | S | P0 (decision) | maintainer decision |
| PERF-14 | Vector bodies for `bytes.find`, `equal`, `compare`, `fill`, `copy_into` | F8 | Out-of-line `bytes.find` on a 64 KiB miss within 2× of `memchr` in instructions at `--opt 2` and natively; `memchr`/`memcmp` rows in the byte-scan results | M | P1 | |
| PERF-15 | Replace the reflective syntax walker with generated visitors | F4, debt | `import(std)` empty program front end ≤ 10 G instructions with byte-identical C | M | P1 | PERF-1 |
| PERF-16 | Extend the stdlib harness to the v1 package cut | F10 | Workloads for `float`, `bytes`, `unicode`, `json` (encode, general decode), `path`, `url`; golden references named per the checklist | M | P1 | v1 package cut |
| PERF-17 | One-byte `Bool` (or unspecified size) | Freeze risk | Decision in `45-representations.md`; `size_of(Bool)` test | S to M | P0 (decision) | maintainer decision |
| PERF-18 | Separate compilation | F4 | Editing one package re-checks that package and its dependents only | XL | P2 | PERF-5 |

---

## 8. Open questions for the maintainer

1. **Is the default build optimized?** Recommended: yes, `--opt 2` for `build` and `install`, with the
   principle in `05-ergonomics-and-cost.md` restated as "do not depend on it" rather than "do not
   provide it". The cost is about 8 percent of build time.
2. **Is benchmark CI a gate or not?** Recommended: both statements become true. Deterministic metrics
   gate every pull request; wall-clock numbers never block a merge but do block a release, measured on
   a dedicated machine. Reword the checklist item accordingly.
3. **Which hardware defines the 1.0 numbers?** Recommended: the hosted `ubuntu-24.04-arm` runner for
   ratio alarms, one dedicated Apple-silicon machine for absolute darwin numbers and release
   qualification.
4. **What does 1.0 promise about compile time?** Recommended: publish the budgets of Appendix D as
   targets, and make linear scaling a tested invariant.
5. **Is the native lane the default for 1.0?** Recommended: no. The C path is the default; native is
   opt-in until a validated build costs at most 5× the C path cold and 1.5× warm.
6. **May a trap fire early?** Recommended: yes, within the limits in section 4.
7. **How large is `Bool`?** Recommended: one byte.
8. **Does `import(std)` survive into the v1 cut?** Recommended: as a deprecated spelling only.

---

## Outside my scope

- **Verdict cache trust (SUSPECTED).** `compiler/verdict_cache.go:247` calls `os.MkdirAll(dir, 0o700)`
  on a predictable path under the temporary directory and does not check who owns a directory that
  already exists. On Linux that path is `/tmp/oak-verify-cache`, shared between users; another local
  user could create it first and plant `"kind":1` ("proven") entries, and a `--verified` build would
  then report proofs it never ran. The key uses the compiler's size and modification time, not its
  contents. I did not attempt it. Owner: the verification reviewers.
- `examples/unicode/unicode.oak` and `examples/unicode/runes/runes.oak` are written in a legacy `fn`
  syntax. Owner: `examples-corpus-health`.
- **Native replacements.** Each native optimization is licensed by a Lean theorem (the `sum`
  vectorization cites `Oak.Reduction.vector16_eq`; extent facts cite `Oak.Extents`). Replacing Lean
  means re-proving those laws with `oak prove`, and the gate should then track validator cost per body
  as a first-class metric, since F7 shows it already dominates a native build.

---

## Appendix A. Measurements

All on the M4 Max described at the top; load average during each block in the last column where wall
time is shown. Probe sources, generator and raw outputs are under
`probes/performance`
(`p/` latency and size probes, `scale/` generated programs and `scaling.out`, `rt/` micro-benchmarks
and `rt.out`, `nat/` native build probes, `bin/m` the timing wrapper, `bin/gen.py` the generator).

### A1. Compiler latency (question 2a)

Five runs each. Instructions are for the `oak` process; `cc` rows give CPU seconds because the driver
forks.

| Program | Command | Instructions, min / median / max | CPU s | Wall s, range (load) | Peak RSS |
| --- | --- | --- | ---: | --- | ---: |
| `main` only | build, `OAKCACHE=off` | 1.830 / 1.838 / 1.842 G | 0.22 | 0.28 to 0.48 (97 to 101) | 42 MB |
| | build, cache hit | 1.827 / 1.833 / 1.856 G | 0.12 | 0.19 to 0.59 | 35 MB |
| | `vet` | 1.821 / 1.836 / 1.932 G | 0.12 | 0.21 to 0.32 | 34 MB |
| | `--emit-c` | 1.821 / 1.824 / 1.834 G | 0.12 | 0.21 to 0.34 | 35 MB |
| | `cc -O1` on 489 lines | | 0.08 | 0.13 to 0.24 | 42 MB |
| hello, `import("host")` | build, cache off | 5.156 / 5.232 / 5.306 G | 0.61 | 0.61 to 1.05 (108 to 119) | 123 MB |
| | build, cache hit | 5.093 / 5.196 / 5.356 G | 0.47 | 0.51 to 0.82 | 118 MB |
| | `vet` | 5.001 / 5.036 / 5.258 G | 0.46 | 0.42 to 0.62 | 128 MB |
| | `--emit-c` | 5.029 / 5.126 / 5.373 G | 0.47 | 0.43 to 0.49 | 125 MB |
| | `cc -O1` on 1,573 lines | | 0.11 | 0.14 to 0.23 | 53 MB |
| `import("strings")` | build, cache off | 13.73 / 14.08 / 15.00 G | 1.68 | 2.2 to 3.5 (206 to 223) | 139 MB |
| | build, cache hit | 13.42 / 14.03 / 14.24 G | 1.18 | 1.5 to 1.8 | 138 MB |
| | `vet` | 10.51 / 10.66 / 10.84 G | 0.89 | 1.1 to 1.3 | 142 MB |
| | `--emit-c` | 12.58 / 12.67 / 13.04 G | 1.08 | 1.3 to 1.5 | 141 MB |
| | `cc -O1` on 5,729 lines | | 0.46 | 0.63 to 1.10 | 88 MB |
| `import("json")` | build, cache off | 17.85 / 18.20 / 18.26 G | 2.14 | 2.3 to 2.9 (214 to 230) | 158 MB |
| | build, cache hit | 17.70 / 18.01 / 18.35 G | 1.54 | 1.5 to 2.1 | 164 MB |
| | `vet` | 12.05 / 12.20 / 12.53 G | 1.02 | 0.9 to 1.2 | 135 MB |
| | `--emit-c` | 16.43 / 16.52 / 16.65 G | 1.31 | 1.1 to 1.6 | 135 MB |
| | `cc -O1` on 7,762 lines | | 0.55 | 0.57 to 0.60 | 96 MB |
| `import(std)`, empty `main` | build, cache off | 28.53 / 28.78 / 28.89 G | 3.60 | 4.4 to 6.2 (138 to 188) | 247 MB |
| | build, cache hit | 28.51 / 28.59 / 28.75 G | 2.34 | 2.5 to 3.1 | 244 MB |
| | `vet` | 18.72 / 18.76 / 18.88 G | 1.54 | 1.5 to 1.7 | 224 MB |
| | `--emit-c` | 28.58 / 28.60 / 29.33 G | 2.45 | 2.6 to 3.3 | 244 MB |
| | `cc -O1` on 16,617 lines (1.12 MB) | | 1.19 | 2.4 to 3.0 | 130 MB |

`oak vet` against `oak build`: `vet` is the check alone and costs 66 to 98 percent of `--emit-c`. Split
between front end and C compiler (CPU seconds): 60/40 for the empty program, 81/19 for hello, about
70/30 for the three library-importing programs.

### A2. Scaling (question 2b)

See F1 and F2 for the tables. C compiler at `-O1` on the emitted C, CPU seconds: chain 0.84, 3.08,
12.24; flat 0.38, 1.23, 4.59 (linear). Emitted C: 367 KB, 1.42 MB, 5.64 MB for chain. Compiler peak
RSS is close to linear: about 120 KB per nine-line function. Answer: the check is not linear; emission
is linear for one shape and not for the other two; the C compile is linear.

### A3. Run time (question 2c)

Five runs each; instructions (M) and CPU seconds. Every variant of a benchmark returned the same exit
code.

| Benchmark | Oak default | Oak `--opt 2` | Oak `--opt 3` | Oak `--native` | C `-O1` | C `-O2` | C `-O3` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Collatz steps to 3,000,000 | 3,032 / 0.48 | 3,036 / 0.49 | 3,036 / 0.49 | 3,903 / 0.82 | 3,033 / 0.50 | 3,035 / 0.49 | 3,035 / 0.49 |
| `sum += (i*i) ^ (i>>3)`, 4·10^8 terms | 2,413 / 0.20 | 1,912 / 0.09 | 1,912 / 0.09 | 3,613 / 0.19 | 2,412 / 0.19 | 1,911 / 0.10 | 1,911 / 0.09 |
| FNV-1a, 64 KiB × 6,000 | 2,379 / 0.57 | 2,373 / 0.58 | 2,375 / 0.58 | 2,376 / 0.56 | 2,377 / 0.56 | 2,375 / 0.57 | 2,375 / 0.57 |
| `bytes.find` + `bytes.equal`, 64 KiB × 20,000 | 17,065 / 1.00 | 1,650 / 0.06 | 1,650 / 0.06 | 19,683 / 1.02 | 17,064 / 0.99 | 1,651 / 0.06 | 1,651 / 0.06 |
| `sum` over 8,192 `u64` × 60,000 | 2,470 / 0.19 | 626 / 0.04 | 627 / 0.04 | 750 / 0.04 | 2,470 / 0.19 | 627 / 0.04 | 627 / 0.04 |

Ratios to C at `-O2`, instructions: Oak `--opt 2` and `--opt 3` 1.00 on all five; Oak default 1.00,
1.26, 1.00, 10.3, 3.94; native 1.29, 1.89, 1.00, 11.9, 1.20.

### A4. Binary size (question 2d)

See F5. By optimization level for the empty `import(std)` program: 502,384 bytes at `-O0`, 397,840 at
`-O1`, 414,288 at `-O2`, 430,976 at `-O3`.

### A5. `oak test` (question 2e)

`examples/testing/arithmetic.oak` with its test file (one unit test, one property with 100 cases, one
fuzz target with 4), copied to the probe directory, five runs at load 182 to 191:

| Command | `oak` instructions | CPU s (all processes) | Wall s, range | Peak RSS |
| --- | ---: | ---: | --- | ---: |
| `oak test` | 3.13 G | 0.36 | 0.78 to 1.07 | 47 MB |
| `oak test --run '^TestClamp$'` | 2.95 G | 0.25 | 0.51 to 0.67 | 47 MB |
| `oak test --list` | 1.83 G | 0.12 | 0.21 to 0.31 | 33 MB |

1.82 G of each row is the start-up of F3.

---

## Appendix B. What is measured today (question 1)

| Area | Harness | Newest result in the tree | Runs in CI | Threshold | Rerunnable |
| --- | --- | --- | --- | --- | --- |
| Kernels against Go and Rust | `benchmarks/kernels/run.py` (ten kernels, C path at `-O3`, and native) | 2026-09-17, M4 Max under load | No | None | One command; builds the compiler with `go run`; Rust rows drop silently when `rustc` fails |
| JSON against simdjson | `benchmarks/json/run.py`, `compare.py` | 2026-09-13; CI artifacts nightly | `json-benchmark.yml` (push, pull request, nightly; `ubuntu-latest`, `macos-15`) | None ("not a performance gate") | Yes, with a simdjson checkout |
| Standard library against Go | `benchmarks/stdlib/run.py` (9 packages, 23 workloads, `-O2`) | 2026-09-12; CI artifacts | `stdlib-benchmark.yml`, same triggers | None ("never gate a merge") | Yes |
| Native against C | `benchmarks/native` (several drivers) | 2026-11-28 (byte scans, solver build) | Only unit tests of one harness (`testing.yml:22-23`) | None | Partly; several manual multi-step recipes |
| Literal scanning | `benchmarks/scanning/run.sh` | 2026-09-13 | No | None | Needs Homebrew Vectorscan and RE2 on arm64 macOS |
| Rings, state machines | `benchmarks/rings`, `benchmarks/state-machines` | 2026-09-13 | No | None | Not checked |
| Solver, Wasm emitter | `benchmarks/solver`, `benchmarks/wasm`, root `solver_bench_test.go`, `lrat_bench_test.go` | 2026-11-28 | No `-bench` in any workflow | None | `prover-performance` owns these |
| Checkpoint application | `examples/checkpoint/release.sh`, `qualify-reactor.mjs` | 2026-11-28 | `checkpoint.yml` (`macos-15`, `ubuntu-24.04-arm`) | Yes: repeated read p50 ≤ ¼ of a cold process's p50 (F9) | Yes |
| Compiler speed | `compiler/syntax_walk_bench_test.go` and 35 other Go benchmarks | A note from October | No | None | `go test -bench` |
| Compile time at scale, compiler memory, binary size | Nothing | | | | |

`README.md:323-326` sends readers to these files, and each result does carry a workload, revision and
toolchain. The claims are backed by scripts; they are not backed by current runs (F10) or by the
product's default flags (F6).

**Comparisons with peers (question 5).** JSON: fair as far as it goes and described honestly as "a
narrow typed workload"; it compares a decoder derived for one schema against a general on-demand
parser on documents of a few hundred bytes, where per-document set-up weighs most, and has no
large-document, float-heavy, string-heavy or encoding workload. Hashing: Oak's portable code against
hand-written Rust and Go's hardware-accelerated library, later joined by Oak's own ARM64 hardware
units (0.97× and 1.26× of Go on the M4, 1.36× and 1.45× on the hosted M1, 45× and 6.5× on x86 where
Oak has no unit); BLAKE3 has no reference at all. Scanning: fair and candid, including the table where
Vectorscan wins at 256 literals; a one-off. UTF-8 validation and byte search are compared with Go's
scalar code or not at all, never with simdutf or `memchr`. All are current to mid-September except the
CI artifacts, which nobody writes back.

---

## Appendix C. A design for gate G9 (question 6)

**Principle.** Gate on numbers that do not move unless the code moves; watch wall time without
blocking merges; block releases on wall time measured where it means something.

**Tier A: deterministic, every pull request, inside the existing `ci.yml` test job.** No new workflow
and no extra place in the queue. About a minute.

| Metric | How it is obtained on a hosted runner | Rule |
| --- | --- | --- |
| Compiler work for fixed inputs: `oak version`; hello with `host`; one-call programs importing `strings` and `json`; empty `import(std)`; `oak vet` of the largest Oak package in the tree | Work counters printed under an `OAK_STATS=1` line (schemes visited by generalization, syntax nodes visited, extent queries, C bytes emitted), plus Go's allocation counts from `testing.B`. Instruction counts where the runner exposes them, taken with `GOGC=off` (spread 0.5 percent here, against 5 percent with the collector on) | ≤ baseline + 2 percent |
| Scaling | The same counters on the three generators at 500 and 2,000 functions | `cost(2000) / cost(500) ≤ 4.4` |
| Compiler peak memory | `ru_maxrss` of the child, with the default collector (for the empty `import(std)` program the maximum over five runs was 243.5, 244.0 and 247.0 MB for three commands) | ≤ baseline + 10 percent |
| Binary size and text-symbol count: empty, hello, empty `import(std)`, `strings`, a derived JSON decoder, one freestanding object | `stat`, `nm` | ≤ baseline + 1 percent |
| Residual run-time checks in the standard library (685 today), and the native lane's proven, witnessed and trusted counts | `oak vet --checks` (PERF-12), the `--verified` burn-down | May only improve |
| Generated-code work for each kernel at the default level, `--opt 2` and native | Instruction counts from a counting run time: Callgrind on `ubuntu-24.04-arm`, or Wasmtime fuel for the WASI build (CI already installs Wasmtime 51 for the checkpoint job); for the native lane, instructions and branches per loop iteration read from `OAK_NATIVE_DUMP`, as `native-optimization-2026-09.md` already does by hand | ≤ baseline + 2 percent; Oak / C ≤ 1.05 at `--opt 2` |

The baseline is a checked-in file changed in the same pull request as the code that moves it, with the
reason in the description, the way `api-snapshot.yml` treats the API. I did not test Callgrind, fuel,
or whether hosted runners expose hardware counters; the design does not depend on the last.

**Tier B: wall time, nightly, one scheduled workflow that is never cancelled.**

- Hardware: `ubuntu-24.04-arm` hosted for ratios; one dedicated darwin/arm64 machine for absolute
  numbers. Hosted `macos-15` is out (F9).
- Method: what the harnesses already do (interleaved samples, rotating order, checksums first), nine
  or more samples, and the statistic is the ratio to a reference twin in the same run (C at `-O2`, Go,
  simdjson), which cancels machine drift.
- Rule on hosted hardware: open an issue when a ratio is more than 10 percent worse than its 14-day
  median on two consecutive nights. Never a red build.
- Rule for a release, on the dedicated machine: simdjson's `perfdiff` rule, which the checklist
  already cites: fail only when the candidate's best of seven interleaved samples is worse than the
  previous release's worst.
- Remove the push and pull-request triggers from `json-benchmark.yml` and `stdlib-benchmark.yml`; keep
  their sanitizer correctness steps in the ordinary test job.

**Benchmark set.** Compiler: the fixed inputs above plus the generators. Generated code: the ten
kernels, byte find/equal/compare, UTF-8 validation, JSON decode (both schemas), sort, float format and
parse. Size: the programs above. Prover and validator: rows from `prover-performance` (seconds and
peak memory per validated body, node counts).

**Public page.** The nightly appends one JSON file per commit to a data branch; a static page plots
each metric over time with links to the raw file and the toolchain metadata. `BENCHMARKS.md` is
generated from the newest file and a test keeps it so (PERF-10).

**The contradiction.** "Benchmark CI is explicitly not a gate" stays true for hosted wall time. G9 is
met by tier A on every pull request and tier B's release rule.

---

## Appendix D. What 1.0 should promise (question 4)

The largest compile-time costs for a user today, in order: (1) the front end re-checking the standard
library on every build (F4: 11 to 27 G instructions, twice the C compiler's CPU); (2) superlinear
checking and emission once a program passes a few thousand functions (F1, F2); (3) per-body validation
on the native path (F7: 11× to 35×); (4) the C compiler (linear, 20 to 40 percent of a small build);
(5) the fixed start-up (F3).

| Promise | Measured in this review | Proposed number | Reason |
| --- | --- | --- | --- |
| Start-up of any command | 1.82 G instructions | ≤ 150 M instructions | What remains should be the Go run time and flag parsing; `oak fmt` on save and the language server's start depend on it |
| Hello world, unchanged, second build | 5.2 G instructions; the front end runs in full | ≤ 300 ms wall on the reference machine, ≤ 500 M instructions | The edit and run loop; the work is hashing inputs and copying a cached executable |
| Hello world, first build | 5.2 G plus 0.11 CPU s of `cc` | ≤ 1 s wall | One small C compile plus a cached standard library |
| Importing the standard library | +11 to +27 G instructions on every build | Paid once per compiler installation; afterwards ≤ 1.5× the hello budget | A library the compiler ships should not be re-checked by every program |
| Scaling | 7.7× to 10× per 4× functions | Linear: ≤ 4.4× per 4×, tested up to 32,000 functions | A quadratic cannot be bounded by any number of seconds |
| 100,000 lines | Extrapolated: about 230 G instructions to check, more to emit | `oak vet` ≤ 5 s, `oak build` ≤ 30 s cold, ≤ 2 GB | Keeps a program the size of all the Oak in this repository (about 52,000 lines) under 15 s to build and 3 s to check |
| Generated code at the default level | 1.0× to 10.3× of `--opt 2` | Within 5 percent of equivalent C at `-O2` on the gate kernels | "Very good performance" has to hold for the command people type |
| Native lane | Run time 1.0× to 11.9× of C at `-O2`; build 11× to 35× cold, 3.4× warm; up to 2.75 GB | Run time ≤ 1.3× on the gate kernels; build ≤ 5× cold and ≤ 1.5× warm; ≤ 2 GB | Below this it cannot be a default |
| Binary size | Empty `import(std)`: 398 KB | Unused library code adds nothing; hello ≤ 64 KB | Tier-1 parity with C; required for the freestanding targets |
| `oak test`, small package | 0.25 to 0.36 CPU s | ≤ 1 s wall | Already close; needs a quiet-machine confirmation |
