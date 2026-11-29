# dogfood-hosted-apps: four small hosted programs written as a newcomer

Reviewer `dogfood-hosted-apps`. Snapshot `6152059b` (`$OAK`); every reproduction re-run with
`$OAK_HEAD` (`40d236d3`). Host darwin/arm64. The machine's load average was 40 to 330 for the
whole session, so wall times are upper bounds; where it matters I give CPU time.

`$WORK` is `probes/dogfood-hosted-apps`.

## 0. Bottom line

All four programs exist, pass their tests, and build for darwin/arm64, `linux/arm64` and
`wasip1/wasm32`; all four WASI modules ran under Deno's `node:wasi` and behave like the
native ones. The language core, the test runner, cross-compilation and the loop-free part of
`oak prove` were a pleasure: two of the four pure cores and two of the three platform layers
compiled on the first attempt, and the other two cores failed on defects reported below.

What stood between me and a working program was almost never the language. It was:

1. **No path from the documentation to a hosted program.** `oak doc` cannot show the standard
   library, the library guide has no signatures for arguments, streams or files and no `json`
   section, and 9 of 14 Tour snippets do not compile. I read standard-library source six times.
2. **The only file API cannot open a file for reading.** `wc missing.txt` created `missing.txt`;
   a `chmod 444` file and `/etc/hosts` cannot be read; paths stop at 63 bytes.
3. **Three compiler defects on ordinary code**: `return` inside a loop does not compile in a
   module package; `n: int = 5` reaches the C compiler as an undeclared type; a global named
   `region` broke the borrow check of the standard library (that one is fixed at head).
4. **The proof system proves steps, not programs.** Every loop-free fact about `wc` and
   `mathlib` decided within three seconds a file, with a counterexample at exactly the overflow
   corner.
   Nothing that mentions a loop, an input of unknown length or my generic record decides, there
   is no way to state induction, and the Lean statement emitted for those is false as written.
5. **The SemVer tool missed a breaking change**: a generic function's return type changed from
   `Pair[T]` to `Box[T]` and `oak mod diff` said `patch`.

Program paths are in section 9; the friction log (blockers, papercuts, praise), the ten
first-day changes and the proof diary are sections 10 to 12.

## 1. Scope covered

**Read as a newcomer:** `README.md`, `TOUR_OF_OAK.md`, `book/README.md` and `SUMMARY.md` (the
book is conceptual; nothing in it helps write a hosted program), `stdlib/README.md` (the host,
process, stream, io, time, sort, collections and strings sections), `stdlib/STRINGS.md`,
`testrunner/README.md`, `examples/checkpoint/README.md`, `examples/io/io.oak`, and `oak help`
for `build`, `test`, `mod`, `doc`, `vet`, `fmt`, `prove`.

**Spec chapters, when those ran out:** `120-io.md` (all), `85-discipline.md` §2–3, `92-ffi.md`
§2.8, `125-verification.md` §2 and §4.1, `docs/notes/host-capabilities-2026-11.md`.

**Source read because no document had the answer (documentation failures, 6):**

| # | What I needed | What I read |
| --- | --- | --- |
| 1 | signatures to capture `argv` and read stdin | `pub` lines of `stdlib/process.oak`, `processnative.oak`, `streamnative.oak`, `host.oak` |
| 2 | signatures of the io port and `buffer.Cursor` | `pub` lines of `stdlib/ionative.oak`, `buffer.oak` |
| 3 | what the `json` package offers (it has no section in the guide) | `pub` lines of `stdlib/json.oak`, the token-kind comment at line 468, `json_string_decode` |
| 4 | how to get more memory than the stack | `pub` lines of `stdlib/pagesnative.oak` |
| 5 | whether sort takes a comparator; `array_list`, `time`, `timenative` signatures | `pub` lines of those four files |
| 6 | why reading a file created it | `stdlib/native/oak_io_host.c:59-63` |

**Built and ran:** four modules (section 9) on the default C path, `--native`, `--opt 0`,
`oak test --sanitize`, `--target wasip1/wasm32` (run under Deno 2.9.6 `node:wasi`; there is no
Wasmtime here) and `--target linux/arm64` (built with zig; not run, no user-mode QEMU).
`oak doc`, `oak vet`, `oak fmt`, `oak mod api|diff|bump`, `oak install`, `oak list`.

**Proofs:** 34 theorems in six packages, `oak prove` with the default solver, `--solver sat`,
`--cases`, `--lean`, and `--lean --check` against the installed Lean 4.33.1.

**Not reached:** the REPL, the language server, `oak mod pack/download/vendor/upgrade`,
simulation tests of my platform layers (`iosim`, `processsim`, `streamsim`), fuzz targets,
execution on Linux, Wasmtime.

**Process note.** I read no other reviewer's report before or while building. After the four
programs and my notes were finished I keyword-searched the `review/` directory to label
overlaps, which reaches beyond the five reports the assignment names; the labels below say
which report already has an item.

## 2. What is solid

Only things I exercised.

- **The core language for pure code.** Records, sum types with payloads, `Result`/`Option`
  matching, `?` conditionals, views and slicing. `wc/count.oak` (38 lines) and `todo/store.oak`
  (161 lines: parsing, RFC 3339, bounded list, sort keys) compiled and passed their tests on
  the first build; `mathlib` needed one fix (finding 13). The only test failures in the whole
  session were two wrong expected constants of my own.
- **`oak test`.** Unit and property tests in one file, 100 generated cases, shrinking, an exact
  replay command on failure, about 2 s per package. `PropertySplitInvariant` (wc) and
  `PropertyLoadTotal` (todo) were written in minutes.
- **Build speed on the C path:** 0.7 s for `wc` at load average 41; 4.6 s and 5.3 s for
  `jsonq` and `todo` with the cache off at load average 250.
- **Cross-compilation.** `--target wasip1/wasm32` and `--target linux/arm64` worked first time
  for all four programs with zig and no configuration. The WASI modules are 3 to 69 kB and
  ran correctly: arguments, stdin, files, the clock, and 16 MiB from `pagesnative`.
- **Standard-library quality where a package exists.** `time` (RFC 3339 parse and format),
  the `strings` text builder, `json` tokenizer and string decoding (escapes and a surrogate
  pair came out right), `array_list`, `sort`, `bytes`, `process`: every one did what its
  description says the first time I called it.
- **`oak prove` on loop-free statements.** Seven theorems about `wc` in 3.0 s, including an
  inductive step over a 201-bit state, and a refutation at the exact corner I expected
  (section 12). Lean 4.33.1 agrees on the four loop-free ones.
- **`oak mod diff`** classified fourteen of fifteen changes correctly: additions, removals,
  parameter and result type changes, a field reorder, a dropped `pub`, a renamed parameter and
  a body-only change. Finding 2 is the fifteenth.
- **Borrow diagnostics about my own code** are good: a primary line, the conflicting borrow,
  the covered range, and a help line.

## 3. Findings

Status is CONFIRMED unless marked. "Head" means re-run with `$OAK_HEAD`.

### 1. `return` inside a `while` does not compile in a module package

**high · CONFIRMED · reproduces at head · not found in other reports**

`$WORK/probes/ret/oak.mod` is `module example.com/ret` / `oak 0.1.0`; `main.oak`:

```oak
package main

first_zero: (xs: []u8): u32 {
  i: u32 = 0
  while i < len(xs) {
    xs[i] == u8(0) ? { return i }
    i = i + u32(1)
  }
  len(xs)
}

main: (): i32 {
  data: [4]u8 = [4]u8{ 3, 0, 5, 0 }
  first_zero(view(&data)) == u32(1) ? 0 | 1
}
```

```text
$ oak build -o a.bin .
modules failed:
error[OAK-M0108]: 3:29: main.oak: identifier "return.value" contains the reserved sequence .
error[OAK-M0108]: 3:29: main.oak: identifier "return.done" contains the reserved sequence .
error[OAK-M0108]: 6:24: main.oak: identifier "return.value" contains the reserved sequence .
```

The same file with no `oak.mod` above it builds and exits 0 (`$WORK/probes/ret1`), with or
without the `package` clause. In a module, `return` outside a loop and `break` inside a loop
both work. `85-discipline.md` §3b says the parser lowers an early return to "a flag and a
`break`"; the module loader's reserved-identifier check then rejects the names the parser
invented. Every real program is a module, so early return from a loop is unavailable in
practice; I rewrote the JSON validator with a result variable and five `break`s
(`$WORK/jsonq/query.oak:42-101`).

### 2. The API snapshot records `()` as the return type of a generic function that returns a generic record, so `oak mod diff` calls a breaking change a patch

**high · CONFIRMED · reproduces at head · not found in other reports**

`$WORK/probes/apiproj/v1/lib.oak` (with `version 1.0.0` in `oak.mod`):

```oak
package semvermiss

pub Pair[T]: type = struct { lo: T, hi: T }
pub Box[T]: type = struct { value: T }

pub make[T]: (a: T, b: T): Pair[T] = Pair { lo: a, hi: b }
```

`v2/lib.oak` differs in one line:

```oak
pub make[T]: (a: T, b: T): Box[T] = Box { value: a < b ? a | b }
```

```text
$ (cd v1 && oak mod api . > ../v1.json); grep -A3 '"make"' v1.json
        "make": {
          "kind": "function",
          "type": "forall[T].fn(T,T)->()"
$ oak mod diff v1.json v2
required change: patch; required version: 1.0.1
```

Every caller that reads `.lo` breaks, and `82-package-semver.md` classifies "any canonical
type change as major". The projection is wrong whenever a generic function
returns `Name[T]` for a user generic record and no parameter mentions that record: expression
body, block body and conditional body all give `->()` (`$WORK/probes/apiproj/lib.oak`), while
`swap[T]: (p: Pair[T]): Pair[T]` and `maybe[T]: (…): Option[T]` are right. A non-generic
function returning `Pair[u32]` is recorded as `fn()->Pair_u32`, the monomorphized internal
name. `oak doc` prints the same strings. The spec's claim for this tool is "API honesty by
construction" (`STATUS.md`, modules row); the classification is the mechanism behind the 1.0
promise for libraries, and here it is silently wrong on the most ordinary generic constructor.

### 3. The standard library's only file API cannot open a file for reading

**high · CONFIRMED · reproduces at head · known: `stdlib-hosted` F2 (this adds the user-visible consequences)**

`open` is `open(path, O_RDWR | O_CREAT, 0644)` (`stdlib/native/oak_io_host.c:61`), `stat`
needs an open slot, and a path is at most 64 bytes with its NUL (`120-io.md` §2). With the
first version of `$WORK/wc`:

```text
$ ./wc.bin a.txt nope.txt ; echo exit=$? ; ls -la nope.txt
       2       5      25 a.txt
       0       0       0 nope.txt
       2       5      25 total
exit=0
-rw-r--r--  1 sam  wheel  0 Nov 29 00:47 nope.txt
```

The assignment asks for exit status 1 on a missing file. The only read-only question the port
can answer is "is this base name listed in its parent directory", so `wc` now runs a `readdir`
before every open (`$WORK/wc/main.oak:63-122`, 60 lines). What remains impossible:

```text
$ ./wc.bin /etc/hosts
wc: /etc/hosts: cannot open for reading (io error 3)        # Access: opened read-write
$ chmod 444 ro.txt; ./wc.bin ro.txt
wc: ro.txt: cannot open for reading (io error 3)
$ ./wc.bin $PWD/a.txt
wc: /private/tmp/…/wc/a.txt: path longer than the io port's 63 bytes
```

`todo list` in an empty directory creates `todo.db`. The repository's own "complete
application" (`examples/checkpoint`) does its file work in hand-written C (`host.c`), which
tells a newcomer the same thing. If `io` ships as the 1.0 file API, `open`'s create-and-write
meaning and the 64-byte path rule are frozen with it.

### 4. Static storage and host I/O do not mix, and the diagnostics do not say why

**high · CONFIRMED · part fixed and part new at head · rule known: `borrowing-ownership`, `stdlib-hosted`**

The borrow checker assumes an extern may write every global, and every host call ends in one.
Among the documents a newcomer reads, the rule appears only in `stdlib/STRINGS.md`. Three
programs a newcomer writes in the first hour:

(a) Bind a literal, print it (`$WORK/probes/litview`). Snapshot rejects; **fixed at head by
`2c9142b8`**.

```oak
package main
import("host")
main: (): i32 {
  greeting: []u8 = text_literal("hello\n")
  _ = host.host_write_all(host.host_stdout(), greeting)
  0
}
```

```text
error[OAK-B0103]: main.oak:7:26: owner "__oak_text_literal_0" cannot be written while read-only views are active
  = secondary: read-only view "greeting" observes this owner
```

(b) Print a global buffer (`$WORK/probes/globalbuf`). Rejected at snapshot **and head**:
`owner "doc" cannot be written while read-only views are active` at the call to
`host_write_all`, whose parameter is a read-only `[]u8`.

(c) Fill a global buffer from stdin, or register one with the io port
(`$WORK/probes/ioglobal`). Accepted at the snapshot, **rejected at head**:

```oak
package main
import("io")
my_ring: [1]io.IoRing
my_bytes: [4096]u8
main: (): i32 {
  io.io_open_region(span(&my_ring), span(&my_bytes), u32(1))
  0
}
```

```text
$ oak-head build -o a.bin .
error[OAK-B0102]: main.oak:9:20: owner "my_bytes" cannot be used while writable access is active
  = secondary: writable span "$argument:1:0x7c0557eb89c0" keeps exclusive access here
```

The address in `$argument:1:0x…` changes on every run. The head rule is deliberate
(`50-borrowing.md` §2 as amended by #831: "A callee's access to global storage also respects
the loans held by its caller, including argument temporaries"), and it is sound. The
consequence is that a megabyte buffer can live only on the stack or behind `pagesnative` and
an `unsafe` block, and a WASI module's stack is small; `jsonq` holds its document in a
`Buffer[u8]` for that reason (`$WORK/jsonq/main.oak:119-134`). None of the messages names the
extern or says "host call"; a newcomer sees "cannot be written" on a function that takes a
read-only view. A program that compiled at the snapshot stopped compiling at head, which is
the kind of change the 1.0 promise forbids.

### 5. `int`, `uint` and `uptr` type-check and then fail in the C compiler

**high · CONFIRMED · reproduces at head · known: `c-backend`, `diagnostics`, `cli-dx`, `type-system`**

```oak
main: (): i32 {
  n: int = 5
  n == 5 ? 0 | 1
}
```

```text
$ oak build -o a.bin local_int.oak
…/program.c:484:5: error: use of undeclared identifier 'oak_int'
```

Same for `uint` and `uptr`, as a local or a parameter, in a single file or a module
(`$WORK/probes/inttype`). `ptr` fails earlier with `operator == requires compatible types, got
ptr and int`. The emitted C prelude has typedefs for the fixed-width types only, and no test
builds a program with `int`. The Tour recommends these types "for locals, temporaries, loop
indices, counters" and says `int == i64` on 64-bit targets; the README says 32 bits;
`20-types.md` does not define them. Nothing compiles with them today, so the decision is
still free.

### 6. Nothing that involves a loop, an input of unknown length, or a generic record can be proved natively, and induction cannot be stated

**high against the v1 direction · CONFIRMED · reproduces at head · general limit known: `prove-engine`; the concrete cases are new**

Section 12 has every theorem. The pattern:

| I wanted to say | Verdict |
| --- | --- |
| `gcd(a, b) == gcd(b, a)` for `u32` | `open … (bit-level: the body has a data-dependent loop)` |
| `count_chunk(c, data).bytes == c.bytes + len(data)` for any `data: []u8` | `open … parameter data: []u8 is not a fixed-width scalar, record, or sum type` |
| an interval built from `a`, `b` contains `a` (generic `Interval[u32]`) | `open … call to interval_contains_u32: parameter i is not a fixed-width scalar, record, or sum type` |
| `pair_of[u32](a, b).lo == a` | `open … the body contains an index that is not into a span parameter` |
| `theorem (p: Pair[u32]) { first[u32](p) == p.lo }` | `open … parameter p: Pair_u32 is not a declared record` |
| `b == 0 \|\| (a / b) * b <= a` for `u32` | `open … exceeded its node budget`; `--solver sat`: "falsifies only the abstraction of an uninterpreted operation" |

The identical interval theorems over a non-generic `Span32` record decide (`$WORK/probes/prove1`,
1.4 M nodes for the five-parameter one, 4.4 s for the file), so the gap is generics, not
records. The fourth row's reason is wrong: the type argument `[u32]` is read as an index.

For `wc` I proved the base case and the inductive step of "n bytes hold at most ⌈n/2⌉ words".
There is no construct that turns those two theorems into the statement about `count_chunk`,
which is the only statement a user cares about. A tool that is to replace Lean needs, at the
least, an induction principle over a loop or a view, and generics.

### 7. "stated for Lean" emits a statement that is false for every theorem with a loop

**high · CONFIRMED with Lean 4.33.1 · reproduces at head · known: `prove-engine` (independently confirmed here)**

`oak prove --lean out/laws.lean $WORK/wc` writes, for the open theorem and for one the native
ladder reports `decided … all 65536 cases`:

```lean
def count_chunk.loop1 (chunk : Array UInt8) (state : Counts) (i : UInt32) : Nat → Option (Counts × UInt32)
  | 0 => none
  …
theorem chunk_counts_every_byte_holds (c : Counts) (data : Array UInt8) (fuel : Nat) :
    chunk_counts_every_byte c data fuel = some true := by …
```

The statement quantifies over every `fuel`, and at small fuel the function returns `none`.
Appended to the generated file (`$WORK/wc/out/laws-fuel.lean`):

```text
#eval chunk_counts_every_byte default #[1, 2, 3] 0    -- none
#eval chunk_counts_every_byte default #[1, 2, 3] 3    -- none
#eval chunk_counts_every_byte default #[1, 2, 3] 4    -- some true
#eval chunk_is_two_steps 1 2 2                         -- none
example : ¬ (∀ c data fuel, chunk_counts_every_byte c data fuel = some true) := by
  intro h; have := h default #[] 0
  simp [chunk_counts_every_byte, count_chunk, count_chunk.loop1] at this      -- accepted
```

Lean reports errors at exactly three generated theorems: the refuted one, and the two whose
bodies contain a loop, one of which the native ladder had decided. The negation is accepted. `--check` adds to the open line only
`(Lean: Tactic `unfold` failed to unfold `count_byte` in)`, a truncated message. So the single
route the tool offers for an open theorem hands the user an unprovable goal. `--check` also
needs `--lean-binary`: with elan and no default toolchain it exits 2 with elan's message,
although the pinned toolchain is installed.

### 8. `oak test --target wasip1/wasm32` cannot build its harness

**high · CONFIRMED · reproduces at head, with and without `--resident=false` · known: `testing-infra`**

```text
$ oak test --target wasip1/wasm32 $WORK/wc
ERROR  (0 cases, 0 discarded, seed 1)
  C compilation: exit status 1
…/oak-test-2231435541/test.c:10238:7: error: call to undeclared function 'pipe'
…/test.c:10240:15: error: call to undeclared function 'fork'
…/test.c:10244:8: error: call to undeclared function 'dup2'
```

`--target linux/arm64` reports `BUILT … not run` with a clear reason. WASI is a tier-1 target
and no package's tests can be built for it.

### 9. A user global with the same name as a parameter in another package broke that package's borrow check

**medium · CONFIRMED at the snapshot · fixed at head by `2c9142b8`**

My first `wc` had `region: [65600]u8` at top level. The result was fourteen errors inside
`<stdlib>/io.oak` (`writable span "region" is suspended by reborrow "path"`), in code I cannot
edit. Two-package reproduction (`$WORK/probes/shadow`):

```oak
// lib/lib.oak
package lib
poke: (data: c.Ptr, count: c.Size): c.Int = c.extern("poke")
pub touch: (region: [*]u8): i32 {
  window: [*]u8 = subslice(region, u32(0), u32(4))
  i32(poke(c.span_mut_of(window)))
}
// main.oak
package main
import("example.com/shadow/lib")
region: [8]u8
main: (): i32 {
  local: [8]u8
  lib.touch(span(&local))
}
```

```text
$ oak vet .
error[OAK-B0107]: lib/lib.oak:7:11: writable span "region" is suspended by reborrow "window"
$ oak-head vet .
.: no recorded assumptions
```

Within one package the no-shadowing rule (`OAK-T1003`) hides this; across packages nothing
did. Worth a regression test at head, since the name-keyed design is still there.

### 10. There is no documentation path to a hosted program

**high for a first day · CONFIRMED · reproduces at head · `oak doc` part known: `cli-dx` 8**

- `oak doc --package host` prints `(no public declarations)`; in a module with no source
  yet it fails with `OAK-M0102 … contains no .oak files`. The binary embeds the library and
  cannot list it.
- `stdlib/README.md` is 1,737 lines with no table of contents, opens with rings, reductions
  and tensors, has no section for `json` (which the top-level README recommends importing),
  and describes `process`, `processnative`, `streamnative` and `io` in prose without one
  signature. The JSON token kinds are thirteen bare numbers named only in a source comment.
- The Tour: I compiled 14 of its snippets (`$WORK/probes/tour`). Nine fail, at head too:

| Tour says | Result |
| --- | --- |
| `status: Status = Ok` (bare variant) | `undefined variable: Ok` |
| `Person: type = { name: string, … }` and a literal | `OAK-B0109 cannot store borrowed access in an aggregate` |
| `fn replicate4[T](value: T): [4]T` | parse failure (finding 19) |
| `Reader: interface = { Read([]u8) -> ReadResult }` | parse failure |
| `int == i64` on 64-bit systems | `literal 5000000000 does not fit in type int` |
| `hex: int = 16rFFFF` | C error, finding 5 |
| `eq: bool = 5 == 5` | `expected type bool, got Bool` |
| `Option.Some(x: i32) => x` | parse failure |
| `strings.join("Hello", ", ", "Oak!")` | `package strings has no member join` |

  `fn add(a: i32, b: i32): i32 = a + b` does compile, although the README says functions
  take no `fn` keyword: two spellings of a function declaration are accepted today.
- Neither the README nor the Tour mentions `break`, `return`, or the one-armed `cond ? { … }`.
  I learned the first two from a discipline error and the third from library source.

### 11. Non-tail recursion is an error in every profile, and the message says otherwise

**medium · CONFIRMED · reproduces at head · rule known to several reviewers**

```oak
depth: (n: u32): u32 = n == u32(0) ? u32(0) | u32(1) + depth(n - u32(1))
```

```text
error[OAK-D0101]: 1:61: recursion through [depth] consumes stack frames without a static bound
  = note: the strict profile requires statically bounded stack depth (docs/spec/85-discipline.md)
```

This is the default profile. `85-discipline.md` §2 says such cycles "are rejected" and lists
declared depth bounds as planned. My recursive-descent JSON validator had an explicit depth
limit of 64 and was refused; the replacement is a hand-written stack machine. The README's
feature list does not mention the rule. Accepting bounded recursion later is compatible, so
this need not gate 1.0, but the note is wrong today and the rule belongs in the first page a
Go or Rust programmer reads.

### 12. `sort` cannot sort records, and says so with thirteen errors inside the library

**medium · CONFIRMED · reproduces at head · known: `stdlib-core`**

`sort.sort_span[Job](span(&jobs))` for `Job: type = struct { priority: u32, id: u32 }` gives
thirteen lines of `<stdlib>/sort.oak:29:34: operator < requires numeric types, got Job and
Job` and none at my call (`$WORK/probes/sortrec`). There is no comparator or key form.
`todo` packs "done, creation second, index" into a `u64` and sorts those
(`$WORK/todo/store.oak:141-161`). The missing function is additive; reporting an unsatisfied
requirement of an unconstrained generic at the instantiation site is a language decision.

### 13. A generic record literal with explicit type arguments reports "undefined variable: a"

**medium · CONFIRMED · reproduces at head**

```oak
package main
Pair[T]: type = struct { lo: T, hi: T }
pair_of[T]: (a: T, b: T): Pair[T] = Pair[T] { lo: a, hi: b }
main: (): i32 {
  p: Pair[u32] = pair_of[u32](u32(1), u32(2))
  p.hi == u32(2) ? 0 | 1
}
```

```text
error[OAK-T1001]: main.oak:5:51: [type error] undefined variable: a
error[OAK-T1001]: main.oak:5:58: [type error] undefined variable: b
error[OAK-T1001]: main.oak:5:37: [type error] undefined variable: Pair
error[OAK-T1101]: main.oak:5:1: [type error] function pair_of_u32: expected return type Pair_u32, got ()
```

`Pair { lo: a, hi: b }` is the accepted spelling. The type is written `Pair[T]` everywhere
else, including the line above. The first two messages point at parameters that are plainly in
scope.

### 14. `oak prove` on a package re-proves its dependencies' theorems under mangled names and inherits their exit status

**medium · CONFIRMED · reproduces at head · `./...` part known: `cli-dx`**

```text
$ oak prove ./app          # app imports mathlib and states two theorems of its own
decided   example_dcom_scalc_smathlib__midpoint_ubetween: at the bit level (68493 BDD nodes)
open      example_dcom_scalc_smathlib__gcd_ucommutes: parameter a: u32 is not a finite scalar, …
refuted   example_dcom_scalc_smathlib__midpoint_uis_unaive: counterexample a=1, b=4294967295
…
decided   gcd_of_self: all 256 cases
decided   midpoint_of_self: at the bit level (33 BDD nodes; the Oak solver); the Go decider agrees
oak prove: 8 decided, 3 open, 1 refuted            # exit 1
$ oak prove ./...
oak prove: open ...: no such file or directory
```

A consumer cannot get a clean run while any dependency has an open theorem, pays the
dependency's proof cost again, and sees internal names. `oak test` and `oak vet` accept `./...`.

### 15. Verdict lines: evidence changes between identical runs, traps are classified two ways, and the wording misleads

**medium · CONFIRMED · reproduces at head (trap classification); determinism measured at the snapshot**

- Eight consecutive `oak prove .` runs in `$WORK/wc`, nothing changed between them:

  ```text
     4 (165450 BDD nodes
     4 (96654 BDD nodes, parameters in blocks
  ```

  for `words_bounded_step`; the counterexample for its unguarded twin was `b=7` in some runs
  and `b=1` in others. The verdict never changed. `prover-performance` reports "exact,
  reproducible node counts"; under this machine's load they are not. SUSPECTED cause: the
  variable-order portfolio reports whichever order finishes first
  (`prove/prove.go:772`, `Winner`). Reading the solver driver's winner selection would
  confirm it. If a time budget is involved, a `decided` could become `open` on a slower
  machine; I did not observe that.
- Division by zero is `refuted … the body traps (a shift count at the width, a failed assert,
  or a construction outside its predicate) at a=0, b=0`, a list that omits the actual cause.
  An out-of-bounds index is `open … evaluation failed at i = 4: array index out of bounds`,
  over a `u8` parameter the exhaustive rung was enumerating. Both are traps on a reachable
  input. `125-verification.md` §2 defines a theorem as "its body is `true` for every
  assignment", and §3 defines `open` as "no decider applies"; here one applied and met a case
  that is not true. (`$WORK/probes/prove3`.)
- `open … parameter a: u32 is not a finite scalar, enum, or record type; stated for Lean
  (bit-level: the body has a data-dependent loop)`: the first clause is the enumeration
  rung's reason and reads as nonsense, since `u32` is a finite scalar; the cause is in the
  parentheses. For a `(u8, u16)` theorem the same rung says "the domain exceeds 65536 cases",
  which is what it means in both cases.
- Counterexamples are `a = 0, b = 1` from the enumerated rung and `a=1, b=4294967295` from
  the bit-level rung; a `Bool` field prints as `c.in_word=1`.
- Exit status is 1 for refuted and for open alike, so a script cannot tell "false" from
  "undecided".

### 16. A refuted theorem does not fail `oak build` or `oak test`

**medium (decision) · CONFIRMED**

`$WORK/wc` contains `words_bounded_step_unguarded`, which is refuted. `oak build` and
`oak test` exit 0. Theorems compile into the program as functions and are checked only when
someone runs `oak prove`. For a language whose point is verification, a false theorem sitting
in a green build is a surprising default; the decision should be made before the CLI freezes.

### 17. A failing unit test writes a file into the source tree and reports only a number

**low · CONFIRMED**

```text
FAIL TestLoad (1 cases, 0 discarded, seed 1)
  correctness: invariant:6
  replay: oak test --replay "testdata/oak/TestLoad/fcbc9f52747f4fcdc85cb2479c6397d6.json" "…/todo"
```

`test_check(cond, u32(6))` gives no file, line or operands; I computed the expected timestamp
with Python to learn what was wrong. The artifact (`"kind": "unit", "input": null`) stays in
`testdata/` after the test is fixed. For generated inputs the file is valuable; for a unit
test it is litter. The numeric-id form is part of the `testing` module's API and will be
frozen with it.

### 18. `oak vet`, `oak fmt` and `oak doc` do less than their names promise

**low · CONFIRMED · reproduces at head · known: `cli-dx` 8, 15, 17**

- `oak vet ./app` lists `stdlib.oak:830:5: loop in id_pool_allocate` (a function my program
  never calls) and `<stdlib>/host.oak:45:3: loop in host.host_write_all` beside my own loop.
- `oak fmt` on `add:(a:u32,b:u32):u32{` with a tab and six-space indentation returns the text
  unchanged; it removes trailing spaces and collapses blank-line runs. The README says so, but
  a `gofmt` user expects a canonical style, and introducing one after 1.0 reformats every
  repository.
- `oak doc` prints `pub gcd: fn(u32,u32)->u32`: no doc comment, no parameter names, a syntax
  that is not Oak's, and record fields in alphabetical order (`record[T]{hi:T,lo:T}`).
  `oak doc --package example.com/calc/mathlib` fails because the module root has no `.oak`
  file; `oak doc mathlib` fails looking for `mathlib/oak.mod`.

### 19. Smaller diagnostic defects met on the way

**low · CONFIRMED · parse items known: `diagnostics` 1, 12**

- Parse errors have no file, line or code and include REPL text:
  `parse failed: expected next token to be '(', received [; … unknown REPL command: T (valid:
  exit, quit, help, …)` for the Tour's `fn replicate4[T](value: T)`.
- Module-phase errors put the position before the path (`56:79: /…/main.oak: bytes is an
  imported package, not a value`), type errors after it (`/…/main.oak:10:47:`), so one of the
  two is not clickable.
- `i32(n)` for `n: u32` gives a good first line ("a same-width change of signedness is
  explicit: `i32_bits_u32(x)`") followed by `undefined variable: i32` and `expected return
  type i32, got ()`.
- The first `oak prove` in a fresh cache compiles the Oak-written solver through C: 53 s wall
  here, with four clang warnings about `program.c` printed above the verdicts.

### Outside my scope

- **Native lane cost.** `oak build --native --verify-fresh` took 158 CPU-seconds (3:15 wall)
  for `jsonq` (99 verdicts) and 601 CPU-seconds (10:54 wall) for `todo` (153 verdicts); the C
  path builds either in about 5 s wall on the same loaded machine with the cache off. Two
  programs, cost growing with the number of bodies.
  With a warm verdict cache both are a few seconds. Both runs end `Built … (cached)`: the
  executable came from the build cache after the verification was repeated.
- **Issue #50 looks stale.** Block-bodied match arms with assignments compile and run
  (`.Ok(written) => { n = written … } | .Err(e) => {}` at `$WORK/jsonq/main.oak:75-78`).
- **Spec and native realization disagree on paths**: `120-io.md` says a component may not be
  `.` or `..`; `ionative` accepted `../wc/a.txt` and `./a.txt` (`stdlib-hosted` F8 covers the
  simulated side).
- **Exhaustive rung speed**: `--cases 16777216` enumerated a 2^24-case theorem with two `gcd`
  loops in 76 s wall, 65 s CPU, about 250,000 cases per CPU-second on one core.

## 4. Freeze risks

| Surface | Why it would hurt to keep | Decision | Recommendation |
| --- | --- | --- | --- |
| `io.io_op_open` = create read-write; 64-byte paths; op and error codes as `u32` functions | Becomes "how Oak reads a file" by default | Is `io` the general file API? | No. Keep it as the storage-engine port; add a small `fs` package before the cut |
| The extern-may-write-every-global rule, and at head its interaction with argument temporaries | Decides which programs with static buffers type-check; changed between snapshot and head | What may an extern touch? | Externs touch only what their pointer arguments name unless they declare otherwise; annotate the stdlib edges |
| `int`, `uint`, `ptr`, `uptr` | Documented two ways, lowered nowhere | Keep or remove | Remove from v1; fixed widths plus `c.Size`/`c.Ptr` at the boundary |
| Two function spellings (`fn name(…)` and `name: (…)`), `->` and `=>` arms, three variant spellings, `type = { }` and `type = struct { }` | Every accepted spelling is frozen | One canonical form each? | Yes; reject the others with a fix-it while nothing depends on them |
| Package-name stutter: `host.host_write_all`, `streamnative.streamnative_fill`, `io.io_submit`, `json.json_token`, `sort.sort_span` | 120 exported names in the ten packages I counted (`io` 40, `json` 49, `sort` 9, the host edges 22) | Rename before the cut? | Yes (`stdlib-hosted` Q8 recommends the same) |
| Bare-number vocabularies in public APIs: JSON token kinds 0–12, io op and error codes | Cannot become sum types later without breaking callers | Sum types now? | Yes for `json.JsonToken.kind`; a closed `TokenKind` |
| `test_check(cond, id)` | No message, no location; every test file ever written uses it | Add `test_eq`/message forms and location capture before freezing `testing` | Yes |
| Theorem vocabulary and exit codes: `decided / proved / refuted / open`, exit 1 for both failures, `!a \|\| b` for implication | Scripts and CI will parse them | Freeze now or mark unstable | Mark `oak prove` output unstable for 1.0 except the four status words and distinct exit codes |
| API snapshot type strings (`forall[T].fn(T,T)->T`, `record[T]{hi:T,lo:T}`, `Pair_u32`) | It is a file format carried in module archives | Canonical grammar | Specify it, spell instantiations `Pair[u32]`, fix finding 2 first |
| Unconstrained generics checked at instantiation | Errors land inside library bodies; any body change can break callers | Constraints required on `pub` generics? | Require a constraint (or a derived requirement set recorded in the API snapshot) for exported generics |
| `oak fmt` as a whitespace canonicalizer | A real formatter later reformats the world | Is there a canonical style in 1.0? | Decide the style now even if the tool lands in 1.x; reserve the right in the compatibility statement |
| Whether theorems gate builds | Changing it later breaks green builds | See finding 16 | `oak test` reports and fails on refuted; open is a warning |

## 5. Gaps against a 1.0 user's expectations

| Gap | Workaround I used | Addable after 1.0? |
| --- | --- | --- |
| Read-only open, stat by path, long and absolute paths | `readdir` of the parent; relative paths only | Yes if it is a new API; no if `io` is declared the file API |
| A growable collection | `array_list` over `[1024]Item`; `Buffer[u8]` of fixed 16 MiB | Yes |
| `read whole stdin` / `read whole file` | 20-line loops over `streamnative_fill` and `pread` | Yes |
| Formatted output (`%8d`, `println`) | `append_right` (14 lines) copied into two programs; `write_u64` | Yes |
| Sorting records | pack a `u64` key | Yes |
| A JSON document model or a skip-value function | wrote a validator and navigator (166 lines) over `json_token` | Yes |
| Bounded recursion | explicit stack | Yes (accepts more programs) |
| Early return from a loop in a module | `break` and a result variable | It is a bug |
| Text in records, string concatenation | byte ranges into a side buffer (`Item.text_start/len`) | Language work; compatible if additive |
| Error propagation | `x ? \| .Ok(n) => n \| .Err(e) => default` at every call, 14 times in the four programs | Yes (sugar) |
| `oak doc` for the library, with comments | read source | Tool |
| Running tests on WASI | none | Tool |
| Proofs about loops and generic types | prove the step, test the loop | Needs syntax; decide before freeze if v1 claims it |
| `oak prove ./...`, proofs in `oak test` | shell loop | Tool, but see finding 16 |

**Size of the result.** Non-blank, non-comment lines, program sources only. The Go versions
are in `$WORK/go-equivalents`, pass `go vet` and `gofmt -l`, and do the same job except that
they read read-only files and long paths.

| Program | Oak | Go | Ratio | Where the Oak lines go |
| --- | --- | --- | --- | --- |
| `wc` | 254 | 74 | 3.4× | io ring ceremony, `readdir` existence check, number padding, argument capture |
| `jsonq` | 283 | 58 | 4.9× | validator and navigator in place of `encoding/json`'s tree; stdin loop; page mapping |
| `todo` | 334 | 120 | 2.8× | fixed storage for file, copy, items and keys; byte-range text; manual line format |
| `mathlib` | 25 | 23 | 1.1× | none: pure code is at parity |

Tests add 254 lines of Oak and the theorem files 47.

## 6. Debt and maintainability

- **The Tour is not compiled by any test.** Nine of fourteen snippets fail. A test that
  extracts fenced `oak` blocks from `README.md`, `TOUR_OF_OAK.md` and `stdlib/README.md` and
  builds them would have caught every one.
- **No test builds a program that uses `int`** (`git grep ': int = '` finds one negative type
  test).
- **No test I could find covers `return` in a loop inside a module package**: none of the
  files named `*return*` (`parser/return_test.go`, `compiler/e2e_native_return_test.go`,
  `compiler/testdata/syntax/control/return.exit42.oak`) mentions `oak.mod`. No `packageapi`
  test contains a `forall[` type, so the projection of generic functions is untested.
- **`stdlib/README.md` mixes three documents**: an API guide, a proof-status ledger and
  benchmark notes. The host packages get the least API text and are what a newcomer needs first.
- **The flagship example bypasses the library** for file I/O (`examples/checkpoint/host.c`),
  and `examples/io/io.oak` is in superseded syntax.
- **Verdict text is assembled in several places with different conventions** (`a = 0` and
  `a=1`; three spellings of who agreed), visible in `prove/prove.go:771-800`.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| DH-01 | `return` inside a loop in module packages | Finding 1 | A package under `oak.mod` with `return` in a `while` builds and runs on the C path, `--native` and the interpreter; new case in `compiler/e2e_modules_test.go` | S | P0 | |
| DH-02 | Correct API projection for generic functions returning generic records | Finding 2 | `oak mod api` on `$WORK/probes/apiproj/v1` records `forall[T].fn(T,T)->Pair[T]`; `oak mod diff v1.json v2` prints `major`; `unit` projects `Pair[u32]`; test in `packageapi` | S | P0 | |
| DH-03 | Decide the v1 file API and add read-only open | Finding 3 | `wc` without `file_missing`: a missing name gives NotFound and creates nothing; a mode-0444 file, `/etc/hosts` and a 200-byte path are counted; on darwin, linux/arm64 and wasip1 | M | P0 (decision), P1 (code) | |
| DH-04 | Say what an extern may touch; stop treating host edges as writers of every global | Finding 4 | `$WORK/probes/globalbuf` and `probes/ioglobal` build at head; an extern declared as touching globals is still rejected; no diagnostic contains `$argument` or an address | M | P0 | |
| DH-05 | Remove or implement `int`/`uint`/`ptr`/`uptr` | Finding 5 | Each file in `$WORK/probes/inttype` exits 0 on tier-1 targets, or is rejected by the type checker with a message naming fixed-width types, and README and Tour agree | S | P0 | |
| DH-06 | Compile the documentation | Finding 10 | `TestDocSnippetsCompile` builds every fenced `oak` block in README, Tour and `stdlib/README.md` (opt-out marker with a reason); Tour passes | M | P0 | DH-05 |
| DH-07 | A "command-line program" chapter and a `json` section | Finding 10 | A new reader builds `wc` from the chapter alone: arguments, stdin, a file, stdout/stderr, exit status, printing a number; each signature shown | S | P0 | DH-03 |
| DH-08 | `oak doc` for the standard library, with comments, in Oak syntax | Finding 10, 18 | `oak doc host host_write_all` prints the declaration as written and its comment, inside an empty module and outside any module | M | P1 | doc-comment convention |
| DH-09 | Uniform trap verdicts and distinct exit codes in `oak prove` | Finding 15 | Out-of-bounds and division by zero both report `refuted` and name the trap; exit status distinguishes refuted from open; one counterexample format; `Bool` prints `true`/`false` | S | P0 (exit codes are CLI contract) | |
| DH-10 | Deterministic evidence | Finding 15 | Twenty runs of `oak prove $WORK/wc` on a loaded machine produce byte-identical output, or the line lists every order tried | S | P1 | |
| DH-11 | Native induction: loop invariants or induction over a view | Finding 6 | `chunk_counts_every_byte` and "`count_chunk(counts_zero(), data)` satisfies `words_bounded`" decide natively in under 5 s from statements in `$WORK/wc/laws.oak`; no Lean | L–XL | P0 for the v1 direction | syntax decision |
| DH-12 | Generic records in the decider | Finding 6 | The three theorems of `$WORK/probes/prove2` and the two open interval theorems of `$WORK/calc/mathlib/laws.oak` decide | M | P0 for the v1 direction | |
| DH-13 | Honest Lean statement for loops | Finding 7 | `chunk_is_two_steps_holds` checks with the pinned Lean; statement is `∃ fuel` or bounded below; until then the verdict says the projection is not provable as emitted | M | P1 | |
| DH-14 | `oak prove ./...`; dependents do not re-prove dependencies; demangled names | Finding 14 | `oak prove ./app` lists two theorems and exits 0; `./...` lists both packages once | M | P1 | |
| DH-15 | Test harness for wasip1 | Finding 8 | `oak test --target wasip1/wasm32 $WORK/wc` reports `BUILT`, or runs under the configured engine | M | P1 | |
| DH-16 | `sort_by`, and call-site errors for unmet generic requirements | Finding 12 | `sort_by(span(&jobs), less)` sorts `Job`; `sort_span[Job]` reports one error at the call | S + M | P1 | constraint decision |
| DH-17 | `vec` over a host buffer; `read_all`; `println` and padded integers | Section 5 | `todo` drops its fixed arrays and `append_right`; `wc` and `jsonq` drop their read loops | M | P1 | DH-04 |
| DH-18 | `test_check` with location and operands; no artifacts for unit tests | Finding 17 | A failing `test_eq(a, b)` prints file, line and both values; no file appears under `testdata/` for a `Test…` target | S | P1 (API freezes with `testing`) | |
| DH-19 | Accept or diagnose `Pair[T] { … }` | Finding 13 | The literal compiles, or one error says "write `Pair { … }`" | S | P1 | |
| DH-20 | Fix the `OAK-D0101` note; document the recursion rule in the README | Finding 11 | Note no longer says "strict profile"; README lists the rule | S | P1 | |
| DH-21 | Regression test for cross-package name capture | Finding 9 | `$WORK/probes/shadow` as a borrow-checker test at head | S | P1 | |
| DH-22 | Theorem checking in `oak test` | Finding 16 | `oak test` on `$WORK/wc` fails naming `words_bounded_step_unguarded` | S | P1 (decision P0) | DH-09 |

## 8. Open questions for the maintainer

1. **Is the completion-ring `io` port how a 1.0 user reads a file?** Recommended: no. It is a
   good storage-engine port. Add `fs` with read-only open and whole-file helpers.
2. **Does `fn name(…)` stay beside `name: (…)`?** Recommended: one spelling; the README's.
3. **What is `int`?** Recommended: nothing in v1.
4. **May an extern write Oak globals by default?** Recommended: no; opt in per declaration.
5. **Should a refuted theorem fail `oak test`?** Recommended: yes; open warns, and fails under
   the strict profile.
6. **Where do loop invariants live?** Recommended: on the loop (`while c invariant p { … }`),
   discharged per iteration by the bit-level decider, with the theorem about the function
   following from them; plus induction over `len` of a view for folds. This is syntax, so it
   precedes the freeze if v1 claims native proofs of programs.
7. **Is bounded recursion in v1?** Recommended: not required; say plainly that it is absent.
8. **Are exported generics required to state what they need of `T`?** Recommended: yes.
9. **Is there a growable collection in the v1 library cut?** Recommended: yes, one (`vec`),
   over an explicit buffer; otherwise the README should say "fixed capacity only".
10. **Does `oak prove` distinguish refuted from open in its exit status?** Recommended: yes.

## 9. The programs

All under `$WORK`. Each is a module with tests; `oak build` and `oak test` exit 0 with the
snapshot compiler and with `$OAK_HEAD`, and the binaries behave the same.

| Program | Files | Tests | Targets built | Tool calls |
| --- | --- | --- | --- | --- |
| `wc` | `wc/oak.mod`, `count.oak`, `main.oak`, `count_test.oak`, `laws.oak` | 2 unit, 1 property | darwin, linux/arm64, wasip1 (run) | about 35, of which 9 looking for documentation and 6 isolating the name-capture bug |
| `jsonq` | `jsonq/oak.mod`, `query.oak`, `main.oak`, `query_test.oak` | 5 unit, 2 property | darwin (C, `--native`, `--opt 0`), linux/arm64, wasip1 (run) | about 26, of which 8 on the recursion rule, `return`, and literal views |
| `todo` | `todo/oak.mod`, `store.oak`, `main.oak`, `store_test.oak` | 4 unit, 1 property (also `--sanitize`) | darwin (C, `--native`), linux/arm64, wasip1 (run) | 9 |
| `mathlib` + `app` | `calc/oak.mod`, `mathlib/mathlib.oak`, `mathlib/mathlib_test.oak`, `mathlib/laws.oak`, `app/main.oak`, `app/laws.oak` | 3 unit, 2 property | darwin, linux/arm64, wasip1 (run) | 15 including the SemVer matrix |
| proofs | `wc/laws.oak`, `calc/mathlib/laws.oak`, `calc/app/laws.oak`, `probes/prove1..3` | 34 theorems | | 18 |

Known limits of the programs, all consequences of findings above: `wc` cannot read a file it
may not write (`/etc/hosts`, anything mode 0444) or a path over 63 bytes; `jsonq`
holds at most 16 MiB and 64 nesting levels, and `-r` decodes strings up to 64 KiB; `todo` holds
1,024 records in 64 KiB and creates `todo.db` on `list`.

Reproductions: `$WORK/probes/` (`ret`, `ret1`, `ret2`, `apiproj`, `shadow`, `ioglobal`, `globalbuf`,
`litview`, `inttype`, `sortrec`, `genlit`, `prove1`, `prove2`, `prove3`, `tour`, `fmt`,
`recur`, `openhead`, `conv`). Go equivalents: `$WORK/go-equivalents/`.

## 10. Friction log, distilled

**Blockers** (I could not do what the assignment asked, or only by a workaround that changes
the program's contract):

1. Reading a file I may not write (for example `/etc/hosts`), or one whose path is over 63
   bytes (finding 3). Missing: a read-only open.
2. Detecting a missing file directly (finding 3). Workaround: list the parent directory.
3. A growable collection. Missing: any owner whose length can grow. Workaround: fixed arrays
   and "list is full" errors.
4. Early return from a loop (finding 1). Workaround: `break`.
5. A recursive parser (finding 11). Workaround: explicit stack.
6. Sorting records (finding 12). Workaround: packed keys.
7. Proving anything about `count_chunk`, `gcd` at `u32`, or `Interval[T]` (finding 6).
   No workaround inside Oak.
8. Running tests for WASI (finding 8).

**Papercuts**, in the order met:

- `oak mod init wc` is refused (first segment needs a dot); the message is clear.
- `oak doc` shows nothing for the library (finding 10).
- A local named `bytes` collides with `import("bytes")`; clear message, surprising to a Go
  programmer.
- A function may not return a view, even of a literal (`OAK-B0109`), so a shared byte constant
  has to be repeated or copied.
- At the snapshot a literal bound to a local cannot be printed (finding 4a).
- `[*]u8` is not accepted where `[]u8` is expected, so a function that both fills and reads a
  buffer must own it; `wc`'s `count_file` owns four arrays for that reason.
- Every conversion is spelled out (`u32_trunc_u64(u64_bits_i64(got))`).
- Numbers print through a builder into a scratch array and then a slice of a view: about
  eight lines to write one integer to stderr.
- `streamnative_fill` returns 0 both at end of input and when the buffer is full.
- JSON token kinds are numbers (finding 10).
- `test_check` failures say `invariant:6` (finding 17).
- `Pair[T] { … }` (finding 13).
- `oak doc --package`, `oak doc <dir>`, `oak prove ./...` (findings 14, 18).
- C compiler warnings on the first `oak prove`.

**Praise**: section 2. The two that surprised me most: the 161-line `todo` store, with RFC
3339 parsing and a property test, was correct on its first build; and `oak prove` returned
`c.bytes=18446744073709551615, c.in_word=1, c.words=1` for the unguarded word-count invariant
in a three-second run of seven theorems, which is the overflow corner I had reasoned out by
hand.

## 11. The ten changes that would most improve a newcomer's first day

| # | Change | Must precede the freeze? |
| --- | --- | --- |
| 1 | A file API with read-only open, whole-file read and write, ordinary path lengths | **Yes** as a decision: otherwise `io`'s open and path rules are the frozen answer |
| 2 | Documentation that compiles: a fixed Tour, a "write a CLI" chapter, a `json` section | **Yes** in part: fixing the Tour forces the choice between duplicate spellings (`fn`, `->`/`=>`, variant forms), which is language surface |
| 3 | `oak doc` for the standard library with comments | No (tool); the doc-comment convention should be fixed with the library cut |
| 4 | `return` in loops inside modules | Bug fix; before any release |
| 5 | Remove or implement `int`/`uint`/`ptr`/`uptr` | **Yes**: language |
| 6 | Let host calls coexist with static buffers; say "host call" in the diagnostic | **Yes**: changes which programs type-check and how externs are declared |
| 7 | `println`, padded integers, `read_all`, a `vec` | No: additive library |
| 8 | Sorting with a comparator; errors for generics at the call site | Library part no; requiring constraints on exported generics **yes** |
| 9 | Proofs about loops and generic types; `oak prove ./...`; theorems in `oak test` | **Yes** for invariant or induction syntax and for the `oak prove` exit-code contract |
| 10 | Test assertions with locations and values | **Yes**: `testing`'s API freezes with the library |

Also before the freeze, though not first-day items: the package-name stutter in the host
packages, sum types for token kinds, and the API snapshot's type-string grammar.

## 12. Proof diary

**How natural was it to state what I wanted?** For a fact about one step of a computation,
very: a theorem is a `Bool` function with the word `theorem`, in the same file, calling the
same functions; implication as `!a || b` is the one unnatural spelling. For a fact about a
whole computation it was not possible. I wanted "for every input, `count_chunk` counts at most
⌈n/2⌉ words". I could write and prove its base case and its step, and a two-byte instance by
enumeration, and no more.

**Runs** (snapshot, default solver unless noted; machine heavily loaded):

| Run | Theorems | Wall | Notes |
| --- | --- | --- | --- |
| `oak prove ./mathlib`, cold cache | 3 | 53.1 s (26.7 s CPU) | built the solver through C first; four clang warnings |
| `oak prove ./mathlib`, warm | 10 | 1.8 s | |
| `oak prove probes/prove1` | 5 | 4.4 s | one theorem with five `u32` parameters, 1.4 M nodes |
| `oak prove wc` | 7 | 3.0 s | |
| `oak prove --lean --check wc` | 7 | 7.4 s | Lean 4.33.1 through `--lean-binary` |
| `oak prove probes/prove3` | 7 | 1.7 s | `--solver sat`: 2.2 s |
| `oak prove --cases 16777216 probes/prove3` | 7 | 76 s (65 s CPU) | 2^24 cases, interpreter |

**Every theorem and what its verdict line told me.**

`calc/mathlib/laws.oak`:

| Theorem | Verdict | What I understood |
| --- | --- | --- |
| `midpoint_between` (min ≤ midpoint ≤ max) | `decided … at the bit level (68493 BDD nodes; the Oak solver); the Go decider agrees` | true for all 2^64 inputs; two implementations agree |
| `clamp_in_range` (`lo <= hi` implies result in range) | `decided … (114658 BDD nodes …)` | same |
| `gcd_commutes` at `u32` | `open … not a finite scalar … stated for Lean (bit-level: the body has a data-dependent loop)` | not proved, not refuted; the reason is the loop; no next step offered |
| `gcd_commutes_u8`, `gcd_divides_u8` | `decided … all 65536 cases` | brute force over a small domain: evidence about `u8` inputs only |
| `abs_diff_symmetric`, `min_max_sum` | `decided` (12 k and 11 k nodes) | true, in wrapping arithmetic |
| `interval_holds_bounds`, `hull_covers` (generic `Interval[u32]`) | `open … call to interval_contains_u32: parameter i is not a fixed-width scalar, record, or sum type` | my exported data structure is invisible to the prover |
| `midpoint_is_naive` (false on purpose) | `refuted … counterexample a=1, b=4294967295` | exactly the wrap; I could check it by hand at once |

`wc/laws.oak`:

| Theorem | Verdict | What I understood |
| --- | --- | --- |
| `words_bounded_at_start` | `decided … all 1 cases` | a zero-parameter theorem is a constant check |
| `words_bounded_step` (invariant preserved while the byte counter does not wrap) | `decided … (96654 BDD nodes, parameters in blocks …)` | the invariant is inductive over a record of three `u64` and a `Bool` |
| `words_bounded_step_unguarded` | `refuted … counterexample b=7, c.bytes=18446744073709551615, c.in_word=1, c.words=1` | a real corner: at 2^64 − 1 bytes the counter wraps; fields I did not need are omitted, which helps |
| `lines_bounded_step`, `step_counts_one_byte` | `decided` | |
| `chunk_is_two_steps` (the loop on every two-byte input) | `decided … all 65536 cases` | the loop was executed, not reasoned about |
| `chunk_counts_every_byte` (any `data: []u8`) | `open … parameter data: []u8 is not a fixed-width scalar, record, or sum type` | the statement I wanted is outside the tool |

`calc/app/laws.oak`: `gcd_of_self` (`decided … all 256 cases`) and `midpoint_of_self`
(`decided … 33 BDD nodes`): theorems may name another package's functions.

`probes/prove1` (non-generic twin of `Interval`): all five decide, including a record as a
theorem parameter and `exists (y: u8) { y == x + x }`.

`probes/prove3`: `gcd_never_one` refuted by enumeration (`a = 0, b = 1`); division by zero
refuted as a trap; the guarded division fact open (node budget); out-of-bounds index open;
`x + i32(1) > x` refuted at `x=2147483647`, which told me signed addition wraps.

**What a refutation looks like.** One line with concrete values for the parameters that
matter, named by field path for records. It is the best output in the toolchain. Three
blemishes: two formats, `Bool` as `1`, and a different counterexample on some runs.

**What the words meant to me.** `decided` reads as "we reached a verdict" and needs the next
clause to learn that the verdict is "true"; `proved` would be plainer, and `oak help prove`
reserves `proved` for Lean. `refuted` is unambiguous. `open` is honest, but the line leads with
the wrong reason and ends at "stated for Lean", which is not a place a newcomer can go:
finding 7 shows the statement waiting there is false.
