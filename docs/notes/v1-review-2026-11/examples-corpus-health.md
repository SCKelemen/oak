# Oak v1.0.0 readiness review: `examples-corpus-health`

A lane-agreement snapshot of everything a user might copy: `examples/`, the compiler's test
corpora, the code blocks of the README, and one consumer per standard-library package.

- Snapshot: `specification` @ `6152059b` (`$OAK`). Every reproduction and every failing or
  disagreeing matrix row was repeated with `40d236d3` (`$OAK_HEAD`).
- Host: Apple M4 Max, macOS 26.3.1, Apple clang 21.0.0, zig 0.16.0, deno 2.9.6. 2026-11-29.
- `$WORK` = `probes/examples-corpus-health`

**The short version.** Where two compiled lanes both run a program they agree: 106 of 108 programs,
on exit status and on every byte of standard output, and the interpreter agrees with them on 99 of
100. The two exceptions are both tail recursion. What is not healthy is everything around the
lanes: 12 of the 39 entries in `examples/` do not work as shipped, the native lane cannot build a
function that never returns, the checker accepts duplicate functions and five type names the C
backend cannot emit, a file and its directory are checked by different front ends, and `oak prove`
evaluates theorems in shared mutable state.

## 1. Scope covered

### What ran

Everything ran on copies under `$WORK/corpus`; nothing was written into the repository.

| Corpus | Rows | Notes |
|---|---|---|
| `examples/` | 80 | all 62 `.oak` files and all 18 package directories (`lib/` copied beside it, because `examples/networking/oak.mod` replaces `../../lib/rpc`) |
| `compiler/testdata` | 129 | all of it, not a sample: 84 syntax programs (51 with a declared exit status), 44 diagnostics cases, `stateful_copy` |
| `golden/*_0_source.oak` | 29 | the lane harness's own default corpus |
| documentation | 19 | every `oak` code block of `README.md`, `stdlib/README.md` and `book/` |
| probes | 12 | written for this review: 6 that print (no shipped example writes to standard output), 6 for known cross-lane classes |
| **total** | **269** | 118 declare `main` and went through every build lane |

Lanes, per row (`$WORK/lanes.py`, results in `$WORK/matrix-snap.csv`, one log per cell under
`$WORK/runs/snap/u/<row>/<lane>.log`):

1. `oak vet`, default and `--profile strict`.
2. C lane at `--opt 1` (the default), `--opt 0` and `--opt 3`; `--native`; `--link oak`; `--verified`.
   Each built and run; exit status, signal, standard output and standard error recorded.
3. `--target core/wasm32`, run under Deno; `--target wasip1/wasm32` through zig, run under Deno with
   a minimal WASI host that keeps the guest's fd 1 and fd 2 apart (`$WORK/run2.mjs`);
   `--target linux/arm64` through zig, build only.
4. The interpreter: `oak prove --solver go` on a copy with one appended theorem,
   `(u32_bits_i32(main()) & u32(255)) == u32(<compiled status>)`; on a refutation eight further
   single-theorem runs recover the byte. One evaluation of `main` per process (F5 explains why).
5. `oak test --json` for packages with tests (default `--runs 100`; `--timeout 20s` because of the
   machine load).
6. `oak fmt`: output, a second pass over the output, `oak vet` and emitted C for any changed file.
7. `oak prove` (default solver, `--solver go`, `--witness`) where a program declares theorems or
   protocols.

A cell is one of: an exit status, `trap`, a signal, Wasm engine stack exhaustion, `timeout`
(repeated when the row was re-run alone), not measured, `refused` (the lane says it does not take
the program), a front-end rejection with its code, `cc-fail` (the C compiler or linker rejected
Oak's output), an uncoded error, or a tool crash. Unlike `tools/lanes`, every row stays in the
matrix, standard output is compared, and trap, timeout, refusal and build failure are separate
outcomes.

Also run: `$WORK/recheck.sh` (seventeen minimal reproductions, both binaries); one consumer program
per package registered in `stdlib/source.go` (`$WORK/stdpkgs.py`, both profiles, file and directory
routes, default build and run); the commands the examples document
(`$WORK/examples_docs.sh`); `oak prove` over the six test files that declare theorems or protocols.

Conditions. The machine was saturated by the other reviewers (load average 150 to 480 on 16 cores,
swapping). Per the coordinator's note the matrix ran with two parallel jobs and a 120-second limit
per step (180 for a prove run, 900 for a whole-package test run), and every row with a timeout was re-run
alone; a timeout that did not repeat is not reported. One did not repeat: the native build of
`examples/strings_encoding.oak` (over 120 s in the loaded pass, 24 s alone). The timeouts that did
repeat belong to the three programs that do not terminate by design (`golden/tail_recursion`, two
strict-profile diagnostics cases); once one lane of such a program ran out of time, its remaining
lanes were given 30 seconds. The native lanes were kept for every row:
they were slow only on the library-heavy examples, which had to run in full anyway. The first 11
example rows were measured with four jobs before that note arrived. Build caching was off
(`OAKCACHE=off`) so each lane really built; the native verdict cache was private to each binary.

### What I read

`tools/lanes/*`, `compiler/differential_corpus_test.go`, `internal/pkgargs/pkgargs.go`,
`prove_cmd.go`, `prove/prove.go` (scheduling), `compiler/stdlib.go`, `compiler/modules.go` (load,
package clause, declarations, imports, link inputs), `compiler/wasm.go`,
`compiler/wasm_declarations.go`, `compiler/native_bodies.go`, `asm/check.go` (`enterLabel`),
`nativegen/nativegen.go` (assert), `typechecker/typechecker.go` (predeclaration, platform types),
`typechecker/ffi.go` (exports), `codegen/globals.go`, `codegen/records.go`, `codegen/codegen.go`
(type names), `internal/fmtcmd/fmtcmd.go`, `build_cmd.go`, `stdlib/source.go`; spec chapters
`83-modules.md` §9, `85-discipline.md`, `91-wasm.md` §2, `110-testing.md` (corpus and replay),
`115-tooling.md`, `125-verification.md` §2, `65-machine-memory.md` (placement), `docs/targets.md`.

### What I did not get to

- `linux/arm64` output is built, never executed (no user-mode QEMU here). RISC-V, amd64,
  freestanding and `--link oak-image` targets were not touched.
- `examples/networking` needs `lib/rpc/native/liboakrpc.a`, a Go c-archive with gRPC and QUIC
  dependencies; I did not build it on a saturated machine. Its rows are "not measured" beyond the
  failure to load.
- The full matrix was run with the snapshot binary only. With the head binary I repeated the
  53 rows that fail or disagree, the reproductions, and the standard-library table.
- No Wasmtime here: Wasm ran under Deno's engine. No Lean-backed proving (`--lean --check`).
- Wall-clock figures are from a saturated machine and are indicative only; CPU-time figures are
  given where I rely on a number.

## 2. What is solid

Only what I measured.

- **The compiled lanes agree with each other.** 108 programs ran in at least two of C `--opt 0/1/3`,
  `--native`, `--link oak`, `--verified`, `core/wasm32` and `wasip1`; 106 produce the same exit
  status in every lane that runs them. The two that do not are tail recursion (F4). All eight
  programs that write to standard output produce identical bytes in every lane with a host,
  including the bytes written before a failed assertion.
- **Declared results hold everywhere.** All 51 `.exitN` programs of `compiler/testdata/syntax` exit
  with `N` under C at three optimization levels, `--native` and `wasip1` (51/51 each), under
  `--link oak` (40 admitted), `--verified` (38), `core/wasm32` (35), and the interpreter returns
  `N` for all 51.
- **The interpreter agrees with the compiled program** for 99 of the 100 programs where both
  produce a value. The exception is `int` (F3). With one evaluation per process, `examples/modules`
  agrees too.
- **The diagnostics corpus is exact.** All 44 cases produce the code in their file name; the six
  `.strict` cases pass in the default profile and are rejected under `--profile strict`.
- **Cross builds.** 109 programs build for `wasip1/wasm32` and for `linux/arm64` through zig; every
  WASI module agrees with the host C lane on its outcome (107 exit statuses, one trap and one
  non-terminating program, both by design).
- **`oak fmt`** formats 249 of 251 files (two are left alone as unparsable), is idempotent on all
  249, and changes exactly one file in the corpus.
- **`oak test`**: `examples/testing` 53 of 53, `examples/time` 8 of 8, `examples/timesim` 5 of 5,
  `examples/protobuf` 5 of 5.
- **`oak prove`** decides every row of the standalone examples (`verification_quantum.oak` 9,
  `verification_synthesis.oak` 1, the README theorem 1) and nothing in the shipped tree is
  `refuted`. The test files are a different story (F12).
- **Standard library from a consumer's side.** A one-call consumer of each of the 56 registered
  packages, and of flat `import(std)`, passes `oak vet` in the default **and** the strict profile on
  both the file and the directory route: the 199 recorded loop assumptions inside the library do
  not reject a strict consumer. 49 of the 57 build and exit 0 (the other eight fail at link time: F10).
- **No panic.** No `oak vet`, `build`, `fmt` or `test` invocation in the matrix ended in a Go panic.
  The only tool crashes are the interpreter's stack overflow on two programs (F4).
- **The verifier's numbers on this corpus.** Over the 107 programs the native lane built: 276
  bodies proven equal to their Oak bodies, 1 witnessed, 48 trusted, 50 left to the C backend; in
  58 programs every body is proven.

## 3. Findings

Reproductions are complete programs. `oak` is the snapshot binary; "head" is `40d236d3`.
R-numbers refer to `$WORK/recheck.sh`, whose output for the two binaries
(`$WORK/recheck-snap.txt`, `$WORK/recheck-head.txt`) is identical line for line.
F1 to F5 and F8 belong to other reviewers' areas (native backend, type checker, C backend,
prover, diagnostics); they are reported here because the matrix found them and each has a
root cause.

### F1. `oak build --native` fails on any function that never returns

**high · CONFIRMED · reproduces at head**

```oak
ticks: u32 = 0

tick: (): () {
  ticks = ticks + u32(1)
}

serve: (): () {
  while true {
    tick()
  }
}

main: (): i32 {
  serve()
  0
}
```

```
$ oak build -o serve serve.oak             # C lane: Built
$ oak build --native -o serve serve.oak    # exit 1
native failed:
error[OAK-0000]: native backend: the checker refuses the lowering of serve: serve:4: label done_5 has no known stack displacement: it is only reachable by a later branch
```

With a reachable `break` in the loop the native build succeeds and both lanes exit 42, so the
trigger is exactly "the loop exit is unreachable". An unconditional tail call fails the same way:
`golden/tail_recursion_0_source.oak` (part of `tools/lanes`' default corpus) gets six such errors.
The lane harness prints `refuse` for it and moves on.

Root cause, in two places:

- `asm/check.go:1608-1622` (`enterLabel`): a label reached neither by fall-through from reachable
  code nor by a pending forward branch is an error. The generator emits the loop-exit label and the
  epilogue after an unconditional back edge although nothing can reach them.
- `compiler/native_bodies.go:212-217`: when the checker refuses the selected lowering
  (`selection.Verdict.Outcome == opt.Refused`) each finding is appended with
  `diagnostic.NewDiagnostic` (an error) and nothing is recorded in `result.Fallbacks`. The
  neighbouring case for a body outside the subset (`:196-201`) records the fallback and leaves the
  body to C. So the lane's own output failing the lane's own check stops the build, against the
  flag's help text ("lower Oak bodies through the native backend where its subset reaches").

Why it matters: a loop that never exits is the normal shape of a kernel, a firmware superloop
(`85-discipline.md` names it) and a server. `--link oak` and `--verified` imply `--native`, so none
of Oak's own backends can build such a program today. The code is the placeholder `OAK-0000` and
there is no source position.

### F2. Duplicate top-level functions and types are accepted, and the lanes then disagree

**high · CONFIRMED · reproduces at head (R9, R13, R14, R15)**

```oak
helper: (): i32 = 1
helper: (): i32 = 2
main: (): i32 = helper()
```

| Command | Result |
|---|---|
| `oak vet dup.oak` | `dup.oak: no recorded assumptions`, exit 0 |
| `oak build -o dup dup.oak` | `program.c:494:16: error: redefinition of 'oak_helper'`, exit 1 |
| `oak build --native …` | `object: symbol oak_helper defined twice`, exit 1 |
| `oak build --target core/wasm32 …` | `opt: artifact candidate:wasm.materialize@9669…e24c failed: wasm: invalid or duplicate function name "helper"`, exit 1 |
| `oak prove` with `is_one: theorem () { helper() == 1 }` and `is_two: theorem () { helper() == 2 }` appended | `refuted is_one`, `decided is_two`: the interpreter runs the last definition |

`oak vet` also accepts two `main`s, and `T: type = A | B` followed by `T: type = C | D`. A second
`helper` with another signature silently replaces the first (a call to the first then reports
`OAK-T1201 function expects 1 arguments, got 0`). A duplicate *global* is rejected with
`OAK-T1003`, so the rule exists and is not applied to functions and types.

The shipped tree contains the case: `examples/strings/encoding/` is four files that each declare
`main`. `oak vet examples/strings/encoding` exits 0; every build lane fails after the checker
(Table 2).

Root cause: `typechecker/typechecker.go:1449-1451` (`predeclareFunctionSignature`) returns silently
when the name is already bound and no later pass reports it. The package loader exempts values
from its own duplicate check (`compiler/modules.go:1343`, `dup && kind != modules.KindValue`). For
types the package route reports `OAK-M0103 T redeclared` and the single-file route reports nothing.

Why it matters: it must be decided before the freeze. Accepting it means "the last definition" is
the language (to the prover and the REPL) while no backend builds it; rejecting it after 1.0 breaks
programs that vet today.

### F3. `int`, `uint`, `byte`, `rune` and `uptr` type-check but have no C lowering

**high · CONFIRMED · reproduces at head**

```oak
main: (): i32 {
  x: int = 41
  x == 41 ? 42 | 1
}
```

```
$ oak vet int1.oak      # exit 0
$ oak build -o int1 int1.oak
program.c:484:5: error: use of undeclared identifier 'oak_int'
oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1
```

The same happens with `uint`, `byte`, `rune` and `uptr` as a local's type, and with `int` in a
signature (`unknown type name 'oak_int'`). The checker treats these as primitives
(`typechecker/typechecker.go:26`, `:881`, `:3210` "platform types"; the REPL has `:intsize`), and
`codegen/codegen.go:3994-4006` (`parseTypeExpression`) has no case for them, so they fall through
to the user-type spelling `oak_<name>` (`:3956-3961`). `primitiveCasts` (`:1841-1848`) knows `byte`
and `rune` as conversions only. `20-types.md` does not define `int` or `uint`.

The two lanes that do run such a program disagree on its width. `probes/int_width.oak`
(`x: int = 2147483647`, `y: int = x + 1`, `y > 0 ? 1 | 0`): `core/wasm32` exits 0 (32 bits), the
interpreter proves the result is 1 (64 bits); C, `--native` and `wasip1` do not build. This is the
one interpreter/compiled disagreement in the matrix.

Why it matters: `int` and `byte` are the first type names a C, Go or Rust programmer writes, and
the answer today is a C compiler error on the default lane. Either they are v1 types with one
specified width per target and a lowering in every lane, or the checker must reject them.

### F4. Self tail recursion through a conditional gives four different outcomes, and `oak build` says nothing

**high (a freeze decision) · CONFIRMED · reproduces at head**

```oak
count: (n: u32, acc: u32): u32 = n == u32(0) ? acc | count(n - u32(1), acc + u32(1))

main: (): i32 = i32_bits_u32(count(u32(1000000), u32(0)) & u32(127))
```

| Lane | Result |
|---|---|
| C `--opt 1` (default), `--opt 3`, `--native`, `--link oak`, `wasip1` | exit 64 |
| C `--opt 0` | SIGSEGV (stack overflow) |
| `core/wasm32` | `RangeError: Maximum call stack size exceeded` |
| interpreter (`oak prove`, hence the REPL and `oak test` properties) | `fatal error: stack overflow` from the Go runtime, with a goroutine dump |

`oak vet` records `warning[OAK-D0102] … relies on tail-call elimination the backend does not
guarantee yet`; `oak build` prints nothing in any lane. `85-discipline.md` ("Current enforcement")
lists the lowerable tail sites as the body result, block trailing expressions and the arms of
matches over an identifier with literal or wildcard patterns; the arm of a `cond ? a | b`
conditional is not among them, so the C backend emits an ordinary call and the result depends on
whether clang eliminates it. Only `codegen/` and `nativegen/` implement tail-call lowering at all:
nothing under `compiler/optir*.go`, `compiler/wasm*.go`, `wasm/`, `optir/` or `evaluator/` mentions
tail calls. So `golden/tail_recursion_0_source.oak`, which the C lane runs forever in constant
stack, exhausts the engine's stack on `core/wasm32` and kills `oak prove`.

Why it matters: README.md says control flow "uses `?` rather than `if`/`else`", so this is the
idiomatic way to write a loop recursively, and a debug build (`--opt 0`) of a correct program
crashes with no warning at build time. `tools/lanes` counts both differences as agreement (F14).
The decision to make before the freeze is whether constant-stack tail recursion is a language
guarantee (then every lane implements it or refuses the program) or a property of two backends
(then the build must say so, not only `oak vet`).

### F5. `oak prove` evaluates all theorems of a file in one mutable program state

**high (verification soundness) · CONFIRMED · reproduces at head (R10)**

```oak
counter: i32 = 0

bump: (): i32 {
  counter = counter + 1
  counter
}

first: theorem () { bump() == 1 }
second: theorem () { bump() == 1 }
untouched: theorem () { counter == 0 }

main: (): i32 = 0
```

```
$ oak prove --solver go leak.oak
decided   first: all 1 cases
refuted   second: counterexample (no parameters)
refuted   untouched: counterexample (no parameters)
oak prove: 1 decided, 2 refuted
```

Two identical statements get different verdicts, and a statement true of the initial state is
refuted because an earlier theorem ran. `prove/prove.go:137-150` prepares and runs every theorem
against one interpreter environment; `writesGlobals` (`prove/prove.go:553`) only switches off
parallelism. `125-verification.md` §2 defines a theorem as "the claim that its body is `true` for
every assignment of its parameters" and does not name the state.

This is how the first version of my interpreter lane reported a disagreement for a shipped
example: `examples/modules` (`counter.bump` writes a package global) exits 42 in every compiled
lane; asked for `main()` by nine theorems in one run, the interpreter answered 42, 43, … 50. One
theorem per process gives 42.

Why it matters: a `decided` row is supposed to be usable as a fact. Today its truth depends on the
order of unrelated declarations in the file.

### F6. A file and the directory containing only that file are different programs

**high · CONFIRMED · reproduces at head (R2, R3, R4, R15, R16)**

Three front-end routes exist (`internal/pkgargs/pkgargs.go:156-175`, `prove_cmd.go:124-134`): a
file whose only imports are `import(std)`/`import(testing)` compiles alone; a file with by-path
imports compiles as a REPL-style session; a directory goes through the package loader.

| Program | `oak vet FILE` | `oak vet DIR` (the same file, alone) |
|---|---|---|
| `examples/strings/runtime_utf8.oak` | pass | 4 × `OAK-T1101 expected strings.TextBuilder, got TextBuilder` |
| `import("hash")` never used, `main = 42` | pass | `OAK-M0107 import "hash" is unused` |
| two declarations of type `T` | pass | `OAK-M0103 T redeclared` |
| a missing `)` | `parse failed: …` with no code, file or line | `error[OAK-P0000]: <path>: …` with no line |

`oak prove FILE` is a fourth behaviour: it refuses what `oak build FILE` accepts.

```
$ cat r4/main.oak
import("varint")

size_ok: theorem () { varint.varint_size(u64(300)) == u32(2) }

main: (): i32 = 0
$ oak prove --solver go r4/main.oak
oak prove: import: unsupported module "varint"             # exit 2
$ oak prove --solver go r4
decided   size_ok: at the bit level (1 BDD nodes)           # exit 0
```

Root causes: `compiler/modules.go:549-557` (the package route implicitly loads the library package
`utf8` for a program naming `is_valid_utf8`/`str_from_utf8`, which triggers F7);
`compiler/modules.go:1729` (the unused-import error is suppressed for a session root, and
`pkgargs.go:172` makes a file with by-path imports a session); `prove_cmd.go:133` (`WithSource`,
whose loader `compiler/stdlib.go:16-36` knows only `std` and `testing`).

The shipped effect: each of the three programs in `examples/strings/` builds as a file, and
`oak vet examples/strings` fails. README.md says a file "resolves [imports] as a one-file package
would".

Why it matters: the compatibility promise needs one answer to "does this program compile".
Moving `main.oak` into a project directory, or typing `oak build .`, changes the checker.

### F7. Flat `import(std)` and by-path library imports do not compose, although the spec says they do

**high · CONFIRMED · reproduces at head (R1)**

```oak
import(std)
import("host")

main: (): i32 {
  storage: [32]u8
  dst: [*]u8 = span(&storage)
  builder: TextBuilder = text_builder().append_text(dst, text_literal("n="))
  host.host_write_all(host.host_stdout(), text_literal("x\n"))
  i32_bits_u32(text_result_value(builder.finish_text()))
}
```

```
$ oak vet r1.oak
fluent call .append_text: append_text belongs to the standard library package "strings"; add import("strings")
$ # after adding import("strings") as told:
error[OAK-T1101]: r1b.oak:8:38: [type error] argument 1: expected strings.TextBuilder, got TextBuilder
error[OAK-T1101]: r1b.oak:8:3: [type error] variable builder: expected type TextBuilder, got strings.TextBuilder
```

Without `import("host")` the builder line is `examples/stdlib_strings.oak` and compiles.
`83-modules.md` §9: "A program may use both: the core types are shared … The flat prelude keeps the
flat names." In the implementation, `compiler/stdlib.go:113-137` (`lowerLibrarySugar`) switches the
library sugar (fluent builder calls, text literals, derived codecs) to package-name resolution as
soon as any library package is loaded by path, and `libraryNames.resolve` (`:148-159`) fails closed
for a flat name whose package was not imported by path. Only the core prelude's types (`Option`,
`Result`, `Overflow`) are shared; `TextBuilder`, `TextError` and the rest exist twice.

Why it matters: printing exists only by path (`host` is "a library package only"), and 32 of the 62
example files use `import(std)`. No example that formats text can be extended to print it; the
diagnostic's own advice leads to a second error. This is the concrete cost of open decision (c).

### F8. A syntax error is reported without a line number

**high for a first-time user · CONFIRMED · reproduces at head (R16)**

```
$ printf 'helper: (x: i32): i32 = x + 1\n\nmain: (): i32 {\n  y: i32 = helper(41\n  y\n}\n' > one.oak
$ oak vet one.oak
parse failed: expected next token to be ')', received IDENTITY
```

`compiler/compilation.go:417-419` hands `p.Errors()` to `phaseError`; `parser/parser.go:108-114`
returns only each diagnostic's `Message`, discarding the range and the stable code the parser
recorded. The package route does the same and stamps every message `OAK-P0000` with a `nil` node
(`compiler/modules.go:829-833`). `oak vet examples/intrusive_scheduler.oak` prints one line of
2.5 kB: 55 messages joined by `;`, one of them `unknown REPL command: IntrusiveListNode`.

### F9. Twelve of the 39 entries under `examples/` fail on the default path, and no test notices

**high · CONFIRMED · reproduces at head (all twelve rows identical)**

An entry is a standalone program file or a package directory (Table 2).

| Entry | `oak vet` / `oak build` | Cause |
|---|---|---|
| `intrusive_scheduler.oak`, `record_composition.oak` | parse failure | pre-2026 syntax (`*T`, `fn (self: *T) hook(...)`, `.True ->` arms); last changed 2025-12 |
| `main_scheduler.oak` | `OAK-M0102 cannot resolve import "scheduler"` | imports the file above. The note printed with it, "only the bootstrap standard library imports std and testing exist today" (`compiler/modules.go:1087`), is out of date |
| `bytes/`, `io/`, `unicode/`, `unicode/runes/` | `OAK-P0000` | design sketches in the old syntax (`fn equal(a: []u8, b: []u8) -> Bool =`, `import io`) |
| `networking/` | `OAK-M0112 … link native/liboakrpc.a: stat …: no such file or directory` | needs `make -C lib/rpc native` first (stated in `lib/rpc/README.md`, not in the example). `oak vet` fails too, because `link` inputs are resolved while loading (`compiler/modules.go:2626-2656`). Not measured further. `origin/specification` removed the dependency (`b3da74ac`) |
| `strings/` as a directory | 4 × `OAK-T1101` | F6/F7; its three files are separate programs |
| `strings/encoding/` as a directory | vet passes, every build fails | F2; four `main`s |
| `protobuf/`, `time/` | `OAK-M0102 … contains no .oak files` | test-only packages: `oak test` passes (5 and 8 tests); `oak vet` and `oak build` do not look at `*_test.oak` |

The other 27 entries are healthy. The seven stale files are referenced by no document and no
test. `compiler/differential_corpus_test.go:37-47` takes only `examples/*.oak` matching
`main: (): i32` and skips everything else silently; `tools/lanes` does the same; no test requires
that every file under `examples/` vets.

`examples/` contains no program that writes to standard output (no `import("host")` anywhere).
The hello-world exists only in README.md.

### F10. `oak vet` passes programs that `oak build` rejects; several end in the C compiler or the linker

**medium · CONFIRMED · reproduces at head (R17; the rest in Table 4)**

`115-tooling.md:59` describes `oak vet` as "Run every semantic gate without generating code".

| Program | `oak vet` | `oak build` |
|---|---|---|
| `value := { x: 40, y: 2 }` (`syntax/expressions/record_literal.parse.oak`; also `struct_literal`, `function_literal`) | pass | `error[OAK-T0501] global value needs a type annotation for static storage` |
| a global with a run-time initializer (`syntax/types/generic_application.check.oak`, `golden/simple_function`, `diagnostics/global_runtime_initializer.strict…`) | pass; T0501 is a *warning* | `error[OAK-T0501] … initializer that is not a compile-time constant` |
| `Manager: type = Person & Employee` (`syntax/records/composition.parse.oak`); a record naming undeclared types (`stdlib/README.md:502`) | pass | C: `OAK_UNSUPPORTED_RECORD_LAYOUT(oak_Person);` → "type specifier missing" |
| `export("oak_answer") pub answer: (): i32 = 42` (`syntax/modules/export.parse.oak`) | pass | C: `redefinition of 'oak_answer'` |
| `SHARED: u32 (section: ".shared") = 42` (`syntax/declarations/section.check.oak`) | pass | C on darwin: "mach-o section specifier requires a segment and section"; builds for `linux/arm64` and `wasip1` |
| a consumer of `iosim`, `objsim`, `timesim`, `processsim`, `streamsim` or `entropysim` | pass | linker: `Undefined symbols … _oak_test_host_classify …` (the packages are built on `import(testing)`) |
| a consumer of `objc`; of `timehost` | pass | linker: `_objc_getClass`; `_oak_time_host_monotonic_nanos` |
| F2 and F3 | pass | C |

Root causes: the T0501 checks live in the code generator (`codegen/globals.go:141-145`), so
`Check()` never runs them and one code is a warning for `vet` and an error for `build` in the same
profile; `codegen/records.go:228-231` "fails closed" by emitting an undefined macro for the C
compiler to trip over; `typechecker/ffi.go:1435-1437` does not compare an explicit `export` symbol
with the function's own `oak_<name>`; the section name is passed through
(`codegen/globals.go:173`) with no check against the target's object format; nothing says that a
simulation package needs `oak test`.

Most of these are `.parse`/`.check` corpus entries, required only to parse or check, so none is a
regression. They show that "vet is clean" does not imply "builds", and that checked Oak can reach
raw C and linker messages. PR #826 (later than the head binary) wraps C-stage failures in an Oak
diagnostic; it does not move the checks.

### F11. The shipped examples exercise almost none of the lanes the v1 direction is about

**medium · CONFIRMED**

Of the 20 distinct example programs that build and run: `core/wasm32` admits **0**, `--verified`
**3**, `--link oak` **8**. `examples/verification_quantum.oak`, the verification showcase, is
refused by both native-only lanes (`first_irq, lookup, main stayed with the C backend`). The README
hello-world is refused by `--link oak`: `host__oak_uhost_uwrite is an extern binding to
oak_host_write_call; a natively linked program has no C to provide it`
(`compiler/compilation.go:1074`). The Oak linker cannot link a program that prints.

The direct Wasm emitter refuses every program that imports a library, used or not:

```
$ printf 'import(std)\n\nmain: (): i32 = 42\n' > r5a.oak
$ oak build --target core/wasm32 -o r5a.wasm r5a.oak
wasm: ring_check: type [*]RingCursor is outside the scalar and flattened-aggregate OptIR subset
```

`compiler/wasm_declarations.go:44-49` collects every top-level function of the merged program and
`compiler/wasm.go:53-70` lowers each, stopping at the first one outside the subset. 30 of the 60
`core/wasm32` refusals in the matrix name a library function rather than one the program declares.
The native lane prunes ("494 function(s) main does not reach were not lowered"). `91-wasm.md` says
"No partial successful module may hide a refused function"; a function `main` cannot reach is
absent, not hidden.

Refusal reasons across all 269 rows (Appendix A.5): `--link oak` 44 refusals, 20 of them "main
stayed with the C backend"; `--verified` 58 refusals covering 118 bodies, led by "left to the C
backend: a call" (18) and "proven, resting on a callee that is not proven" (16).

### F12. Eleven invariants in four shipped test files are `open`, and the package route never looks at them

**medium · CONFIRMED · reproduces at head**

No theorem in a shipped example is `refuted`. The standalone examples are fully decided
(`verification_quantum.oak` 9 rows, `verification_synthesis.oak` 1). The security-protocol test
files under `examples/testing/` are not (`oak prove --solver go FILE`; the default solver gives the
same rows):

| File | decided | open | Open invariants (each also has an open generated `__step` row) |
|---|---|---|---|
| `double_ratchet_security_test.oak` | 9 | 4 | `double_ratchet_established_has_live_root`, `double_ratchet_closed_has_no_live_keys` |
| `noise_security_test.oak` | 3 | 6 | `noise_established_has_authenticated_keys`, `noise_closed_has_no_live_traffic_keys`, `noise_pre_auth_has_no_traffic_keys` |
| `security_protocols_test.oak` | 12 | 4 | `ratchet_message_key_matches_state`, `ratchet_closed_has_no_live_keys` |
| `security_resources_test.oak` | 4 | 8 | `ratchet_key_live_iff_message_state`, `ratchet_key_destroyed_has_no_message`, `authorization_requires_bound_auth`, `authorization_locked_has_no_live_evidence` |
| `protocol_data_test.oak`, `protocol_test.oak` | 1, 0 | 0 | |

Every open row reads the same:

```
open      ratchet_message_key_matches_state: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_message_key_matches_state whose body contains the aggregate s in scalar position)) (reachable states: more than 65536 reachable states (raise --cases))
```

Three rungs give up in turn: enumerating the inductive step is over the default budget, the
bit-level rung refuses a record parameter passed on to a helper, and the reachable-state
exploration is over budget too. With `--cases 1048576`, `security_protocols_test.oak` becomes fully
decided (26 s of CPU); `double_ratchet` and `noise` stay open after 45 s and 68 s of CPU (`security_resources_test.oak` at that budget was not measured: the run was stopped when the review closed).

`oak prove examples/testing` prints `oak prove: no theorems`: the package route excludes
`*_test.oak`, so these 51 rows exist only for someone who names each file. No workflow does;
`testing.yml:32` runs `oak test` on the directory, which passes.

Why it matters: these are the examples that state security properties of protocol state machines,
the use the maintainer wants to take over from TLA+ and Apalache, and at the default budget the
tool hands eleven of them to Lean. A native replacement needs the bit-level rung to follow a record
through a helper call, or a symbolic exploration that does not enumerate 2^16 to 2^20 states.

### F13. The interpreter cannot evaluate a program that prints

**medium · CONFIRMED · reproduces at head**

Any `host` write makes a theorem `open … c.span_of requires the native backend; the interpreter
cannot call foreign code` (8 programs in the matrix: the README hello-world, the printing probes,
`golden/c_ffi*`). A property of a function that also logs cannot be decided, and `oak prove FILE`
additionally refuses the by-path import that printing needs (F6). For the interpreter to be the
reference semantics of a systems language it needs a model of the host boundary (collect the
bytes; return the count).

### F14. `tools/lanes` cannot see most of what this matrix found

**medium (test infrastructure) · CONFIRMED by reading `tools/lanes/main.go`**

- Exit status only: `runNative` (`:100-117`) and `runWasm` (`:119-132`) discard output; `run.mjs`
  sends the guest's fd 1 to the host's stderr.
- A row whose C lane yields no number is not compared at all (`:231-235`). A C lane that traps is
  `crash`, not a number, so trapping programs are never compared.
- `agrees` (`:251-256`, pinned by `main_test.go`) accepts `trap` and `crash` where the reference
  timed out. On `golden/tail_recursion` that hides the Wasm stack exhaustion (F4) and the native
  build failure (F1), which is merely `refuse`.
- No interpreter lane, no `--opt 0`/`--opt 3`, no package directories (`examples/*.oak` only), no
  `oak test`.
- CI runs it with `--lanes c,wasip1` only (`.github/workflows/wasm.yml:114`); PR #830 is open.

### F15. Smaller confirmed items

| # | Claim | Sev. | Evidence | Head |
|---|---|---|---|---|
| a | `--native` drops the located assertion message that `85-discipline.md` §5 says a hosted build prints. C lane: `oak: assertion failed at r8.oak:3`; native lane: nothing; both end by SIGTRAP | low | `nativegen/nativegen.go:6350-6353` branches to the shared trap; `codegen/codegen.go:2594` prints. R8 | same |
| b | `oak build -o prog DIR` for a package without `main` ends in the linker (`Undefined symbols … "_main"`); executable versus object is decided by the `.o` suffix alone | low | `build_cmd.go:325`. R7 | same |
| c | `oak fmt` exits 0, silently, on a file that does not parse when its whitespace is already canonical (6 corpus files, e.g. `examples/bytes/bytes.oak`); it reports "left alone: does not parse" only when it would change something | low | `internal/fmtcmd/fmtcmd.go:106-117`. R6 | same |
| d | Under `--profile strict` all six promoted rejections of the diagnostics corpus (T0501, T0202, T0203, B0110, D0102, D0103) are printed as `warning[...]` under the line "<phase> failed:" | low | `$WORK/runs/snap/u/*strict*/vet_strict.log` | not re-run |
| e | A REPL directive is a statement of the file grammar: a file containing `:exit` vets, builds and runs | low, freeze | `compiler/testdata/syntax/repl/exit.parse.oak`, `parser/parser.go:264`. R11 | same |
| f | User-facing errors without a stable code or a position: the fluent-sugar message (F7), `object: symbol … defined twice`, `import: unsupported module`, `opt: artifact candidate:wasm.materialize@<hash> failed`, `OAK-0000` (F1), `parse failed` (F8); placeholder codes `OAK-P0000`, `OAK-T0000` | low | matrix class `error:uncoded` | same |
| g | Building `examples/verification_quantum.oak` with `--native` prints `asm unit quantum_next disagrees with its Oak body at … len(data)=0 …: asm yields 1, Oak yields 0`. The counterexample is not real: on that input the C lanes, the native lane and the interpreter all trap (the generated step function reads `data[0]` first). The validator's Oak-side trap term omits that bounds trap; it fails safe here ("witnessed") | low | `$WORK/probe/qnext.oak` | not re-run |
| h | The first `oak prove` with the default solver compiles the solver written in Oak and lets four C compiler warnings reach the terminal (`program.c:2184:10: warning: returning 'const void *' …`) ; that first run costs 27 s of CPU for the solver build, later runs 0.35 s, `--solver go` 0.22 s (A.8) | low | `$WORK/runs/snap/u/examples__verification_quantum.oak/prove.log` | not re-run |
| i | `stdlib/README.md:86`, the `rings` producer example, is rejected by the borrow checker: `OAK-B0102 owner "data" cannot be used while writable access is active` | low | Table 3, `D:stdlib_README_L86` | same |
| j | The PR #832 C backend bug (`n ? 0 => 10 \| other => other + 1` emits an undeclared `other`) is still present; `core/wasm32` and the interpreter return 42 for the same program | known | R12, `P:match_scalar_binding` | same |
| k | A cold `--native` build verifies slowly even for small programs: `--native --verify-fresh` costs 262 s of CPU for `examples/strings_encoding.oak` (17 lines; the C lane takes 3.5 s), 245 s for `examples/stdlib_strings.oak` (23 lines) and 95 s for the three-line `syntax/declarations/literals.exit2.oak`; with the verdict cache warm the same builds take seconds | medium (performance is a stated requirement; native backend's area) | A.8 | not re-run |

### The failures investigated to a root cause

| Failure in the matrix | Root cause |
|---|---|
| `golden/tail_recursion`, service loops: `--native` exits 1 | `asm/check.go:1608-1622`; `compiler/native_bodies.go:212-217` (F1) |
| `examples/strings/encoding/`: vet passes, all builds fail | `typechecker/typechecker.go:1449-1451`; `compiler/modules.go:1343` (F2) |
| `probes/int_width`: C `cc-fail`, wasm 0, interpreter 1 | `codegen/codegen.go:3994-4006`, `:3956-3961` (F3) |
| `probes/tail_recursion_deep`: 64 / SIGSEGV / stack exhaustion / crash | no conditional tail site in `codegen`; no tail-call lowering in the OptIR/Wasm path or `evaluator/` (F4) |
| `examples/modules`: interpreter 46, compiled 42 (nine theorems in one run) | `prove/prove.go:137-150` (F5) |
| `examples/strings/` as a directory | `compiler/modules.go:549-557` then `compiler/stdlib.go:148-159` (F6, F7) |
| `probes/print_numbers_std_host`: every lane, uncoded error | `compiler/stdlib.go:113-159` (F7) |
| the seven stale examples: one-line parse errors | `compiler/compilation.go:417-419`; `parser/parser.go:108-114`; `compiler/modules.go:829-833` (F8) |
| `golden/simple_function`, `generic_application.check`: vet passes, build `OAK-T0501` | `codegen/globals.go:141-145` (F10) |
| `records/composition.parse`, `stdlib/README.md:502`: C error | `codegen/records.go:228-231` (F10) |
| `modules/export.parse`: C redefinition | `typechecker/ffi.go:1435-1437` (F10) |
| `declarations/section.check`: C error on darwin only | `codegen/globals.go:173` (F10) |
| README hello-world on `core/wasm32` | `compiler/wasm_declarations.go:44-49`; `compiler/wasm.go:53-70` (F11) |
| `examples/networking`: `OAK-M0112` even for `vet` | `compiler/modules.go:2626-2656` (F9) |

## 4. Freeze risks

| Surface | Why it hurts to keep as it is | Decision | Recommendation |
|---|---|---|---|
| What counts as "the same program": `FILE`, `DIR`, `oak prove FILE` (F6) | Three front ends with different acceptance. After 1.0 each difference is a compatibility bug in one direction | Choose one route | Compile a file as a one-file package through the package loader in every command, `oak prove` included; remove the restricted single-file loader and the session leniency from CLI builds |
| Duplicate top-level functions and types (F2) | Accepted today; rejecting later breaks programs, keeping it makes "last definition wins" the language | Reject | `OAK-T1003` for functions and types on both routes before the freeze |
| The primitive type names (F3) | `int`, `uint`, `byte`, `rune`, `uptr` are accepted by the checker, undefined in `20-types.md`, unbuildable in C, 32 bits in one lane and 64 in another | In or out | Either specify them (width per target, in the type chapter) and lower them in every lane, or reject them in the checker. Do not ship names that only the interpreter and the Wasm emitter understand |
| Tail recursion (F4) | `85-discipline.md` promises a loop for some tail sites and records an obligation for the rest; the canonical `cond ? base \| self(...)` form is in "the rest", and the guarantee is implemented in two of five execution paths | Language guarantee or backend property | Add conditional arms to the lowerable tail sites; make `core/wasm32` and the interpreter loop or refuse; print `OAK-D0102` from `oak build`, not only from `oak vet` |
| Flat `import(std)` beside by-path packages (F7; open decision (c)) | The spec promises they mix; they do not. 32 of 62 example files teach the flat form; `host` exists only by path | Keep one spelling, or fix the sugar | Make by-path the v1 spelling and port the examples; keep `import(std)` as a legacy mode that may not be combined with path imports (a coded diagnostic), unless the sugar is changed to resolve by the receiver's type |
| Theorem bodies that write globals (F5) | A verdict depends on declaration order | Define the state | Evaluate each theorem, and each enumerated case, from the initial state; or reject a body that reaches a global write with an `OAK-V` code. Add the sentence to `125-verification.md` §2 |
| REPL directives in the file grammar (F15e) | `:exit` in a `.oak` file is a valid program forever | Remove from files | Parse `:name` only in REPL mode; move `repl/exit.parse.oak` to a REPL test |
| The meaning of `oak vet` (F10) | "Every semantic gate" is the documented contract and is false for T0501, record layout, export symbols, placement, simulation packages | Move the gates | Every rejection before C emission happens in `Check()`; a code has one severity per profile in every command |
| Entry point and exit contract | `main: (): i32`, `main: (): u32` and `main(): i32` are all accepted; the status is the low byte; a trap is SIGTRAP natively (133 from a shell) and `unreachable` on Wasm; a C-lane assertion prints, a native one does not | Write it down | One section in `90-backend.md`: accepted signatures, the low-byte rule, what a trap looks like per target, what is printed; one corpus program per rule |
| Legacy spellings used by shipped examples (`fn name(...) -> T` in `examples/hypervisor/*` and `examples/atomic_counter.oak`; compatibility-tagged `.parse` entries) | README: "Functions do not need a `fn` keyword". Whatever parses at 1.0 parses forever | Per form | Port the examples to the canonical form now; publish the list of compatibility forms 1.0 keeps |
| `oak test` writes failure artifacts beside the package (`testdata/oak/<Test>/<digest>.json`), also for a per-case timeout on a busy machine | Location and schema become tool contract. In a four-job run on the loaded machine `examples/timesim` saved a `liveness` timeout artifact for `PropertyGenerators`; run alone with the default 2-second limit the suite passes 5 of 5 and writes nothing | Confirm | Keep the location; record timeouts that did not reproduce differently; document `--timeout` for loaded CI |

## 5. Gaps against what a 1.0 user expects

| Gap | Addable compatibly after 1.0? |
|---|---|
| No example prints; no `examples/README.md`; no example reads arguments, input or a file | Yes. It should still precede 1.0: the examples are the tutorial |
| No example passes all of Oak's own lanes: `core/wasm32` admits none of the 20, `--verified` 3, `--link oak` 8 (F11) | Yes |
| The Oak linker cannot link a program that writes to the host (F11) | Yes |
| The interpreter has no model of host writes and no recursion bound; `oak prove`, the REPL and `oak test` properties inherit both (F4, F13) | The model: yes. The crash should be fixed before 1.0 |
| `oak prove FILE` with by-path imports (F6) | It is the same change as the freeze item |
| `oak vet` cannot check `*_test.oak`; on a test-only package it reports "contains no .oak files" | Yes |
| Source positions for syntax errors (F8) | Yes |
| The simulation packages (`iosim`, `objsim`, `timesim`, `processsim`, `streamsim`, `entropysim`) and `objc` fail at link time from an ordinary `oak build`, with no Oak diagnostic (F10) | Yes |
| A lane-agreement gate in CI that includes the native lanes, `--opt 0`, the interpreter and standard output (F14) | Yes |
| `linux/arm64` (tier 1) output is built but not executed on this host | Yes (CI) |

## 6. Debt and maintainability

- Four harnesses each carry their own idea of "the corpus": `tools/lanes` (`golden/*_0_source.oak`,
  `examples/*.oak`, `compiler/testdata/syntax` with `^main:`), `compiler/differential_corpus_test.go`
  (golden plus `examples/*.oak` matching `main: (): i32`), `compiler/e2e_stdlib_text_test.go:370`
  (a hand-written list of eight example paths), `wasip1_cli_test.go:71-74` (four). None walks
  `examples/` recursively, so a new or broken example is invisible to all of them.
- `tools/lanes/main_test.go` pins `agrees("timeout", "trap")` and `agrees("timeout", "crash")` as
  intended behaviour.
- Seven dead example files and two golden sources that no longer parse
  (`golden/adt_with_values_0_source.oak`, `golden/package_import_0_source.oak`) sit beside live
  ones with nothing marking them.
- "Fail closed in C" as a pattern: `OAK_UNSUPPORTED_RECORD_LAYOUT` and
  `OAK_GLOBAL_NEEDS_TYPE_ANNOTATION` (`codegen/records.go:230`, `codegen/globals.go:142`) are text
  emitted only to make the C compiler fail. Each is a check that belongs in the checker.
- Placeholder codes on shipped paths: `OAK-0000` (native), `OAK-P0000` (every parse error on the
  package route), `OAK-T0000` (three `.parse` corpus files).
- Documentation code is untested: of 19 Oak blocks in README.md, stdlib/README.md and `book/`, one
  fails the borrow checker and one passes `vet` only because unknown type names are accepted
  (open decision (b)).
- The matrix of this review is about 1,700 lines of Python, zsh and JavaScript. The first pass over
  244 rows took 28 minutes of wall-clock with two jobs on a saturated machine; retries, the added
  rows and the interpreter pass took another 25. The same
  checks as one Go test over a pinned corpus would replace the four partial harnesses.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| ECH-1 | Native lane builds functions that do not return | F1 | `oak build --native` and `--link oak` succeed on `serve.oak` (F1) and on `golden/tail_recursion_0_source.oak`; a checker refusal of one body leaves that body to C with an information diagnostic and never fails the build; new corpus case `syntax/control/loop_forever` built in every lane | S | P0 | — |
| ECH-2 | Reject duplicate top-level functions and types | F2 | `oak vet` exits 1 with `OAK-T1003` naming both positions for: two functions of one name in a file; in two files of a package; two `main`s; two types of one name, on both routes. Diagnostics corpus gains `duplicate_function…` and `duplicate_type…`; `oak vet examples/strings/encoding` reports that code | S | P0 | — |
| ECH-3 | Decide the primitive type names | F3 | For each of `int`, `uint`, `byte`, `rune`, `uptr`: either `x: T = 41` builds and exits 42 in C at three levels, `--native`, `wasip1`, `core/wasm32`, with the interpreter agreeing and the width stated in `20-types.md`, or `oak vet` rejects it with a coded diagnostic. `probes/int_width.oak` gives one answer in every lane | S–M | P0 | maintainer decision |
| ECH-4 | Constant-stack tail recursion in every lane, or an honest refusal | F4 | `probes/tail_recursion_deep.oak` exits 64 under C `--opt 0`, `core/wasm32` and the interpreter (or each of the three refuses it with a coded diagnostic); `oak build` prints `OAK-D0102` when it applies; `oak prove` on unbounded recursion ends in an `open` row, never in a Go fatal error | M | P0 | maintainer decision |
| ECH-5 | Hermetic theorem evaluation | F5 | In `leak.oak`, `first` and `second` get the same verdict and `untouched` is decided (or all three are rejected with one `OAK-V` code); nine theorems calling `main()` of `examples/modules` in one run all see 42; one sentence added to `125-verification.md` §2 | S–M | P0 | — |
| ECH-6 | One front end for a file and its directory | F6 | A test that, for every single-file program in `examples/`, `compiler/testdata/syntax` and `golden/`, compares `oak vet FILE` with `oak vet` of a directory holding only that file (status and codes) reports 0 differences; `oak prove FILE` accepts every import `oak build FILE` accepts | M | P0 | ECH-7 |
| ECH-7 | Decide and implement the `import(std)` and by-path story | F7 | Either R1 builds and `oak vet examples/strings` passes, or mixing is a coded diagnostic, `83-modules.md` §9 says so, and no file under `examples/` uses `import(std)` | M | P0 | maintainer decision |
| ECH-8 | Positions and codes for syntax errors | F8 | `oak vet one.oak` prints `error[OAK-P…]: one.oak:4:21: …` on both routes, one diagnostic per line | S | P0 | — |
| ECH-9 | Examples are a tested contract | F9 | A Go test walks `examples/` recursively and requires, for every file and directory, `oak vet` to pass and, where `main` exists, C, `--native` and `wasip1` to build, run and agree with the interpreter; exceptions are an explicit list with reasons. The seven stale files are ported or deleted; `examples/strings/` and `examples/strings/encoding/` hold one program per directory; `examples/README.md` lists each example with its command; `examples/hello` prints | M | P0 | ECH-2, ECH-7 |
| ECH-10 | Remove REPL directives from the file grammar | F15e | A `.oak` file containing `:exit` is a parse error; the REPL still accepts it | S | P0 | — |
| ECH-11 | `oak vet` runs every gate | F10 | For every program in the corpus of this review, `vet` passing implies `build --emit-c` plus the C compiler and linker passing (0 violations; today 13 rows of the matrix and 8 standard-library consumers, Tables 4 and 5); T0501 has one severity per profile in every command; no `OAK_UNSUPPORTED_*` text reaches C; a simulation package in an ordinary build is an Oak diagnostic | M | P1 | ECH-2, ECH-3 |
| ECH-12 | The lane matrix as the gate | F14 | `tools/lanes` compares standard output, keeps every row, reports trap, stack exhaustion, timeout, refusal, build failure and crash separately, adds the interpreter and `--opt 0`/`--opt 3`, takes package directories, and runs in CI with the native lanes | M | P1 | #830 |
| ECH-13 | The direct Wasm emitter admits by reachability | F11 | `import(std)` plus `main = 42` builds for `core/wasm32`; the admitted count over the lane corpus is reported before and after | M | P1 | — |
| ECH-14 | The interpreter models host writes | F13 | `oak prove` decides a theorem about the exit status of the README hello-world (bytes collected, not written) | M | P1 | ECH-6 |
| ECH-15 | Small diagnostics | F15a–d, f | The native lane prints `oak: assertion failed at file:line`; `oak build -o x DIR` without `main` is an Oak diagnostic; `oak fmt` exits 1 for an unparsable file whatever its whitespace; promoted strict rejections are labelled `error`; no user-facing message lacks an `OAK-` code | S each | P1 | — |
| ECH-16 | `oak vet` for tests | §5 | `oak vet DIR` checks `*_test.oak` (or `--tests` does); a test-only package no longer reports "contains no .oak files" | S | P2 | — |
| ECH-17 | Documentation code is compiled | §6 | A test extracts every `oak` block of README.md and stdlib/README.md, and requires `oak vet` to pass or the block to be marked as a fragment | S | P2 | — |
| ECH-18 | The shipped protocol invariants are decided natively and checked in CI | F12 | `oak prove` reaches the theorems in `*_test.oak` on the package route; a CI job runs it over `examples/`; the eleven invariants of `examples/testing/*security*_test.oak` are `decided` at the default budget, or each open row is listed with its reason in the example | M–L | P1 | ECH-5, ECH-6 |

## 8. Open questions for the maintainer

1. Is `import(std)` in the v1 language? Recommended: no. By-path packages only, examples ported,
   the flat prelude kept as an unpromised legacy mode.
2. May `oak build main.oak` and `oak build .` (one file) ever differ? Recommended: never.
3. Are `int`, `uint`, `byte`, `rune`, `uptr` v1 types? Recommended: `byte` and `rune` as aliases
   of `u8` and `u32` (the casts already say so); `int`, `uint`, `uptr` rejected until the type
   chapter gives them a width per target.
4. Is constant-stack tail recursion a language guarantee? Recommended: yes, including the arms of
   a conditional, and every lane either implements it or refuses the program.
5. May a theorem body change program state? Recommended: no (reject). Any other answer than
   "initial state, each time" makes verdicts depend on declaration order.
6. Which lanes must every shipped example pass? Recommended: C at all three levels, `--native`,
   `wasip1`, `linux/arm64` and the interpreter, with a generated table per example; `--verified`
   and `core/wasm32` reported, and at least one example that passes each.
7. What is the entry-point and exit contract? Recommended: specify once and test per target.
8. Port or delete the dead examples? Recommended: delete `bytes/`, `io/`, `unicode/`,
   `intrusive_scheduler.oak`, `main_scheduler.oak`, `record_composition.oak`. They describe a
   language that no longer exists.

## 9. Outside my scope

Each of these is a finding above with its evidence; the owner is another reviewer.

- Native backend: F1 (non-returning functions), F15a (assertion text), F15g (the validator's
  Oak-side trap term for `quantum_next` omits a bounds trap).
- Type checker and C backend: F2 (duplicates), F3 (primitive names).
- Prover and interpreter: F5 (shared state), F4 (Go stack overflow), F12 (eleven open invariants in shipped test files), F13 (no host model). For the
  maintainer's direction (replace Lean, TLA+ and the rest with `oak prove`): a native replacement
  needs verdicts that do not depend on declaration order, an evaluator that cannot be crashed by the
  program under proof, a model of the host boundary, and the same import resolution as the build.
  Speed was not the limit on this corpus: `--solver go` decides the nine rows of
  `verification_quantum.oak` in 0.22 s of CPU.
- Diagnostics: F8 (positions), F15d and F15f (labels and codes).
- Standard library: the eight packages that cannot be linked from an ordinary build (F10), and
  the README example that fails the borrow checker (F15i).

## Appendix A. Tables

Generated by `$WORK/mdtables.py`, `$WORK/stdtable.py` and `$WORK/report.py` from `$WORK/matrix-snap.csv` and the per-cell logs.

### Table 1. Lanes by corpus group (programs that declare `main`)

Each cell is *built / ran to an exit status*, out of the programs in the group.

| Group | Units | Programs | C `--opt 1` | C `--opt 0` | C `--opt 3` | `--native` | `--link oak` | `--verified` | `core/wasm32` | `wasip1/wasm32` | `linux/arm64` | Interpreter value |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `examples/` (files and package directories) | 80 | 26 | 23 / 23 | 23 / 23 | 23 / 23 | 23 / 23 | 10 / 10 | 4 / 4 | 0 / 0 | 23 / 23 | 23 | 22 |
| code blocks of README, stdlib/README, book | 19 | 5 | 5 / 5 | 5 / 5 | 5 / 5 | 5 / 5 | 3 / 3 | 1 / 1 | 1 / 1 | 5 / 5 | 5 | 4 |
| `compiler/testdata` | 129 | 58 | 56 / 54 | 54 / 54 | 54 / 54 | 54 / 54 | 42 / 42 | 39 / 39 | 38 / 38 | 55 / 55 | 55 | 55 |
| `golden/*_0_source.oak` | 29 | 17 | 17 / 16 | 17 / 16 | 17 / 16 | 16 / 16 | 9 / 9 | 8 / 8 | 9 / 8 | 17 / 16 | 17 | 14 |
| probes written for this review | 12 | 12 | 9 / 9 | 9 / 8 | 9 / 9 | 9 / 9 | 2 / 2 | 0 / 0 | 4 / 3 | 9 / 9 | 9 | 5 |

### Table 2. `examples/`: every standalone program and every package directory

Cells: an exit status, `trap`, `built` (no `main`, object output), `refused` (the lane states it does not take the program), a diagnostic code or `parse` (front-end rejection), `cc-fail` (the C compiler or linker rejected Oak's output), `n/m` = not measured. Files that are members of a multi-file package are listed with their package directory, not alone.

| Example | vet | strict | C O1 | C O0 | C O3 | native | link oak | verified | core wasm | wasip1 | linux | interp | test | prove |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `atomic_counter.oak` | pass | pass | built |  |  |  |  |  |  |  |  |  |  |  |
| `intrusive_scheduler.oak` | parse | parse | parse |  |  |  |  |  |  |  |  |  |  |  |
| `main_scheduler.oak` | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 | OAK-M0102 |  |  |  |
| `record_composition.oak` | parse | parse | parse |  |  |  |  |  |  |  |  |  |  |  |
| `stdlib_builder.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `stdlib_deque_ids.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `stdlib_intrusive_queue.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `stdlib_priority_queue.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `stdlib_queue_transfer.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `stdlib_ring.oak` | pass | pass | 42 | 42 | 42 | 42 | 42 | refused | refused | 42 | ok | 42 |  |  |
| `stdlib_strings.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `strings/encoding/ascii.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `strings/encoding/utf16.oak` | pass | pass | 42 | 42 | 42 | 42 | 42 | refused | refused | 42 | ok | 42 |  |  |
| `strings/encoding/utf32.oak` | pass | pass | 42 | 42 | 42 | 42 | 42 | refused | refused | 42 | ok | 42 |  |  |
| `strings/encoding/utf8.oak` | pass | pass | 42 | 42 | 42 | 42 | 42 | 42 | refused | 42 | ok | 42 |  |  |
| `strings/logascii.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `strings/runtime_utf8.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `strings/strings.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `strings_encoding.oak` | pass | pass | 42 | 42 | 42 | 42 | 42 | refused | refused | 42 | ok | 42 |  |  |
| `verification_quantum.oak` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  | decided=9 |
| `verification_synthesis.oak` | pass | pass | 0 | 0 | 0 | 0 | 0 | 0 | refused | 0 | ok | 0 |  | decided=1 |
| `asm/` | pass | discipline | 42 | 42 | 42 | 42 | 42 | 42 | refused | 42 | ok | 42 |  |  |
| `bytes/` | OAK-P0000 | OAK-P0000 | OAK-P0000 |  |  |  |  |  |  |  |  |  |  |  |
| `checkpoint/` | pass | discipline | built |  |  |  |  |  |  |  |  |  |  |  |
| `hypervisor/` | pass | pass | built |  |  |  |  |  |  |  |  |  |  |  |
| `io/` | OAK-P0000 | OAK-P0000 | OAK-P0000 |  |  |  |  |  |  |  |  |  |  |  |
| `modules/` | pass | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | ok | 42 |  |  |
| `modules/counter/` | pass | pass | built |  |  |  |  |  |  |  |  |  |  |  |
| `modules/geometry/` | pass | pass | built |  |  |  |  |  |  |  |  |  |  |  |
| `networking/` | OAK-M0102 | OAK-M0102 | OAK-M0102 |  |  |  |  |  |  |  |  |  | OAK-M0112 |  |
| `protobuf/` | OAK-M0102 | OAK-M0102 | OAK-M0102 |  |  |  |  |  |  |  |  |  | 5 pass |  |
| `sme/` | pass | pass | 42 | 42 | 42 | 42 | 42 | refused | refused | 42 | ok | 42 |  |  |
| `strings/` | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 | OAK-T1101 |  |  |  |
| `strings/encoding/` | pass | pass | cc-fail | cc-fail | cc-fail | error:uncoded | error:uncoded | error:uncoded | refused | cc-fail | cc-fail |  |  |  |
| `testing/` | pass | pass | built |  |  |  |  |  |  |  |  |  | 53 pass |  |
| `time/` | OAK-M0102 | OAK-M0102 | OAK-M0102 |  |  |  |  |  |  |  |  |  | 8 pass |  |
| `timesim/` | pass | pass | built |  |  |  |  |  |  |  |  |  | 5 pass |  |
| `unicode/` | OAK-P0000 | OAK-P0000 | OAK-P0000 |  |  |  |  |  |  |  |  |  |  |  |
| `unicode/runes/` | OAK-P0000 | OAK-P0000 | OAK-P0000 |  |  |  |  |  |  |  |  |  |  |  |

Distinct example programs that build and run on the default path: **20**. Of these, ran to the same status under: C `--opt 0` 20, C `--opt 3` 20, `--native` 20, `--link oak` 8, `--verified` 3, `core/wasm32` 0, `wasip1/wasm32` 20; built for `linux/arm64` 20; interpreter value equal 20.

Entries shown: 39; entries where `oak vet` or the default `oak build` fails: 12.

### Table 3. Probes written for this review, and the Oak code blocks of README.md, stdlib/README.md and `book/`

`P:` probes (`$WORK/corpus/probes`), `D:` documentation blocks named by file and line (`$WORK/corpus/docsnippets`). `stack` = the Wasm engine's call stack was exhausted; `crash` = the tool died with a Go fatal error.

| Program | vet | C O1 | C O0 | C O3 | native | link oak | verified | core wasm | wasip1 | interp | stdout equal in all lanes that ran |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `D:README_L121` | pass | 0 | 0 | 0 | 0 | 0 | refused | refused | 0 | 0 |  |
| `D:README_L255` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:README_L48` | pass | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |  |
| `D:README_L74` | pass | 0 | 0 | 0 | 0 | refused | refused | refused | 0 | no-host | yes |
| `D:book_concurrency_csp_models_L30` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:book_concurrency_csp_models_L94` | OAK-T1001 | OAK-T1001 |  |  |  |  |  |  |  |  |  |
| `D:book_foundations_layout_L28` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:book_foundations_layout_L82` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:book_hierarchies_intrusive_L21` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:book_hierarchies_intrusive_L73` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:book_structures_catalog_L14` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:book_structures_constructing_guarantees_L23` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:book_structures_constructing_guarantees_L66` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:stdlib_README_L383` | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | 42 |  |
| `D:stdlib_README_L436` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:stdlib_README_L46` | pass | 42 | 42 | 42 | 42 | 42 | refused | refused | 42 | 42 |  |
| `D:stdlib_README_L502` | pass | cc-fail |  |  |  |  |  |  |  |  |  |
| `D:stdlib_README_L600` | pass | built |  |  |  |  |  |  |  |  |  |
| `D:stdlib_README_L86` | OAK-B0102 | OAK-B0102 |  |  |  |  |  |  |  |  |  |
| `P:global_helper` | pass | 21 | 21 | 21 | 21 | refused | refused | refused | 21 | 21 |  |
| `P:global_helper_stmt` | pass | 16 | 16 | 16 | 16 | refused | refused | refused | 16 | 16 |  |
| `P:hello` | pass | 0 | 0 | 0 | 0 | refused | refused | refused | 0 | no-host | yes |
| `P:int_width` | pass | cc-fail | cc-fail | cc-fail | cc-fail | refused | refused | 0 | cc-fail | 1 |  |
| `P:match_adt_payload` | pass | 42 | 42 | 42 | 42 | 42 | refused | 42 | 42 | 42 |  |
| `P:match_scalar_binding` | pass | cc-fail | cc-fail | cc-fail | cc-fail | refused | refused | 42 | cc-fail | 42 |  |
| `P:print_both_streams` | pass | 7 | 7 | 7 | 7 | refused | refused | refused | 7 | no-host | yes |
| `P:print_exit_wide` | pass | 42 | 42 | 42 | 42 | refused | refused | refused | 42 | no-host | yes |
| `P:print_numbers` | pass | 30 | 30 | 30 | 30 | refused | refused | refused | 30 | no-host | yes |
| `P:print_numbers_std_host` | error:uncoded | uncoded | uncoded | uncoded | uncoded | uncoded | uncoded | uncoded | uncoded | n/a |  |
| `P:print_then_trap` | pass | trap | trap | trap | trap | refused | refused | refused | trap | no-host | yes |
| `P:tail_recursion_deep` | pass | 64 | segv | 64 | 64 | 64 | refused | stack | 64 | crash |  |

### Table 4. Rows where `oak vet` passes and the default `oak build` fails

| Program | Stage that rejects | Message |
|---|---|---|
| `examples/strings/encoding/` | C compiler | error: redefinition of 'oak_main' |
| `D:stdlib_README_L502.oak` | C compiler | error: type specifier missing, defaults to 'int'; ISO C99 and later do not support implicit int [-Wimplicit-int] |
| `P:int_width.oak` | C compiler | error: use of undeclared identifier 'oak_int' |
| `P:match_scalar_binding.oak` | C compiler | error: use of undeclared identifier 'other' |
| `diagnostics/global_runtime_initializer.strict.error.typecheck.OAK-T0501.oak` | `oak build`, OAK-T0501 | 2:1: global bad has an initializer that is not a compile-time constant; … |
| `syntax/declarations/section.check.oak` | C compiler | error: argument to 'section' attribute is not valid for this target: mach-o section specifier requires a segment and sec |
| `syntax/expressions/record_literal.parse.oak` | `oak build`, OAK-T0501 | 1:1: global value needs a type annotation for static storage |
| `syntax/expressions/struct_literal.parse.oak` | `oak build`, OAK-T0501 | 1:1: global value needs a type annotation for static storage |
| `syntax/functions/function_literal.parse.oak` | `oak build`, OAK-T0501 | 1:1: global f needs a type annotation for static storage |
| `syntax/modules/export.parse.oak` | C compiler | error: redefinition of 'oak_answer' |
| `syntax/records/composition.parse.oak` | C compiler | error: type specifier missing, defaults to 'int'; ISO C99 and later do not support implicit int [-Wimplicit-int] |
| `syntax/types/generic_application.check.oak` | `oak build`, OAK-T0501 | 4:1: global value has an initializer that is not a compile-time constant; … |
| `golden/simple_function_0_source.oak` | `oak build`, OAK-T0501 | 14:1: global sum has an initializer that is not a compile-time constant; … |

13 rows. The eight standard-library consumers that fail at link time are in Table 5.


### Table 5. One consumer per standard-library package (`stdlib/source.go`, `Packages`) and flat `import(std)`

Each program imports the package and calls one exported member (`$WORK/stdpkgs/<name>/main.oak`). "file" is `oak vet main.oak`, "dir" is `oak vet .` in a directory holding only that file. Recorded assumptions are the library's own (mostly `OAK-D0103` loops); the strict profile does not charge them to the consumer.

| Package | vet default (file) | recorded assumptions | vet strict (file) | vet default (dir) | vet strict (dir) | default build | run | same at head |
|---|---|---|---|---|---|---|---|---|
| `bytes` | pass | 7 | pass | pass | pass | ok | exit=0 | yes |
| `bitset` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `endian` | pass | 7 | pass | pass | pass | ok | exit=0 | yes |
| `buffer` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `array_list` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `iosim` | pass | 44 | pass | pass | pass | cc-fail — undefined symbol _oak_test_host_classify |  | yes |
| `ionative` | pass | 5 | pass | pass | pass | ok | exit=0 | yes |
| `objsim` | pass | 21 | pass | pass | pass | cc-fail — undefined symbol _oak_test_host_classify |  | yes |
| `strings` | pass | 71 | pass | pass | pass | ok | exit=0 | yes |
| `unicode` | pass | 4 | pass | pass | pass | ok | exit=0 | yes |
| `json` | pass | 101 | pass | pass | pass | ok | exit=0 | yes |
| `utf8` | pass | 71 | pass | pass | pass | ok | exit=0 | yes |
| `literals` | pass | 14 | pass | pass | pass | ok | exit=0 | yes |
| `wide` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `filters` | pass | 8 | pass | pass | pass | ok | exit=0 | yes |
| `hash_table` | pass | 11 | pass | pass | pass | ok | exit=0 | yes |
| `bitset_algebra` | pass | 3 | pass | pass | pass | ok | exit=0 | yes |
| `sort` | pass | 23 | pass | pass | pass | ok | exit=0 | yes |
| `varint` | pass | 9 | pass | pass | pass | ok | exit=0 | yes |
| `protobuf` | pass | 75 | pass | pass | pass | ok | exit=0 | yes |
| `random` | pass | 4 | pass | pass | pass | ok | exit=0 | yes |
| `uuid` | pass | 25 | pass | pass | pass | ok | exit=0 | yes |
| `path` | pass | 89 | pass | pass | pass | ok | exit=0 | yes |
| `reduce` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `tensor` | pass | 17 | pass | pass | pass | ok | exit=0 | yes |
| `shape` | pass | 17 | pass | pass | pass | ok | exit=0 | yes |
| `grapheme` | pass | 75 | pass | pass | pass | ok | exit=0 | yes |
| `normalize` | pass | 79 | pass | pass | pass | ok | exit=0 | yes |
| `float` | pass | 22 | pass | pass | pass | ok | exit=0 | yes |
| `causal_frontier` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `encoding` | pass | 20 | pass | pass | pass | ok | exit=0 | yes |
| `url` | pass | 21 | pass | pass | pass | ok | exit=0 | yes |
| `math` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `hash` | pass | 12 | pass | pass | pass | ok | exit=0 | yes |
| `crypto/subtle` | pass | 3 | pass | pass | pass | ok | exit=0 | yes |
| `crypto/hmac` | pass | 14 | pass | pass | pass | ok | exit=0 | yes |
| `crypto/hkdf` | pass | 15 | pass | pass | pass | ok | exit=0 | yes |
| `mx` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `time` | pass | 16 | pass | pass | pass | ok | exit=0 | yes |
| `timesim` | pass | 26 | pass | pass | pass | cc-fail — undefined symbol _oak_test_host_classify |  | yes |
| `timenative` | pass | 16 | pass | pass | pass | ok | exit=0 | yes |
| `timehost` | pass | 16 | pass | pass | pass | cc-fail — undefined symbol _oak_time_host_monotonic_nanos |  | yes |
| `arena` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `host` | pass | 3 | pass | pass | pass | ok | exit=0 | yes |
| `process` | pass | 9 | pass | pass | pass | ok | exit=0 | yes |
| `processnative` | pass | 11 | pass | pass | pass | ok | exit=0 | yes |
| `processsim` | pass | 19 | pass | pass | pass | cc-fail — undefined symbol _oak_test_host_classify |  | yes |
| `streamnative` | pass | 3 | pass | pass | pass | ok | exit=0 | yes |
| `streamsim` | pass | 10 | pass | pass | pass | cc-fail — undefined symbol _oak_test_host_classify |  | yes |
| `crypto/drbg` | pass | 16 | pass | pass | pass | ok | exit=0 | yes |
| `entropynative` | pass | 17 | pass | pass | pass | ok | exit=0 | yes |
| `entropysim` | pass | 26 | pass | pass | pass | cc-fail — undefined symbol _oak_test_host_classify |  | yes |
| `pagesnative` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `slab` | pass | 3 | pass | pass | pass | ok | exit=0 | yes |
| `rings` | pass | 2 | pass | pass | pass | ok | exit=0 | yes |
| `objc` | pass | 2 | pass | pass | pass | cc-fail — undefined symbol _objc_getClass |  | yes |
| `std (flat)` | pass | 199 | pass | pass | pass | ok | exit=0 | yes |

Totals: vet_default_file {'pass': 57}; vet_strict_file {'pass': 57}; vet_default_dir {'pass': 57}; vet_strict_dir {'pass': 57}; build {'ok': 49, 'cc-fail': 8}; run {'exit=0': 49, '': 8}

### A.5 Refusal reasons per lane, all 269 rows

```
== top refusal reasons per lane ==
[oaklink] 44 refusals
    20  link: main stayed with the C backend (the native backend's diagnostics name why); a natively linked program lowers every body
     6  link: host__oak_uhost_uwrite is an extern binding to oak_host_write_call; a natively linked program has no C to provide it
     2  link: the global example_dcom_shello_scounter__value needs the C backend; a natively linked program has none
     2  link: the global counter needs the C backend; a natively linked program has none
     1  link: append_text, text_case_size, text_require stayed with the C backend (the native backend's diagnostics name why); a natively linked program lowers every body
     1  link: text_copy stayed with the C backend (the native backend's diagnostics name why); a natively linked program lowers every body
     1  link: append_text stayed with the C backend (the native backend's diagnostics name why); a natively linked program lowers every body
     1  link: append_text, main, text_require stayed with the C backend (the native backend's diagnostics name why); a natively linked program lowers every body
[verified] 58 refusals
    58  (see the per-body table below)
[wasm] 60 refusals
    36  type T is outside the scalar and flattened-aggregate OptIR subset
     4  expression type T is outside the scalar OptIR subset
     4  zero-initialized local values of type T is outside the scalar and flattened-aggregate OptIR subset
     2  assignment to nonlocal example_dcom_shello_scounter__value is outside the first OptIR subset
     2  nativeCPU options are not supported
     2  assignment to nonlocal counter is outside the first OptIR subset
     2  requires concrete, non-extern, non-dispatched functions
     1  top-level *ast.PackageStatement is outside oak.wasm.scalar.v2 (functions, typetag declarations and global bindings only)
[verified] bodies that hold programs back, by reason (118 bodies)
    18  left to the C backend: a call to f
    16  proven, resting on a callee that is not proven
    11  left to the C backend: identifier x
     6  witnessed: no register is an affine image of the loop variable x of loop N at its header
     4  trusted: the Oak body contains a call to f whose body contains a condition that is not a comparison (*ast.Invo
     4  trusted: the Oak body contains *ast.BlockStatement
     4  trusted: the Oak body contains an expression statement before the end of a block
     4  left to the C backend: a span value (slice)
     3  trusted: a 8-byte store at offset 0 of a storage element, which is no field
     3  witnessed: the loop proof's diagram budget ran out in the coupling search
     3  trusted: a call to f whose body contains a call to f whose body contains a condition that is not a comparison
     3  trusted: a call to f whose body contains a condition that is not a comparison (*ast.InvocationExpression)
     3  left to the C backend: a local of type T
     2  left to the C backend: a call to f returning T

== native lane: per-body verdicts over programs that built (107 programs) ==
   bodies: {'proven': 276, 'witnessed (evidence, not proof)': 1, 'trusted (not verified)': 48, 'left to the C backend': 50}
   programs: {'every body proven': 58, 'some body witnessed/trusted/left to C': 49, 'validator printed a disagreement': 1}
   top reasons a body is left to C:
      15  a call to f
       4  identifier i
       2  a call to f returning f
       2  identifier n
       2  a local of type string
       1  the span local storage: the callee-saved registers are exhausted
   top reasons a body is trusted rather than proven:
      16  a call to f whose body contains a condition that is not a comparison (*ast.InvocationExpre
      15  a 8-byte store at offset 8 of a storage element, which is no field (in a loop body
      13  more paths than the verifier's budget (a loop whose trip count depends on the inputs, or t
      13  a 8-byte store at offset 0 of a storage element, which is no field
      12  the Oak body contains an expression statement before the end of a block
      12  unbound stack argument read (in a loop body
```

### Table 6. The head binary (`40d236d3`) on the 53 rows that fail or disagree at the snapshot

53 unit(s) identical at head, 0 changed. Rows that changed:

```
(none)
```

### A.7 The commands the examples document

```
##### oak

== oak run examples/asm   (asm/main.oak: 'prints one verdict per function')
status=42
verdict lines: 4
asm: asm unit field: proven equal to its Oak body (the same term on both sides)
asm: asm unit sat_add: proven equal to its Oak body at the bit level (32-bit result, 12459 BDD nodes)
asm: asm unit max32: proven equal to its Oak body (the same term on both sides)
asm: asm unit checksum: proven equal to its Oak body at the bit level — data-dependent loop coupled inductively (i↔r9, acc↔r10) (loop 1 under the inva

== oak run examples/sme   (sme/main.oak: 'executes it')
status=42
asm: asm unit fmopa_f32: not verified (instruction smstart) — trusted per docs/spec/94-assembler.md §5

== oak run examples/verification_quantum.oak ; oak prove examples/verification_quantum.oak
run status=42
prove status=0 ; oak prove: 9 decided

== oak build examples/modules   (modules/main.oak: 'Build with: oak build examples/modules')
build status=0
run status=42

== oak test examples/time ; oak test examples/timesim   (default --timeout 2s, run alone)
time: status=0 ; 8 pass line(s), 0 fail/error line(s)
PASS $WORK/docs-snap/tree/examples/time/TestLeapSecondRejected (1 cases, 0 discarded, see
PASS $WORK/docs-snap/tree/examples/time/TestLowercaseAccepted (1 cases, 0 discarded, seed
timesim: status=0 ; 5 pass line(s), 0 fail/error line(s)
PASS $WORK/docs-snap/tree/examples/timesim/SimLeaseTwoClients (100 cases, 0 discarded, se
PASS $WORK/docs-snap/tree/examples/timesim/TestLeaseFixedClock (1 cases, 0 discarded, see
files written beside the packages by oak test:

== examples/checkpoint/build.sh native   (README: checkpoint put / get)
build.sh native status=0
Built $WORK/docs-snap/tree/examples/checkpoint -> /var/folders/…
put status=0
get status=0 value=[offset=417]

== examples/checkpoint/build.sh wasi   (zig cc -target wasm32-wasi)
build.sh wasi status=0
Built $WORK/docs-snap/tree/examples/checkpoint -> /var/folders/…
73816 checkpoint
35042 checkpoint.wasm
```

### A.8 CPU time of the slow steps (user + sys; wall-clock on this machine is not meaningful)

```
C default            examples/strings_encoding.oak: rc=0 real 9.54 user 3.30 sys 0.16
native, fresh verdicts examples/strings_encoding.oak: rc=0 real 209.26 user 252.33 sys 10.17
C default            examples/stdlib_strings.oak: rc=0 real 3.45 user 3.26 sys 0.11
native, fresh verdicts examples/stdlib_strings.oak: rc=0 real 116.42 user 237.04 sys 7.54
C default            examples/stdlib_ring.oak: rc=0 real 3.67 user 3.30 sys 0.10
native, fresh verdicts examples/stdlib_ring.oak: rc=0 real 6.38 user 4.82 sys 0.15
C default            compiler/testdata/syntax/declarations/literals.exit2.oak: rc=0 real 0.69 user 0.40 sys 0.05
native, fresh verdicts compiler/testdata/syntax/declarations/literals.exit2.oak: rc=0 real 78.62 user 91.15 sys 3.48
oak prove (default solver, cold build cache) examples/verification_quantum.oak: rc=0 real 76.24 user 26.41 sys 0.71
oak prove (default solver, warm build cache) examples/verification_quantum.oak: rc=0 real 0.65 user 0.30 sys 0.05
oak prove --solver go                        examples/verification_quantum.oak: rc=0 real 0.31 user 0.21 sys 0.01
```

### A.9 `oak prove` over the test files that declare theorems or protocols

```
double_ratchet_security_test.oak solver=go rc=1 6.9s : oak prove: 9 decided, 4 open
open      double_ratchet_established_has_live_root: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_established_has
open      double_ratchet_closed_has_no_live_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_closed_has_no_liv
open      double_ratchet_established_has_live_root__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_established_has_live_root whose body contains the aggregate
open      double_ratchet_closed_has_no_live_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_closed_has_no_live_keys whose body contains the aggregate s i
double_ratchet_security_test.oak solver=oak rc=1 5.7s : oak prove: 9 decided, 4 open
open      double_ratchet_established_has_live_root: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_established_has
open      double_ratchet_closed_has_no_live_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_closed_has_no_liv
open      double_ratchet_established_has_live_root__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_established_has_live_root whose body contains the aggregate
open      double_ratchet_closed_has_no_live_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to double_ratchet_closed_has_no_live_keys whose body contains the aggregate s i
noise_security_test.oak solver=go rc=1 6.8s : oak prove: 3 decided, 6 open
open      noise_established_has_authenticated_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_established_has_authenti
open      noise_closed_has_no_live_traffic_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_closed_has_no_live_traffic_
open      noise_pre_auth_has_no_traffic_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_pre_auth_has_no_traffic_keys w
open      noise_established_has_authenticated_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_established_has_authenticated_keys whose body contains the aggregate
open      noise_closed_has_no_live_traffic_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_closed_has_no_live_traffic_keys whose body contains the aggregate s in
open      noise_pre_auth_has_no_traffic_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_pre_auth_has_no_traffic_keys whose body contains the aggregate s in scalar
noise_security_test.oak solver=oak rc=1 7.0s : oak prove: 3 decided, 6 open
open      noise_established_has_authenticated_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_established_has_authenti
open      noise_closed_has_no_live_traffic_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_closed_has_no_live_traffic_
open      noise_pre_auth_has_no_traffic_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_pre_auth_has_no_traffic_keys w
open      noise_established_has_authenticated_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_established_has_authenticated_keys whose body contains the aggregate
open      noise_closed_has_no_live_traffic_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_closed_has_no_live_traffic_keys whose body contains the aggregate s in
open      noise_pre_auth_has_no_traffic_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to noise_pre_auth_has_no_traffic_keys whose body contains the aggregate s in scalar
protocol_data_test.oak solver=go rc=0 2.2s : oak prove: 1 decided
protocol_data_test.oak solver=oak rc=0 2.2s : oak prove: 1 decided
protocol_test.oak solver=go rc=0 2.4s : oak prove: no theorems
protocol_test.oak solver=oak rc=0 2.1s : oak prove: no theorems
security_protocols_test.oak solver=go rc=1 3.8s : oak prove: 12 decided, 4 open
open      ratchet_message_key_matches_state: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_message_key_matches_state who
open      ratchet_closed_has_no_live_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_closed_has_no_live_keys whose b
open      ratchet_message_key_matches_state__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_message_key_matches_state whose body contains the aggregate s in scalar p
open      ratchet_closed_has_no_live_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_closed_has_no_live_keys whose body contains the aggregate s in scalar posit
security_protocols_test.oak solver=oak rc=1 5.5s : oak prove: 12 decided, 4 open
open      ratchet_message_key_matches_state: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_message_key_matches_state who
open      ratchet_closed_has_no_live_keys: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_closed_has_no_live_keys whose b
open      ratchet_message_key_matches_state__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_message_key_matches_state whose body contains the aggregate s in scalar p
open      ratchet_closed_has_no_live_keys__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_closed_has_no_live_keys whose body contains the aggregate s in scalar posit
security_resources_test.oak solver=go rc=1 3.9s : oak prove: 4 decided, 8 open
open      ratchet_key_live_iff_message_state: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_live_iff_message_state w
open      ratchet_key_destroyed_has_no_message: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_destroyed_has_no_messa
open      authorization_requires_bound_auth: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_requires_bound_auth who
open      authorization_locked_has_no_live_evidence: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_locked_has_no_l
open      ratchet_key_live_iff_message_state__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_live_iff_message_state whose body contains the aggregate s in scalar
open      ratchet_key_destroyed_has_no_message__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_destroyed_has_no_message whose body contains the aggregate s in sc
open      authorization_requires_bound_auth__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_requires_bound_auth whose body contains the aggregate s in scalar p
open      authorization_locked_has_no_live_evidence__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_locked_has_no_live_evidence whose body contains the aggrega
security_resources_test.oak solver=oak rc=1 3.7s : oak prove: 4 decided, 8 open
open      ratchet_key_live_iff_message_state: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_live_iff_message_state w
open      ratchet_key_destroyed_has_no_message: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_destroyed_has_no_messa
open      authorization_requires_bound_auth: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_requires_bound_auth who
open      authorization_locked_has_no_live_evidence: invariant: base decided (all 1 cases), step open (the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_locked_has_no_l
open      ratchet_key_live_iff_message_state__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_live_iff_message_state whose body contains the aggregate s in scalar
open      ratchet_key_destroyed_has_no_message__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to ratchet_key_destroyed_has_no_message whose body contains the aggregate s in sc
open      authorization_requires_bound_auth__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_requires_bound_auth whose body contains the aggregate s in scalar p
open      authorization_locked_has_no_live_evidence__step: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a call to authorization_locked_has_no_live_evidence whose body contains the aggrega
--- package route: oak prove examples/testing
oak prove: no theorems
```

## Appendix B. Files

All under `$WORK`:

| File | What it is |
|---|---|
| `matrix-snap.csv`, `matrix-head.csv` | the matrix: one row per program, one column per lane cell |
| `runs/snap/u/<row>/<lane>.log` | the command, status, standard output and standard error of every cell |
| `report-snap.txt`, `numbers-snap.txt` | lane counts, refusal reasons, disagreements |
| `stdpkgs-snap.csv`, `stdpkgs-head.csv`, `stdpkgs/` | the standard-library consumers and their results |
| `recheck.sh`, `recheck-snap.txt`, `recheck-head.txt` | reproductions R1 to R17 with both binaries |
| `lanes.py`, `report.py`, `run2.mjs` | the harness: `python3 lanes.py --oak BIN --tag NAME [--only REGEX] [--lanes a,b] [--retry-timeouts]` |
| `corpus/` | the copied sources, `corpus/probes/`, `corpus/docsnippets/` |
| `probe/` | the small programs quoted in the findings (`serve.oak`, `leak.oak`, `qnext.oak`, `int1.oak`, …) |
