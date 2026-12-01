# The result differential

A change detector. `expected.tsv` records, for each program of a list, what
the compiler does with it **today**: whether it builds, how the built
program ends, and a digest of what it prints. `TestDifferential`
(`../differential_run_test.go`) builds and runs every program with the
compiler under test and compares.

This is not the corpus (`../cases/`), and the difference is the point of
both. A case of the corpus states what Oak **must** do, from the
specification. A line here states what the compiler does, and some of what
it does today is wrong: a program that is refused and should build, a
program that builds and returns the wrong value. Those are findings of the
review with rows in the road map (`docs/notes/v1-roadmap-2026-11.md`), and
a line here neither excuses nor repeats them. What the differential holds is
that **nothing changes unseen**: a change to the checker, to lowering or to
the emitted C alters the programs it is about, and no others.

It exists because that is what failed. A merged change narrowed an operand
of a mixed-width comparison, so that `x := 128` compared wrongly against an
`i8`. It passed the whole `compiler` package, the corpus and the golden
files: no test ran a program whose answer depended on it. These programs,
built and run with the compiler before and after the change, showed it. The
differential is part of item 3 of "What to do first" in the road map
(section 5; row A18).

## Running

```sh
OAK_REGRESSIONS_DIFFERENTIAL=1 go test ./regressions -run TestDifferential -count=1 -timeout 60m
```

A pass is about three minutes of processor time. At the default four jobs
it takes about two minutes on a 16-core darwin/arm64 host, and took five
when that host was busy. So it does not run with `go test ./regressions`;
the variable turns it on. Without it the test is skipped, and
`TestDifferentialFiles` alone runs: it reads the expected file and the
directory, with no compiler.

| Variable | Effect |
| --- | --- |
| `OAK_REGRESSIONS_DIFFERENTIAL=1` | Build and run every program and compare with `expected.tsv`. |
| `OAK_REGRESSIONS_DIFFERENTIAL=update` | The same, and write `expected.tsv` again instead of failing on a difference. |
| `OAK_REGRESSIONS_JOBS=N` | Programs built and run at a time (default 4; `-parallel` bounds it too). |
| `OAK_REGRESSIONS_OAK=path` | Test this `oak` executable instead of building one, as for the corpus. |
| `OAK_REGRESSIONS_KEEP=dir` | Keep each program's directory there: the executable, the compiler's output (`oak-build.txt`), the program's standard error (`stderr.txt`). |

A subtest is a program, named by its path without `.oak`:

```sh
OAK_REGRESSIONS_DIFFERENTIAL=1 go test ./regressions -run 'TestDifferential/verify-language/bo' -count=1
OAK_REGRESSIONS_DIFFERENTIAL=1 go test ./regressions -run 'TestDifferential/cases' -count=1
```

With `-v`, the last line of the test's log counts the programs by status
and says how many are not as recorded, how many have no line, and how long
the longest build and the longest run took.

## The programs

| Directory | Programs | From |
| --- | --- | --- |
| `verify-language/` | 763 | The language findings as `docs/notes/v1-review-2026-11/verify-language.md` re-ran them: types (`ts/`), patterns and records (`adt/`), borrows (`bo/`), effects and the discipline (`eff/`), syntax (`sf/`), types as proofs (`tp/`). |
| `verify-backends/` | 164 | The back-end findings as `verify-backends.md` re-ran them: the C backend (`cb/`), the optimizer (`op/`), the pipeline (`cp/`), the native backend (`na/`), Wasm (`wa/`), targets (`tr/`). |
| `verify-redteam/` | 88 | The red team's findings as `verify-redteam.md` re-ran them: memory safety (`p/`) and arithmetic (`ar/`). |
| `../cases/` | every case | The corpus, by reference: a case is a program of the differential where it is, and is not copied here. |

The 1,015 files are the reviewers' programs and the variants the three
re-runs added, unchanged, and each is given to `oak build` by itself. In
`ts/` the first line of most says whether the program must be accepted or
rejected (`// EXPECT: reject -- i32 == u32`); that is the reviewer's claim
about the language, and the suite does not read it.

A program keeps the set and the path the review gave it, so a path in a
report (`probes/verify-language/bo/p32.oak`) is a path here
(`verify-language/bo/p32.oak`). One program of the list the fix effort ran
is left out: `verify-backends/cp/scale/fn_2000.oak`, 188 KB of generated
functions; `fn_500.oak` and `fn_1000.oak` are the same shape.

Twenty of the programs stand in a module. The nineteen `oak.mod` files are
here, and so are the fourteen library packages that sixteen of the twenty
import (`geom/geom.oak`, `lib/lib.oak`). A library package is not a program
and has no line: it is an `.oak` file below an `oak.mod` whose package
clause names something other than `main`.

## The expected file

One line for each program, in the order of the paths, four fields separated
by tabs:

```
cases/c-backend/01-store-index-once.oak	built	7	e3b0c44298
differential/verify-backends/cb/f1.oak	built	7	e3b0c44298
differential/verify-language/bo/p32.oak	refused-oak	-	-
```

| Field | Value |
| --- | --- |
| path | The source file, relative to `regressions/`. |
| status | `built`: `oak build` at its defaults wrote an executable. `refused-oak`: the compiler refused the program with its own diagnostics. `refused-c`: the compiler accepted it and the C compiler or the linker refused the C. |
| exit | For a built program: its exit status; `trap` for Oak's trap, as the corpus tells one; `timeout` for a program that was still running at the time limit; `signal:SIGSEGV` and the like for any other signal. `-` otherwise. |
| digest | For a built program: the first ten hexadecimal digits of the SHA-256 of the first 4,096 bytes of its standard output (`e3b0c44298` is no output). `-` otherwise. |

The `#` lines at the top are written with the file. One of them names the
host the results were recorded on.

## How a result is observed

Each program is built where it is, with `oak build -o <executable> <file>`,
and the executable runs with nothing on its standard input, in an empty
directory of its own. The caches are private, as for the corpus.

Every command has a time limit, and the machine being slow is never a
result:

- A build that is stopped at its limit (90 seconds) is tried again at five
  minutes and at fifteen. Stopped there too, it has **no result**: the
  program fails the test and nothing is written for it.
- A run that is stopped at its limit (5 seconds) is tried again at 20 and
  at 60. A program still running then is recorded as `timeout`.
- A program whose line says `timeout` is run once, for 5 seconds, and held
  to not ending within them. Nineteen programs loop on purpose
  (`verify-language/eff/disc/l*`, `verify-backends/op/f8` and `tr0`), and
  the longer limits are for a program that is expected to end.
- A compiler that ends with anything but a refusal (a signal, an internal
  error) and a built program that something on the machine kills also have
  no result.

A program with no result is run again before anything is concluded from it.

## When a line changes

`TestDifferential` fails for each program whose result is not its line, and
shows both. For each such program there are two cases.

- **The change is about that program.** Record the new result, and say in
  the pull request, program by program, why it changed: "refused now:
  the borrow of a block's local, #1200". Then the line is the new baseline.

  ```sh
  OAK_REGRESSIONS_DIFFERENTIAL=update go test ./regressions -run TestDifferential -count=1 -timeout 60m
  ```

  With a `-run` pattern the lines of the programs that ran are replaced and
  the others are kept. The file is never edited by hand.
- **It is not.** Then the change has altered a program it was not meant to
  alter, which is what this suite is for. The compiler is repaired; the
  line stays.

A change that makes a wrong result right is the first case: the line
changes, the pull request says which finding it closes, and the corpus
gets the case that holds it.

If a line differs on a branch that does not touch the compiler, the file is
behind the development branch: a change landed without it. Run the
differential with a compiler built from the tip to see which lines, and
record them in a pull request of their own that names the commit.

## No program is refused by the C compiler

A program `oak vet` accepts and the C compiler refuses is a leak of gate
G12 of the road map: the emitted C of a program Oak accepts compiles. The
baseline has none, and the suite holds it at none whatever the file says:
`TestDifferential` fails for a program the C compiler refuses, in both
modes, and `TestDifferentialFiles` fails for a line that says `refused-c`.
The repair is in the checker, which refuses the program, or in the emitter.

## Adding a program

Put the file under the set it belongs to and record it:

```sh
OAK_REGRESSIONS_DIFFERENTIAL=update go test ./regressions -run 'TestDifferential/verify-language/bo/p99$' -count=1
```

`TestDifferentialFiles` fails for a program under this directory that has
no line, and for a line whose program is gone. A good program for this
suite is small, ends in a fraction of a second, and shows its result in its
exit status or its output; whether the result is right does not matter
here. The repository is public: a file that comes from someone's working
directory is read first, for paths and names that belong to a machine.

A case added to the corpus has no line until the file is written again.
`TestDifferentialFiles` does not fail for that, since cases are added by
changes that know nothing of this suite; `TestDifferential` does, and
prints the line.

## Another host

The results were recorded on darwin/arm64, the only host this suite has
run on, with that host's `cc`. On another host a line can differ with no
change of the compiler:

- A program whose result is undefined behavior in the emitted C (an
  unchecked access past an object, a read of an uninitialized byte) ends
  as that host's C compiler and memory layout make it end. Such programs
  are among the findings.
- A program that binds a function of the C library (`putchar`, `malloc`,
  `open`) gets that host's library and its ABI.
- A trap is `SIGTRAP` on AArch64 and `SIGILL` on x86; both are `trap`.

So a difference on another host says "this host and darwin/arm64 differ on
this program", and by itself nothing about a change. That holds for a
program the other host's C compiler refuses, too: the test reports it as a
leak of G12, and the C compiler's message says whether it is one. The front
end's verdict is the part that does not depend on the host: a program that
is `built` on one and `refused-oak` on the other is worth a look.

There is no second expected file, and one is not to be guessed at. To use
the differential on another host, record that host's results for the tip
first and compare a change against them, without committing either:

```sh
OAK_REGRESSIONS_OAK=<oak built from the tip> OAK_REGRESSIONS_DIFFERENTIAL=update go test ./regressions -run TestDifferential -count=1 -timeout 60m
OAK_REGRESSIONS_OAK=<oak built from the change> OAK_REGRESSIONS_DIFFERENTIAL=1 go test ./regressions -run TestDifferential -count=1 -timeout 60m
git checkout regressions/differential/expected.tsv
```

The first command records every program. On a host other than the file's
an update of some of them is refused: the file would hold two hosts'
results.

## What it does not do

- It runs one lane, `oak build` at its defaults. Agreement between lanes is
  `tools/lanes`; the corpus states the `native` and `sanitize` lanes.
- It does not say why a program is refused. A program that is refused for
  a new reason has the same line.
- It compares the first 4,096 bytes of standard output and nothing of
  standard error.
