# The nine programs

Two reviewers of the v1 readiness review wrote real programs against the
language from outside, with the documentation a user has and nothing else:
four hosted applications (`docs/notes/v1-review-2026-11/dogfood-hosted-apps.md`)
and five systems programs (`dogfood-systems.md`). Section 9 of each report
lists them and says how each is built. This directory holds them, and
`TestPrograms` (`../programs_test.go`) builds, tests and runs them with the
compiler under test. It is item 3 of "What to do first" in the road map
(`docs/notes/v1-roadmap-2026-11.md` section 5; rows A18 and A21).

The corpus beside this directory (`../cases/`) holds one small program per
defect. These are the other kind of evidence: whole programs, with modules,
tests, C beside them and no finding in mind. One of them, `jsonq`, stopped
building on 2026-11-29 after a change that passed every test of the tree,
and nothing noticed for two days.

```sh
go test ./regressions -run TestPrograms          # about fifteen seconds; part of `go test ./regressions`
go test ./regressions -run 'TestPrograms/dogfood-systems/03-cinterop' -v
```

## What is built, tested and run

A program's directory keeps the report's name and path:
`<report>/<program>/`.

| Program | What it is | Built | `oak test` | Run |
| --- | --- | --- | --- | --- |
| `dogfood-hosted-apps/wc` | `wc` over files and standard input, through the `io` port | `oak build .` | 3 tests in `.` | `wc a.txt` exits 0 |
| `dogfood-hosted-apps/jsonq` | Validates a JSON document on standard input and prints the value at a dotted path | `oak build .` | 7 tests in `.` | `jsonq nested.ok < doc.json` exits 0 |
| `dogfood-hosted-apps/todo` | A to-do list kept in a file | `oak build .` | 5 tests in `.` | not run: it writes `todo.db`, and the report states no result |
| `dogfood-hosted-apps/calc` | A library package with generic records, and a program that imports it | `oak build ./app` | 5 tests in `./mathlib` | `calc` exits 0 |
| `dogfood-systems/01-wire` | A DNS header and question codec over a packed record | `oak build .` | 8 tests in `./dns` | `wire` exits 0 |
| `dogfood-systems/02-structures` | A ring buffer, a block pool and an intrusive list: three library packages | `oak vet ./ring ./pool ./ilist` | 12 tests in the three | no `main` |
| `dogfood-systems/03-cinterop` | Oak calls C: `oak.mod` links `native/cdns.o`, made from `native/cdns.c` | `cc -c`, then `oak build .` | | `oak_calls_c` exits 0 |
| | C calls Oak: `native/cmain.c` and the header of `./dnsapi` | `oak build --emit-c --header`, then `cc` | | `c_calls_oak` exits 0 |
| `dogfood-systems/04-freestanding` | The codec as firmware, on the host | `oak build .` | | `fw-host` exits 0 |
| | The same for a Cortex-M3 | `oak build --target freestanding/arm --cpu cortex_m3 .` | | needs a board |
| | A closed program as an image of Oak's own linker | `oak build --target freestanding/arm64 --link oak-image ./image-core` | | needs a board |
| | A UART through typed MMIO | `oak build --target freestanding/arm64 ./mmio-uart` | | needs a board |
| `dogfood-systems/05-verified` | The closed core of the codec under the verified profile | `oak build --verified ./image-core`, in `04-freestanding` | | exits 42 |
| | The ring and the pool through the native backend | `oak build --native ./app`, in `structs` | | exits 42 |

`TestPrograms` holds the number of tests that pass, not only the status of
`oak test`: a test that is no longer found is a failure too.

Three parts of `04-freestanding` are built and not run. Running them takes
an emulator (QEMU's `mps2-an385` for the Cortex-M3 object, `virt` for the
two AArch64 ones), and no emulator is part of the suite. The reviewer's
startup code and linker scripts are in `04-freestanding/board/` for a host
that has one. `mmio-uart` is built as an object through the C backend, which
is how the review ran it: Oak's own linker leaves a register access to the
C backend (`dogfood-systems.md`, finding 10), whatever the program's header
hopes.

## As the reviewers wrote them

The programs are not tidied. Their workarounds are findings: a loop that
carries its result in a variable because `return` inside `while` did not
compile in a module, a nesting stack because non-tail recursion is refused,
a binding declared `c.UInt64` because `c.Size` has no conversion. A
workaround that is no longer needed stays; it must keep working.

One program is changed. `04-freestanding/mmio-uart/main.oak` built a
register outside an `unsafe` block, which has been refused since #1067
(`OAK-B0124`, `docs/spec/96-aarch64-mmio.md` section 2). The access now
stands in a block, and the program's header says so.

Left out of the reviewers' directories: what they built or extracted
(`out/`), the modules and single files they wrote to isolate a finding
(`scratch/`, `*-probe/`, `borrow-probes/`, `try/`, `loop-cost/`, `image/`),
and inputs of runs the suite does not make (`wc/b.txt`, 400 KB of text, and
`wc/ro.txt`, `wc/sub/c.txt`, `jsonq/doc2.json`). `03-cinterop/native/` and
`04-freestanding/board/` are the reviewer's C, assembly and linker scripts,
which the review kept apart from the Oak sources.

## What a step needs

Every program is copied to a temporary directory first: a build writes
beside the sources, `wc` opens its input for writing, and a failing
`oak test` leaves a file. Every command has a time limit (five minutes for a
build, ten for the verified one and for `oak test`, fifteen for the native
one, one for a run) and private directories: the corpus's `OAKCACHE` and
`TMPDIR`, and an `OAKBIN` and an `OAKMODCACHE` beside them.

A step that needs what the host lacks is skipped, and `go test -v` shows the
reason:

| Needs | Steps | With `OAK_REQUIRE_REGRESSION_LANES=1` |
| --- | --- | --- |
| `cc` on `PATH` | the builds for the host, `oak test`, and the C of `03-cinterop`, without whose object the module does not load | a failure, as for the corpus's lanes |
| A C compiler for a freestanding target (`zig`, `clang`, or a GNU cross compiler, as `oak build` resolves one) | the Cortex-M3 object and `mmio-uart` | skipped |
| An AArch64 host | `05-verified`: elsewhere the native backend lowers nothing | skipped |
| A board | the three runs of `04-freestanding` named above | skipped |

## When a step fails

The message is the command, how it ended and the end of what it printed.
`OAK_REGRESSIONS_KEEP=dir` keeps the copies and what was built.

A failure is a change of the compiler that a real program met. The program
is not edited to pass. If the change is meant to refuse what the program
does, as #1067 was, the pull request says so, the program gets the smallest
change that states what its author meant, and its header records the change
and the reason.

A program is added the same way these were: written from outside, kept as
written, with its steps and results in the table of `TestPrograms`.
