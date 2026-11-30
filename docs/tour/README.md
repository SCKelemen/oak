# A Tour of Oak

Oak is a systems programming language for embedded, freestanding, and hosted
software. Storage, borrowing, numeric conversions, effects, and verification
are explicit parts of the language rather than conventions left to discipline
or external scripts.

Every Oak code block in this tour is checked automatically by
`docs_tour_test.go`:

| Block tag | What the test suite verifies |
| --- | --- |
| `oak` | Compiles to C, passes `cc -std=c99 -ffp-contract=off -fsyntax-only`, and executes with exit status `0` when it declares `main`. |
| `oak reject=OAK-Xnnnn` | Fails compiler checking with the exact diagnostic code `OAK-Xnnnn` (under `--profile strict` for recorded-assumption warnings). |
| `oak test` | Compiles and passes under the `oak test` runner. |
| `oak prove` / `oak prove=refuted` | Runs through `oak prove`'s obligations and deciders, asserting every theorem is `decided` (or `refuted` for counterexample demos). |
| `oak-mod` | Parses as a valid `oak.mod` manifest. |

## Prerequisites

Build the `oak` CLI with the Go toolchain pinned in `go.mod` (**Go 1.27.1**)
and a host C compiler (`cc`, or another compiler named by `OAK_CC`):

```sh
git clone --branch specification https://github.com/SCKelemen/oak.git
cd oak
go build -o build/oak .
./build/oak version
./build/oak help
```

All commands in the tour assume `oak` is on your `PATH` (or invoked as
`./build/oak`).

## Chapters

| # | Chapter | Topics |
| --- | --- | --- |
| 01 | [First Program](01-first-program.md) | `main`, `import("host")`, `oak run`, `oak build`, `oak vet`, `oak fmt`, `oak repl`, single files vs packages |
| 02 | [Values and Integers](02-values-and-integers.md) | `u8`..`u128`, `i8`..`i64`, wrapping vs checked/saturating/trapping arithmetic, explicit conversions, `f32`/`f64`, `Bool`, `string`, `str_bytes` |
| 03 | [Functions and Control](03-functions-and-control.md) | Function declarations, `?` conditionals, blocks, `while`, `break`, `return`, `defer`, constant-stack self & mutual tail recursion |
| 04 | [Records and Structs](04-records-and-structs.md) | Semantic record shapes vs `struct`, `packed`, `align: N`, `no_padding`, `size_of`, `align_of`, `offset_of`, `static_assert` |
| 05 | [ADTs and Pattern Matching](05-adts-and-matching.md) | Sum types, exhaustive `?` matching, `Option[T]`, `Result[T, E]`, `try` propagation, `OAK-T0201` |
| 06 | [Arrays, Views, Spans, and Borrowing](06-arrays-views-spans-and-borrowing.md) | `[N]T`, `[]T`, `[*]T`, `view(&a)`, `span(&a)`, `view(s)`, `subslice`, disjoint reborrows, regions (`View[T, R]`), `unsafe`, `OAK-B0102`/`OAK-B0108` |
| 07 | [Generics and Refinements](07-generics-and-refinements.md) | Generic functions and structs, shape constraints, refinement types, checked construction, bounds-check elision, `OAK-T0602` |
| 08 | [Effects and Discipline](08-effects-and-discipline.md) | `effects`, `forbids`, effect-rowed callbacks, `--profile strict`, bounded loops, `steady` entry points, `OAK-E0101`/`OAK-D0101` |
| 09 | [Modules and Packages](09-modules-and-packages.md) | `oak.mod`, `package`, `import`, `pub` vs `pub(opaque)`, sealed imports, `oak doc`, `oak list`, `oak mod` |
| 10 | [Testing](10-testing.md) | `*_test.oak`, `import(testing)`, `test_check`, choice-tape property tests, shrinking, replay artifacts, `--json`, `--sanitize` |
| 11 | [Proving and Protocols](11-proving-and-protocols.md) | `theorem`, `oak prove`, `--json`, `laws { ... }`, `protocol` state machines and invariants |
| 12 | [FFI and Targets](12-ffi-and-targets.md) | `c.extern`, `c.span_of`/`c.span_mut_of`/`c.cstr`, `Buffer[T]`, `export("sym")`, `--header`, cross targets, `--native`, `--verified` |

## Reference Material

- [Language specification](../spec/README.md) — normative rules for syntax, types, borrowing, effects, modules, FFI, testing, and verification.
- [Target maturity matrix](../targets.md) — backend, execution, and verification status per target.
- [Standard library guide](../../stdlib/README.md) — current library packages and APIs.

Start with [Chapter 1: First Program](01-first-program.md).
