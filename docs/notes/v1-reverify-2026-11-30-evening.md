# Note: a targeted run of the review's findings, evening of 2026-11-30

**Status: recorded 2026-11-30. Nothing that was fixed has come back at
`69d33c94`, 43 commits after the [morning's run](v1-reverify-2026-11-30.md).
Four rows moved to fixed, one of them critical. Of the 191 findings the
review rated critical or high, 142 are fixed, 21 are fixed in part, 27 still
reproduce and 1 could not be run.**

The [road map](v1-roadmap-2026-11.md) says in which order to do what is
left.

## Why it was run

Forty-three commits landed between `712782a3` and `69d33c94`. Fifteen are
the prover's pull requests and about a dozen are direct pushes. None of
those passed the gate the fix effort holds its own changes to (the whole
`compiler` package, the regression corpus, the sweeps over the examples,
and a differential that builds and runs 1,193 programs before and after),
and several rewrite what the tables exercise:

- a cache in front of the front end (`81674d9c`, `0ce65789`);
- compositional call summaries and bounded quantifier witnesses in native
  validation (`211de423`);
- budgets in the prover, and `oak prove --json` (`ce773156`);
- the prover reading constant tables by value (#1129).

The run asked first whether anything that was fixed had come back, and
second whether the open rows had moved.

## How it was run

The verifiers of the two earlier runs, each with one compiler built from
`specification` @ `69d33c94` and a copy of the tree at that commit. Nothing
in the tree was changed. Scope by table:

| Table | Scope | Rows run |
| --- | --- | ---: |
| Red team | The whole table on every lane, the 59 neighboring programs of the earlier runs, and new ones aimed at native validation and the cache | 23 of 23 |
| Prover and tooling | The whole table, the rows about a verdict first | 37 of 37 |
| Backends | Rows with a `--native` or `--verified` lane, rows in which a cache is part of the probe, and the two rows about a cached verdict | 32 of 41 |
| Language | `types-as-proofs` F4 to F7, and the other rows whose probe runs `oak prove` | 7 of 57 |
| Standard library | One probe of `lib-networking` 3 | none whole |

Every compiler run had a new, empty cache, except in the rows that are
about a cache. The machine was heavily loaded throughout (a load average
between 100 and 530 on 16 cores, and no free memory), so nothing here is a
timing. For that reason the three cost items of the backends table
(`native-arm64` F4, `compiler-pipeline` F8 and the item on long loop bodies)
were withdrawn and keep the morning's verdict.

## Result

Rows in scope:

| Table | In scope | Fixed | Fixed in part | Reproduces | Not run | Came back |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Red team | 23 | 23 | 0 | 0 | 0 | 0 |
| Prover and tooling | 37 | 31 | 4 | 2 | 0 | 0 |
| Backends | 32 | 26 | 3 | 1 | 2 | 0 |
| Language | 7 | 4 | 2 | 1 | 0 | 0 |

All 191, with every row that was out of scope at its morning verdict:

| Table | Rows | Fixed | Fixed in part | Reproduces | Not run |
| --- | ---: | ---: | ---: | ---: | ---: |
| Backends (C lane, optimizer, pipeline, native, Wasm, RV64) | 41 | 31 | 5 | 5 | 0 |
| Language (types, borrows, effects, patterns, syntax, proofs in types) | 57 | 47 | 3 | 7 | 0 |
| Prover and tooling (engine, caches, CLI, diagnostics, modules, testing) | 37 | 31 | 4 | 2 | 0 |
| Red team (memory safety, arithmetic) | 23 | 23 | 0 | 0 | 0 |
| Standard library and the language freeze | 33 | 10 | 9 | 13 | 1 |
| **Total** | **191** | **142** | **21** | **27** | **1** |

### Did anything that was fixed come back

No.

- **No false or trapping theorem is `decided` or `proved`**, in any solver
  mode that runs on the machine (`oak`, `go`, `self`, `sat`, with and
  without `--witness`), in the rows or in 21 new theorems written for what
  changed: tables read by value, quantifier witnesses, loop unrolling, the
  Lean rung. Where the prover cannot settle a claim it says `open`. In the
  language rows, compared with the morning's logs, no theorem went from
  `decided` or `refuted` to `open` and five went the other way.
- **No program that the safe subset refused, trapped on or refuted in the
  morning builds and runs wrong.** The red team's 105 memory-safety
  programs give the morning's result on the default C build, under both
  sanitizer recipes and with `--native`. Under `--verified`, 10 of those
  105 and 27 of the 85 programs of the backends rows are accepted; the
  morning's compiler accepts the same ones, and each exits with its C
  build's value. Eight hand-written assembly units aimed at the condition
  canonicalization of `211de423` split as they should: the four wrong ones
  are refused with a counterexample. A generated differential of 45
  call-graph programs, each built four ways (C, C with the helpers inlined,
  native, verified), shows no difference.
- **No cache entry is believed after an edit of an input.** Eighteen pairs
  of the red team (a program, then the same path with the defect put in,
  one cache, on the C lane, `--native`, `--verified` and `oak prove`) give
  what a fresh build gives. Seventeen edit-then-build steps of the tooling
  table over one cache (a source file, a package file, an imported
  package, a replaced dependency, `oak.mod`, a symbolic link, added and
  deleted files, a profile, a `vendor` directory, a cached module,
  `oak test`), with size and modification time kept, each used the edited
  input. The front-end fast path is not taken for `--verified`, `--native`
  or `--verify-fresh`.
- The two defects the morning's run found stay fixed on every lane it
  tried: the comparison at the narrower type (#1116) and the inlined call
  that took its argument's type (#1118).

### Rows that moved

| Finding | Morning | Evening | By |
| --- | --- | --- | --- |
| `prove-engine` F3 (critical): `proved` awarded to theorems whose bodies trap | Not run | Fixed | #835. Run this time with the Lean 4.33.1 binary on the machine, passed by path: the three theorems are `open`, a trapping theorem that Lean closes without `bv_decide` is `open` ("source totality … was not established"), and a total control is `proved`. The morning's compiler gives the same rows, so the finding has been fixed since the first re-run and was not run for want of Lean. |
| `types-as-proofs` F6: no specification fact reaches the API snapshot | Fixed in part | Fixed | `e548d423`. The snapshot holds the measured range and each law; a version that only widens the range and drops the laws is a major change. |
| `compiler-pipeline` F7: a cached build repeats the front end | Fixed in part | Fixed | `81674d9c`, `0ce65789`. A cached build of the 5,000-function program spends 0.12 billion instructions where it spent 14.6 billion. |
| `diagnostics` 5: the language server hides classes of errors | Fixed in part | Fixed | `e548d423`. `OAK-M0105` is published in a package of several files, and a borrow diagnostic carries its related location, note and help. |

Parts that closed inside rows that stay fixed in part:

- `types-as-proofs` F4: `oak prove` states the laws of scalar functions and
  refutes a false one (`e6ab8f66`). What is left is under "Found by this
  run".
- `types-as-proofs` F5: eight of the report's ten constructs are decided,
  where five were (#1121, #1129). Still `open`: a binary search over four
  elements and a `u128` local.
- `modules-packages` F5: an unpinned download fails closed (`e6ab8f66`).
  `oak mod edit --require` to a new version still drops the pin silently.
- `replace-tla-modelcheck` F6: arrays print as the Go ladder prints them
  (#1132) and a full table of reachable states is held (#1131). Payload
  steps remain.
- `lib-networking` 3: the probe that still passed in the morning,
  `forbids { Memory.Allocate, Host.Read, Host.Write }` over
  `grpctest.enqueue`, is refused (`e6ab8f66`). The other externs of
  `stdlib/net` were not audited again.

## Critical findings that are not closed

| Finding | State | What remains |
| --- | --- | --- |
| `borrowing-ownership` F7 | Reproduces (not in tonight's scope) | An unmarked resource parameter may be consumed by the callee while the caller keeps it. Waits on Q6. |
| `cli-dx` 2 | Fixed in part | An edited `.verdict` file and a planted solver whose digest is in the manifest are still believed. `--verify-fresh` refuses the build and leaves the edited file in place, so the next `--verified` build believes it again. |
| `modules-packages` F4 | Fixed in part | A cache entry whose `.oakdigest` tree line is rewritten after an edit still verifies at `69d33c94`. A later direct push, `98020e38`, binds pinned module cache trees to verified archives; it has not been run. |

## Found by this run

- **A law the prover refutes is still consumed.** `oak prove` refutes
  `law_minus_associative` with a counterexample, and the program that
  declares it still builds, also under `--profile strict`, and exits 9.
  `oak vet --profile strict` lists each law as "declared, not checked" and
  ends "no recorded assumptions". This is what is left of
  `types-as-proofs` F4, and it is a decision: road map Q37.
- Since `211de423` a caller is reported "proven … (callees taken at their
  Oak bodies)" over a callee that is trusted or left to the C backend; the
  callee is taken as an unknown function of its arguments. `--verified`
  refuses both programs, at both commits. Under plain `--native` an
  optimized body is now selected on such a verdict.
- One quantifier over `u32` makes `oak prove` reject the whole file under
  the fallback code (`OAK-T0000`, "ranges over u32, which is not a finite
  domain"), exit 2.
- `oak prove --solver self` leaves `open` a loop theorem that the Go ladder
  decides, and exits 1 with "the Go ladder disagrees".
- `oak build --verified -o name.c` writes C and exits 0 for a program the
  verified profile refuses.
- `oak vet --profile strict` prints "2 recorded assumption(s); the strict
  profile rejects them" for two library loops and returns 0, and the strict
  build succeeds.
- `oak prove <file>` refuses a file with an aliased package import; the same
  source as a package proves.
- The node counts the prover reports differ between two runs of one theorem
  with one compiler. The verdicts do not.
- As in the morning: `oak mod api` gives a layout to a record with a
  `string` field that `oak vet` refuses, and the REPL spends about 90
  seconds of CPU on one 200 KB line.

## What this run did not do

- Fifty rows of the language table, nine of the backends table and the
  standard library table were not run. They keep the morning's verdicts.
- The cost items were not run, so nothing is known tonight about what
  `211de423` did to the cost of native validation.
- `--solver wasm` and the WASI tests did not run (no WASI runtime), and
  nothing ran on a cross target.
- `prove-engine` F3 ran with a `lean` binary only. The repository's Lean
  library was neither built nor used.
- The tables are not in the repository. They are kept beside the review's
  probe programs, outside it.

## Corrections, 2026-12-01

Three things in this note were found wrong or overtaken a day later, when
every item of the review was inventoried
([v1-roadmap-2026-12/](v1-roadmap-2026-12/README.md)).

- **"The 191 findings the review rated critical or high" are the 191 its
  verifiers were given**, not every such finding. The networking report's
  first finding, rated critical, was never in a table and has never been
  re-run: one idle client stops every server built on `http.serve`, and
  waiting requests pile up without bound. By the source it is unchanged.
  Its fourth finding, rated high, is in no table either, and the reports on
  CI, documentation, the language server, performance, prover performance,
  instruction models and self-hosting hold at least 41 high findings that
  no table covers. So the list of critical findings that are not closed
  has a fourth row.
- **`cli-dx` 2 moved after this run.** Since `98020e38` a verdict file that
  its owner edited is not believed under `--verified`: the build takes no
  verdict from the cache and refuses. A plain `--native` build still
  believes the file, and a solver planted in the user's own proof cache
  still runs, so the row stays fixed in part.
- **A finding that was not in scope has become worse.**
  `borrowing-ownership` F11 was rated medium because the C backend could
  not compile its programs. It can now: a view of an array that a block
  declares, yielded by the block and indexed where it stands, passes
  `oak vet`, builds, and reads the array after the block has ended. A
  variant returns different values at `--opt 0` and `--opt 2`. The red
  team's 23 rows do not cover it, so "the safe subset holds" in this note
  means those rows and their neighbors, no more. It was closed on
  2026-12-01 (#1200): a block's value may not borrow what the block
  declares.
