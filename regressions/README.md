# Regression suites of the v1 readiness review

Six suites live here, and one comparison beside them ("A file and its
directory", below). Each is a test of this Go package, and each drives
the `oak` command from outside, as a user does.

| Suite | Holds | What a pass says | Takes |
| --- | --- | --- | --- |
| The corpus (this page) | `cases/`: one small program per finding of the review (`docs/notes/v1-review-2026-11/`) or defect found since, with a header that states the **correct** behavior on each lane. `ledger.txt`: the lanes that still fail. | Oak does what is right, case by case. | About a minute. |
| The nine programs ([programs/README.md](programs/README.md)) | `programs/`: four hosted applications and five systems programs that two reviewers wrote against the language from outside, as they wrote them. | Real programs build, pass their tests and run. | About fifteen seconds. |
| The result differential ([differential/README.md](differential/README.md)) | `differential/`: 1,015 single-file programs of the reviewers, and `expected.tsv`, which records what the compiler does **today** with each of them and with each case of the corpus. | A change alters the programs it is about, and no others. | About two minutes at four jobs, five on a busy host. On request. |
| The value differential ([values/README.md](values/README.md)) | `values/`: the builtin operations on scalars, as the type checker gives them, and a list of float literals; the classes of their inputs; and `ledger.tsv`, the inputs on which the lanes are known to disagree. Its programs are generated. | For an operation at an input, every lane gives the same value or the same trap: the C lane at three optimization levels and for WASI, the native lane, a constant initializer, the REPL and three modes of `oak prove`. | Six to ten minutes at four jobs. On request. |
| The twins ([twins/README.md](twins/README.md)) | `twins/`: the ways the suite rewrites a program that the specification says keep its meaning (its names spelled another way; its declarations in another order or in two files; a declaration that nothing uses added or taken away; an operand bound to a local first; a conditional as a match; a block of its own; a loop body by indentation; parentheses), and `ledger.tsv`, the twins that are known to differ. The twins are generated from the programs of the result differential. | A program that builds, and each of its twins, give the result that `expected.tsv` records for the program: what every lane shares is held too. When the session lane is asked for, the session says of a twin what it says of the program. | About 13 minutes of processor time, and 6 more with the session lane. On request. |
| The catalog sweep ([catalog/README.md](catalog/README.md)) | `catalog/`: one generated program for every member of the `simd` and `arm64` catalogs, as the type checker declares them; the value each program gives, computed from the specification; `lanes.tsv`, what the lanes that may have nothing to say said of each member; and `ledger.tsv`, the lanes that are known to differ. | For a member of a catalog, every lane gives the value the specification gives: the C lane at three optimization levels and under the sanitizers, the native lane, `oak run`, the interpreter and two modes of `oak prove`. The census of instruction forms lowers the same programs (`asm/census/README.md`). | Seven to seventeen minutes at four jobs, by how busy the host is. On request. |

```sh
go test ./regressions                                   # the corpus and the nine programs
OAK_REGRESSIONS_DIFFERENTIAL=1 go test ./regressions -run TestDifferential -count=1 -timeout 60m
OAK_REGRESSIONS_VALUES=1 go test ./regressions -run TestValues -count=1 -timeout 90m
OAK_REGRESSIONS_TWINS=1 go test ./regressions -run TestTwins -count=1 -timeout 120m
OAK_REGRESSIONS_CATALOG=1 go test ./regressions -run '^TestCatalog$' -count=1 -timeout 60m
```

The times are those of a 16-core darwin/arm64 host with other work on it.

The corpus and the differential are not two of the same thing. A case of
the corpus states what is right, and a lane that does not do it is a
failure or a line of the ledger. A line of the differential states what the
compiler does, right or wrong, and fails when that changes. The value
differential holds the lanes to each other: it fails when two of them give
different outcomes for a row that its ledger does not hold. The twins hold
what the lanes share, the front end: they fail when a program and the same
program written another way give different results. The catalog sweep
holds every lane to the specification on the members of the `simd` and
`arm64` libraries, which the value differential leaves out for their
vectors: it fails when a lane does not give a member the value the suite
computes for it.

## A file and its directory

A file given alone is the root package of one file
(`docs/spec/83-modules.md` section 2), so a program is the same program
as the directory that holds only its file, and every command is held to
giving the two one answer. Two tests hold it, over the programs of the
result differential, and the second also over the one-file programs of
`golden`, `compiler/testdata/syntax` and `examples`:

- the twins build each program that builds as that directory, and hold
  it to the recorded result (`directory-of-one`,
  [twins/README.md](twins/README.md));
- `TestRoutes` (`routes_run_test.go`) gives every program, the refused
  ones too, to `oak vet` as its file and as that directory: both accept
  it or both refuse it, and each diagnostic of the one is a diagnostic of
  the other, with its code, at its line and column and in the same file.

```sh
OAK_REGRESSIONS_ROUTES=1 go test ./regressions -run TestRoutes -count=1 -timeout 60m
```

`TestRoutes` starts the compiler twice for each program. By default it
compares the cases of the corpus, so a case is compared the day it is
added: 428 cases on 2026-12-03, about twenty seconds at four jobs on a
busy host, where the default run of this package takes five and a half
minutes with them and without them. With `OAK_REGRESSIONS_ROUTES=1` it
compares every program named above: 1,604, of which 747 are accepted on
both ways and 857 refused on both, in about a minute, and in four and a
half beside another suite. It has no ledger: a difference is a defect,
of the compiler or of this test. The way a file is named is not
compared, only which file it is: a diagnostic names a file by the path
the command was given for a file, and by its absolute path for a
directory (`docs/spec/15-diagnostics.md` section 2).
`OAK_REGRESSIONS_OAK`, `OAK_REGRESSIONS_JOBS` and `OAK_REGRESSIONS_KEEP`
are read as the other suites read them.

Until 2026-12-03 a file took a way of its own to the compiler, chosen by
what it imports, and the package loader was not on it for a file that
imports no package by path: a nested module was refused in the file with
the fallback code and built in the directory.

The suites are item 3 of "What to do first" in the road map
(`docs/notes/v1-roadmap-2026-11.md` section 5; rows A18 and A21). Until CI
gives a verdict on each commit, they are the gate, run by hand: run all
three before pushing a change to the checker, the borrow checker, lowering,
the inliner, the C emitter or the module loader. Build the compiler once
and name it, so the three test the same one:

```sh
go build -o build/oak .
OAK_REGRESSIONS_OAK=$PWD/build/oak go test ./regressions -count=1
OAK_REGRESSIONS_OAK=$PWD/build/oak OAK_REGRESSIONS_DIFFERENTIAL=1 go test ./regressions -run TestDifferential -count=1 -timeout 60m
```

Run the value differential as well before pushing a change to the
interpreter, to what a prover computes for an operation, or to the code a
backend emits for an operator, a conversion or an intrinsic:

```sh
OAK_REGRESSIONS_OAK=$PWD/build/oak OAK_REGRESSIONS_VALUES=1 go test ./regressions -run TestValues -count=1 -timeout 90m
```

## When a suite fails

| Suite | A failure is | What to do |
| --- | --- | --- |
| The corpus | A lane that is not in the ledger failed: a regression, or a new case without its ledger line. | Repair the compiler. A line is never added to the ledger to quiet a lane that used to pass ("The ledger", below). |
| The nine programs | A step of a program failed: a build, the number of tests that pass, an exit status. | Repair the compiler. A program is not edited to pass ([programs/README.md](programs/README.md), "When a step fails"). |
| The result differential | A program's result is not its line of `expected.tsv`. | Decide, program by program, whether the change is about that program. If it is, record the new line and say why in the pull request; if it is not, the change has a defect ([differential/README.md](differential/README.md), "When a line changes"). |
| The value differential | Two lanes give different outcomes for a row that `values/ledger.tsv` does not hold, or a line of it no longer holds. | A disagreement is a finding: report it, say in `values/findings.txt` what the specification gives for it, and record the row. A repair takes its lines out of the ledger in the same change ([values/README.md](values/README.md), "When the lanes disagree" and "When a line changes"). |
| The twins | A twin does not give the result recorded for its program, or the session does not say of it what it says of the program, and `twins/ledger.tsv` does not hold the difference; or a line of it no longer differs. | Decide whether the transformation keeps the meaning of that program. If it does not, the suite is repaired. If it does, the difference is a finding: report it, say in `twins/findings.txt` what the specification gives, and record the line ([twins/README.md](twins/README.md), "When a twin differs"). |
| The catalog sweep | A lane does not give a member the value its program states, or a prover refutes the theorem that states it or settles the one that denies it, and `catalog/ledger.tsv` does not list the lane; or a lane of the ledger agrees now; or a lane says another thing of a member than `catalog/lanes.tsv` records. | A difference is a finding: report it, say in `catalog/findings.txt` what the specification gives, and record the lane. A repair takes its lines out of the ledger in the same change ([catalog/README.md](catalog/README.md), "When a lane differs" and "When a line changes"). |

A step that hit a time limit on a loaded machine is run again alone before
it is believed. A test that is skipped says why with `go test -v`: a lane or
a step that needs a tool this host lacks.

## The corpus

The corpus holds reproductions of the findings of the v1 readiness review
and of defects found since, one small Oak program per case, and a ledger of
the cases that still fail. The road map closes a finding "when its
reproduction is in a regression suite and passes on `specification`"; the
corpus is that suite.

| File | Content |
| --- | --- |
| `cases/<report>/<finding>-<what>.oak` | One program. Its header states the **correct** behavior on each lane. |
| `cases/post-review/<label>-<what>.oak` | The same, for a defect found after the review. |
| `ledger.txt` | The lanes of cases that fail today, with the finding and the pull request that fixes it when one is known, and the date and commit of the last full run. |
| `corpus.go` | Reads the two formats. |
| `regressions_test.go` | `TestCorpus`: runs every case through the `oak` command. |

A case states what Oak must do, never what the compiler does today. A case
that fails today is in the ledger; when the fix lands the case passes and its
ledger lines are deleted. From then on the case guards the fix.

The rest of this page is about the corpus.

## Running

```sh
go test ./regressions -run TestCorpus              # every case
go test ./regressions -run 'TestCorpus/c-backend'  # one report's cases
go test ./regressions -run 'TestCorpus/c-backend/01-store-index-once/sanitize' -v
go test ./regressions -run TestCorpusFiles         # headers and ledger only, no compiler
```

`TestCorpus` builds the `oak` command once from this module, runs the cases in
parallel (`-parallel N` bounds it), and gives every command a private build
cache and temporary directory, so nothing reads or writes your caches. No
`OAK*` variable of your environment reaches the compiler. The first
`oak prove` builds the prover's solver, about 25 CPU seconds. A native build
verifies every body it lowers, which is why few cases state the `native`
lane.

| Variable | Effect |
| --- | --- |
| `OAK_REGRESSIONS_OAK=path` | Test this `oak` executable instead of building one. |
| `OAK_REGRESSIONS_STRICT=1` | A ledger entry that passes fails the test. For the release gate. |
| `OAK_REGRESSIONS_EMPTY_LEDGER=1` | The ledger must have no entries. For the release that claims gate G3. |
| `OAK_REQUIRE_REGRESSION_LANES=1` | A lane that cannot run because a tool is missing fails the test instead of being skipped. CI sets it. It does not apply to the `native` lane on a host that is not AArch64: no tool is missing there. |
| `OAK_REGRESSIONS_TIMEOUT=90s` | The time limit of one case (default 5 minutes). |
| `OAK_REGRESSIONS_KEEP=dir` | Keep every case's files there: the copied source, the emitted C, the binaries. |

`OAK_REGRESSIONS_OAK`, `OAK_REQUIRE_REGRESSION_LANES` and
`OAK_REGRESSIONS_KEEP` are read by the other two suites as well; the rest
are the corpus's.

A release gate that checks a built archive runs
`OAK_REGRESSIONS_OAK=<the archived oak> OAK_REGRESSIONS_STRICT=1 OAK_REQUIRE_REGRESSION_LANES=1 go test ./regressions -run TestCorpus -count=1`.

## The lanes

| Lane | What runs | Passes when |
| --- | --- | --- |
| `frontend` | `oak vet` | `accept`: exit status 0. `reject`: exit status 1; with a code, that diagnostic is among the errors. A panic or any other exit status is neither. |
| `build` | `oak build` at its defaults, then the program | The build succeeds, the C compiler prints nothing, and the program gives the stated exit status (and standard output, when the header states one), or stops in Oak's trap. |
| `sanitize` | `oak build --emit-c`, then clang at `-O0` with AddressSanitizer and UndefinedBehaviorSanitizer, then the program | No sanitizer reports, and the program gives the result of the `build` line. |
| `native` | `oak build --native`, then the program | The build succeeds, the C compiler prints nothing, and the program gives the result of the `native` line, judged like `build`. A build the native backend refuses fails the lane with its own message. |
| `prove` | `oak prove` with its default solver | The row of each named theorem has one of the stated statuses. |

The sanitizer flags are the review's recipe (`sanitizerFlags` in
`regressions_test.go`). `-O0` matters: three of the review's borrow findings
report only there. The lane needs a `clang` that links both sanitizer
runtimes; without one it is skipped with a message that says so, and with
`OAK_REQUIRE_REGRESSION_LANES=1` that is a failure. The `build` and `prove`
lanes need `cc`.

A trap is a process ended by `SIGTRAP` or `SIGILL`, which is how
`__builtin_trap` ends one on AArch64 and on x86.

A build that succeeds and passes a line of the C compiler through, a warning
for one, fails the `build` and `native` lanes: the emitted C of a program Oak
accepts compiles without a diagnostic under the flags `oak build` passes
(road map gate G12). The `sanitize` lane compiles with `-w` and does not
look.

The `native` lane runs only for a case that states a `native:` line. The
native backend checks each body it lowers against the Oak body and fails the
build when the two disagree or when it cannot lower one; the lane reports
that as `the native build refused the program: <reason>`, apart from a wrong
exit status and apart from an error of the front end or the C compiler. A
body the backend leaves to the C backend does not fail the build. The lane
runs on AArch64 hosts. On x86-64 `--native` lowers nothing and builds through
C alone, so the lane would only repeat `build` there: it is skipped with a
message instead, which is what happens on CI's x86-64 shards. The cases that
state it are the lane-agreement findings where the native result is the point
(mixed widths and the `u8` complement in `redteam-arith-types`, the signed
atomic loads in `post-review`) and one control,
`optimizer/f02-byte-pack-offset-wraps`.

Not yet lanes: `--link oak` and `--verified`, WebAssembly, other optimization
levels, the other solver modes, and a differential between the interpreter
and the build. The header format has room for them: a new lane is a new key.

## The header

A case starts with `//` comment lines. Description comes first, in your own
words: what Oak must do, in the present tense, and what the review found, in
the past tense, so the header stays true after the fix. Then the fields,
starting with `finding:`. From that line on every line is `// key: value`
with a known key; a misspelled key is an error, not a lane that silently does
not run.

```oak
// A deferred store keeps its bounds check on the exit no guard dominates.
// The review found the proof for the guarded copy removing both checks.
// finding: redteam-memory-safety MS-3
// roadmap: A5
// probe: redteam-memory-safety/p/d01.oak
// frontend: accept
// build: trap
// sanitize: clean
```

| Key | Value |
| --- | --- |
| `finding` | The report and the finding, `<report> F<n>`, with `;` between several. `<report>` is the file name under `docs/notes/v1-review-2026-11/` without `.md`; `F<n>` is finding *n* of that report. The red-team memory-safety report labels its findings `MS-<n>`, and they are cited that way. A defect found after the review cites the note that records it, by its file name under `docs/notes/` and its label there: `library-language-requests-2026-11 D7`. Required. |
| `roadmap` | The row of the road map: `A5`, or `A5, A6`. Required. |
| `probe` | The program the case was reduced from, as a path in the review's working files, which are kept outside the repository: under their `probes/` directory for a reviewer's program, and with the directory spelled out (`language-asks/...`) for one written after the review. The line is provenance. Optional, repeatable. |
| `frontend` | `accept`, `reject`, or `reject OAK-<code>`. Name the code when the specification does. Required. |
| `build` | `exit N`, `exit N stdout "text"` (a Go string literal), or `trap`. |
| `sanitize` | `clean`. Needs a `build` line. |
| `native` | The same values as `build`, for the program built with `--native`. State it only where the native result is the point. |
| `prove` | `<status> <theorem>`, one line per theorem. The status is `decided`, `proved`, `refuted` or `open`, or several joined by a bar. A false theorem, or one whose body traps, is `refuted|open`: it must never be reported settled. |

A program the front end must reject has no `build`, `sanitize` or `native`
line. It may have `prove` lines: `oak vet` is held to what the code generator
lowers and `oak prove` is not, so a program that only the compiled lanes
refuse (`docs/spec/90-backend.md` §5b) is rejected by the one and its
theorems are decided by the other. Such a case states both.

## The ledger

`ledger.txt` has one line for each lane of a case that fails today:

```
<case>  <lane>  <finding>  [#<pull request>, or its branch]
```

A pull request, or a branch that has no number yet, is named on a line only
after a compiler built from it passed that lane with the header unchanged.
A line that says `owner:` names the branch where the fix is being written,
before there is one to run. The file's header gives the date and the commit
of the last full run, so a reader can tell how fresh the ledger is.

`TestCorpus` applies two rules.

1. A lane that is **not** in the ledger must pass. A failure there is a
   regression, or a new case without its ledger line.
2. A lane that **is** in the ledger must fail. When it passes instead, the
   test still passes and logs one line,
   `<case> <lane>: now passes; remove from the ledger` (run with `-v` to see
   it; CI does). Fixes land from several branches at once, and a fix must not
   turn this test red on a branch that did not make it. With
   `OAK_REGRESSIONS_STRICT=1` the line is a failure.

A ledger line that names no case, or a lane its case does not state, is an
error, so the ledger cannot outlive what it excuses.

The ledger only shrinks, except for new cases. Never add a line to make a
lane that used to pass go quiet: that lane found a regression.

The ledger was produced on darwin/arm64 with Apple clang. A `build` lane
whose failure is undefined behavior in the emitted C, such as an unchecked
access past an object, can end differently under another C compiler, and a C
compiler may turn such an access into a trap instruction. Such a lane can pass
by accident elsewhere; in the default mode that is one report line. The
`sanitize` lane of the same case still fails, on the sanitizer's report.

## Adding a case

1. Reduce the reproduction to one file that shows one defect. Make the
   result visible in the exit status (prefer a status other than 0 and 1 for
   success), in standard output, or as a trap. Make the wrong behavior unable
   to produce the expected result whatever a stray access reads: test a
   length or a value the program wrote, not a sum that includes bytes past an
   array. Keep a helper out of the source inliner's reach the way the
   existing cases do, with a `while` that runs once or a recursive `spin`.
2. Work out the correct behavior from the specification, not from a lane that
   happens to be right. Leave the case out if the specification does not
   settle it; say so in the pull request instead.
3. Name the file `cases/<report>/<finding>-<what-must-hold>.oak` and write the
   header. A defect found after the review goes in `cases/post-review/`, named
   by its label in the note that records it (`d07-...` for D7), and its
   description says "found after the review" where the others say "the
   review found".
4. Run it: `go test ./regressions -run 'TestCorpus/<report>/<name>' -v`. For
   each lane that fails, the message prints the ledger line to add. Check
   that it fails for the reason the finding gives, then add the lines.
5. Do not add a case whose result changes from run to run, or one that an
   existing test already checks in the same shape; note that test in the
   table below instead.

## Fixing a finding

A pull request that fixes a finding:

1. deletes the finding's lines from `ledger.txt` (the test names them:
   `now passes; remove from the ledger`);
2. leaves the case as it is. If the fix changes what is correct, because the
   specification changed with it, it changes the header and says so;
3. adds cases for shapes the fix covers and the corpus does not.

To see what a branch fixes, build it and run the corpus with
`OAK_REGRESSIONS_OAK`.

## Findings tested elsewhere

These reproductions pass today, and a test outside this directory checks each
in the same shape, so the corpus does not repeat them.

| Finding | Test |
| --- | --- |
| borrowing-ownership F1 | `compiler/returned_match_borrow_test.go`, `TestReturnedMatchBorrowOrigins` |
| borrowing-ownership F2 | `compiler/region_result_origins_test.go`, `TestSingleRegionResultOrigins` |
| cli-dx F4, `oak build` over a pattern: a package without `main` is checked and not linked, under every link; a lane here builds one program | `wasi_and_cli_fail_closed_test.go`, `TestBuildPatternChecksLibraryPackagesAndBuildsExecutables`; `build_pattern_cli_test.go`, `TestBuildPatternChecksLibrariesUnderEveryLink`, `TestBuildPatternGoesOnPastAFailure` |
| cli-dx F6, a signal to `oak build`, `oak run`, `oak prove` or `oak test` while a program it started runs, which no lane here can send | `child_signals_cli_test.go`, `TestRunForwardsSignalsAndCleansUp`, `TestBuildEndsTheCompilerOnASignal`, `TestProveEndsTheSolverOnASignal`; `test_signals_cli_test.go`, `TestTestEndsItsProgramsOnASignal` |
| cli-dx F8, `oak doc` and `oak list` for the standard library, which no lane here runs | `internal/doccmd/doccmd_test.go`, `TestStandardLibraryPackageFromAnyDirectory`, `TestEveryPublicDeclarationOfTheStandardLibraryIsShown`; `internal/listcmd/listcmd_test.go`, `TestStandardLibraryFromAnyDirectory` |
| compiler-pipeline F1, two generic functions whose instance names collide | `compiler/generic_identity_test.go`, `TestGenericFunctionSpecializationIdentity` |
| compiler-pipeline F5 and diagnostics F4, the shapes the cases here do not hold: each kind of field that leaves a record without a layout, on `EmitC`, `EmitNative` and `oak vet`, and the verdict of that check against the emitter's marker for every record shape; each statement and comparison that made the C compiler warn, at `--opt 3` and with `--native` | `compiler/record_layouts_test.go`, `TestRecordWithoutALayoutIsRefusedBeforeAnyBackend`, `TestRecordLayoutVerdictIsTheEmittersMarker`; `c_compiler_output_cli_test.go`, `TestBuildOfAValidProgramPrintsNoCCompilerOutput`, `TestRecordWithoutALayoutIsOneOakDiagnostic` |
| compiler-pipeline F4 and c-backend F11, the names the three cases here do not hold: every C keyword, every identifier of the generated C and every helper name, as a local, a top-level binding, a binder, a parameter, a function, a field, a type, a variant and a generic function | `codegen/reserved_names_e2e_test.go`, `TestReservedNamesBuildAndRun`; `compiler/e2e_c_identifiers_test.go`, `TestE2ENamesOfTheGeneratedC` |
| c-backend F11, the name of a builtin declared in every position: each family of builtin as a function, an extern binding, a binding of function type, a local, a parameter, a top-level binding, a field and a type, and as a member of a package | `compiler/builtin_names_test.go`, `TestBuiltinNamesAsDeclarations`, `TestBuiltinNamesInPackages` |
| c-backend F14, which takes two libraries and a C program: two libraries built apart, each with a private `helper`, a global and a dispatched function, linked into one C program that includes both headers; and two freestanding objects of the Oak assembler | `compiler/e2e_c_linkage_test.go`, `TestE2ETwoLibrariesLinkIntoOneCProgram`, `TestE2ETwoFreestandingObjectsLink` |
| redteam-memory-safety MS-13, a generic function at a refinement type | `compiler/generic_identity_test.go`, `TestGenericScalarRefinementIdentity` |
| redteam-arith-types F6 and optimizer F1, an argument that names a global the helper writes | `compiler/e2e_inline_helpers_test.go`, `TestInlineCapturesGlobalBeforeHelperWritesIt` |
| redteam-arith-types F6 and optimizer F1, the order of two calls in one argument list | `compiler/e2e_inline_evaluation_order_test.go`, `TestInlineOperandEvaluationOrder` |
| prove-engine F1 | `solver_proof_origin_test.go`, `TestProofRowsRetainTheirSourceMeaning` |
| prove-engine F6, types-as-proofs F2 | `prove/package_state_test.go`, `TestProofInputsExcludeHiddenPackageState`; `solver_package_state_test.go` |
| type-system F3, `oak vet`, `oak doc`, `oak mod api`, the single-file mode and the REPL at the build's `int` | `prove_data_model_test.go`, `TestCommandsShareTheBuildDataModel` |
| library-language-requests-2026-11 D97: what `oak build --profile strict` says of a program whose helper a build expands, and the payload of a recorded assumption with what a session's `:lean` prints of it; no lane here states a profile or reads a payload | `compiler/second_check_test.go`, `TestABuildListsWhatTheWrittenProgramIsTold`, `TestTheSecondCheckIsReadInOnePlace`; `compiler/diagnostic_payloads_test.go`, `TestAnAssumptionOnAnArgumentIsRecordedOnce`, `TestNoDiagnosticOfTheCorpusHoldsAnAddress`; `repl/lean_assumption_names_test.go`, `TestLeanNamesABorrowWrittenAsAnArgument` |
| library-language-requests-2026-11 D91, the argument of a generic package in its instance: a generic package is a directory, and a case here is one file. Each face found is a module with a theorem, held to `oak vet`'s verdict, to the value its `main` gives and to the decider's verdict | `compiler/generic_package_faces_test.go`, `TestGenericPackageArgumentFaces`; the table of 513 modules beside their twins, `internal/genericargs/table_test.go`, `TestAnInstanceReadsItsArgumentAsItsTwinDoes` |
| library-language-requests-2026-11 D94, a declaration of the root under a builtin's name read from another text: a package of a module, a package two imports away, an instance of a generic package and a library package are directories, and a case here is one file (the cases `d94-*` hold the faces that fit in one: a nested module, and the spliced library). Each face is a module held to `oak vet`'s verdict, to the value its `main` gives and to the decider's verdict; three modules whose test file splices the testing library; what the root is refused for alone | `compiler/root_names_faces_test.go`, `TestADeclarationOfTheRootIsTheRoots`, `TestTheTestingLibraryMeansWhatItMeansBesideAnyRoot`, `TestTheRootIsRefusedForItsOwnDeclarationAsItWas`; the table of modules beside their twins, `internal/rootnames/table_test.go`, `TestAPackageMeansWhatItMeansBesideAnyRoot` |
