# Regression corpus of the v1 readiness review

This directory holds reproductions of the findings of the v1 readiness review
(`docs/notes/v1-review-2026-11/`) and of defects found since, one small Oak
program per case, and a ledger of the cases that still fail. It is row A18 of the road map
(`docs/notes/v1-roadmap-2026-11.md`): "the review's probe sets committed as
regression suites". The road map closes a finding "when its reproduction is in
a regression suite and passes on `specification`"; this is that suite.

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

## Running

```sh
go test ./regressions                              # everything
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
