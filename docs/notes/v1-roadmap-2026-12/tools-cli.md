# Tools and contracts (command line, diagnostics, testing): what remains

Stream `tools-cli`: the part of the road map's workstream T (gates G8 and
G5; rows T1, T2, T3, T5) that comes from the review reports `cli-dx`,
`diagnostics` and `testing-infra`. State is at `specification` @
`98c4b0fb3`, read in the snapshot and run with the compiler built from it
(`oak version`: `commit = 98c4b0fb3db42ec630b61e1e34c81f84c4ca465b`).

Working notes, probe outputs and the scripts that produced the counts:
`roadmap/tools-cli-work/` (`notes.md`, `out/`, `dg/`, `ti/`).

## 1. Finish line

What must hold at v1.0 for this stream. The road map's words are quoted;
where they are vague the checkable form follows.

**G8, diagnostics and tooling** ("Workstream T"; state on 2026-11-29: "59%
of emission sites use a fallback code; syntax errors reach the user without
position or code"). Checkable form, from T1, T2, T3, T5 and the three
reports' acceptance criteria:

1. *The command line is a recorded contract (T1).* `115-tooling.md` carries
   a stability mark for every command and flag; a golden test pins every
   help text; the legacy single-file mode and `--file` are gone; bare `oak`
   prints help; the global `-v` is dropped; a signal to `oak` ends what it
   started; every exit status in `oak help exit-codes` is distinct and
   tested; the set of `OAK*` variables in the promise is closed and the
   rest are named unstable.
2. *One meaning for a path (T2).* `build` of a package without `main`
   checks and does not link; a file and the directory that holds only that
   file are one program to every command (`build`, `run`, `vet`, `test`,
   `prove`, `doc`, `list`).
3. *Diagnostics (T3).* One code registry with a uniqueness test; every
   error has a position; a versioned JSON form on `build`, `vet`, `run`,
   `test` and `prove`; lint levels with a rule for how a new warning enters
   the strict profile; a targeted message for each word a user brings from
   another language. No reachable path prints a fallback code
   (`OAK-T0000`, `OAK-B0000`, `OAK-P0000`, `OAK-0000`).
4. *Testing (T5), the owner's "very good testing infrastructure".* One C
   flag set for `build` and `test`; `oak test` builds **and runs** on WASI
   in CI; a failing check names its `file:line` in text and JSON; the
   formats (`--json`, replay artifact, campaign state) carry a schema and a
   version and a 1.x compiler reads a 1.0 corpus; the flags in the promise
   are named and the rest marked unstable; a conformance suite a second
   implementation could run exists, cites a spec section for every case,
   and passes on the three tier-1 targets.

**G5, compatibility** ("G19, plus a `## Changes` rule enforced in CI"). For
this stream: `STABILITY.md` has a row for the command line, for diagnostic
codes and the JSON schema, and for the testing API, discovery rules,
signature grammar and exit codes; none of those rows contradicts behavior.

**The repository's own test infrastructure** is stream R's (R1: green CI on
tier-1 hosts, the whole suite on one of them, a per-commit ledger, a guard
against tests that do not run; sources TI-04, TI-05, TI-09). It is listed
here because the three reports raised it and because the owner's "very good
testing infrastructure" cannot be claimed while no commit has a verdict;
the rows are marked "(R1)" and belong to that stream's count.

**Explicitly after 1.0** (each can be added without breaking a 1.0
program, provided the reservation named beside it is made before the
freeze): source excerpts with carets (DG-18); `oak explain` (DG-19; needs
the registry, which exists); near-miss suggestions (DG-21); `oak init`,
`oak check`, `oak bench` (CLI-19; nothing to reserve);
completion values and a cache trim (CLI-20); benchmarks, code coverage,
parallel unit tests, fixtures, JUnit (TI-20; reserve the `Bench` and
`Example` prefixes and settle what `--cover` means); exhaustive
exploration (TI-12; reserve the arity-reporting draw hook); `--lane` and
`--opt` for `oak test` (TI-14); the standard library's tests rewritten in
Oak (TI-19).

## 2. Where it stands at `98c4b0fb3`

The defects of these three reports are mostly fixed and the contracts are
mostly not started. Of their eighteen critical and high findings that the
verifiers re-run, seventeen are fixed at the tip and one in part (cli-dx 2:
`--verified` no longer believes an edited verdict, since a direct push
after the third re-run; a solver planted in the user's own proof cache
still runs). Of the
129 single-mistake programs of the diagnostics review, every one that is
rejected now gets a coded diagnostic with a line and a column, where 38 of
105 got a bare `parse failed:`, C compiler output or a panic. What has not
moved is everything that is a decision or a machine interface: the command
line still has its legacy mode, `--file`, a global `-v` and a REPL on bare
`oak`, and nothing pins its help; diagnostics have no JSON form, and 57% of
emission sites still print a fallback code; `oak test` does not say where a
check failed, its formats have no schema, it has not been run on WASI by
anyone, and there is no conformance suite. The 46 work items that are not
behind a verifier's row had never been re-run: this inventory ran or read
each, and 2 are done, 15 partly, and 29 open or waiting on a decision.

**Counts.**

| Set | Listed | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Work items of `cli-dx`, `diagnostics`, `testing-infra` | 64 | 13 | 21 | 25 | 5 | 0 | 0 |
| of which this stream's (rows T1, T2, T3, T5 and the items no row cites) | 47 | 4 | 17 | 21 | 5 | 0 | 0 |
| of which other rows own (A3, A10, A13, A14, B1, B6, B7, B8, L2, S9, R1) | 17 | 9 | 4 | 4 | 0 | 0 | 0 |
| Items of other reports that rows T1 to T3 cite (CP-07, CP-09, N-06, ECH-6, LDF-2, DS-14) | 6 | 0 | 2 | 3 | 1 | 0 | 0 |
| Added by this inventory (§3: "T1 (CLI-06)", "T1 (new)", "cli-dx 21") | 3 | 0 | 1 | 2 | 0 | 0 | 0 |
| Road map rows T1, T2, T3, T5 | 4 | 0 | 4 | 0 | 0 | 0 | 0 |
| Open questions of the three reports | 29 | 4 answered by what landed | | 25 | | | |

What could not be determined about parts of items is in §8.

**Gates.**

- **G8, diagnostics and tooling: not met.** The road map's sentence of
  2026-11-29 is half out of date: syntax errors have had a position and a
  code since #871, and the fallback share is 57% (450 of 784 sites) against
  59% (427 of 722), with more fallback sites than before.
- **G5, compatibility, for this stream: not met.** `STABILITY.md` gained
  coarse "stabilizing" rows for the command line, the testing library and
  the test formats on 2026-11-30; no command or flag is marked, diagnostic
  codes and a schema have no row, `oak test --json` carries no version, and
  no rule enforces a `## Changes` entry.

**The command line at the tip, against the cli-dx report's contract items.**
From `oak help` of every command at `98c4b0fb3` and from `docs/cli/README.md`.

| Contract item | At the tip |
| --- | --- |
| Commands and flags | 17 commands and the `mod` group of 15 subcommands; two help topics. About 100 flags (`test` 31, `build` 23, `prove` 18, `protocol` 10, `run` 7, `install` 4), and about a dozen positional arguments that are also accepted as flags. The manual has a section for every command and subcommand and a row for every listed variable, which its test checks; a text search here finds every flag named in it too, which no test checks. |
| The legacy single-file mode | Present: in the help, the manual and the chapter, and pinned by `TestRootRunsREPLAndCompilesOneFile`. |
| `--file` | Present, as a flag of the root. |
| `-v` | `--version` on every command but `oak test`, where it is `--verbose`. |
| Bare `oak` | Starts the REPL. |
| Exit statuses | 0, 1, 2, 70, 124, 129, 130, 143, and 128 plus the signal for a program a signal ended: the same list in the help, the manual and the chapter. Behavior departs from it in the rows of finding 14 (§3, CLI-13). |
| Signals | Forwarded by `build`, `run`, `install`, `prove` and `test`; specified in `115-tooling.md` §1; verified in ten scenarios. Done. |
| `--json` | On `test` (no version field), `prove` (`schema_version` 1, shown in the proving guide and in no normative chapter), `list` (one array) and `protocol --conform`. Not on `build`, `vet`, `run`, `env`, `version` or `doc`. |
| Environment | 16 variables listed by `oak help environment`; 36 more are read. |

**`oak test` today, against what the testing report asked for.**

| Asked | Today |
| --- | --- |
| A conformance suite a second implementation could run | None. `regressions/` (185 programs, expectations in a header, five lanes) is the nearest thing and is indexed by review finding. |
| A failure names its source location | No. Only `assert` in a module package names its line. A failed `test_check` is a number, a bounds trap is `trace/BPT trap`, a clause-less package reports lines of the joined source. |
| Formats and flags frozen | Not decided. Result JSON has no schema, duration or summary; an artifact with an unknown field or another engine string fails the run; no flag is marked unstable. |
| Tests on WASI | The harness builds. No run has been observed, and CI does not run one. |
| Property and fuzz support | There, and what the report found solid still is: process isolation, deterministic generation, shrinking, strict replay, simulation, campaigns, a mutation engine and a libFuzzer export that `testing.yml` compiles and runs. Since the review: generators and law checks (`testing/property`), a bounded exhaustive explorer for `concurrent` tests with data-race detection, and signals that end a run cleanly (#1058). No feedback from a case to the next case's generator. |
| Coverage | None. `--cover` means sample counts per author-assigned class. |
| Tests exercise what ships | Yes since #868 for the C dialect; one backend and `-O1` only. |
| Theorems in test files | Seen by both tools since #862; `oak test` lists and counts them, `oak prove` decides them. |

**The repository's own tests.**

| What | State at the snapshot |
| --- | --- |
| Size | 5,968 top-level Go tests in 1,981 files, 366,000 lines, counted over the whole tree as `func Test…(t *testing.T)` (3,987 in 1,341 at the review); `compiler` 2,285, `asm` 718, `typechecker` 517, the root package 378 in 172 files. 401 `t.Skip` sites. 19 Go fuzz targets. 103 `*_test.oak` files, none under `stdlib/`. |
| Time | The whole `./compiler` package took 5,940 s for 2,220 tests in the merge gate last night, `testrunner` alone 3,549 s, both on a loaded machine. `tools/localtest`'s README: a plain `go test ./...` takes hours. |
| CI | Does not gate. 99 of the last 100 `ci.yml` runs on `specification` are cancelled and one is pending; no run has completed since 2026-11-29 09:58 UTC. `arm64-hosts.yml` has one success ever. None of the last 100 runs of `wasm.yml`, of `testing.yml` (the workflow that runs `oak test`) or of `golden.yml` completed. |
| What gates | The fix effort's local run, by hand, for its own pull requests: the whole `compiler` package, the strict regression corpus, `vet` and build sweeps, and a result differential over 1,193 of the reviewers' programs. Direct pushes do not pass it; three tests were red on the tip last night after such pushes (§3 "T1 (CLI-06)", §7 "G5"). |
| Local runner | `tools/localtest` (#929): builds each test binary once, packs tests into chunks by measured duration, runs them in parallel, and with `--changed` selects the tests a change affects. |
| Documentation tests | Four files landed on 2026-11-30 (`docs_cli_test.go`, `docs_tour_test.go`, `docs_proving_test.go`, `docs_spec_integrity_test.go`), fourteen tests, sixteen with the older `docs_tables_test.go`: the tour's blocks compile, the proving guide's examples are proved, spec citations and links resolve, the manual covers every command. |

## 3. Remaining work

One row per item that is not DONE. "Run" means run by this inventory on
2026-12-01 with the compiler of `98c4b0fb3` (outputs under
`roadmap/tools-cli-work/out/`); "verifier" means the row of
`reverify-2026-11-30-evening/verify-prover-tooling.md` at `69d33c94`. An ID
gives the road map's row first where one cites the item. Items that another
stream's row owns (R1, B8, S9, A13, and R4 and T6 for two that no row
cites) are listed so that they are not lost and are marked with that row;
§4 counts them apart.

### T1. The command-line contract

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T1 / CLI-07 | Decide and record the 1.0 command-line contract | cli-dx D1–D16 | DECISION, then OPEN | Nothing of it is done. `oak help` at the tip still lists the `<file>` argument and a global `--file` ("the original single-file mode"), `-v, --version` on every command but `oak test`, and "Running oak with no arguments starts the REPL". Run: `oak build -v` and `oak run hello.oak -v` print the version and exit 0 without building or running; `oak hello.oak` fails with `import: unsupported module "host"` and `oak demo.oak` overwrites an existing `demo.c`. The pseudo-flags are in every help (`--packages`, `--package`, `--args`, `--names`, `--paths`, `--command`, `--shell`). `app_test.go` pins the present behavior (`TestRootRunsREPLAndCompilesOneFile`; `TestExitCodes` pins `oak help nope` at 1). `115-tooling.md` has no mark per command or flag; `STABILITY.md` has one coarse row since `5358599ff` ("CLI (… build, run, test, vet, prove, fmt, mod, caches, exit codes) … stabilizing"). No test pins help text: `docs_cli_test.go` (landed `c11b64023`) checks that every registered command, every `oak mod` subcommand and every variable of `oak help environment` has a place in `docs/cli/README.md`, and that the commands in the shell blocks of `README.md`, `docs/install.md` and the manual resolve against the live command tree; it does not check flags, so the tables drift (next row). | M | D-CLI-1, D-CLI-3, D-CLI-9, D-CLI-10 (§5) | `115-tooling.md` has a stability mark for each command and flag; `oak file.oak`, `--file`, the global `-v` and the pseudo-flags are usage errors that name the replacement; bare `oak` prints help and exits 0; `TestHelpGolden` pins the help of every command and topic; `docs_cli_test.go` fails on a flag the manual lacks | none |
| T1 / CP-07 | Remove the legacy single-file mode; one loader | compiler-pipeline F17 | DECISION (the same one) | As above: the mode exists, cannot import a package, and writes `x.c` beside the input over a file it did not generate (run). | S | D-CLI-1 | `oak file.oak` is a usage error naming `oak build --emit-c`; one loader takes a file with or without package imports | none |
| T1 / CP-09, N-06 | The environment-variable surface frozen | compiler-pipeline F18, native-arm64 | OPEN | Counted in the snapshot from literal `os.Getenv`/`LookupEnv` names in non-test Go: 47 distinct `OAK*` names are read; `oak help environment` lists 16; 36 of the names read appear in no help (the review counted 34). Among them `OAK_VERIFY_OFF`, `OAK_VERIFY_ONLY`, `OAK_NATIVE_ONLY`, `OAK_OPT_SKIP`, `OAK_OPT_BEAM`, `OAK_VERIFY_BUDGET`, `OAK_MEASURED_*`, which select what is emitted or what is verified. The manual documents four more under "additional" (`OAK_SAT_SOLVER`, `OAK_VERIFY_CACHE`, `OAK_OPT_REPORT`, `OAK_SOLVER_NATIVE`). No test compares the help with the source. | S | D-CLI-6 | `oak help environment` lists every variable the binary reads, held by a test that reads the source; the rest sit behind one documented debug switch that prints a notice; `--verified` refuses when a switch that weakens verification is set | none |
| T1 (CLI-13) | Exit statuses and message prefixes | cli-dx finding 14 | OPEN | Every row of the finding reproduces but the signal one (run): `oak help bogus` exits 1 where the topic lists an unknown command under 2; a missing path is 1 for `build`, `vet`, `fmt` and 2 for `run`, `prove`, `test`; `oak build --cpu bogus` is the C compiler's error with status 1; `unknown flag: --bogus`, `invalid value for opt: …` and `oak test`'s `stat x.oak: …` carry no `oak <command>:` prefix; `oak buidl` has no suggestion. Fixed: a program a signal ended is 128+n with one line (#873). | S | D-CLI-11; CLI-07 | The table of `oak help exit-codes` matches `TestExitCodes` for every row of finding 14; every error line starts with `oak <command>:` | none |
| T1 (CLI-14) | `oak env`: argument order, unknown names, `--json` | cli-dx finding 11 | OPEN | Run: `oak env OAKOPT OAKBIN` prints the `OAKBIN` path first; `oak env OAKBIN BOGUS OAKOPT` prints two lines for three names; `oak env --json` is `unknown flag`. | S | CLI-07 | `TestEnvPrintsInArgumentOrder`; an unknown name prints an empty line; `--json` | none |
| T1 (CLI-06) | The tests that hold signal forwarding for `oak prove` | fix ledger, 2026-11-30 | PARTLY | The behavior is done and verified (§7). Two root tests are red on the tip since the direct push `211de423e`: `TestProveEndsTheSolverOnASignal` and `TestProveTimeout`. The cause is their fixture: the three theorems it relied on to be slow now decide in about a second, so the command ends before the signal or the limit arrives. | S | none | Both tests pass on a machine of any speed, and still fail when the forwarding is switched off | `sam/prove-signal-fixture`, assigned and in work |
| T1 (new) | The normative chapter, the help and the manual say different things | this inventory | OPEN | `115-tooling.md` §1: nine flags of `oak prove` that the help lists appear nowhere in the chapter (`--certify`, `--replay`, `--synthesize`, `--candidates`, `--synthesis-rounds`, `--synthesis-json`, `--conflicts`, `--lean-binary`, `--solver-module`), and its row of the command table also lacks `--json` and `--solver wasm`; no normative chapter describes the JSON that `oak prove --json` prints; `oak build --wasm-exports` is absent; the `oak test` row says `--target` "reports built, not run" where `110-testing.md` ("Foreign targets under an emulator") and the manual say it runs under an emulator or Wasmtime; the `oak lsp` row points at "section 4" (the server is section 5); "named after the package directory" where a build of `examples/modules` writes `hello`, the last segment of the module path (cli-dx finding 13). `oak list --json` prints one array where help and chapter say "one JSON object per package". | S | CLI-07 (the golden test would catch each) | The chapter's command table is generated from, or checked against, the command tree | none |

### T2. One meaning for a path

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T2 / ECH-6 | A file and the directory that holds only that file are one program to every command | examples-corpus-health F6; cli-dx §6 "four loaders" | PARTLY | Run, on a file with `import("host")` and on a directory holding only it: `vet`, `build` and `run` agree (same status, same output). `oak prove FILE` exits 2 with `import: unsupported module "host"` where `oak prove DIR` loads it: `prove_cmd.go:198` and `:530` still load a file through `WithSource`, the loader of the legacy mode. `oak doc DIR` and `oak list DIR` need an `oak.mod` that `build`, `vet` and `run` do not. A clause-less test package cannot import a package by path (`import: unsupported module "host"`, run), which a module test package can. The import rules are one since #1101 (Q28 holds what is left). No test compares a file with its directory over the corpora. | M | D-CLI-1 (removes one loader); D-TI-1 (clause-less test packages); Q28 | For every single-file program of `examples/`, `compiler/testdata/syntax` and `golden/`, `oak vet FILE` and `oak vet` of a directory holding only that file give the same status and codes; `oak prove FILE` accepts every import `oak build FILE` accepts | none |

### T3. Diagnostics

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T3 / DG-05 | One code registry with a uniqueness test | diagnostics finding 6 | PARTLY (the freeze risk is closed) | Done by #1077: `15-diagnostics.md` §2.1 is the registry and `diagnostic/registry_test.go` (`TestCodeRegistry`, `TestCodeRegistryRefuses`) parses every package against it; the three collisions are renumbered; families `K` and `V` are declared; §2.2 is the rule for taking a code. Counted in the snapshot: 156 rows, of which 147 specific codes, 8 family fallbacks and 1 reserved (`OAK-D0104`), none retired; by family B 25, C 8, D 4, E 8, F 17, I 2, K 4, M 27, P 8, R 9, S 2, T 39, V 3. Left of the criterion: a row holds code, constant, meaning and chapter, with no default severity; and nothing requires a corpus case for a code: 80 of the 147 specific codes have a case in `compiler/testdata/diagnostics` (93 cases, 74 codes) or `regressions/cases`, 67 have none (M 25, B 11, F 11, C 4, E 4, K 4, R 3, T 2, V 2, I 1). | M (67 witnesses) | none | The registry test fails on a specific code without a corpus case | none |
| T3 / DG-06, DS-14 | A position on every error; one path form | diagnostics finding 7; dogfood-systems finding 15 | PARTLY | Done: every node kind has a range (`TestEveryNodeKindHasItsTokensRange`), 1:1 is a position (`TestFirstLineFirstColumnIsAPosition`), syntax errors keep position and code on every route (#871), library diagnostics name their file (#1108), and two corpus tests hold every case to a place (#1057). Run over the reviewer's 129 single-mistake programs: 108 rejected, 153 error lines, none without `line:column` (17 of 98 at the review). What the snapshot still lacks is what #1145 covers: errors built with no node (the module loader's, 18 `bc.addError` sites, 14 `addError(nil, …)` sites) and errors at generated tokens; its author counted 318 unplaced lines over 9,267 probes going to none. Not covered by #1145 and still open (run): a type error on a single file prints `3:3:` with no file name, where a syntax or entry error on the same file prints `probes/x.oak:3:25:`; a package build prints absolute paths; `source is not valid UTF-8 at byte offset 44` has no code and no line. `15-diagnostics.md` §10 does not state the unit of the printed column (observed: 1-based UTF-16, as at the review). | S | #1145; D-DG-1 for the path form and the column unit | Every corpus case prints `path:line:column` with one path form; §10 states the column unit; no diagnostic of class P or M lacks a position | #1145 was in the merge gate at the snapshot and, by the fix ledger (2026-12-01 00:21), landed after it as `8b72edf9`; not run here |
| T3 / DG-07 | The stability policy for diagnostics, written | diagnostics §4 | DECISION, then S | `15-diagnostics.md` §2 says identity is stable and wording may improve; `STABILITY.md` still lets "a diagnostic code" move while a surface is stabilizing and has no row for codes or for a JSON schema. Stated today: the exit statuses (70 for an internal error since #874). Not stated: that tools must not parse the text, the column unit, the levels, and how a warning added in 1.x enters the strict profile (`85-discipline.md` §7: strict promotes every warning). | S | D-DG-1, D-DG-3 | `15-diagnostics.md` and `STABILITY.md` state what is stable, the column unit, the levels, how warnings enter strict, and the exit statuses | none |
| T3 / DG-08 | Diagnostics as JSON | diagnostics §4 | OPEN | No command that compiles has it: `build`, `vet`, `run` have no such flag (help at the tip). `oak prove --json` exists (`ce7731568`) and prints a compile error as text on standard error with an empty standard output (run); `oak test --json` likewise. This is the machine interface the conformance suite (TI-08), the presentation snapshots (DG-23) and proof outcomes as diagnostics (DG-20) all need, and without it the text format freezes by use. | M | DG-06 (path form), DG-07 (what the schema promises), D-CLI-9 | A versioned schema carries code, severity, file, byte span, line and column, labels with spans, notes and help, on `build`, `vet`, `run`, `test` and `prove`; a golden test covers the corpus | none |
| T3 / DG-10 | Lint levels; the unused import | diagnostics findings 13, 14 | DECISION | One part moved: since #1101 an unused import is the same `OAK-M0107`, with file, line and column, for a file and for its directory (run). It is still an error, still reported in the modules phase before type checking, and still hides every type error of the file (run on the reviewer's `gate/` probe: only the import is reported). `oak build` prints no warnings in the default profile; `admit` covers five recorded-assumption codes; no unused-variable, parameter or result diagnostic exists (`OAK-D0104` is the reserved row). | M | D-DG-2, D-DG-3, Q28, Q30, L6 (results that must be used) | An unused import is a warning by default, rejected under strict, reported after type checking, identical for a file and a directory; `oak build` prints warnings for the root module only | none |
| T3 / DG-12, LDF-2 | Words from other languages: reserved, with a targeted message | diagnostics finding 10; language-design-freeze F1, F17 | DECISION (reserve: row L1), then OPEN | Run: `if: i32 = 1` (`probes2/kw_ident.oak`) builds and runs. No habit has a targeted message: `if n > 2 {…}` is `undefined variable: if`; `let n = 3` is three errors; `for i in 0..4` is `OAK-P1005 … ..`; `match`, `switch` four to six errors; `not`, `and`, `or`, `null`, `continue` are undefined variables. Fixed since the review: no message names the REPL (#871, `OAK-P1003`), and `main: (): int` is one `OAK-C0203` with help. | S + S | D-DG-4 (= L1) | Each "not accepted" row of the report's appendix C produces exactly one error that names the Oak form | none |
| DG-15 | Retire fallback codes on reachable paths | diagnostics finding 8; G8's "59%" | OPEN | Counted in the snapshot by the report's method (call sites in non-test Go): typechecker 314 of 536 sites use `OAK-T0000`, parser 110 of 176 use `OAK-P0000`, borrowchecker 26 of 72 use `OAK-B0000`: 450 of 784, 57% (427 of 722, 59%, at the review). The share has not moved and the count has grown. The `compiler` package has 35 constructor calls without a code (30 at the review); since #1077 those of the assembler and native lanes print the registered fallback `OAK-C0000` where they printed `OAK-0000`. Run: 11 of the 108 rejected probes print a fallback (mixed signedness, a match arm of another type, a non-`Bool` condition, `break` outside a loop, a failed widening, narrowing in an assignment). The registry's list of packages that may print a fallback "is there to shrink" (§2.2 item 6); it names the parser, the type checker and the borrow checker for their families, so nothing stops a new site in them from taking the fallback. | M for the reachable common paths, L for all 450 | DG-05 (done) | No corpus or probe case prints `OAK-T0000`, `OAK-B0000`, `OAK-P0000` or `OAK-C0000`; the fallback-printer list is empty for the parser and the checkers | none |
| DG-14 | One mistake, one error | diagnostics finding 9 | PARTLY | Run: 27 of 108 rejected probes report two or more errors (36 of 105 at the review). Gone: exact duplicates and follow-up lines about a refused expression (#1108), the inliner's echo (#909). Left: the return-type echo after an error in a tail expression, a foreign keyword read as several names, joined parser recoveries (`match`: 6, `switch`: 4), an unknown type reported after the mismatch it causes. | M | DG-12 messages remove about ten of the 27 | Every single-mistake program of `probes/` yields exactly one error | none |
| DG-16 | Illegal characters named; a byte-order-mark rule | diagnostics finding 11 | PARTLY | Run: each now has a code and a position (`OAK-P1005`, `uni/l_bom.oak:1:1`), and the message is still the character alone: `#`, `'`, `..`, an invisible mark, a no-break space, a curly quote. `10-syntax.md` and `70-strings.md` say nothing about a leading mark. | S | D-DG-5 | Each row of finding 11's table names the character by code point; the spec states whether a leading mark is skipped | none |
| DG-17 | An unknown type name is one `OAK-T1002` | diagnostics finding 16 | PARTLY | Run: `count: int32 = 3` now reports `OAK-T1002 unknown type int32` at the name, after `expected type int32, got int`; `Integer` gives one `OAK-T1103` and two `OAK-T1002`; `bool` gives `expected type bool, got Bool` and two `OAK-T0000` with no `OAK-T1002`. | S | Q4 for what `int` is | `int32`, `bool` and `Integer` each produce one `OAK-T1002` at the name | none |
| DG-20 | Proof outcomes as diagnostics | diagnostics finding 17 | PARTLY | Done by `ce7731568`: `OAK-V0101` (refuted) and `OAK-V0102` (open) are registered and the language server publishes them at the theorem; `oak prove --json` carries `schema_version`, name, status, file, line, column and the counterexample (run). Left: the JSON has no code and gives counterexample values as strings; the text line (`refuted   sub_commutes: counterexample x = 0, y = 1 …`) has no file or line; a package that does not compile is prose on standard error. | S | DG-08 | A refuted or open theorem is a V-family diagnostic at the theorem with the counterexample as structured data, in text, JSON and the language server | none |
| DG-22 | The text defects of finding 19 | diagnostics finding 19 | PARTLY | Read in the snapshot: still there are the garbled help (`typechecker/modules.go:243`, `%ss the value for you`), the unfilled template (`typechecker/typechecker.go:3724`, `{target}_bits_{source}`), `OAK-B0109` for `"a" + s` (`borrowchecker/borrowchecker.go:673`; run), and `OAK-T1102` described as a condition of `if` (`15-diagnostics.md:79`). Fixed: token-kind names in messages (#1057); the stale note is gone. | S | none | Each listed message is corrected and pinned by a test | none |
| DG-23 | Presentation snapshots through the command line | diagnostics §6 | PARTLY | The corpus grew from 44 to 93 cases and its naming admits nine stages (typecheck 51, borrowcheck 13, syntax 9, values 6, discipline 4, layout 3, effects 2, modules 1, patterns 1). `syntax_diagnostics_cli_test.go` and the two hygiene tests of #1057 read what the commands print. There is no golden rendering per case produced by the `oak` binary. | M | DG-06 (path form), DG-08 | Each corpus case has a golden rendering produced by the binary | none |
| DG-24 | An error limit and a summary line | diagnostics §5 | OPEN | Run: the 400-error file prints 401 lines; no count, no limit. | S | none | A default limit with a flag; the last line counts errors and warnings | none |
| DG-18 | Source excerpts with a caret | diagnostics finding 18 | OPEN (after 1.0 if the text layout is not promised) | No excerpt in any output (run). | M | DG-06; D-DG-1 | Golden snapshots show the line and a caret under the primary range | none |
| DG-19 | `oak explain` and a generated index of codes | diagnostics §5 | OPEN (after 1.0) | No such command (help at the tip). The registry it needs exists. | S | DG-05 | `oak explain OAK-T1101` prints the registry entry; a generated page lists every code | none |
| DG-21 | Suggestions for near-miss names | diagnostics §5 | OPEN (after 1.0) | Run: none of n01, n02, n06, n07, n08, h37 names the intended name. Two newer diagnostics do (`OAK-E0106` "did you mean Host.Write?", `OAK-C0201` "rename Main (line 1) to main"). | S | none | The seven probes each include the intended name | none |

### T5. Testing

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T5 / TI-02 | `oak test` builds and runs on WASI | testing-infra F2 | PARTLY | The harness builds for `wasip1/wasm32` (`bd1ccdcf`; `testrunner/wasi_build_test.go`; verifier: five tests `BUILT`), and the runner has a path that runs a case under the WASI runtime. Nobody has run it: no verifier had a runtime, this machine has none, and `wasm.yml`'s `wasi-target` job runs Go tests of built modules with `OAK_REQUIRE_WASI_TESTS=1` but not `oak test --target wasip1/wasm32`. Without a runtime the result is `BUILT` with exit 0, so a CI job that lost its runtime passes (TI-17). | S | a WASI runtime in CI (it is installed in `wasm.yml`) | `oak test --target wasip1/wasm32 examples/testing` passes under Wasmtime and Node in `wasm.yml` with `OAK_REQUIRE_WASI_TESTS=1` | none |
| T5 / TI-06 | A failure names its source location | testing-infra F7 | OPEN | Unchanged (run with the reviewer's `recheck.sh` and `mod1`): `test_check` and `test_check_eq_*` give `invariant:<id>` and no place; an out-of-bounds index is `crash: exit:signal: trace/BPT trap` with no place, index or length; `assert` in a clause-less package names `<oak-test-package>:25` for `fail_test.oak:12`; a compile error there is `6:3` with no file for `bad_test.oak:4:3`; `--json` carries the declaration's `file` and `line`, not the failing check's. `110-testing.md` states the last two as current behavior. Only `assert` in a module package names its line. | M | D-TI-1, D-TI-2; the C lane for trap sites (stream A) | For `test_check`, `test_check_eq_*`, `assert` and an out-of-bounds index, text and JSON carry `file:line` of the failing operation (and index and length for bounds) in both package modes | none |
| T5 / TI-07 | The testing freeze, decided and recorded | testing-infra R1–R11 | DECISION, then M | Recorded so far: two coarse `STABILITY.md` rows (`import(testing)` library; typed commands, `oak test` flags, artifact and campaign formats: stabilizing, "the runner rejects other versions"). Nothing else: no `Bench` or `Example` reservation in `testrunner/discover.go`; two name prefixes (`test_`, `testing_`); `--json` has no `schema`, no duration and no summary record (run); no `testrunner/schema/`; a corpus artifact is still loaded with `DisallowUnknownFields` and an exact `version` and `engine` (`testrunner/engine.go:262`, `:282`); signatures hold host text (`exit:signal: trace/BPT trap`); campaign state is keyed by the absolute path (run: a copy starts a second file); no flag is marked unstable in `oak help test`. The surface has grown since the review, which adds to what the freeze must decide: `concurrent` declarations with `--preemptions` and `--stale-reads` (#992), and eight `testing/*` packages (#896); `STABILITY.md` marks `testing/laws` and `testing/consistency` as direction and has no row for the others. | M | D-TI-1 to D-TI-7 | `STABILITY.md` rows for the core API, discovery, signatures and exit codes; `Bench` and `Example` reserved; one name prefix; corpus load tolerant, `--replay` strict; `--json` has `schema`, `duration_ms` and a final summary record; JSON Schemas under `testrunner/schema/` validated by a test | none |
| T5 / TI-08 | A conformance suite a second implementation could run | testing-infra §9 | OPEN | No `conformance/` directory. What exists to build it from: `regressions/` (185 programs in 17 groups, a header that states the correct behavior per lane, lanes `frontend`, `build`, `sanitize`, `native`, `prove`, and `OAK_REGRESSIONS_OAK=path` to test any `oak`), indexed by review finding and not by spec section; `compiler/testdata/diagnostics` (93 cases) and `compiler/testdata/syntax`; `spec/oak` laws; `tools/lanes`. Since `5358599ff` the spec has unique section headings and a test that every Go citation of a section resolves (`docs_spec_integrity_test.go`), which is the anchor the `spec:` directive needs. The driver contract needs diagnostics as JSON (DG-08), a trap class at run time (TI-06), expected-trap and compile-fail forms (TI-13), and `oak test` on WASI (TI-02). | L | TI-02, TI-06, TI-13, DG-08; D-TI-5 | `conformance/` with a manifest; a runner that needs only compile, run and diagnostics as JSON; the on-disk corpora migrated; every case cites a spec section; a coverage report lists sections without a test; witnesses for `OAK-P1001`–`P1007`; passes on the three tier-1 targets in CI | none |
| TI-13 | Expected-trap and compile-fail test forms | testing-infra §5.1 | OPEN | `110-testing.md:492`: "expected-trap annotations, and compile-fail registration are not yet part of this API". | M | TI-06 (trap classes) | A test can assert a trap class; a package can declare a file that must be rejected with a given code; used by `conformance/` | none |
| TI-10 | Corpus hygiene | testing-infra F8, F10 | OPEN | Run: after `--max-bytes 1024` saves a 300-byte artifact, a plain `oak test` is `ERROR … invalid or unsupported replay artifact`, exit 2, and the message does not name the flag; one minimized input is saved three times; a failing unit test writes into `testdata/oak/` (two files for two failures). | S | D-TI-7 (layout) | An artifact is replayed under its own `max_bytes`; one (test, signature, input) is saved once; a unit-test failure writes nothing unless asked; the error names the flag | none |
| TI-17 | Runner output | testing-infra F15 | OPEN | Run: no summary line and no duration in text or JSON; absolute package paths on every line; `--runs 0` prints only `invalid test configuration`; `--replay` prints `reproduced invariant:2002` without the values; no flag keeps the test binary; a foreign target without a runtime is `BUILT`, exit 0. | S | D-TI-6 | Summary line and durations; package-relative paths; each configuration error names its flag; `--keep`; `BUILT` without a run exits non-zero unless allowed | none |
| TI-11 | `oak prove` and `oak test` share statements | testing-infra F3, §5.2 | PARTLY | Step 1 is done (#862: both tools see theorems in test files; run: `oak test --list` prints `LIST …/false_law (theorem, checked by oak prove)`). Step 2 in part: `oak prove --json` gives one record per theorem with the counterexample, values as strings. Not started: saved counterexamples replayed by `oak test`; open theorems sampled and reported `tested`. | M–L | DG-20; stream B (B8) | `oak prove --json`; saved counterexamples replayed by `oak test`; open theorems sampled and reported `tested` | none |
| TI-12 | Exhaustive exploration | testing-infra §5.3 | PARTLY (in another form) | New since the review (#992 and #896, 2026-11-29): a `concurrent { setup, thread, check }` test runs every execution within a preemption and a stale-read bound on the checked interpreter, prunes by state, and reports a data race, a failed check or a livelock with the schedule and file positions (`110-testing.md`, "Concurrent tests"); `testing/simulation` has an exhaustive scheduler for step machines (`Explore`, `explore_next`) and a linearizability checker. Not there: exploration of a `Sim` or `Property` target's choice tree by the runner with a completeness verdict (a draw still hides its bound from the runner), and the port of the Stateright model with its counts and mutants, which is stream D's (G16). | L | D-TI-7 (the draw contract, R3); stream D | `oak test --explore` on a `Sim` target reports states, depth and completeness; the ported remap model matches Stateright's counts and mutants | none here |
| TI-14 | `oak test --lane` and `--opt` | testing-infra R9 | OPEN (after 1.0) | `110-testing.md`: "`oak test` runs one backend — the C backend — per invocation"; the harness is `-O1`. No such flag (help at the tip). | M | Q14; G10's lane differential (A18) covers the same ground for the corpus | `oak test --lane native examples/testing` and `--opt 2` run the same tests; a difference is reported as a lane disagreement | none |
| TI-15 | The lane matrix cannot pass vacuously | testing-infra F11 | PARTLY | `tools/lanes` has `--require` (a required lane must run a program) and `--require-execution` (every selected lane executes and matches; a missing reference is a disagreement); `arm64-hosts.yml` runs every lane with `--require`, `wasm.yml` runs `c,wasip1` with `--require-execution`. Left: a checked-in floor of admitted programs per lane; standard output compared. Neither workflow has a completed run among its last 100 (R1). | S | A18 (the lane harness that compares output) | A missing or crashing reference is an error; admitted counts are held to a floor per lane; stdout is compared; all lanes in CI | none |
| TI-16 | The golden workflow | testing-infra F12 | OPEN | In the snapshot: `cmd/generate_golden/generate_golden`, a 3.5 MB executable, is still in the tree; the generator takes no flag; `serialize/generate_golden_test.go` is still there. | S | none | The binary and the dead test removed; `generate_golden --case NAME` and `--check`; a structural diff for the JSON stages; one source of truth for case sources | none |
| TI-19 | The standard library's tests written in Oak | testing-infra F16 | OPEN (after 1.0) | 103 `*_test.oak` files in the snapshot (23 at the review), all under `examples/` but one (`examples/testing` 44, `text` 13, `networking` 9, `slices` 7, …) and none under `stdlib/`. `testing.yml` runs `oak test` over four example directories. The library is still tested by Go tests that hold Oak programs as strings. | L | TI-06, TI-08; the library cut (S4) | Each v1 package has a `*_test.oak` suite run by `oak test` in CI | none |
| TI-20 | Benchmarks, code coverage, parallel unit tests, fixtures, JUnit | testing-infra §5.1 | OPEN (after 1.0, with reservations) | None exists. `--cover` means class sample counts (`110-testing.md`), so code coverage needs another spelling or `--cover` renamed before the freeze; `Bench` and `Example` are not reserved. | M each | D-TI-7 (reservations, before 1.0) | Each ships behind its own flag without changing existing behavior | none |

### The repository's own tests (row R1; stream R owns these)

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| R1 / TI-04 | Green CI on tier-1 hosts and a per-commit ledger | testing-infra F4, F5 | OPEN | From `gh run list` on 2026-12-01: of the last 100 `ci.yml` runs on `specification`, 99 are cancelled and 1 is pending; the last run that completed is from 2026-11-29 09:58 UTC (failure) and the last success from 2026-11-28 22:27 UTC. `arm64-hosts.yml`: 99 of the last 100 cancelled, one success ever (2026-11-28 23:30 UTC). `wasm.yml`, `testing.yml` and `golden.yml`: none of the last 100 runs of each completed. About 700 commits have landed since without a completed run. No script merges `go test -json` across lanes. The suite at the snapshot: 5,968 top-level tests in 1,981 files (3,987 at the review), 401 `t.Skip` sites (235). | M | a merge queue or batching (TI-18) | `arm64-hosts.yml` green on 20 consecutive pushes; a subtest skip fails when its gates hold; a script fails a commit with a test that passed on no lane | none |
| R1 / TI-05 | The whole Go suite on a tier-1 host | testing-infra F4 | OPEN | No job runs the shard scripts on `ubuntu-24.04-arm`; `arm64-hosts.yml` runs the host-gated tests only. | M | TI-04; Q12 | A nightly job runs the 13 shards on `ubuntu-24.04-arm` and gates a release tag | none |
| R1 / TI-09 | A guard against tests that do not run | testing-infra F6 | OPEN | No misnamed file in the snapshot, and no guard in `.github`, `tools` or the Go tests (verifier; read again here). | S | none | CI fails on a tracked `*_test_*.go` that does not end in `_test.go` and on a non-test file importing `testing` outside an allowlist | none |
| TI-18 | Every merged change gets a verdict | testing-infra F13 | OPEN | As TI-04. No workflow has a `merge_group` trigger. What gates today is the fix effort's local run: the whole `./compiler` package (2,220 tests, 5,940 s at last night's load), the strict regression corpus and a result differential over 1,193 programs, run by hand per batch; direct pushes do not pass it. `tools/localtest` (#929) runs the suite in parallel on one machine with chunks sized from measured durations and has `--changed`; its README says a plain `go test ./...` takes hours. | M | R6 (one required check behind a merge queue) | No commit on `specification` lacks a completed run for more than N hours; the tests above 60 s are reported per run | none |

### The rest of the command line, and items that other rows own

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B8 / CLI-08 | `oak prove` as a CI command | cli-dx finding 9 | PARTLY | Done: `--json` with a version (`ce7731568`), `--timeout` with exit 124 (#873), theorems of test files (#862). Run: `oak prove ./...` is `open ...: no such file or directory`, exit 2; a file with `import("endian")` is `unsupported module`, exit 2; `no theorems` exits 0; `--cases -1` is accepted; the JSON has no rung or evidence field, only the prose `detail`. `prove_cmd.go:265–269` still selects the cross-check by `strings.Contains(r.Detail, …)`. Refuted and open share exit status 1. | M | T2 (the loader); D-CLI-3 | `oak prove ./...` proves every package and exits by the worst verdict; a file with a package import is accepted; no test on detail text; no theorems under a pattern is a stated outcome | prover session (budgets) |
| B8 / CLI-09 | The solver shipped built | cli-dx finding 9 | OPEN | Run: with an empty proof cache the first `oak prove` takes 7.2 s (6.1 s of processor time; 33 s at the review) and prints no compiler output; warm, 0.5 s. With no C compiler on `PATH` it exits 2 with `no C compiler … use --emit-c to write C instead`, a hint that does not apply; `--solver go` works. | M | D-CLI-8; R4 (archives) | The first `oak prove` on a machine with no C compiler succeeds in under 2 s | none |
| S9 / CLI-10 | Documentation comments and `oak doc` | cli-dx finding 8 | PARTLY | Done (`bd1ccdcf`, #1066): `oak doc bytes`, `bytes equal`, `bytes.equal` and `oak list std` work from any directory, with parameter names, effects and the comment above each declaration. Left: no chapter defines the comment form; a module's own package still prints the snapshot form (`pub make: fn(i32,i32)->Point`, run); no `--format json`; no generated reference checked against `stdlib/README.md`. | L | D-CLI-7 | The spec defines the comment form; `oak doc --format json` feeds a generated reference checked in CI | none |
| A13 / CLI-05, DG-04 | No accepted program fails in the C compiler; a residual failure is wrapped | cli-dx finding 5; diagnostics finding 4 | PARTLY | The report's shapes are coded errors or build (verifier; run: duplicates `OAK-T1003`, `a: int = 5` builds, no C warning, `OAK-C0201`–`C0203`). Left: a C failure is still `C compilation for … failed` with the C compiler's text (`cbuild.go:308`, `:341`), not an internal error with the Oak position; the leaks G12 lists; the gate runs by hand. | S for the wrapper | DG-02 (done) | Any remaining C failure prints one internal-error line with the Oak position and the C output attached | #1137, #1170 (stream A) |
| CLI-11 | The REPL | cli-dx finding 7 | PARTLY | Line handling and value display are fixed (#1076; verifier; run: a typo is one `OAK-P1002` and the next line is read; the greeting names `:exit`). Left: nothing marks it experimental (help, `115-tooling.md`, `STABILITY.md`); a piped session prints prompts and reads on after an error (Q27); `exit` is `undefined variable` at `repl.oak:1:19`, a column of the hidden wrapper; agreement with compiled code rests on G10, not on a test of the REPL. | S | Q27; D-CLI-2 | Help and spec carry the mark; a piped session stops at the first error and prints no prompt | none |
| CLI-12 | Output-path safety | cli-dx findings 12, 13 | PARTLY | Run: `-o` naming a directory, or under a missing directory, is one line from `oak build` (it was the linker's). `oak build -o src.oak src.oak` still exits 0 and replaces the source with an executable; `--emit-c -o src.oak` replaces it with C. | S | none | `-o` equal to an input is a usage error before any compiler runs | none |
| CLI-15 | `oak list` and `oak doc` anywhere in a module | cli-dx finding 15 | PARTLY | Run: both work from a subdirectory and on a package directory, and a file argument is a clear error. Left: `--json` is one array and is documented as "one JSON object per package". | S | none | `--json` documented as what it prints | none |
| CLI-16 | What `oak vet` lists; `oak check` | cli-dx finding 17 | DECISION (Q30) | Run: `oak vet hello.oak` prints three warnings, all in the standard library, and "3 recorded assumption(s)". No `oak check`. | S | Q30 | `oak vet hello.oak` reports none for this module and counts the library's under a flag | none |
| CLI-17 | README and spec corrections, executed | cli-dx findings 13, 23 | PARTLY (row T6) | The README's commands are validated against the command tree and the tour's blocks are compiled (`docs_cli_test.go`, `docs_tour_test.go`); the README blocks are not executed. The naming rule is still stated as it is not implemented (T1, "new"). `REPL_FEATURES.md` and other stale files are still at the root. | S | T6 | A test runs the README's blocks | none |
| CLI-18 | Version stamping; `oak version --json` | cli-dx finding 24 | OPEN (row R4) | The version is read from Go's build information (`internal/ice/ice.go:283`) and is `dev` without it; `release.yml` passes no `-ldflags`; no `--json`. | S | R4 | A build from a source archive reports the release version and commit | none |
| CLI-19 | `oak init`, `oak fmt --check`, `oak explain` | cli-dx §5 | OPEN (after 1.0, but for `fmt --check`) | None exists. Run: `oak fmt -l` exits 0 when a file differs, so CI cannot gate on formatting. | S for `fmt --check` | CLI-07 | `oak fmt --check` exits 1 on a difference | none |
| CLI-20 | Completion values, a cache trim, markers for `oak clean` | cli-dx findings 22, 24 | OPEN (after 1.0, but for the marker) | Run: the completion command answers `:files` for `--target`, `--opt`, `--link`, `--solver`, `--profile` and `oak env`. `115-tooling.md`: "Entries are not trimmed". `oak clean` checks no marker before it empties a directory. | S | none | `oak clean` refuses a directory without its marker; `--target <TAB>` lists the targets; the cache is bounded | none |
| cli-dx 21 | Side outputs of a failing build; the default name on `core/wasm32` | cli-dx finding 21 (no work item) | OPEN | Run: `--header api.h --lean out.lean` with a C compiler that fails leaves both files and exits 1; `--target core/wasm32` writes `out.wasm` and prints no `Built` line. | S | none | Side outputs are written after the build succeeds; the Wasm output is named after the source | none |

## 4. Order

Three tracks run in parallel and share little code: the command line
(`main` package, `internal/cliapp`), diagnostics (`diagnostic`, `parser`,
`typechecker`, `borrowchecker`, `compiler`), and testing (`testrunner`,
`stdlib/testing`). They meet at three points: JSON diagnostics feed the
conformance suite; the removal of the legacy mode leaves one loader fewer
for T2; and "passes in CI" needs stream R's green CI.

1. **Land what is in flight.** #1145 (landed after the snapshot, by the
   ledger) and `sam/prove-signal-fixture`. Release: v0.2. S.
2. **Decisions** (§5), no code: D-CLI-1, D-TI-1, D-TI-2, D-DG-1, D-DG-2,
   D-DG-3, D-DG-4 first. They gate steps 4 to 7. Before v0.2, because
   three of them remove something that programs or scripts use today.
3. **Fixes that wait on nothing** (S each, any order, in parallel with 2):
   CLI-12 (`-o` naming an input), CLI-13 (prefixes), CLI-14, CLI-15,
   CLI-17, the chapter and help drift ("T1 (new)"), CLI-19's `fmt --check`,
   CLI-20's marker for `oak clean`, cli-dx 21; DG-16's message, DG-17,
   DG-22, DG-24; TI-02's CI job, TI-10, TI-15, TI-16, TI-17; R1's TI-09.
   Release: v0.2. Nineteen S. (CLI-13's statuses wait on D-CLI-11 and
   TI-10's layout on D-TI-7; the rest of each does not.)
4. **The breaking removals and reservations**, once decided: CLI-07's
   removals with CP-07; CP-09 and N-06 (the variable surface); DG-12's
   reserved words (row L1); DG-10 (the unused import as a warning, after
   type checking); CLI-11 and CLI-16 as Q27 and Q30 are answered; TI-07's
   reservations (`Bench`, `Example`, one name
   prefix, `--cover`) and, if D-TI-1 says so, the end of clause-less test
   packages with the migration of the top level of `examples/testing` (21
   test files; the tree's other 82 already have a clause). Release: v0.2,
   with the road map's "cheap breaking changes of
   L", for the same reason: each later release makes them dearer.
5. **The machine interfaces** (the critical path): DG-06's path form and
   DG-07's text, then DG-08 (JSON diagnostics, M); in parallel TI-06
   (failure locations, M), then TI-13 (expected-trap and compile-fail
   forms, M); TI-07's schema, duration and summary record for `--json` and
   the tolerant corpus load (M); T2 / ECH-6 (one loader, M), which B8's
   package patterns for `oak prove` also need. Release: v0.5, earlier where
   stream B wants `oak prove ./...` (v0.3).
6. **Codes and the suite**: DG-15 (fallback codes off the reachable paths,
   M), DG-14 (cascades, M) and DG-05's missing witnesses (M) are one pass
   over the corpus and belong together; DG-20 and DG-23 follow DG-08; TI-08
   (the conformance suite, L) is built on step 5 and takes in
   `regressions/`, the diagnostics and syntax corpora and the laws of
   `spec/oak`; TI-11. Release: v0.5.
7. **The freeze**: `TestHelpGolden` and a stability mark per command and
   flag (CLI-07); `STABILITY.md` rows for diagnostic codes and the JSON
   schema (DG-07) and for the testing API, discovery, signatures and exit
   codes with the JSON Schemas (TI-07); the conformance suite passing on
   darwin/arm64, linux/arm64 and WASI in CI. Release: v1.0-rc.

**Critical path.** The decisions of step 2, then DG-06 and DG-07 (S), DG-08
(M), TI-06 and TI-13 (M each, in parallel with DG-08), TI-08 (L), and the
suite green on three targets, which waits on R1 and on TI-02. At the upper
bounds of the road map's sizes the longest chain (TI-06, TI-13, TI-08) is
about three months from the decisions; the suite is two of them, and adding
people to the other tracks does not shorten it.

**Belongs to other streams, and this stream waits on it:** R1 (TI-04,
TI-05, TI-09, TI-18) for any "in CI" criterion; stream A for trap sites on
the C lane (TI-06) and the wrapper for a residual C failure (DG-04); B8 for
`oak prove` patterns and the shipped solver; S9 for the comment form; L1
for the reserved words; L3 (an enforced language version) for the way a new
warning enters the strict profile (D-DG-3).

**After 1.0**, each compatible to add once its reservation is made: DG-18,
DG-19, DG-21; CLI-19's `oak init` and `oak explain`; CLI-20's completion
values and cache trim; TI-12's exploration of `Sim` targets (reserve the
draw hook), TI-14, TI-19, TI-20 (reserve `Bench`, `Example` and the
meaning of `--cover`).

**Total by size**, this stream's own rows of §3, before 1.0: 28 S, 12 M, 1
L. After 1.0: 4 S, 7 M, 2 L. Listed in §3 and counted by their own
streams: R1's four (1 S, 3 M), B8's two (2 M), S9's one (L), A13's wrapper
(S), R4's version stamp (S).

## 5. Decisions needed

The three reports ask 29 questions. Four are answered by what landed: does
`--verified` ever trust a cached verdict (no: `98020e383` verifies fresh);
may codes be renumbered once (done, #1077); the exit status of an internal
error (70, #874); do theorems belong in test files (yes, and both tools see
them, #862). The other 25 are below, merged where one answer settles
several, under the road map's Q number where it has one. The
recommendations are the reports', changed only where the tip changes the
facts.

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| D-CLI-1 | The legacy forms of the command line (cli-dx questions 2, 3, 4; D1, D2, D3, D8): `oak file.oak` and `--file`; a REPL on bare `oak`; `-v` as `--version` on every command but `oak test`; positional arguments also accepted as flags | Keep each, or remove it | CLI-07, CP-07, the golden help test, one of the four loaders of T2, every stability mark of T1 | Remove all four in v0.2: `oak build --emit-c` covers the first, `oak repl` the second, `--version` the third, and the positional spelling the fourth. A tag makes each a promise, and `oak build -v` doing nothing with exit 0 is the worst of them. |
| D-CLI-2, Q27 | Is the REPL in the 1.0 promise, and how does it behave as a filter (cli-dx question 1) | In the promise; or experimental. As a filter: read on and exit 1 (today), or stop at the first error and print no prompt | CLI-11; the `STABILITY.md` row for the command line, which does not name the REPL today | Experimental, said in help and in `115-tooling.md`, until G10 holds the interpreter to the compiled lanes. Stop at the first error when standard input is not a terminal. |
| D-CLI-3 | Are `oak protocol` (all TLA+ and TLC) and the Lean flags of `oak prove` and `oak build` frozen surface (cli-dx question 5; D10) | Frozen; or an unstable export form | The stability marks of `prove`, `protocol` and `build`; CLI-08 | Not frozen: G15 and G16 retire what they drive. Freeze `oak prove [packages] [--json] [--timeout]` and the verdict words; mark the projections unstable. |
| Q14 | The default optimization level (cli-dx question 6) | 1 everywhere (today); or 2 for `build` and `install`, 1 for `run` and `test` | The defaults frozen by T1; what `oak test` exercises (TI-14) | The road map's: 2 for `build` and `install`, 1 for `run` and `test`. |
| Q30 | What `oak vet` and `oak build` show (cli-dx question 7, diagnostics question 8, CLI-16) | List everything (today: three library warnings for the README's program); or the root module only, with one line counting the library's | CLI-16, DG-10 | The road map's: list what the packages named on the command line produce, count the library's in one line, a flag to list them. `oak build` prints the root module's warnings. |
| D-CLI-6 | Which environment variables are stable (cli-dx question 8; D11) | The 16 of `oak help environment`; or more; the rest unlisted (today), or behind one debug switch | CP-09, N-06, CLI-14 | The 16 listed, with `OAK_EMULATOR_ARGS`, which the help names under `OAK_EMULATOR`; the 36 others that the code reads behind one documented, unstable switch that prints a notice, and refused under `--verified` where they weaken it. |
| D-CLI-7 | The documentation-comment form (cli-dx question 9; D9) | Go's (the comment block above a declaration, which `oak doc` already prints for the standard library); or a marked form | CLI-10, S9; it must precede the library cut, because those comments become the reference | Go's, written into the spec as what `oak doc` does today. |
| D-CLI-8 | Is the solver compiled on first use or shipped built (cli-dx question 10) | On first use (today: 7 s and a C compiler); or in the archive, with compiling as the fallback | CLI-09; G18's cold budget; a machine without a C compiler | Shipped, per host, in the release archive. |
| D-CLI-9 | Is the text a command prints on success part of the contract (cli-dx question 12; D5) | Yes (`Built a -> b` on standard output, today); or no, with `--json` and `--quiet` for tools | DG-08's placement; the golden tests; what scripts may parse | No. Status to standard error, data to standard output, JSON for tools. |
| D-CLI-10 | `-` as a file name (D16) | An ordinary name (today); or reserved for standard input and output | `oak fmt -`, `--emit-c -o -` later | Reserve it now; it cannot be reserved after programs name files `-`. |
| D-CLI-11 | Exit statuses for a missing input and an unknown help topic; `oak env` answering in argument order (D13) | Today's mix; or 2 for both, and positional answers | CLI-13, CLI-14, `TestExitCodes` | Missing input and unknown topic are usage errors (2); `oak env A B` answers positionally with an empty line for an unknown name. |
| D-DG-1 | What is promised about a diagnostic (diagnostics questions 1, 6) | The text layout; or the code, the primary position and a JSON schema. The unit of `column`. Relative or absolute paths | DG-07, DG-08, DG-06's path form, DG-18, DG-23, the driver contract of TI-08 | Promise the code and its meaning, the primary position and the JSON schema; not wording or layout. Keep 1-based UTF-16 columns in text and say so; byte offsets in JSON; paths relative to the working directory. |
| D-DG-2, Q28 | Is an unused import an error (diagnostics question 3) | An error in the modules phase (today, the same for a file and a directory since #1101); or a warning that strict rejects, reported after type checking | DG-10 | A warning by default. An error that hides every type error of the file is the first thing a user who comments out one line meets. Q28's two open cases follow the same rule. |
| D-DG-3 | How a warning added in 1.x reaches users of the strict profile (diagnostics question 4) | Strict rejects every warning (today), so each new one breaks strict builds; or strict rejects a set of codes tied to the `oak` line of `oak.mod` | DG-07, DG-10, L6 (an unused result as `OAK-D0104`); needs L3 | The versioned set. Without it no warning can be added after 1.0. |
| D-DG-4 (L1) | Reserve `if`, `else`, `let`, `var`, `const`, `for`, `match`, `switch`, `continue`, `null` (diagnostics question 5) | Leave them ordinary identifiers (today: `if: i32 = 1` builds); or reserve | DG-12, LDF-2, about ten of the 27 cascades of DG-14 | Reserve in v0.2; the tree's Oak sources declare one such name (`match`, `lib/net/native/testdata/client.oak:126`). A reserved word can carry the targeted message. |
| D-DG-5 | A leading byte-order mark (diagnostics question 9) | Reject (today, with an invisible message); or skip one at the start of a file | DG-16 | Skip one at the start; reject elsewhere by name. |
| D-TI-1 | Is a test package without a `package` clause a 1.0 surface (testing-infra question 1; R8) | Yes, and fix its positions and imports; or no | TI-06 (half of it), T2 / ECH-6, Q28's `oak test` case, TI-08's `test` level | No: require the clause. In the tree 21 of 103 test files have none, all at the top level of `examples/testing`, which `testing.yml` runs; the other 82 already have one. v0.2 is the cheap time for the migration. |
| D-TI-2 | What identifies a failure (testing-infra question 2; R5) | The author's number (today); or the source location, with an optional stable number for stateful tests | TI-06; what shrinking, replay and campaigns compare; the artifact format (TI-07) | Location by default. It cannot be added after the formats freeze. |
| D-TI-3 | Defaults: a fixed seed of 1; tests run in the runner's working directory (testing-infra question 4; R6) | Keep; or add `--seed commit` and `--seed random`, and run each package in its own directory | TI-07 | Keep the fixed seed, add the two spellings, print the seed; run in the package directory, as Go does. |
| D-TI-4 | Which `oak test` flags are in the promise (testing-infra question 6; R11) | All of today's; or a core set | TI-07; the stability marks of T1 | The report's core set (`--run`, `--fuzz`, `--sim`, `--list`, `--json`, `--seed`, `--runs`, `--max-bytes`, `--timeout`, `--shrink`, `--workers`, `--replay`, `--target`, `--sanitize`, `-v`); the rest, `--preemptions` and `--stale-reads` included, marked unstable in help. |
| D-TI-5 | Must the conformance suite exist, and must the bootstrap compiler pass it, before 1.0 (testing-infra question 7) | Yes; or after | TI-08 (L, the stream's longest item), TI-13, the last criterion of T5 | Yes: the road map's risk "one implementation" names it as the preparation for a second. A second implementation passing it is not a 1.0 condition. |
| D-TI-6 | Does `oak test` exit 0 when nothing ran (`BUILT`) (testing-infra question 8) | Yes (today); or no, unless allowed by a flag | TI-17; TI-02's CI job, which today would pass without a runtime | No. |
| D-TI-7 | The rest of the testing freeze (R1 to R4, R7, R10) | Per item | TI-07, TI-10, TI-12, TI-20 | Reserve `Bench` and `Example`; one name prefix (`test_`), host externs private; freeze replay of a stored tape, not the generator's distribution, and add a draw that reports its bound; corpus load ignores unknown fields and the engine string, `--replay` stays strict; signatures spelled `crash:signal:SIGTRAP`, not the host's text; unit-test failures write nothing; decide what `--cover` means before code coverage needs the word. |
| Q12 | Is linux/amd64 tier 1 (testing-infra question 5) | Yes; or fund the whole suite on linux/arm64 | TI-05 | The road map's. Either way the whole suite must run on a host the promise covers. |

Also touching this stream and decided elsewhere: Q4 (what `int` is: DG-17's
message), Q22 (may `oak prove` decide a program `oak build` refuses: the
`vet`, `build`, `prove` agreement of T2).

## 6. Risks and unknowns

- **Nothing holds what is done.** Every DONE of §7 rests on tests that run
  only when someone runs them: no `ci.yml` run on `specification` has
  completed since 2026-11-29. Last night three tests of this stream's
  surfaces were red on the tip after direct pushes (two signal tests, the
  stability inventory), found by the fix effort's local run, not by CI. A
  contract pinned by a golden test is not pinned while the test does not
  run. This is R1's, and it is the first dependency of this stream's
  finish line.
- **The fallback share is not falling by itself.** 427 sites at the review,
  450 now. The registry's rule that a new diagnostic has a code exempts the
  three packages that hold almost all of them. Without a ratchet (a count
  that may only fall, in the registry test), G8's 59% sentence will still
  be true at the freeze.
- **The text format is freezing by use.** With no JSON diagnostics, the
  regression corpus, the fix effort's sweeps, editors' problem matchers and
  users' scripts read `error[CODE]: path:line:col:`. Each month without
  DG-08 makes D-DG-1's "the layout is not promised" harder to hold. The
  path form is still three forms.
- **Three descriptions of one command line.** The help (generated from the
  command tree), the manual (`docs/cli/README.md`, by hand, checked for
  commands and variables) and the normative chapter (`115-tooling.md`, by
  hand, unchecked) already disagree on `oak prove`'s flags and on what
  `oak test --target` does. The promise names the chapter.
- **The surface to freeze is growing while it is undecided.** Since the
  review `oak test` gained `concurrent` declarations, two flags and eight
  library packages; `oak prove` gained `--json`, `--timeout`, budgets;
  `OAK_CC_ENV` and `OAKPROOFCACHE` joined the environment. Each is
  reasonable; none has a stability mark; D-TI-4 and D-CLI-3 get larger
  every week they wait.
- **`oak test` on WASI has never been observed to run** by a reviewer, a
  verifier, this inventory or CI. It is one of the three tier-1 targets and
  the conformance suite's third leg.
- **The conformance suite is one L item on four dependencies**, none
  started (JSON diagnostics, failure locations, trap and compile-fail
  forms, WASI). If it slips, T5 and G8 slip with it; the fallback is to
  declare `regressions/` plus the diagnostics corpus the 1.0 suite and say
  so, which D-TI-5 would have to allow.
- **The exhaustive explorer runs on the interpreter.** `concurrent` tests
  are judged by `modelcheck`, not by the compiled lanes, so their verdicts
  are subject to G10 like `oak prove`'s.
- **Two holes the criteria did not name.** A solver planted in the user's
  own proof cache runs (run at the tip), and `--native` without
  `--verified` believes an edited verdict. Both are stream B's (G14); they
  are here because the work item that would have covered them (CLI-02) is
  met by its letter.
- **Rows nobody inventoried tonight.** The fix ledger lists fifteen
  inventories; none is for T6 (documentation), T7 (the Go API boundary), T8
  (the C interface) or T9 (the language server and editors). This file
  reports the three items of its reports that those rows own (CLI-17, DG-09
  and, with S9, CLI-10) and nothing else of them.
- **Unknown: what the clause-less migration breaks** (D-TI-1). It is the 23
  files at the top level of `examples/testing`, 21 of them test files;
  whether those tests and `testing.yml`, which runs them, survive a
  `package` clause and an `oak.mod` there was not tried.

## 7. Done since the review

"Verifier" is the row of `reverify-2026-11-30-evening/verify-prover-tooling.md`
(`69d33c94`); "run" is this inventory's run at `98c4b0fb3`; "landed log" is
the road map's section 8.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| B1 / CLI-01 | A theorem whose body traps is not `decided` | #837, #845, #1043 | Verifier, cli-dx 1: FIXED in every solver mode. Run (the reviewer's `headcheck.sh`): `refuted shl8: the body traps at s=8, x=0`, exit 1. A witness that dies from a signal ends the command with `witness: signal: trace/BPT trap`, exit 2, not with a `refuted` row; no false verdict comes of it. |
| B7 / CLI-02 | One owner-checked cache root; an edited verdict does not change a `--verified` build | #849, then the direct push `98020e383` (2026-11-30 22:12, after the third re-run) | Run: after `"kind":0` is edited to `1` in both `.verdict` files, `oak build --verified` still exits 1 ("0 of 2 verdicts from the verdict cache": it verifies every body fresh), where the verifier at `69d33c94` saw `Built`. The road map's sentence under G13, "`--verified` accepts a cached verdict its owner rewrote", is no longer true. Two things the criterion does not name still hold at the tip (run), and are G14's (B7, B10): `oak build --native` without `--verified` believes the edited file ("1 proven … 1 of 1 verdicts from the verdict cache"), and a script planted as the cached solver with its digest written into `manifest.json` is executed (three times; `oak prove` then exits 2, "2 theorems without a verdict"). So the verifier's row cli-dx 2 is still "fixed in part" at the tip, for the solver. A cache directory owned by another user was never tried (§8). |
| B7 / CLI-03 | Builds are staged privately before they are cached | #850 | Verifier, cli-dx 3. Run: after `-o /dev/null` the next build is a 16,840-byte executable; `OAK_CC=/usr/bin/true` exits 1 with "the C compiler produced no output"; a cache hit under `umask 077` is mode 700. `TestBuildCacheIgnoresDevNullOutput` is in `build_cache_cli_test.go`. |
| T2 / CLI-04 | `build` of a package without `main` checks and does not link | `ccef6c3a`, `bd1ccdcf`, #1066 | Verifier, cli-dx 4. Run: `oak build` over a copy of `examples/modules/...` exits 0 with no linker output. `build_pattern_cli_test.go`. |
| T1 / CLI-06 | A signal to `oak` ends what it started; a program a signal ended is 128+n | #873, #911, #1058 | Verifier, cli-dx 6: ten scenarios, `run`, `build` and `test`. Run: `oak run` on a trapping program exits 133 with one line naming SIGTRAP. `115-tooling.md` §1 "Signals" states the contract; `child_signals_cli_test.go` holds it (two of its tests are red for their fixture, §3). |
| A14 / DG-01 | Syntax errors keep their position and code | #871 | Verifier, diagnostics 1. Run: none of the 108 rejected probes prints `parse failed:` (31 did); each syntax error is `error[OAK-P1xxx]: path:line:col:`. |
| A14 / DG-02 | An internal-error path | #874 | `internal_error_test.go` (`TestInternalErrorInEveryPhase` and five more) injects a panic in each phase; `oak help exit-codes` lists 70; `ice_valid_unit2.oak` builds (run). No verifier exercised the path with a real panic: none was at hand. |
| A3 / DG-03 | The source is type-checked before it is inlined | #909 | Verifier, diagnostics 3. `compiler/compilation.go:787` (`inlineCheckedCalls` checks the source first). Run: `c03` and `c08` give one error each, the same from `vet` and `build`; no probe output contains `__inl`. |
| A13 / DG-04 (first part) | A missing or ill-shaped `main`, an empty file and a duplicate top-level name are coded errors | #869, #835, #1084 | Verifier, diagnostics 4. Run: `OAK-C0201` (three shapes), `OAK-C0202`, `OAK-C0203`, `OAK-T1003`. The wrapper for a residual C failure is in §3. |
| T3 / DG-05 (the collisions and the test) | One meaning for each code; a registry with a uniqueness test | #1077 | Verifier, diagnostics 6. `diagnostic/registry_test.go`; counts in §3. |
| T9 / DG-09 | The language server publishes every diagnostic | `e548d423`; #871, #1101 | Verifier, diagnostics 5: moved to FIXED at `69d33c94`. Not run again here. |
| L2 / DG-11 | REPL directives are not file syntax | #871 | Run: `probes2/repl_in_file.oak` is three `OAK-P1003`; no probe output names the REPL. |
| A10 / DG-13 | An undeclared effect name is refused | #914, #1039 | Run: `probes2/effect_typo.oak` is `OAK-E0106 … did you mean Host.Write?`. |
| T5 / TI-01 | One C dialect for `oak build` and `oak test` | #868 | Verifier, testing-infra F1. Run: `TestSettleOdd` fails with `liveness: timeout`; a pure infinite loop is `liveness: timeout`. `toolchain/dialect.go` gives both paths `-std=c99`. The criterion's `-fno-finite-loops` is deliberately not passed (only some compilers know it, and a cache hit starts none); three tests compile a diverging loop with the drivers' flags and fail if a compiler deletes it. `testing.yml`'s libFuzzer line uses `-std=c99`. |
| B6 / TI-03 | Theorems in test files are discharged and listed | #862 | Verifier, testing-infra F3. Run: `oak prove .` refutes the false theorem, exit 1; `oak test` passes and prints the line that names `oak prove`; `oak test --list` lists the theorem. |
| CLI-15 (most of it) | `oak list` and `oak doc` from a subdirectory, on a package directory, and with a clear error for a file | `bd1ccdcf`, #1066 | Run. `doc_list_stdlib_test.go`, `doc_list_module_cli_test.go`. |
| CLI-12 (part) | `-o` naming a directory or a missing directory is Oak's one-line error | not attributed | Run: `oak build: adir is a directory`; `oak build: nodir/x: no such file or directory`. |
| CLI-11 (line handling) | The REPL survives a typo, a long line, non-ASCII input and an interrupt | #1076 | Verifier, cli-dx 7. Run through a pipe. `repl/` has 55 tests where it had none for the editor. |
| TI-12 (in another form) | Concurrent tests that explore every execution within their bounds; the `testing/*` packages | #992, #896 | `110-testing.md` "Concurrent tests", "The testing packages" (the chapter went from 743 to 1,446 lines); not run here. |
| T1 (the manual) | A CLI manual and a drift test | `c11b64023` (direct push) | `docs/cli/README.md`; `docs_cli_test.go`: two tests, described in §3. One of four documentation test files of 2026-11-30, with `docs_tour_test.go` (`f67b2e486`), `docs_proving_test.go` (`e5f0fc94b`) and `docs_spec_integrity_test.go` (`5358599ff`). |
| G5 (rows) | `STABILITY.md` rows for the command line, the testing library, the language server and the data model | `5358599ff`; #1180 for their evidence entries, after the snapshot | Read in the snapshot. The inventory test `TestSourceSurfaceInventoryHasStrongestEvidenceLane` was red on the tip from the first to the second. |

## 8. Not determined

- **Whether `oak test` runs its cases on WASI (TI-02).** Tried: the harness
  builds (verifier; `testrunner/wasi_build_test.go`). This machine has no
  `wasmtime`, which is what `oak test` looks for unless `OAK_EMULATOR`
  names a runner; the Node host of `tools/lanes` has no file system, and
  the harness writes its report to a preopened directory, so it could not
  stand in. No workflow runs the command. The first run in CI decides it.
- **A proof-cache directory owned by another user (CLI-02).** Needs a
  second account; the verifiers did not have one either. The refusal of
  group- and other-writable directories and files was run by them.
- **Whether `--verified` refuses when a variable that weakens verification
  is set (CP-09's last clause).** Read only: `OAK_VERIFY_ONLY` makes a
  skipped body `trusted`, which `--verified` refuses; `OAK_VERIFY_OFF`
  switches rules off by name and its effect on a `--verified` build was
  not run, because a native validation was out of bounds for this
  inventory.
- **#1145 at the tip.** It was not in `98c4b0fb3`; the fix ledger records
  it landed afterwards as `8b72edf9`. The compiler used here is the
  snapshot's, so the counts of §3 (no unplaced line in 153 error lines of
  the probes; the 18 and 14 node-less sites in the source) are before it.
- **The internal-error path with a real panic (DG-02).** The tests inject
  one through a hook that only the test binary has; no program that makes
  the tip's compiler panic was at hand.
- **The language server items (DG-09)** rest on the verifier's row at
  `69d33c94`; the server was not driven again at the tip.
- **CI's verdict on anything.** No completed run exists for `98c4b0fb3` or
  for any commit since 2026-11-29, so "passes in CI" could not be read for
  any item; what is known comes from the fix effort's local runs and from
  the runs of this inventory.

How this was run: the compiler `scratchpad/bin/oak-perf2` (`98c4b0fb3`),
one command at a time, niced and time-limited, with `OAKCACHE`, `OAKBIN`,
`OAKMODCACHE` and `TMPDIR` under `roadmap/tools-cli-work/`. The reviewers'
own scripts were run against it from copies in that directory:
`cli-dx/headcheck.sh` (27 reproductions), `diagnostics/run.sh` over
`probes/` (129 programs), `probes2/` (20, without the scaling probes) and
`uni/` (19), and `testing-infra/scripts/recheck.sh` (12). No Go test was
run and nothing was built from the repository. Outputs are in
`roadmap/tools-cli-work/out/` and `dg/out-*`; counts of emission sites,
registry rows, variables and tests were taken from the snapshot with the
commands recorded in `roadmap/tools-cli-work/notes.md` and
`count_sites.sh`. The CI figures are from `gh run list` between 00:40 and 01:20 on
2026-12-01.
