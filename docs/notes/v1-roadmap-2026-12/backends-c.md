# Backends, C lane (c-backend, optimizer, compiler-pipeline): what remains

Stream `backends-c` of the roadmap inventory. Tip: `specification` @ `98c4b0fb3`
(snapshot `S/perf2/snapshot`, compiler `S/bin/oak-perf2`). Sources: the road
map's section 4 A rows that cite the three reports, the 57 work items of
`c-backend` (CB-01 to CB-20), `optimizer` (W1 to W17) and `compiler-pipeline`
(CP-01 to CP-20), their 23 open questions, and the road map's Q numbers that
came out of fixes to them.

STATUS OF THIS FILE: all eight sections are written (2026-12-01). The
working notes, the probe programs and the scripts behind "my run" are in
`S/roadmap/backends-c-work/` (`notes.md`, `p/`, `corpus_run.py`,
`corpus_san.py`, `levels.py`, `failclosed.py` and their `*.out` files; the
caches and the binaries they built were removed).

## 1. Finish line

The stream owns the C lane's part of three gates. Each is quoted from the
road map's section 3 and then made checkable.

**G10, one semantics.** "The interpreter, the C lane at every optimization
level, the native lane and the WASI lane agree on values and output over the
corpus and over generated programs, checked on every commit. A verdict names
the source body it judged." Checkable form (from CB-11, optimizer W3 and the
last clause of CP-02):

1. *Lanes.* The interpreter (the reference `oak prove` evaluates; Q16),
   `oak build` at `--opt 0`, `1`, `2` and `3`, `--native`, `--link oak` and
   `--verified` where they accept the program, and `wasip1/wasm32`.
2. *What is compared.* Exit status, standard output and whether the program
   trapped; for generated programs the whole result value, not a status
   modulo 256.
3. *Inputs.* (a) The committed corpus: `regressions/cases`, `golden/`,
   `examples/`, the e2e programs. (b) The reviewers' probe sets, committed
   (today they are outside the repository). (c) Generated programs: every
   integer operator at every width with boundary operands (CP-02), and
   programs with effectful helpers, globals and inputs (W3), with a new seed
   on each run and a fixed budget.
4. *Every commit.* A required check that runs for each commit that reaches
   `specification`, on an arm64 host (on x86-64 `--native` lowers nothing),
   and fails on one disagreement.
5. *The body judged.* A native verdict is against the checked source before
   any Oak-level rewrite (W11), or each rewrite carries its own decided
   obligation (W15).

**G11, safe subset** (the C lane's part). "No known way for safe code to
reach undefined behavior. Emitted C is clean under AddressSanitizer and
UndefinedBehaviorSanitizer over the corpus and the committed probe sets. A
removed check is a discharged obligation." Checkable form: the emitted C of
inputs (a) and (b) above runs clean under both sanitizers at `-O0` and `-O2`
in CI (CB-11); every operand of a store, slice, index and match is emitted
once, held by a test over each position (CB-01); no critical or high finding
of the three reports reproduces. The third sentence is row A5 and belongs to
the memory stream.

**G12, fail-closed front end.** "No program the front end accepts fails in
the C compiler; no input makes the compiler panic, hang or drop source text
silently." Checkable form: over inputs (a), (b) and mutated programs, every
program `oak vet` accepts builds, and the C compiler prints nothing (the fix
effort's result differential calls the failures `refused-c`; the count must
be 0 and stay 0 in CI); a C-stage failure that does happen is one Oak-coded
line that names a file that still exists (CB-13); a compiler panic is
`OAK-I0001` and no input overflows the Go stack (CP-12); a signal stops a
build without output (CP-13).

**The surfaces these reports say are frozen by a tag**, and so must be
decided before v1.0: the names of C symbols and what is exported (Q23 and
the questions of section 5); the content of a generated header, `Bool`'s
representation in it included (CB-10, CB-16); the C dialect and the set of
compilers (CB-12); what `--opt` means and its default (W5, Q14); the
environment variables (CP-09, W9); the Go packages a tag promises (CP-06);
cache locations and their trust (CP-08, CP-14, Q34).

**After 1.0**, by the reports' own tables and the road map's section 1: a
binding that passes variable arguments beyond what Q26 decides, `errno`,
callbacks from C into Oak; system libraries, per-target objects and C
sources as link inputs (CB-17); located trap messages (CB-14); `oak test
--opt` and `--native` (W13); an interpreter entry point for a file; an
optimization report for the C lane; a tier-1 build that needs no C compiler;
MSVC and Windows; separate compilation; cache eviction; splitting package
`compiler` (CP-20); generator tests for `optir/` (W16). RV64, the
freestanding boards and amd64 beyond Q12 are outside the promise, so W6 (no
FP or SIMD on a freestanding target) gates no v1 claim.

## 2. Where it stands at `98c4b0fb3`

The defects are fixed and the gate is not built. Of the 30 critical and high
rows the verifiers hold for these three reports, 26 are fixed, 2 are fixed in
part (c-backend 13, which waits on Q26, and the verdict cache, optimizer F6),
1 reproduces (optimizer F11, a dispatch assumption a verdict does not name)
and 1 has not been measured since a fix for it landed (compiler-pipeline F8,
the cost of native validation on call chains). With the tip compiler, on the
C lane, the 43 corpus cases of the three reports pass, the 33 that can be
sanitized are clean at `-O0` and at `-O2`, and the 60 probe programs of the
optimizer and C backend reviewers give one result each at `--opt 0` to `3`
(56 run, 4 are refused by Oak at every level; my runs, section 7). The
pipeline reviewer's 52 hostile inputs, which no re-run had covered, print
no Go stack, but four of them kill the C compiler and two keep the compiler
busy past a minute (section 3). The
medium and low findings had not been run again before this inventory: of
them the front-end cost, the front-end cache, cancellation, path-independent
C and the stack probes are done, and the rest are the open rows of section
3. What keeps the fixed rows fixed is still mostly a script outside the
repository, run by hand: the tree has no job that compares two lanes on
their standard output, none that runs a second optimization level over more than
one program, none whose generated programs have effects, and eight kinds of
program are known that `oak vet` accepts and the C compiler refuses.

| | Listed | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rows of workstream A that cite the reports (A1, A2, A3, A4, A11, A12, A13, A15, A18; this stream's part of each) | 9 | 4 | 3 | 0 | 2 | 0 | 0 |
| Work items (CB-01 to CB-20, W1 to W17, CP-01 to CP-20) | 57 | 19 | 17 | 15 | 5 | 0 | 1 |
| Open questions of the three reports | 23 | 8 | 0 | 0 | 15 | 0 | 0 |
| In neither (N1 to N4) | 4 | 0 | 1 | 3 | 0 | 0 | 0 |
| Total | 93 | 31 | 21 | 18 | 22 | 0 | 1 |

By report, the work items: c-backend 7 done, 7 partly, 4 open, 2 decision;
optimizer 5 done, 3 partly, 7 open, 2 decision; compiler-pipeline 7 done, 7
partly, 4 open, 1 decision, 1 not determined. Section 3 has 42 rows: the
38 work items that are not done take 35 (CB-11 and W3 are rows A18-a and
A18-b; W7 shares a row with CP-08, W9 with CP-09, W13 with CP-15), rows A2
and A13 stand for what is left of those two rows of the road map, N1 to N4
have one each, and row F1 / F7 carries what is left of a done item (CP-05's
benchmark in CI and the report's low finding on one long expression).

The road map's section 4 cites 30 of the 57 work items: 18 in workstream A,
and 12 in ten rows of other workstreams (B1, B7, F1, F4, F5, F8, L4, T1, T7,
R2), whose streams will list them too. The other 27 are cited by no row: 4
of them are done (W10, CP-13, CP-17, CP-18) and 23 are in section 3 (CB-13
to CB-20, W9, W11 to W17, CP-11, CP-12, CP-14 to CP-16, CP-19, CP-20). The
text of a row covers some of these without citing them: W11 in A15, CB-13 in
A13, CP-12 in A14, W9 in T1, W13 and CP-15 in T5. The rest have no row.

The 15 questions that wait on the owner come to 4 of the road map's numbers
(Q4, Q14, Q15, Q16) and 8 decisions that have no number yet (section 5 lists
ten: `Bool`'s width comes from row F8 and the mechanism behind G14's rule
for `--verified` from the gate, not from a question still open). Ten more of
the road map's numbers came out of this stream's fixes (Q21, Q22, Q23, Q25,
Q26, Q27, Q29, Q34, Q35, Q36). All are in section 5 and none is counted
twice above.

- **G10** does not hold. Seven pieces exist (the table in section 3). The
  interpreter is compared with the C lane on exit codes over `golden/` and
  `examples/` and on the result of 24 generated programs with fixed seeds
  and no effects; no piece compares standard output between lanes;
  optimization levels are compared on one program; the corpus's native lanes run in no job; and no
  job runs for every commit. A native verdict is against the body after the
  source inliner (W11).
- **G11**, the C lane's part: no critical or high finding of these reports
  that reaches undefined behavior reproduces, and the corpus's sanitizer
  lane (`-O0`, 120 cases) has an empty ledger. The standing run lacks `-O2`,
  the probe sets and a trigger on the emitter.
- **G12** does not hold: eight known kinds of program pass `oak vet` and
  fail in the C compiler (three wait on Q4; one is in flight as #1170 and
  one family as #1137 and `sam/elements-and-arguments`; two, a store target
  and an operand of `c.own`, have nobody on them; one is a missing limit on
  nesting, found by this inventory's run of the reviewer's hostile inputs), a C failure reaches the user as
  the C compiler's text, two of the reviewer's hostile inputs (60 KB and
  150 KB) keep `oak vet` or `oak build` busy for more than a minute, and
  nothing in the tree checks the gate's sentence.

## 3. Remaining work

One row per item that is not done, in the order of the road map's section 4.
The ID is the road map's row where its Sources column cites the item (then
the report's ID follows it); otherwise the report's, with the nearest row
named in the Item column.
N1 to N4 are in neither and are explained under the table. "My run" is as in
section 7. Rows whose remaining part belongs to another stream say so in
the last column, so that the merge can drop the duplicate.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A2 | Nested binding patterns on the C lane (the rest of the row; CB-04 is done) | APR-1 to 3, CB-04; Q21 | DECISION | `.Some(.Some(n))` is refused by `vet` and `build` (`OAK-C0301`, `compiler/match_lowering.go`; test `TestNestedBindingPatternIsRefusedBeforeAnyBackend`) and evaluated by `oak prove` and the REPL. Lower it in the C emitter's match lowering, or take it out of the pattern algebra | M | Q21, Q22 | The nested-pattern programs of `adt-patterns-records` build and give the interpreter's value on every lane | No. Also the language-types stream's |
| A4 / CB-05 | The `i32` default of an inferred declaration (rest of A4) | CB-05; Q4 | PARTLY | Every shape the report and the re-runs named is declared with the checker's type (#835, #867, #936, #1081, #1112). Left: `varType = "i32"` at `codegen/codegen.go:6421`, taken for a context-free integer literal (an `int` that is not an `i32` until Q4) and for any shape `inferLocalType` does not recognize, where it is a fail-open default | S | Q4 | No type default in the emitter: an unrecognized shape is an Oak diagnostic or `OAK-I0001`; `x := 5` has on every lane the type Q4 gives it | No |
| A11 / W8 | Tail cycles the backend does not lower | optimizer W8, F5; Q25 | DECISION | Self recursion and cycles of functions with the same parameter types are loops at every level (#1074, #1009, #934; my run: `st1`, `tc1`, `tc2` agree at four levels). A cycle whose functions differ in the number or types of their parameters, or that goes through a method, is recorded (`OAK-D0102`), printed by the build, and overflows the stack at `--opt 0` (verifier: `own/tc3.oak` 139 at `--opt 0`, 0 at `--opt 1`; the prover's own `tree.oak:1674` is such a cycle) | M | Q25 | `tc3.oak` exits 0 at `--opt 0`, or a build refuses the cycle outside an opt-in; no `OAK-D0102` from the standard library or `prove/solver` | No |
| A13 | Programs `oak vet` accepts and the C compiler refuses (the known leaks of G12) | A13, CP-04, CB-07; the result differential's baseline | PARTLY | Eight kinds are known. (1) to (3) `int(5)`, `uint(5)`, `uptr(7)`: "call to undeclared function 'oak_id_int'" (my run; Q4). (4) A store through a conditional of two block-local spans: `OAK_UNSUPPORTED_STORE_TARGET` (`probes/verify-language/bo/p32.oak`, my run; the span of a block-local array leaving its block is also a borrow question for the memory stream). (5) `c.own[u8](c_malloc(...), n)`, a call as the pointer operand of the form `92-ffi.md` specifies: "use of undeclared identifier 'c'" (`eff/unsafe/u05*.oak`, my run). (6) An array of 2^32 elements (`verify-redteam/ar/r11_bigarray.oak`). (7) `x: Opt[[4]u8] = .Some(a)`: "use of undeclared identifier 'OAK_UNRESOLVED_VARIANT'" (my run); and from the road map's G12 cell, not run here: a list literal of function values, a function literal or `forall` in a generic body, markers on a generic function (Q31). (8) One expression of 2,000 `+` terms, and a chain of nested conditionals of 84 KB: `oak vet` accepts and the C compiler itself dies, "clang: error: unable to execute command: Illegal instruction: 4"; 1,000 terms build (`probes/compiler-pipeline/ice/chain_2000.oak`, `a25_deep_cond.oak`, my run; row CP-12). The differential's last baseline (`69d33c94`): 584 built, 605 refused by Oak, 4 refused by C | S each | Q4, Q31; CP-12 for (8) | `refused-c` is 0 over the differential's 1,193 programs and over the reviewers' hostile inputs (`probes/compiler-pipeline/ice`), and row N1 keeps it there | (6) #1170; (7) #1137 and `sam/elements-and-arguments` |
| CB-13 | C-stage failure policy | c-backend F16; G12 | PARTLY | Done: the emitted C of a valid program compiles without a line of output (#1084; `c_compiler_output_cli_test.go`; the corpus fails a case whose build prints). Left: a C compile that fails prints clang's text with a path under `$TMPDIR/oak-build-N/program.c`, which is removed before the user can open it, then `oak build: C compilation for darwin/arm64 failed`, with no Oak code (my run). 47 distinct `OAK_UNSUPPORTED_*`, `OAK_UNRESOLVED_*` and `OAK_INVALID_*` markers in `codegen/` are undeclared identifiers by design; only the record-layout one has a check before emission (`OAK-R0305`) | M | — | A failing C stage is one `OAK-` line that names a kept C file and says it is a compiler defect; a test lists the emitter's markers and holds each to a diagnostic before emission or to `OAK-I0001` | No |
| W11 | The native verifier's reference is the checked source before Oak-level rewrites (A15; the last sentence of G10) | optimizer W11 | OPEN | `asm.Verify(fn, d.written(), verifiedBody(fn, d.written()))` (`compiler/native_search.go:249`): `written` is the tree after the source inliner, and a law-backed stage replaces the reference body. The inliner is held by a source check (#909) and typed seams (#1118), which judge types and borrows, not values | L | — | With W1's fix reverted in a test build, `--native` reports a mismatch for reproduction A instead of `proven` | No. Shared with backends-native |
| W14 | A verdict names a dispatch assumption (A15) | optimizer W14, F11 | OPEN | Verifier at `69d33c94`: "proven equal to its Oak body ... (callees taken at their Oak bodies: wrong)" while the binary exits 3. `--verified` refuses the program. `oak test` compares a realization with its body only for integer and Bool results without span parameters (`codegen/dispatch.go:220`) | S | — | The verdict for a caller of a dispatched function names the realization as an assumption and `--verified` lists it | No |
| W15 | Decided obligations for law-backed rewrites (A15, C) | optimizer W15, F12 | OPEN | Nine rewrites cite Lean theorems by name and the Go matcher is unchecked. `Oak.Reduction.vector4_eq` is cited (`nativegen/opt.go:329`, `nativegen/vector_reduction.go:10`) and is not in `spec/lean/Oak/Reduction.lean` | L | W11; the replace-Lean stream | Each rewrite site carries a decider verdict for the original against the rewritten body; no citation names a theorem that does not exist | No |
| W12 | Which forms prove is pinned (A15) | optimizer W12, F9 | OPEN | No committed table of verdict and selected form per function (`compiler/`, `opt/`, `nativegen/` searched). The native validation session lists "a census of the standard library's verdicts, tracked over time" with nobody on it. Issue #541 is open, untouched since 2026-09-16 | S | — | A committed table; CI fails when a function falls from `proven`; issue #541 closed | No |
| N3 | What `proven` means over a callee that is not proven (A15) | evening run, Noticed 1; the native session's input | OPEN | Since `211de423e` a caller is "proven ... (callees taken at their Oak bodies: classify)" where the callee is left to C or trusted; the callee is taken as an unknown function of its arguments, and the message says otherwise. `--verified` still refuses. Under `--native` the rule of W4 selects on such a verdict. `3d8e68b80` narrowed which calls are abstracted | S | — | The verdict says what was assumed of the callee; a test holds that a caller's optimized body is selected only when that assumption is one the validator checks | The native session passed it to its two-way trap-domain work; nobody is on it |
| A18-a | The lane differential of G10, in CI, for every commit | optimizer W3, CB-11, CP-02; G10 | PARTLY | See "What exists of G10" below. Left: one harness with the interpreter and `--opt 0`, `2`, `3` as lanes beside the eight of `tools/lanes`; standard output and traps compared, not the exit status alone; `regressions/cases` and the probe sets as its corpus; generated programs with effects in every operand position, helpers that write globals, every operator and width, and a new seed per run; programs whose result depends on input; a required check on an arm64 host that runs for each commit | M | Q16 (the reference lane), Q22 (programs only some lanes accept), R1 (CI that reaches a verdict on each commit), N1 | W3's and CB-11's. Each of the four defects of 2026-11-30 (#1102, #1112, #1118, #1116), put back in a test build, fails the job | No |
| A18-b | Emitted C under both sanitizers at `-O0` and `-O2` | CB-11; G11 | PARTLY | Exists: the corpus's `sanitize` lane (120 cases, `-O0`) in `ci.yml` on x86-64 and in `sanitizers.yml` on both arm64 hosts, nightly and on pushes that touch the sanitizer machinery; `TestE2EStdlib` under ASan, UBSan and the elision audit, nightly. Left: `-O2` as a second level (my run: the 33 cases of this stream are clean there); the probe sets; the e2e programs beyond `TestE2EStdlib`; a trigger on `codegen/`, `lowering/` and `compiler/`, since an emitter change now waits for the nightly run | S | N1 | A sanitizer report at either level on any corpus or probe program fails a job that runs for the commit that caused it | No |
| N1 | The probe sets and the result differential in the tree; `refused-c` held at 0 | A18 ("the review's probe sets committed as regression suites"); G12 | PARTLY | In the tree: 185 reduced cases, ledger empty. Outside it: the 1,193 single-file programs of the differential's list (the verifiers' copies of the probe sets, the corpus and a few smaller sets) and `fixes/scripts/rundiff.py`, `rundiff_cmp.py`, run by hand before each merge of the fix effort. Left: the programs committed (or a pinned archive), with the reviewers' own directories, which the list does not hold today (the hostile inputs of `compiler-pipeline/ice` among them); the tool under `tools/`, a committed baseline (built, refused by Oak, exit status, output digest), and a job that fails on a changed result of a built program and on any `refused-c` | M | — | The job fails when #1084's regression (#1116) is put back; the baseline has no `refused-c` row | No |
| N2 | The corpus's `native` lanes run in no CI job | `regressions/regressions_test.go:173`; G10 | OPEN | 16 cases state a `native` line. `ci.yml` and `stdlib.yml` run the corpus on x86-64, where the lane is skipped by design; `sanitizers.yml` runs only `/sanitize`; `tools/hosttests` selects from `.`, `./asm`, `./compiler`, `./testrunner` (`tools/hosttests/main.go:93`) and `arm64-hosts.yml` passes no `--packages`, although the test's comment expects `./regressions` among them | S | — | A native-lane failure of a corpus case fails `arm64-hosts.yml` | No |
| B7 / W7, CP-08 | The verdict cache (B7; G14) | optimizer W7, F6; CP-08, F12 | PARTLY | Done: `$OAKCACHE/proof/verdict`, owner and mode checked, key over the compiler's content (#849), over the callees' digests (`211de423e`: an edit to a callee was noticed). The witness and the solver's build use private `MkdirTemp` directories. Left (verifier at `69d33c94`): `--verified` reads the cache; an entry its owner rewrites is believed and changes the selected body; `--verify-fresh` does not replace it, so the next build believes it again; entries are never trimmed (`115-tooling.md` section 3.2 says so) | S | compiler-pipeline question 6; G14's certificates (B10) | W7's test: a planted `proven` entry is ignored by `--verified` | No. The prover stream's row |
| F1 / F7 | The front end's cost held in CI; one long expression | CP-05's last clause; compiler-pipeline F7 (low part) | OPEN | No job measures checking or emission against a budget (`generalization.yml` runs the checker's tests on pull requests). One expression of 2,000, 4,000, 8,000 and 16,000 terms takes 0.12, 0.37, 1.28 and 4.75 CPU-s to emit and 0.16 and 0.50 to check at 4,000 and 8,000 (my run): three to four times for each doubling. Emission is also quadratic in nesting depth and the layout check worse than that (row CP-12) | S | F7 | CP-05's: a recorded benchmark; time per term within 20% between 2,000 and 16,000 terms | The second performance measurement (`S/perf2/report.md`, not written yet). The performance stream's row |
| N4 | The front-end cache in the specification | `81674d9c`, `0ce65789`; evening run, Noticed 7 | OPEN | `115-tooling.md` section 3.1 describes the executable cache only. Not written: that a hit skips parsing, checking, emission and the C compiler; what a manifest binds (each file read by SHA-256, the directories scanned, absent files, cached modules, tracked variables: `buildcache/frontend.go`); which commands never take it; that `build/frontend/self.memo` holds the compiler's own digest and is believed when its path and stat fields match | S | Q34 | The section states the key, the commands and the trust; a test holds the list of tracked variables to the variables the front end reads | No |
| CP-14 | Cache key and lifecycle (F2) | CP-14, F11, F13; Q34 | PARTLY | Done: the C compiler's environment is in the key (#1100; `TestBuildCacheKeyHoldsCompilerEnvironment`), `oak clean --cache` removes the build and proof caches, the specification states that entries are not authenticated. Left: the compiler behind macOS's `/usr/bin/cc` launcher is not in the key (Q34); entries are never trimmed; a header named by `OAK_CFLAGS=-include` is not hashed (my run: edited to `#error`, the build is "(cached)") | S | Q34 | CP-14's: the launcher's target is keyed; entries unused for N days are trimmed | No |
| F4 / W5 | What `--opt` means, and the default (F4) | optimizer W5, F10, R1; Q14 | DECISION | `--opt` is the C compiler's level, default 1 (`oak build --help`, `OAKOPT`); no level turns off Oak's own rewriting (inlining, check elision and byte pack run at `--opt 0`); `oak test` is fixed at `-O1` | M | Q14 | W5's: `115-tooling.md` defines each level for both lanes, one level has no Oak-level rewriting, the default is in `STABILITY.md` | No |
| CB-20 | Linux hardening and size (F3, F4) | c-backend F17 | PARTLY | Done: `-fstack-clash-protection` for Linux targets, with the guard-size parameter for GNU on arm64 (#1150, `toolchain/stackprobe.go`); section garbage collection (`cbuild.go:224`; `build_dead_strip_test.go`; my run on darwin: a hello world is 50,232 bytes and keeps two `oak` symbols, `_oak_host_write` and its literal, though its C still defines 128 functions). Left: the default level (Q14); the guard-page program was not run on Linux by anyone (`stackprobe.go`: "nothing was run for a Linux target") | S | Q14; a Linux arm64 host or emulator | A 1 GiB local array on linux faults at the guard page, in CI | No |
| F5 / CP-10 | Compositional call summaries in the native verifier (F5) | CP-10, F8 | NOT DETERMINED | `211de423e` landed them with `compiler/native_chain_scaling_test.go` (a branching chain of 100 in under 15 s, every body proven). Nobody has measured since: the evening run withdrew its cost rows, the native session states "not measured: before and after the compositional summaries", and no native validation was run for this inventory. At `712782a3` a chain of 60 cost 150 CPU-s and 1.6 GB | L (S if the test's numbers hold at 500) | — | CP-10's: the 500-function chain builds with `--native` in under 60 s and under 1 GB | The second performance measurement; the native session |
| F8 / CB-10 | `Bool` as a fixed-width typedef (F8) | c-backend F18 | OPEN | `typedef enum oak_Bool { ... } Bool;` in the emitted C and in the generated header (my run), four bytes by the C compiler's choice, with no assertion of its size | S | The choice in F8 ("one byte or unspecified") | `sizeof(Bool)` is asserted in the emitted C and equal with `-fshort-enums` on and off | No |
| L4 / CB-07 | The machine-sized types (L4) | c-backend F10; Q4 | DECISION | Annotated `int`, `uint`, `uptr`, `byte`, `rune` build (`f0d3dbc5`); the conversions are leaks (1) to (3) of row A13; an unannotated literal is an `int` that is not an `i32`; the width tables disagree (32 bits in `typechecker/mono.go` and `target/target.go`, 64 in `repl/lean.go`: verifier) | S after the decision | Q4 | Each of the five names builds and runs in every position (annotation, conversion, parameter, literal) or the checker rejects it | No |
| T1 / CP-07 | The legacy single-file mode (T1) | CP-07, F17 | OPEN | `oak legacy.oak` prints "Compiled legacy.oak -> legacy.c" and writes beside the source; a function named `a__b` passes `vet` and `build` given as a file; bare `oak` starts the REPL (my run) | S | — (T1 already says "removed") | CP-07's | No. The tools-cli stream's row |
| T1 / CP-09, W9 | The environment-variable surface (T1) | CP-09, F18; optimizer W9, F7 | OPEN | `oak help environment` lists 16 names. Non-test code reads about 30 more, among them `OAK_VERIFY_BUDGET`, `OAK_VERIFY_OFF`, `OAK_VERIFY_ONLY`, `OAK_VERIFY_CACHE`, `OAK_OPT_SKIP`, `OAK_OPT_BEAM`, `OAK_NATIVE_ONLY`, `OAK_NATIVE_UNROLL_SMALL`, `OAK_NATIVE_LOOP_RESULT_HOMES`, `OAK_NATIVE_REALIZE`, `OAK_SOLVER_NATIVE`, `OAK_SAT_SOLVER`, `OAK_JAVA`, `OAK_TLA2TOOLS_JAR`, `OAK_MEASURED_<NAME>` and the trace switches. An unknown name in `OAK_OPT_SKIP` is ignored (`compiler/native_search.go:333`). Only `OAK_VERIFY_BUDGET` is in the verdict key | S | compiler-pipeline question 8 | CP-09's and W9's | No. The tools-cli stream's row |
| W13 / CP-15 | `oak test` builds what `oak build` builds (T5) | optimizer W13; CP-15, F14 | PARTLY | Done: one dialect for both (#868, `toolchain/dialect.go`; `TestBuildAndTestShareTheCDialect`). Left: `oak test` has no `--opt` and no `--native` (my run of its help); it compiles `EmitC()` output with inline asm at `-O1 -g` where a build links the assembler's companion object (`testrunner/native.go:273`, `:351`) | S | W5 | CP-15's: the default test build has the build's flags and asm mode; a test runs one package both ways | No |
| T7 / CP-06 | The Go API boundary (T7) | CP-06 | DECISION | 19 packages under `internal/`; about 40 public, `compiler`, `codegen`, `typechecker` and `asm` among them; `COMPILER_API.md` presents `compiler` as the public path | S | compiler-pipeline question 1 | Every package is under `internal/` or listed in `STABILITY.md` as uncovered | No |
| CP-20 | Split package `compiler` | CP-20, F19 | OPEN | 81 production files and 841 test files in one package | M | CP-06 | CP-20's | No. After 1.0 |
| CB-15 | A binding that passes variable arguments (T8) | c-backend F13; Q26 | DECISION | Done: an extern is declared under Oak's identifier and bound by an assembler label; a variadic C function is bound with its fixed parameters or refused (`OAK-F0117`, #1082; my run: the three `c-backend/13-*` cases). Left: no binding passes a variable argument, so `open` with `O_CREAT` cannot be given its mode (verifier: the two-parameter binding creates the file with mode `--w-r-----`); a variadic function outside the table (`shm_open` on Darwin) is still mis-called; GCC and Clang only | M | Q26 | CB-15's: a variadic binding form creates the file of the `open` reproduction with mode 0644 | No |
| CB-16 | Linkable libraries and the header as a product (T8) | c-backend F14 | PARTLY | Done: two Oak libraries link into one C program and both headers include in one unit (#1064; `TestE2ETwoLibrariesLinkIntoOneCProgram`); guards carry a digest (my run: `OAK_MAIN_8C654F21_H`). Left: no `extern "C"`; the header defines `u8`, `i32`, `Bool`, `string`, `byte`, `rune` and `Comparison` unprefixed in the consumer's namespace; inclusion from C++ was never tried. Noticed: `oak build --header lib.h lib.oak` writes the header and then exits 1 with `OAK-C0201` | M | CB-10; c-backend question 4 | CB-16's: both headers include in one unit in C and in C++ | No |
| CB-17 | System libraries, per-target objects and C sources as link inputs | c-backend F20 | OPEN | `83-modules.md` section 4.6: `link <file.a or .o>` and `framework <Name>` only | M | — | A module linking `z` builds for the host and one cross target | No. After 1.0 |
| R2 / CB-12 | Supported compilers: the statement and the matrix (R2) | c-backend F17, section 3.0 | PARTLY | Done: one dialect, documented (`90-backend.md` section 2b) and tested. Left: `STABILITY.md` has one row for the dialect and names no compiler or version; CI has no compiler matrix (`cc` is GCC on the Linux runners, Apple clang on macOS, zig 0.15.2 for cross builds); `oak env` prints the compiler's path and not its version | M | c-backend question 2; R2 | CB-12's | No. The release stream's row |
| CP-11 | Reproducible builds on tier-1 targets (R4) | CP-11, F10 | PARTLY | Done: emitted C is identical across directories and holds no absolute path (my run). Left, my runs with `OAKCACHE=off`: on darwin `-o a2` and `-o b2` differ, since the ad-hoc signature's identifier is the output name, and with the cache on `-o b` is served the binary signed `a`; three builds for `linux/arm64` through zig 0.16 give three digests, 892,800 bytes each, "with debug_info, not stripped" | S | compiler-pipeline question 5 | CP-11's: two directories and two output names give identical bytes on the three tier-1 targets | No |
| B1 / CP-02 | A constant shift count at the width | CP-02, F2 (the medium part) | PARTLY | Done: a trapping theorem is `refuted` (#837, #845, #1043). Left: `u32(1) << u32(32)` passes `oak vet` and traps at run time (my run), where `y << 32` is `OAK-T1503`; the value-level differential of the acceptance is `tools/scalar_differential`, which no workflow runs (row A18-a) | S | — | `u32(1) << u32(32)` is `OAK-T1503` | No |
| CP-12 | Internal-error boundary and limits | CP-12, F16 | PARTLY | Done: a panic is one `OAK-I0001` line, exit 70 (#874; `internal/ice`, `internal/cliapp/internal_error.go`), and the language server has its own boundary (`lsp/server/internal_error.go`). The report's program, 400,000 nested unary minus, now passes `oak vet` (my run). No Go stack was printed in any run made of the reviewer's 52 hostile inputs (`probes/compiler-pipeline/ice`: `oak vet` and `oak build` of 44, `oak vet` of four more; my run). Left: no nesting limit in the parser or the specification, and the lack of one shows three ways (my runs). (a) Leak (8) of row A13: the emitted C nests `oak_add_u32(` as deep as the expression, and clang dies at 2,000 terms. (b) `oak vet` on an array type nested 1,600, 3,200 and 6,400 deep takes 1.6, 9.5 and 53 CPU-s and ends in `OAK-R0306`; nested 12,800 deep it was stopped at 75 s, and the reviewer's 60 KB file (`d4_array_type.oak`) at 60 s. (c) C emission of a unary operator nested 20,000 and 60,000 deep takes 3.3 and 28 CPU-s, and the 150,000-deep file was stopped at 146 CPU-s; `oak vet` takes 0.4 s at 60,000 | S | — | Nesting beyond a documented limit is a diagnostic, and the limit is one the emitted C stays under for every supported C compiler; the 52 inputs each end in under ten seconds; `FuzzParse` holds it | No. Row A14 ("bounded work on hostile input") is the front-end stream's |
| CP-16 | Cheap gates before native lowering; one tree for `vet` and `build` | CP-16, F8, F15; optimizer F13 | PARTLY | Done: when the inliner proposes an expansion the unchanged source is type-checked and borrow-checked first (`compiler/inline_validation.go:35`), and `vet` and `build` report one error once (#909, re-run at `2285984a`). Left: with nothing to inline, native lowering and its verification (`compiler/compilation.go:914`) still precede the borrow check (`:941`) and always precede the discipline and effect gates (`:956`); no test compares the diagnostics of `vet` and `build` over the examples and the standard library (the fix effort's sweeps do it by hand). One difference found here: `g: i32 = i32(1) / i32(0)` at file scope passes `oak vet` with nothing said, and `oak build` refuses it with `OAK-T0501` and no position (`probes/compiler-pipeline/ice/a32_global_div_zero.oak`, my run) | S | — | CP-16's | No. #1145, which gives every diagnostic a place, landed after the snapshot |
| CB-14 | Located trap messages | c-backend F15 | OPEN | An out-of-range index and a division by zero exit 133 with nothing on standard error (my run) | M | L9 (what a trap looks like) | CB-14's: `oak: index out of range at file:line` in hosted builds, with a flag that removes the strings | No. Can follow 1.0 |
| CB-18 | A regression test for issue #174; #171 closed or narrowed | c-backend F21 | OPEN | No test names #174 (`grep` over the tree). Both issues are open on GitHub and were last touched on 2026-09-11 (`gh issue view`, 2026-12-01) | S | — | CB-18's | No |
| CB-19 | Documentation truth for the C lane | c-backend F22, F23 | PARTLY | Done: `C_BACKEND_SPEC.md` carries "Historical design note (superseded)" (`c11b64023`). Left: `STATUS.md:101` still marks the arithmetic row refined and still says file-scope initializers keep the plain C operator, which #851 changed; no row says that the C lane is tested and not validated (c-backend question 1) | S | c-backend question 1 | CB-19's | No |
| CP-19 | Repository hygiene and the architecture documents | CP-19, F19, F20 | OPEN | `k`, `main`, `repro`, `repro2`, `repro3` and `variants` are still tracked executables at the root; `lowering.NormalizeSliceBounds` is still a stub with empty branches; `docs/SEMANTIC_ARCHITECTURE.md:41` and `docs/COMPILER_API.md:165` are unchanged since the review; pull requests #792 and #793 are open and untouched since 2026-10-20 | S | — | CP-19's | No. R6 names "tracked build outputs removed" |
| W16 | Generator-based tests for `optir/` | optimizer W16 | OPEN | 31 test files, none generated or fuzzed | M | — | W16's | No. After 1.0 |
| W17 | Fast-math refused in emitted C | optimizer W17, F14 | OPEN | `OAK_CFLAGS=-ffast-math oak build --opt 2` builds, with clang's warning passed through (my run); the emitted C has no `#error` under `__FAST_MATH__` | S | — | W17's | No |

Rows of the road map's workstream A that cite these reports and whose rest
is another stream's: A12 (CP-01 is done; instantiation at array and view
types and arrays of function values are in flight in
`sam/elements-and-arguments`, generic bodies in #1137); A15 apart from the
four rows above (the native stream's); A18 apart from the four rows above
(MS-W11, MS-W12, BO-7, BO-8, BO-10, APR-5, N-03, SH-08, TS-16, AR-14).

**What exists of G10 at the tip**, piece by piece:

| Piece | Lanes | Compares | Programs | Runs |
| --- | --- | --- | --- | --- |
| `regressions/` (`TestCorpus`) | `oak vet`; the default C build; clang `-O0` with ASan and UBSan; `--native`; `oak prove` | Each lane against the result its header states, not lane against lane | 185 cases: 120 state `build` and `sanitize`, 16 `native`, 35 `prove`; ledger empty | The `packages-rest` shard of `ci.yml` and of `stdlib.yml`, on x86-64 (the native lane is skipped there); `sanitizers.yml` for `/sanitize` on both arm64 hosts. The 16 native lanes: nowhere (N2). The release script (`.github/scripts/qualify-release.sh`) does not run it |
| `tools/lanes` | C, `--native`, `--link oak`, `--verified`, the two Linux builds, `core/wasm32`, `wasip1/wasm32` | Exit status against the C lane | `golden/` 29, `examples/` 14, syntax fixtures with `main` 63 | `arm64-hosts.yml` on pushes to `specification` and nightly, not on pull requests; `wasm.yml` for C and WASI on pushes and pull requests |
| `compiler/differential_corpus_test.go` and five narrower `differential_*_test.go` | Interpreter, C at the tests' level | Exit code | `golden/` and `examples/` programs with `main: (): i32` | `ci.yml` compiler shards |
| `compiler/fuzz_differential_test.go` | Interpreter, C, Core Wasm | The 32-bit result | 24 generated programs with fixed seeds (`OAK_FUZZ_PROGRAMS`, which no workflow sets): locals, arrays, records; no helper with an effect, no global | `ci.yml` compiler shards |
| `tools/scalar_differential` | Interpreter, C, native, against an oracle | Values | Generated operator batches | No workflow |
| `opt_level_cli_test.go` | C at `--opt 0`, `2`, `3` | Exit status 42 | One program | `ci.yml` root shards |
| `fixes/scripts/rundiff.py` (outside the tree) | The default C build of two compilers | Build status, exit status, output digest | 1,193 | By hand, before each merge of the fix effort |

So no piece compares two lanes on standard output, none runs a second
optimization level over more than one program, none generates programs with
effects, and `ci.yml` keeps one running and one pending push
per branch, so a commit between two pushes gets no run. That is the gap rows
A18-a, A18-b, N1 and N2 close.

**What this inventory ran for G12.** `oak vet` and `oak build` with the tip
compiler over 135 programs of the pipeline reviewer that no re-run had
covered: the 52 hostile inputs (`probes/compiler-pipeline/ice`) and 83
others (`mangle/`, `mono/`, `recheck/`, `p1/`, `p2/`, `prove/`, `fuzz/`).
Of the 83, 64 are accepted and build, 16 are rejected by both commands, and
3 are accepted by `vet` and refused by `build` for want of a `main` it can
start, which is the rule of #869; the C compiler refused none and printed
nothing. The 52 gave leak (8) of row A13, the three limits of row CP-12 and
the difference of row CP-16; the rest end in an Oak diagnostic or build.
In the 60 probe programs of the other two reviewers (section 7) the C
compiler refused none either. The differential's list of 1,193 holds the
verifiers' copies (`verify-language` 469, `verify-backends` 165,
`verify-redteam` 88), the corpus and a few smaller sets; it does not hold
the reviewers' own directories, and none of the 52 hostile inputs is in it.
N1 should take them in.

**Why N1 to N4 are here.** N1: G12 is a sentence about every accepted
program and the tree has no check of it; the one that exists is a script
outside the repository. N2: the corpus's README and its test both say the
native lane runs on the arm64 hosts, and no workflow runs it. N3: W4's rule
("only proven selects") now rests on a verdict whose meaning changed on
2026-11-30. N4: a cache that delivers a program without running the
compiler is part of what G10 and Q34 are about, and it is described
nowhere.

## 4. Order

Releases are the road map's section 5. The stream's three gates belong to
v0.2 ("sound by default"), so most of the order is about v0.2.

**Step 0. Days, all S, in parallel, no decision needed (v0.2).** They make
what already exists count.

- N2: `./regressions` among the packages of `tools/hosttests`, so that the
  16 native lanes run on the arm64 hosts.
- A18-b: a second sanitized build at `-O2` in the corpus's lane, and
  `codegen/`, `lowering/` and `compiler/` in the paths of `sanitizers.yml`.
- A13, leaks (1) to (5) and (8): refuse `int(5)`, `uint(5)` and `uptr(7)` in
  the checker until Q4 is decided (one change); refuse or lower the store
  target of (4) and the `c.own` form of (5) before emission; a limit on the
  depth of one expression, which is CP-12, for (8). Leaks (6) and (7) are in
  flight (#1170, #1137, `sam/elements-and-arguments`).
- CP-02 (the constant shift count), W17, CB-18, CB-19, CP-19, N4.

**Step 1. The gate (v0.2). This is the critical path.**

1. N1 (M): the probe sets and the result differential in the tree, with a
   baseline. It needs nothing else and is what the fix effort already runs
   by hand; it makes G12's sentence checkable and gives A18-a its corpus.
2. A18-a (M), in two halves that can run beside N1: (a) `tools/lanes` gains
   the interpreter (in process, as `interpretChecked` of
   `compiler/differential_sweep_test.go` does it) and `--opt 0`, `2`, `3` as
   lanes, and compares output and traps; (b) the generator of
   `compiler/fuzz_differential_test.go` gains helpers that write globals, a
   call in every operand position, every operator and width, and a seed
   that changes with each run. It waits on Q16 and Q22 only for the rule of
   which lane is wrong when two disagree and what to do with a program only
   the interpreter runs; the job can fail on a disagreement before either
   is decided.
3. The job is required and runs for each commit on an arm64 host. This
   waits on R1 (CI that reaches a verdict on every commit), which is the
   release stream's. Until then the job runs on the newest push and nightly,
   as `tools/lanes` does today.
4. The mutation check: the four defects of 2026-11-30 put back, one at a
   time, each fails the job. Then the State cell of G10 can change.

Beside step 1, also v0.2: CB-13 (M; with N1 it closes G12), A2 (M, after
Q21), W8 (M, after Q25), CB-05 (S, after Q4), and W11 (L). W11 is the one
long item under G10's wording ("a verdict names the source body it judged")
and it is shared with the native stream; if Q15 keeps `--native` a preview,
W11 still gates `--verified`. Nothing else in v0.2 depends on it, so it
should start first.

**Step 2. With the proof core (v0.3: G14, G18, F1 to F7).** W7 / CP-08
(with the prover stream's certificates), CP-10 (first a measurement, which
is in flight; the work only if the 500-function chain misses its bound), W5
(after Q14), the F1 / F7 row, CP-14 (after Q34), CB-20's Linux run, CP-16.

**Step 3. With the replacements (v0.4).** W15, after W11, with the stream
that retires the Lean laws.

**Step 4. The cut (v0.5: G19, G5 to G9, T, R).** What a tag freezes:
CB-10 (before any header is promised), CB-16, CB-15 (after Q26), CB-07
(L4, after Q4), CB-12 (R2), CP-06 (T7), CP-07 and CP-09 / W9 (T1), W13 /
CP-15 (T5), CP-11, CP-12, W12, W14, N3.

**After 1.0.** CB-14, CB-17, CP-20, W16.

**What runs in parallel.** Step 0's items are independent of each other.
In step 1, N1, the two halves of A18-a, CB-13 and W11 touch different files
(`tools/`, `compiler/*_test.go`, `cbuild.go` and `codegen/`,
`compiler/native_*.go` and `asm/`). A2 and CB-13 both edit the C emitter and
should not run at once. Steps 2 to 4 are small rows that wait on their
decisions more than on each other.

**Totals by size**, 42 rows: 26 S, 13 M, 2 L, and CP-10, which is L if the
landed change does not hold at 500 functions and nothing otherwise. Before
v1.0: 26 S, 9 M, 2 L. For the stream's gates at v0.2: 10 S, 5 M (N1,
A18-a, CB-13, A2, W8) and 1 L (W11).

**v0.1.0** needs nothing built from this stream. Its release notes, which
the road map says list known failures, should carry from here: the eight
kinds of program of row A13; the tail cycle of Q25 at `--opt 0`; a cached verdict
its owner rewrote being accepted by `--verified`; executables that differ
with the output name on darwin and from build to build for `linux/arm64`;
`oak test` building at `-O1` whatever `--opt` a build uses.

## 5. Decisions needed

In the order of how much each blocks in this stream. Recommendations with a
Q number are the road map's unless marked as mine.

**The road map's numbers.**

| # | Question | Options | Blocks here | Recommendation |
| --- | --- | --- | --- | --- |
| Q4 | The machine-sized integers and the type of a context-free literal (c-backend question 3) | Reserve `int`, `uint`, `ptr`, `uptr` and reject or default the literal to `i32`; or keep them and give each a width per target | CB-07, CB-05, leaks (1) to (3) of row A13 and so G12 at v0.2, L4 | The road map's. Mine: refuse the three conversions now, so that G12 does not wait on the decision |
| Q14 | The default optimization level (c-backend question 6, optimizer question 3); with it W5: is `--opt` the C compiler's level only, or Oak's level for both lanes with a level 0 that does no Oak-level rewriting | Keep `-O1` and today's meaning; 2 for `build` and `install`, 1 for `run` and `test`; redefine `--opt` and reserve level 0 | W5, CB-20, W13 / CP-15, F4, which levels are lanes of A18-a, what the published benchmarks may cite | The road map's levels, and the optimizer report's level 0 without Oak-level rewriting |
| Q16 | Is the interpreter the normative reference (optimizer question 6, compiler-pipeline question 3) | The interpreter; one named typed semantics (B4) from which it is derived; compiled code for exhaustive theorems | The rule for which lane is wrong in A18-a; CP-02's differential; Q22 | The road map's. Mine: take the interpreter as the gate's reference now and add the scalar oracle of `tools/scalar_differential` as a lane, because on `^` the interpreter and the C lane were wrong together |
| Q22 | May `oak prove` decide a theorem about a program `oak build` refuses | Keep the rule and say so with the verdict; refuse in every command | What A18-a does with a program only the interpreter runs; Q21 | The road map's |
| Q21 | Nested binding patterns: lower them or leave the pattern algebra smaller | Lower in the C emitter; refuse in every lane | A2 | Lower them |
| Q25 | Tail cycles the backend does not lower | Lower them; an error outside an opt-in; keep the warning | W8 / A11; a program that runs at `--opt 1` and overflows the stack at `--opt 0` is a lane difference under G10 | The road map's: lower them or make the record an error |
| Q26 | Passing a variable argument to a C function | A binding form with a marker; C shims from a manifest line; the compiler's table | CB-15 | The binding form |
| Q34 | The build cache and the compiler behind it | Keep `OAK_CC_ENV`; resolve the macOS launcher's target and key on it; leave `PATH` and the locale out | CP-14, N4 | The road map's |
| Q23 | Are the names of builtins reserved | Reserve; keep #1064's rule that a package's declaration wins | What CB-08 left open; L1 | Reserve |
| Q15 | Is `--native` in the promise (optimizer question 1) | `--verified` only; both | Whether W14, N3 and W12 gate v1.0 | The road map's. W11 gates `--verified` either way |
| Q29 | The largest type, and that an array length is a `u32` | The target's limit with one bound per target; 4294967295 bytes everywhere | Leak (6) of row A13 (#1170 in flight takes a position) | The road map's |
| Q35, Q36 | A list literal without an expected type; conversions the checker and section 11.1 read differently; the inliner's guard | As the road map lists them | The G10 corpus: both are places where the interpreter ran what the C lane refused | The road map's; keep the inliner's guard an internal error |
| Q27 | The REPL as a filter | Stop at the first error on a pipe; read on | Nothing here; left from CP-17's fix | The road map's (the tools-cli stream's) |

**Decisions the reports ask for that have no number.**

1. **What C symbols and header content are promised** (c-backend question
   4, compiler-pipeline question 2, and what #938 left of c-backend
   question 5). Today a root package's `pub`
   functions are external (`90-backend.md` section 9a), a `pub` function with
   a reserved name is exported as `oak_0_<name>` (#938, "the owner confirms
   or refuses that"), and a header defines `u8`, `Bool` and `string`
   unprefixed. Options: only `export("...")` symbols are stable and the rest
   is internal or unstable; or root `pub` stays an implicit export under a
   documented scheme. Blocks CB-16, CB-10, the header's freeze, the
   `STABILITY.md` row of L10. Recommendation: `export("...")` only.
2. **`Bool`'s representation** (F8: "one byte or unspecified"). Blocks
   CB-10 and every header. Recommendation: a one-byte typedef, asserted in
   the emitted C.
3. **The supported C compilers** (c-backend question 2): the named set and
   versions, and whether one is pinned or bundled. Blocks CB-12, R2 and the
   compiler axis of the sanitizer gate. Recommendation: the report's (name
   and test a set; `zig cc` at a pinned version for cross builds and WASI;
   bundle nothing). CI pins zig 0.15.2 today and nothing else.
4. **The Go API** (compiler-pipeline question 1; T7): everything under
   `internal/`, or a statement that no Go package is covered. Blocks CP-06,
   CP-20. Recommendation: `internal/` before a v1 tag.
5. **Is reproducibility promised** (compiler-pipeline question 5). Blocks
   CP-11 and what R4's attestations can say. Recommendation: yes for `--link
   oak`, and for the C lane given one C compiler; then the darwin signing
   identifier and the debug information of cross builds are defects.
6. **May `--verified` rest on a cached verdict** (compiler-pipeline question
   6). G14 says a cache is never the only basis of a `--verified` build, and
   row B7 names the two ways ("verifies fresh or accepts only re-checkable
   certificates"); what is open is which, and when. Blocks W7 / CP-08.
   Recommendation: `--verified` verifies afresh until verdicts are
   certificates (B10).
7. **Is the order of traps observable** (optimizer question 4; F8, L9).
   Blocks what A18-a compares for a program that traps, and W11's reference.
   Recommendation: one abort, order among traps unspecified, a trap against
   an effect ordered. No chapter says anything today.
8. **The environment switches of a release binary** (compiler-pipeline
   question 8; optimizer R8). Blocks CP-09 / W9. Recommendation: a closed
   documented list, diagnostics behind one variable, `--verified` refusing
   under a switch that weakens verification.
9. **The twelve-line inlining rule in the specification** (optimizer
   question 7; `90-backend.md:1419`; the constant is defined in
   `compiler/inline.go:67` and again in `codegen/codegen.go:2833`). Blocks
   nothing; it freezes a line count as part of the cost model.
   Recommendation: a non-normative note without the count.
10. **Pull requests #792 and #793** (compiler-pipeline question 9), open and
    untouched since 2026-10-20: merge, regenerate or close. Blocks CP-19.

Questions of the reports that the road map itself already answers, counted
as done in section 2: the C lane is outside the verification claim and
inside the differential one (section 1 of the road map names the host C
compiler in the trusted boundary; c-backend question 1); the legacy
single-file mode is removed (row T1; compiler-pipeline question 7, with the
work still open as CP-07); a cache is never the only basis of a `--verified`
build (gate G14; compiler-pipeline question 6, of which item 6 above is
what is left); a trap refutes a theorem (`125-verification.md` section 3
and #1043, which is Q2's recommendation; compiler-pipeline question 4).

## 6. Risks and unknowns

- **A fix can regress unseen until step 1 is done.** 44 commits landed
  between the evening re-run and the snapshot, and 15 more by 00:14 on
  2026-12-01. The four defects of 2026-11-30 (#1102, #1112, #1118, #1116)
  were found by hand or by the script outside the tree. `ci.yml` keeps one
  running and one pending push per branch, so most commits get no run of
  their own.
- **The emitter still derives types from syntax.** `inferLocalType`, the
  `i32` default and 47 fail-closed markers are the design behind c-backend
  7, 10 and 12. Every shape the review and the re-runs named is fixed; a new
  shape lands in the same place. N1 and A18-a are the guard and CB-13 the
  backstop. Leak (4) of row A13 is such a marker reached by an ordinary
  program.
- **Limits are the part of G12 nobody had run.** The reviewer's 52 hostile
  inputs were not in any re-run. On the tip no run of them printed a Go
  stack, but four of them kill clang and two were still running after a
  minute (row CP-12). Whether these came with the fixes or were there at the review is
  not known (section 8).
- **A gate over today's corpus can be green and blind.** The optimizer
  report counted 69 of 92 corpus programs that exit 42 and take no input.
  The interpreter and the C lane were wrong together on `^` for narrow
  integers, and only the native lane disagreed: a differential needs an
  oracle that is none of the lanes for scalars, and programs whose result
  depends on input.
- **The evidence for "done" is one host and one C compiler.** Every run
  behind section 7 is darwin/arm64 with Apple clang. GCC is exercised only
  by CI's Linux runners; the 43 programs of c-backend 11 were built for
  linux/arm64 and not run; no cross output was executed locally; the stack
  probes were read from assembly, not run.
- **The front-end cache is two days old and decides which program is
  delivered.** A stale hit is a wrong program with "(cached)" beside it. It
  has 14 tests and the verifier's 35 edits were all noticed; it is not in
  the specification (N4), its manifest and `self.memo` are plain JSON in the
  owner's cache, and it is not taken for `--verified` or `--native`.
- **What `proven` means changed on 2026-11-30** (N3). A caller is proven
  over a callee taken as an unknown function, the message still says "taken
  at their Oak bodies", and W4's selection rule reads that verdict.
  `--verified` refuses such a program, so the profile holds. The native
  session has nobody on it.
- **The cost of the gate itself.** A per-commit job with a native lane pays
  native validation: the native session reports one CI shard five hours
  inside canonicalization, and a verdict cache that is cold for every `go
  test` because its key is the executable's digest. A18-a has to say which
  lanes run per commit (the C levels, the interpreter, WASI) and which
  nightly, or it will be cancelled like the runs before it.
- **The owner's queue.** This stream alone waits on 14 of the road map's
  numbers and ten decisions without one. Q4 and Q14 each hold three rows,
  and the question of what C symbols a header promises holds the header's
  freeze.
- **Unknown: GCC, Linux, C++.** No real GCC was at hand for the review, the
  re-runs or this inventory; whether a 1 GiB frame faults at the guard page
  on Linux, whether two generated headers include from C++, and what a
  compiler other than clang does with the emitted C's GNU extensions are
  not known from a run.
- **Unknown: the cost rows.** Nobody has measured native validation of call
  chains or of long loop bodies since `211de423e`; on 2026-11-30 the second
  re-run found long loop bodies costing 1.4 to 1.9 times what they cost a
  day earlier, not bisected.

## 7. Done since the review

"Verifier" is the table `reverify-2026-11-30/verify-backends.md` (all rows,
at `712782a3`) and `reverify-2026-11-30-evening/verify-backends.md` (the
native and cache rows, at `69d33c94`). "My run" is with `oak-perf2`
(`98c4b0fb3`), C lane only, on 2026-12-01: the 43 corpus cases of the three
reports (`regressions/cases/{c-backend,compiler-pipeline,optimizer}`) pass
their `frontend` and `build` lanes; the 33 of them that state a `sanitize`
line run clean under `oak build --sanitize` at `--opt 0` and at `--opt 2`
with the stated exit status; the optimizer reviewer's 27 probes give one
result each at `--opt 0`, `1`, `2` and `3` (26 agree, 1 is a library that
Oak refuses at every level), and the values are the interpreter's values of
the report (reproduction A 1, B 12, C and D 1, the byte pack 7, self tail
recursion 64 at `--opt 0`); the C backend reviewer's 33 probe programs
(`p*/p.oak` and `final/`) give one exit status and one output each at the
four levels (30 agree, 3 are refused by Oak at every level with the
diagnostics the fixes introduced, `OAK-R0304` twice and `OAK-F0117`). No
program differed between levels. Since the evening run 44 commits landed;
three touch C-lane files (#1150, #1153, #1146).

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| A1 | Every operand emitted once on the C lane (the row as a whole: CB-01, CB-06, MS-W1) | #835, #836, #845, #872 | Rows below; landed-log rows A1 and A2 |
| CB-01 | A store's index and a slice's bounds evaluated once | #835, #836, #872 | Verifier c-backend 1 and 2 FIXED at both commits. My run: `c-backend/01-*`, `02-*` pass, clean at `-O0` and `-O2`. Tests: `compiler/e2e_operands_once_test.go`, `compiler/nested_value_match_test.go`, `TestScalarCastEvaluatesDescriptorOnce` (`view_as` and `span_as` go through one helper, `codegen/slices.go:119`). The acceptance's test that counts a call in every index, bound, scrutinee and store position is not in the tree; the generated programs of row A18-a in section 3 take its place |
| CB-02 | `string` literals as numeric initializers | #857 | Verifier c-backend 3 FIXED. My run: the four `c-backend/03-*` cases (trigraph, `\x07a`, `\x00abc`, `é1`) pass and are clean at both levels. The array has its explicit size (`codegen/codegen.go:762`), so the length assertion of the acceptance has nothing left to check |
| CB-03 | Constant-context arithmetic folded in Oak's widths; `^` truncated; the interpreter too | #841, #851 | Verifier c-backend 4 and 5 FIXED, C and native lanes, the interpreter prints 255. My run: `c-backend/04-*`, `05-*`. Tests: `compiler/e2e_constant_arithmetic_test.go`, `compiler/e2e_mixed_width_test.go`, `prove_mixed_width_test.go` |
| CB-04 | One match lowering: scrutinee once, catch-all binders, ADT matches as operands | #833, #845 | Verifier c-backend 6 and 12 (a), (b) FIXED. My run: `c-backend/06-*`, `12-adt-match-as-operand`, `12-match-binder-arm`. Nested binding patterns are not this item: they are refused (`OAK-C0301`) and are row A2, Q21 |
| CB-06 | A global read beside a call that writes it is sequenced | #836 | Verifier c-backend 8 FIXED at `--opt 0` to `3` and `--native`: both orders (`g + tick()` and `tick() + g`) are emitted through temporaries. Test: `compiler/e2e_store_order_test.go` (`TestE2EIndexedStoreOrder`, the case "global operand before a call"), which `ci.yml` runs on Linux, where `cc` is GCC: the half the report could not confirm. The reversed order has no test of its own that was found |
| CB-08 | User names cannot meet the names of the generated C; what is not exported is internal | #938, #1064 | Verifier c-backend 11 and 14 FIXED: 43 of 44 programs build and exit 42, the 44th is the new rule of Q23; `nm -g` lists the exports only. My run: the six `c-backend/11-*` cases. Tests: `codegen/reserved_names_e2e_test.go`, `compiler/e2e_c_identifiers_test.go`, `compiler/builtin_names_test.go`, `compiler/e2e_c_linkage_test.go`. Done by another design than the item's: the mappings are injective, libc headers are still included in the user unit (`<stdio.h>` at line 75 of my emitted C) and helpers keep the `oak_` prefix. The programs were built for linux/arm64 and not run there. Open decisions: Q23, and the two in section 5 on exports |
| CB-09 | A view or span over a field a packed record leaves unaligned | #1047 | Verifier c-backend 9 FIXED (`OAK-R0304`). My run: the three `c-backend/09-*` cases |
| A3 | The source inliner: by effect, after checking (the row as far as optimizer W1 goes) | #835, #908, #909, #1118 | Row W1 below. The unchanged source is type-checked and borrow-checked before the first expansion, and the expanded tree's typed boundaries are held to the checker's types (`compiler/inline_validation.go:35`, `compiler/compilation.go:788`) |
| W1 | The source inliner is effect-correct | #835, #908, #909, #1118 | Verifier optimizer F1 FIXED at both commits (A 1, B 12, C, D, the array and the comment variant 1, at every level and `--native`). My run: `eo1` to `eo9` and `eo7fmt` agree at four levels. Tests: `compiler/e2e_inline_evaluation_order_test.go`, `e2e_inline_helpers_test.go`, `inline_source_validation_test.go`, `e2e_inline_seam_types_test.go` |
| W2 | Byte pack keeps `u32` wrap | `9853b7ff` | Verifier optimizer F2 FIXED. My run: `optimizer/f02-*` and `bp1.oak`, 7 at four levels, clean under the sanitizers. Test: `compiler/e2e_byte_pack_wrap_test.go` |
| A4 | Literals and constants (the row: CB-02, CB-03, CB-05 as far as Q4 allows, W2) | #857, #841, #851, #835, #1081, #1112, `9853b7ff` | Rows above; what is left of CB-05 is in section 3 |
| W4 | Only `proven` selects an optimized native body | `16e86ca7` | Verifier optimizer F3 FIXED at both commits ("only proven selects an optimized body"; no verdict on 0 inputs). Tests: `opt/opt_test.go` `TestSearchRequireProvenRefusesUnprovedTransform`, `compiler/native_search_verdict_test.go`. See the risk in section 6 on what `proven` means since `211de423e` |
| W6 | No FP or SIMD on a freestanding arm64 target | `16e86ca7` | Verifier optimizer F4 FIXED (31 instructions, none on a vector register). Test: `compiler/e2e_native_soundness_test.go` `TestNativeFreestandingArm64EmitsNoNeon` |
| W10 | A function that never returns builds under `--native` | `4acf5757`, `16e86ca7` | Verifier optimizer F8 and native-arm64 F1 FIXED. Test: `compiler/e2e_native_diverging_test.go` |
| CP-01 | Injective instance identity and names; a generic function at an instance of a generic type | #835, #845, #919, #882, #1046 | Verifier compiler-pipeline F1 and F3 FIXED (98, 161, 0, 0; `keep[Result[u8, u32]](o)` 7). My run: `compiler-pipeline/f01-*`, `f03-*`. Tests: `compiler/generic_identity_test.go`, `compiler/generic_instance_argument_test.go`. Not in the tree: the property test over random templates. The native lane still leaves the two colliding-instance programs to C, with the right values |
| CP-03 | Reserved names and C identifier escaping | #938 | Verifier compiler-pipeline F4 FIXED (`add[u8]`, `store`, locals `register`, `int`, `errno`). Tests as CB-08 |
| CP-04 | Front-end checks for duplicate declarations, record size and the shape of `main` | #835, `0fb7e7e3`, #869, #1054, #1084, #1104 | Verifier compiler-pipeline F5 FIXED: six of six are Oak diagnostics. My run: the seven `compiler-pipeline/f05-*` cases. The acceptance's CI job ("no program in the negative corpus reaches the C compiler") is row N1 in section 3 |
| CP-05 | Linear generalization in the type checker | #858, #923; `5377e93af` for emission | Verifier compiler-pipeline F7. My run: `oak vet` on 2,000 / 5,000 / 10,000 / 20,000 functions takes 0.24 / 0.57 / 1.16 / 2.30 CPU-s (0.115 to 0.12 ms a function), 10,000 in 1.13 s where the criterion is 3 s. Tests: `typechecker/generalization_linear_test.go`, `codegen/sequence_scaling_test.go`, `compiler/emit_scaling_perf_test.go`. No time budget in CI (row F7 of the road map). One expression of 2,000 to 16,000 terms is still superlinear (0.12, 0.37, 1.28, 4.75 CPU-s to emit): the report's low part, row F1 |
| CP-13 | A signal stops a build | #873, #911, #1058 | My run: `SIGINT` and `SIGTERM` to `oak build --emit-c` of 20,000 functions, one second in: exit 130 and 143, 0.26 s after the signal at a load average of 22, no output file. Tests: `child_signals_cli_test.go`, `test_signals_cli_test.go`. Not run: a signal during native verification |
| CP-17 | The REPL calls generics, prints `u64`, traps on wide shifts | #1076; #837, #845 | Verifier compiler-pipeline F6 FIXED |
| CP-18 | The front end is skipped when nothing changed | `81674d9c`, `0ce65789` | Verifier compiler-pipeline F7 FIXED at `69d33c94`: 0.12 billion instructions for 14.6, and every edit tried was noticed. My run: the 25,003-line program builds in 4.86 s, and again in 0.05 s and 30 MB (criterion 0.5 s). Tests: `frontend_cache_test.go` (nine), `buildcache/frontend_test.go` (five). Not cached: `oak vet`, `--emit-c`, `--native`, `--verified`, `--verify-fresh`. What the cache is and may be trusted for is not in the specification: row N4 in section 3 |

Findings without a work item that are closed at the tip: c-backend 24
(`view_as` length product: the helper traps past `UINT32_MAX / K`,
`codegen/slices.go:137`), c-backend 25 (file names in C strings: one quoting
function, `codegen/codegen.go:774`), c-backend 19 (the contraction pragma is
clang-only by decision, and `90-backend.md` section 2b says `--emit-c` output
has its meaning only under the dialect's flags), compiler-pipeline F10 (b)
(emitted C is byte-identical in two directories and holds no absolute path:
my run, file and directory routes).

Questions of the reports that a change answered: c-backend 5 (user names
stay as written where they are free and take an injective escape otherwise,
#938; the spelling of an escaped export is in decision 1 of section 5);
c-backend 7 (a fixed-arity binding of a variadic C function is refused,
#1082); optimizer 2 (evidence
short of proof selects nothing, `16e86ca7`); optimizer 5 (the inliner runs
after the source is checked, #909); compiler-pipeline 4 (a trap refutes in
every solver mode, #1043, as Q2 recommends). Three more (c-backend 1,
compiler-pipeline 6 and 7) are answered by the road map itself (section 5,
last paragraph): eight of the 23 in all.

## 8. Not determined

| What | What was tried | What would settle it |
| --- | --- | --- |
| CP-10: the cost of native validation on a call chain at the tip | Read `211de423e` and `compiler/native_chain_scaling_test.go` (chains of 20 to 100 branching functions, 100 in under 15 s, every body proven; arithmetic chains of 60 and 100; a diamond of depth 25). No run: native validation was excluded from this inventory, the evening re-run withdrew its cost rows at 20:50 for want of memory, and the native session's note says "not measured: before and after the compositional summaries" | The reviewer's chain generator at 20, 40, 60, 100 and 500 functions with `--native --verify-fresh`, in CPU seconds and peak memory. The second performance measurement is in flight |
| The native and `--verified` lanes of this stream's rows at `98c4b0fb3` | Last run at `69d33c94` (the evening table), 44 commits earlier; of those #1146, `3d8e68b80` and `9cd871104` touch native validation or the candidate search. The five corpus cases of this stream that state a `native` line and the three that state `prove` lines were not run here | The corpus with `OAK_REGRESSIONS_OAK` set to a compiler of the tip, on an arm64 host (which is N2) |
| CP-12: whether any input still overflows the Go stack | 400,000 nested unary minus, 200,000 nested blocks and 5,000 nested parentheses pass `oak vet` (0.5 s and 480 MB for the blocks). Deeper inputs were not run: the machine had 13 of 14 GB of swap in use. No limit was found in `parser/` or in `docs/spec/`. Two of the reviewer's inputs were stopped at their time limit and so have no result: `d4_array_type.oak` under `oak vet` (60 s) and `d2_150000.oak` under `oak build` (146 CPU-s); the builds of `d2_unary.oak` and `d3_blocks.oak` were not started | Inputs of 10^6 and 10^7 levels of each nesting form (unary, parentheses, blocks, calls, types) on a quiet machine, each to its end |
| CP-13 during native verification | Run for checking and C emission only (section 7) | A signal sent during a `--native` build of a long program |
| CB-20: a large frame on Linux faults at the guard page | Read `toolchain/stackprobe.go`, whose own comment says nothing was run for a Linux target | The acceptance's 1 GiB local array on a linux/arm64 host or under user-mode QEMU, which `ci.yml` has |
| CB-06, CB-08, CB-12 under GCC and on Linux | No GCC here (`gcc --version` prints Apple clang 21.0.0), as for the review and the re-runs. The tests run under GCC on CI's Linux runners; whether those runs are green on the tip was not looked up | The last finished `ci.yml` run on `specification` |
| Whether the pieces of G10 that are in CI reach a verdict on the tip (`packages-rest`, the `lanes` job, `sanitizers.yml` nightly) | Not looked up: it is R1's question, and the road map's own statement is that most runs are cancelled | The run history of the three workflows on `specification` |
| Whether the three limits of row CP-12 are regressions | The review's report gives no result for `chain_2000.oak`, `a25_deep_cond.oak` or `d4_array_type.oak`, only emission times for long expressions. No compiler older than `69d33c94` is at hand (`S/bin`) | The same inputs with a compiler built from `6152059b` |
| The other 142 corpus cases at the tip | Outside this stream; the fix effort's gate ran the corpus in strict mode for each merge up to #1145 | The corpus on the tip |
