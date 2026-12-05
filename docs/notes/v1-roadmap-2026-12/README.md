# The inventory of 2026-12-01

On 2026-11-30 the owner asked for a full road map of everything that has to
be done to finish Oak. These files are the evidence under the answer, which
is [the road map](../v1-roadmap-2026-11.md): one inventory per part of a
workstream, of the state of every item at `specification` @ `98c4b0fb3`.

Each inventory took the rows of its workstream in the road map's §4, every
work item of its review reports whatever its priority (the reports are in
[v1-review-2026-11/](../v1-review-2026-11/README.md)), and their open
questions. For each it says: done, done in part, open, waiting on a
decision, or obsolete, with the evidence beside it: a change, a test in the
tree, a row of a re-run, or a run of the reviewer's own program with a
compiler built from that commit. Then it orders what is left.

| Workstream | Gates | File | Entries |
| --- | --- | --- | ---: |
| A. Types, patterns, syntax, arithmetic | G10, G12 | [language-types.md](language-types.md) | 85 |
| A. Borrows, effects, memory safety, concurrency | G11 | [language-memory.md](language-memory.md) | 89 |
| A. C backend, optimizer, pipeline | G10, G11, G12 | [backends-c.md](backends-c.md) | 93 |
| A, R. Native lanes, Wasm, cross targets | G10, G11, G6 | [backends-native.md](backends-native.md) | 69 |
| B. The prover | G13, G14, G18 | [prover.md](prover.md) | 66 |
| C. Replacing Lean | G15, G14 | [replace-lean.md](replace-lean.md) | 96 |
| D. Model checking | G16 | [model-checking.md](model-checking.md) | 38 |
| E. Instruction models | G17 | [instruction-models.md](instruction-models.md) | 37 |
| F. Performance | G9, G18 | [performance.md](performance.md), with the measurement in [performance-measurement.md](performance-measurement.md) | 27 |
| L. The freeze, and the decision register | G19, G5 | [freeze.md](freeze.md) | 40 |
| S. Core and text library | G7 | [stdlib-core.md](stdlib-core.md) | 71 |
| S. Crypto, hosted runtime, networking | G7, G6 | [stdlib-hosted.md](stdlib-hosted.md) | 59 |
| A, S, T. The reviewers' programs, the examples, the requests note | | [dogfood.md](dogfood.md) | 65 |
| T. Command line, diagnostics, testing | G8, G5 | [tools-cli.md](tools-cli.md) | 73 |
| T. Modules, editors, documentation | G8, G5 | [tools-modules.md](tools-modules.md) | 76 |
| R. CI, releases, governance | G1 to G4 | [release.md](release.md) | 58 |

Every file has the same eight sections: the finish line, where the stream
stands, the remaining work as a table, the order, the decisions it needs,
risks, what was done since the review, and what could not be determined.

## How to read them

- **They are a snapshot.** The tip moved by about thirty commits while they
  were written. Changes that landed after `98c4b0fb3` are "in flight" in
  these files; the road map's first section and its landed log say which
  have landed since (#1145, #1137, #1170, #1180, #1185, #1187 among them).
- **Paths that begin `S/` or `R/` are outside the repository.** `S` is the
  working directory of the inventory and `R` the review's directory of
  reports, probe programs and re-run tables. Neither is committed; the road
  map's row A18 is to commit the probe sets.
- **"My run" means a run by the inventory's author** with a compiler built
  from `98c4b0fb3`, on darwin/arm64, usually on the default C build. The
  machine was heavily loaded, so nothing in these files is a wall-clock
  time: the performance files count instructions retired and peak memory.
- **Other sessions are named by what they do**: the prover session, the
  native-validation session, the library session, and the fix effort that
  merges fixes through a gate run by hand. Each of the first three sent its
  own list of what is open, and the inventories cite those lists as
  witnesses beside what the tree shows.
- **Sizes** are the road map's: S up to two days, M up to two weeks, L up
  to two months, XL more.

## What they did not do

- Nothing was run under AddressSanitizer or UndefinedBehaviorSanitizer, and
  no Go test suite was run: the states come from reading and from single
  programs.
- Nothing ran on Linux or under a WASI runtime as part of the method. One
  inventory ran four linux/arm64 programs in a container and some WASI
  modules under a WASI runtime, and says so.
- The cost of native validation was measured for call chains and for one
  small program that calls the library, not for the library itself.
- The adversarial security review of the toolchain was stopped during the
  review and is not part of any inventory.

## Since the inventory

The files are not edited after the fact. What is known to have changed
or to be wrong in them, as of 2026-12-01:

- **`backends-native.md`, rows NV-1 and NV-2.** The native-validation
  session read rows NV-1 to NV-8 and found them correct, with two
  updates. The two-way trap obligation (NV-1) is implemented on a branch
  of its own and not landed: it turns four `compiler` tests red, because
  the converse is undecided for equal bodies. With it, three rotation
  functions of the library that are realized as one rotate instruction
  are a `mismatch`: the Oak source traps at a count of zero and at a count
  of the width or more, and the instruction does not. For NV-2, the
  callee is recorded in the verdict and `--verified` refuses it; what is
  open is only the label of the caller. Reported by that session; not
  re-run.
- **`prover.md`, line 18 and rows PE-15 and X1.** The default mode no
  longer races on the clock (#1190), and the prover written in Oak
  refuses 3 of 267 files of theorems whole, not 78 (#1201). The prover
  session's order from here is in the road map's §4 B.
- **`tools-modules.md`.** Found after the file was written: two megabytes
  of `[` end `oak vet` and the language server with a stack overflow in
  the parser, which has no nesting limit (item SF-11 of
  `language-types.md`; in work); and the tour names a flag that does not
  exist, `oak mod api -o` (in work).
- **`language-memory.md`, row A7, and `dogfood.md`, row N1.** Both closed
  on 2026-12-01 (#1200, #1206).
- **`performance.md`, rows PERF-19 and PERF-20.** Both closed on
  2026-12-01 (#1203, #1204).
- **The road map's row A19** named two things in the first version of
  this inventory's summary: the defects found after the review (D1 to
  D18), which is what these files mean by it, and the reviewers' nine
  programs as a suite, which is row A21 now.

Later on 2026-12-01:

- **`backends-native.md`, row NV-1** landed (#1215): `proven` needs the
  machine code to trap exactly where the Oak body traps. What is open
  under it is in the road map's landed log. Row N-03 (a generated
  differential of the validator's model of a body against the
  interpreter) has new evidence: a wrong program was `proven` for mixed
  float widths because the model and the lowering shared one rule.
- **`prover.md`**: B9 exists as a test in every solver mode (#1216,
  #1222) and not yet as a release gate (#1217, open); the parity rows
  moved (#1209, #1218, #1224). Rows B10 and G14: a design for
  certificates of diagram verdicts is proposed in
  [diagram-certificates-2026-12.md](../diagram-certificates-2026-12.md)
  (#1226).
- **`replace-lean.md`, row RL-4**: its first part, a count, exists
  (#1210); the porting ledger does not.
- **`tools-cli.md`, row DG-15**: the reachable common paths have codes
  (#1219); 401 fallback sites are left, held by a test.
- **`tools-modules.md`, row MP-17**: the pin is kept or the edit refused
  (#1207); the tour's flag is fixed and its shell blocks are tested
  (#1212). The parser's stack overflow is still in work.
- **`performance.md`, row PERF-23** closed (#1214).
- **`dogfood.md`, row N3, and `backends-c.md`, row A13's baseline**: the
  nine programs and the result differential are in the tree (#1213).
- **Not in any inventory, found since**: an integer converted to `f32`
  was rounded twice outside compiled code (closed, #1221); an operator
  with one `f32` and one `f64` operand is wrong on the native lane and in
  the prover written in Oak (open); six conversions from a float to
  `u128` are accepted and computed by no lane (the road map's Q55); the C
  backend nests a bracket for each early return, so the C compiler stops
  at 2,049 in a row.

In the afternoon of 2026-12-01:

- **`backends-native.md`, row NV-3**, to be read as "canonicalization has
  no step budget": the one unbounded case that was seen is fixed
  (`692bd89b7`); an input that needs the budget was found later the
  same day (below). Row N-03
  landed for scalar expressions (#1256). The mixed-width float defect is
  closed on the native lane (#1229).
- **`language-types.md`, rows X1, X2 and X3, and `dogfood.md`, row N2**:
  function values on the C lane (#1228) and identifiers outside ASCII
  (#1223) build. SF-11 is in work.
- **`performance.md`, row PERF-8**: the first half landed (#1225).
- **`prover.md`**: B9 is a release gate (#1217); the parity rows moved
  again (#1230, #1231, #1232, #1252, #1257).
- **`stdlib-core.md`, row N2, and `freeze.md`, row LB2**: the held
  contract defects of `sync`, `intrusive` and `crdt` are fixed (#1243,
  #1244, #1248); what stays open by decision is in the road map's landed
  log.
- **Not in any inventory, found since**: the classes of wrong verdict
  and wrong value that the road map's first section lists; `oak build`
  stops at the first initializer of a global that does not fold without
  naming it.

Later the same afternoon:

- **`backends-native.md`, row NV-3**: an input that needs the budget is
  known. Verifying `le_init` of the Oak solver does not end in practical
  time inside the case split that #1215 added, so the verified native
  build of the solver cannot finish on the tip (found by the
  native-validation session, in work there). **Row N-03 and what is
  behind B4**: the validator reads the checker's types for the bodies
  the native lane lowers (#1267).
- **`language-types.md`**: SF-11 landed (#1220): the parser has limits
  (the road map's Q61).
- **`stdlib-hosted.md`**: `stdlib/VERIFICATION.md` is held to the
  registry by a test (#1265, SC-16 in part). `net/tcp`, `net/quic` and
  `net/stream` are imported by no test, `net/tls` is never executed,
  `net/udp` has no Go test, and nobody owns `stdlib/net`.
- **`prover.md`**: the parity rows moved again (#1262, #1266).
- **Not in any inventory, found since**: a span over an array literal
  passed to a function that stores through it is copied by the
  interpreter, so a decided theorem is false of the built program
  (open); a generic function declared inside a body is found by its
  name alone on every lane (open); a type declared inside a body passes
  `oak vet` and stops in the C compiler (in work); a global initialized
  from a global declared after it passes `oak vet` and is refused by
  `oak build`; the tour's nested-module program is refused as a single
  file, with the fallback code.

In the evening of 2026-12-01:

- **`backends-c.md`, row A13**: a conditional, a match or a block used
  as a container where it stands builds (#1234); a store into a value
  that has no name is refused where code is generated (the road map's
  Q60).
- **`backends-native.md`, rows NV-1 and NV-3**: the work of the two-way
  trap decision is bounded (#1283, reported by its author). The
  verified native build of the whole Oak solver was still stopped at
  five minutes and 8.4 GiB in a run of the fix effort.
- **`prover.md`**: the parity rows moved again (#1272, #1273, #1281),
  and the prover written in Oak is held to the interpreter over
  generated bodies (#1275).
- **`dogfood.md`, and the road map's row A18**: the value differential
  takes every combination of argument types the checker accepts
  (#1276), and twins hold 593 of the differential's programs to
  rewritten copies of themselves (#1274).
- **Not in any inventory, found since**: the generic function declared
  inside a body is closed for the shapes first found (#1269) and open
  for two; the span over an array literal has its repair in the gate
  (#1277); a generic function with a shape constraint called from above
  its declaration passes `oak vet` and stops in the C compiler; a
  package binding with an inferred type is not in scope above its
  declaration (the road map's Q62); `return e` inside a bare block of a
  function that yields a value is refused; a function with a region
  parameter declared in a body is refused, with the fallback code.

In the night of 2026-12-01 to 2026-12-02:

- **`prover.md`**: a span over an array literal is one storage in the
  interpreter (#1277: the tenth class of the road map's first section
  is closed); the parity rows moved again (#1287, #1288, #1290, #1292).
- **`backends-native.md`**: three tests of the `compiler` package are
  red on the tip since #1280, a change of the lowering that the
  validator had not passed over. The native-validation session has a
  repair for one and says the other two need the lowering changed.
- **`instruction-models.md`, row N1**: taken up (the census of the
  instruction forms the native lane emits).
- **Not in any inventory, found since**: a type declared twice in a
  file given alone is proved with the second declaration and built with
  the first (the twelfth class; #1289, before its gate); thirteen more
  classes from an audit of every table that maps a name to a
  declaration, which the road map's first section lists and its row
  A22 is to end; a span of the package declared below the function that
  hands it on is refused by the borrow checker; an anonymous record
  literal as a statement passes `oak vet` and stops in the C compiler;
  a session parses an input without the layout pass.

In the morning of 2026-12-02:

- **`language-types.md`, `backends-c.md`**: the eleventh and the
  twelfth class of the road map's first section are closed (#1285,
  #1289). Three changes for ten of the audit's classes and for the two
  found on this day are in the gate as one stack (#1299, #1305,
  #1306); two more are written (#1302, #1307).
- **`backends-native.md`**: the `compiler` package is green again on
  the tip (#1295, #1303), and nothing was reverted. The
  native-validation session's halves of two findings of the audit
  landed (#1296, #1297), and two causes of one body having two texts
  (#1300, #1301).
- **`instruction-models.md`, row N1**: done (#1298). `asm/census`
  holds 260 forms of 88 mnemonics for darwin/arm64 and 261 of 89 for
  linux/arm64.
- **`prover.md`**: the battery holds the tenth and the eleventh class
  (#1294, 308 cases); the twins' second round landed (#1291).
- **Not in any inventory, found since**: a call in an imported package
  reaches the program's own function, the standard library's calls of
  a float intrinsic included; a record field's value named like a
  primitive type was typed by that spelling, so that a `u64` entered a
  `u8` field; a function declared later in a body under an intrinsic's
  name is found by the interpreter, so that `oak prove` decides a
  false theorem; the native lane's lowering is linear in an array's
  length, and it counts an array in 32 bits.

In the afternoon of 2026-12-02:

- **`language-types.md`, `backends-c.md`**: the lookups the emitter,
  the checker and the interpreter did by spelling landed (#1305: the
  27th class of the road map's first section is closed, and half of
  the 26th). The passes that move a name, instance symbols and the
  package reach are in the gate as one stack (#1299, #1306, #1307).
- **`backends-native.md`**: the native lane's work for a large array
  is bounded (#1309). The validator's cost bounds landed (#1313), and
  a soundness bug in the seam checker was found and repaired by the
  native-validation session (#1314).
- **`prover.md`**: the battery is at 356 cases (#1311). Four branches
  of the prover session wait for the owner's word.
- **Not in any inventory, found since**: the prover written in Oak
  takes a declaration its parser skipped, or a binding named `arm64`,
  for a builtin, so that without the cross-check a false theorem is
  decided; a sum type's method named like an instruction, called on a
  binding named like the library, is realized natively as the
  instruction with a `proven` verdict (a verified miscompile, and a
  privileged instruction from ordinary source); a form admitted only
  inside `unsafe` is admitted after an unsafe block that returns early.

In the late afternoon of 2026-12-02:

- **`language-types.md`, `backends-c.md`**: the passes that move a
  name, instance symbols and the package reach landed (#1299, #1306,
  #1307): 23 of the 29 classes of the road map's first section are
  closed.
- **`backends-native.md`**: the validator's verdict kind could follow
  the scheduler (repair written); the seam checker's stale state was
  counted (common in generated code, never met its guard there).
- **`model-checking.md`, `instruction-models.md`, `prover.md`,
  `replace-lean.md`**: five direct pushes moved workstreams B, C, D
  and E without a gate; one of their certificate checkers certifies
  false claims.
- **Not in any inventory, found since**: the tip is red on eleven
  tests since a direct push that refuses arrays of more than 2^32 - 1
  elements against `90-backend.md` §6d (Q67) and lets a fluent call
  build without its package's import (Q68); the disk of the one
  machine filled and stopped the gate for six minutes.

In the night of 2026-12-02:

- **`language-types.md`, `backends-c.md`**: the later function under
  an intrinsic's name, `__` in a file given alone and three statement
  forms landed (#1315, #1302, #1312): 25 of the 30 classes of the road
  map's first section are closed. The thirtieth was found that day:
  the effect analysis took a program's own call through a field named
  like a library form for the library's and charged nothing, so a
  function that forbids allocation passed `oak vet` (repair written,
  #1324).
- **`backends-native.md`**: the verdict's race is closed (#1319); a
  hole in the label rule and one in the RV64 checker were found and
  closed by the session that owns the lane (#1321, #1323); the
  checker's mark for library calls is written (#1322) with the native
  lane's readers on top, which is the repair of the verified
  miscompile by the positive fact.
- **`prover.md`, `replace-lean.md`, `instruction-models.md`**: three
  direct pushes answered what the road map had named within the hour
  (the certificate checker rewritten, the division's special inputs
  compared, two rules restored).
- **Decisions**: Q31, Q67 and Q68 are answered.
- **Not in any inventory**: the tip is green again; the disk of the
  one machine has room again (77 GiB) after the owner cleared caches
  and 149 finished worktrees were removed.

In the early morning of 2026-12-03:

- **`language-types.md`, `backends-c.md`, `backends-native.md`**: the
  checker's mark for library calls and the readers that require it
  landed (#1322, #1324, #1328), and so did emitted C inside the C
  compiler's limits (#1326). 26 of the 30 classes of the road map's
  first section are closed, and the verified miscompile is closed for
  the built program.
- **`prover.md`**: two classes still decide a false theorem on the
  default path of `oak prove`, each run on the tip: a checked form
  where `Overflow` is not the first variant of its type (both engines
  take it by position), and a sum type's method on a binding named
  `arm64` where the Go side declines a wide parameter. Both are
  repaired on branches of the prover session that wait on the owner's
  word. The battery holds 477 cases (#1327).
- **`instruction-models.md`**: the census and the model's guard cover
  what the library and the corpus call; four forms of the `simd` and
  `arm64` catalogs were found outside both.
- **`performance.md`**: the front end alone passes 4 GB on long
  generated code of three shapes (measured by the agent of #1326).

At midday on 2026-12-03:

- **`language-types.md`, `backends-c.md`**: five shapes that passed
  `oak vet` and that no lane lowers are refused where the program is
  checked (#1332), and the places where the C emitter fails closed
  are held to a record, eight of them open. 28 of the 32 classes of
  the road map's first section are closed: a method declared in a
  body beside the package's was the thirty-first (Q69 is new). Two
  changes are in their gate: what `oak vet` accepts and a build
  refuses (#1333), and the front end's cost on long generated code
  (#1335).
- **`backends-native.md`**: a second soundness hole in the AArch64
  seam checker's span lengths and a false `proven` for a hand-written
  vector store are closed (#1336, the thirty-second class), and a
  vector access through a view builds (#1334); all three were
  hand-written bodies or refusals, and no wrong value was built.
- **`instruction-models.md`**: the sweep of the `simd` and `arm64`
  catalogs is the census's third part (#1331): 172 forms, 69 outside
  the two lists, 44 of those without an entry in the instruction
  model. The builtin operations are not in the census yet (the scalar
  float intrinsics emit ten mnemonics no list holds); a fourth part
  is in work.

In the evening of 2026-12-03:

- **`language-types.md`, `backends-c.md`**: `oak vet` and a build
  agree on every refusal of a top-level binding but one, and a
  diagnostic prints what the program wrote (#1333). Three classes
  more, all of indexed sum types and all open: a true theorem refuted
  with a value the type excludes, a zero value that is a variant the
  type excludes, and a payload laid out at another type than the
  checker gave it (a wrong value on both compiled lanes). 28 of 35
  classes are closed. In work: indexed sum types, a constant
  initializer the emitter cannot evaluate, and a file given alone
  against its directory. In its gate: the front end's cost on long
  generated code (#1335). The reviewers' 168 hostile inputs were
  timed again: none passes 20 s and none ends in a fatal error.
- **`backends-native.md`**: three names the lane read twice build
  (#1341). The corpus was run as a whole on the native lane for the
  first time: for linux/arm64 `--native` builds 701 of 704 programs
  and all give the recorded result, and three are refused with
  "disagrees with its Oak body" (a store of a sum-type value through
  a span, the verifier's model; two matches on an indexed sum type).
  By the native-validation session's runs the verified native build
  of the prover written in Oak passes in all 32 shards (NV-5).
- **`instruction-models.md`**: the census has a fourth part, the
  value differential's programs (#1338). The three parts together
  hold 365 forms of 113 mnemonics for darwin/arm64 and 366 of 114
  for linux/arm64, 64 without an entry in the instruction model; of
  the 39 mnemonics only the emit sites showed, a program reaches 25.
- **`release.md`**: the gate has two steps more, the corpus on the
  native lane for linux/arm64 and what the C compiler prints for
  the differential's programs (nothing, for 704). Row R1-x2 lists
  `TestNativeShapesSearchElidesGuards` as red at the snapshot; by
  the native-validation session's run it passes five times of five
  on `d23ed388`. The gofmt line is closed (#1339). Q70 is new: what
  a line of the C compiler on emitted C means for a build.
- **`tools-modules.md`**: a file given alone that declares a nested
  module and imports no package is refused with the fallback code,
  where the same file as a directory builds; in work.

In the night of 2026-12-03:

- **`language-types.md`, `backends-c.md`**: indexed sum types are
  assessed (#1340): an instance's declaration says which variants it
  excludes; the zero value that is an excluded variant is refused
  (`OAK-T0303`); the payload laid out at another type is refused on
  the compiled lanes (`OAK-T0304`), and the provers still decide a
  false theorem over such an instance, with the layout repair in work
  (#1348: taken out of the gate the same night, when its own agent
  found that it let a borrow escape through a moved payload; the tip
  refuses that instance); the third class waits for the
  native-validation session's readers. Four classes more, all of
  operators over literals: a constant initializer that the C compiler
  evaluates (300 for 44), an operator in a body that is undefined
  behavior in the emitted C (`7 / 0`), a narrow sum the native lane
  folds at the outer width, and a literal past `int` under a
  comparison. **29 of 39 classes are closed.** Safe code reaches
  undefined behavior on the default build again; in work. Q71 (indexed
  sum types) and Q72 (what `oak vet` and a build agree on at a
  top-level binding) are new.
- **`performance.md`**: the front end's cost on long generated code
  landed (#1335): of 300 cells the ones over 4 GB go from nine to
  three. Left: a function whose result is a sum type or a record.
- **`backends-native.md`**: two changes of the verifier landed: a
  store of a sum-type value through a span is decided, so the first of
  the three programs the lane refused builds (#1347), and sixteen
  bodies that convert a float to a narrow integer are proven where
  they were trusted (#1346). In the gate: the reader of #1340's mark,
  which closes the class of the refuted true theorem, and the repair
  of the narrow sum folded at the outer width. The lane's verified
  path doubles its work with each conditional of two paths in one
  function, and a build of 90 does not end; no budget stops the
  verifier there.
- **`release.md`, `proof-lean.md`**: the gate passed over 222 tests by
  the word `Lean` in their name from its first day, and
  `TestLeanStdlibExtract` failed on the tip from #1306 to #1344: the
  Lean proofs of the library's sort, search, dedup and slices were
  about text the compiler no longer emitted. The gate runs the 222
  with the toolchain out of reach since.
- **`tools-modules.md`**: a file given alone takes its directory's
  route through the compiler, so the nested module builds; in the gate
  (#1343).

In the morning of 2026-12-04:

- **`language-types.md`, `language-memory.md`, `backends-c.md`**:
  four classes more, found in the night, of one root: a stage knows a
  callee or a type by its spelling where the checker bound the name
  to a declaration of the program. The optimizer's identity rewrite
  removes an operand that traps (`x + u8(0)` with `u8` a refinement
  that excludes 0); a local of function type named `int`, `uint` or
  `uptr` is called by every build and read as the conversion by the
  checker and both provers; an inferred local or the elements of an
  inferred list of a refinement declared under a builtin type's name
  are stored at the builtin's width (44 for 300 under `u8`); and a
  view escapes the borrow checker in a payload whose type parameter
  is spelled like a builtin type or a declared one, so safe code
  reaches undefined behavior on the default build in a second way. **31 of 43 classes
  are closed.** The
  class of the excluded tag (#1353) and the narrow sum (#1354) are
  closed. The changes for operators over literals (#1350), the layout
  of an indexed instance (#1348) and a generic function declared in
  a body (#1351) went through the gate as a stack and did not land:
  one test failed, of the first, which knew a constructor by its
  spelling under a refinement named `u8`; repaired, and in the gate
  again. Q74 is new: whether a declaration other than a function may
  take a primitive type's name, which six failures of that night
  stand on. Q71 has three points more.
- **`backends-native.md`**: the reader of #1340's mark (#1353) and
  the repair of the narrow sum (#1354) landed, and the cost of two
  paths in the verifier is repaired (#1356): the case of 90
  conditionals that did not end builds, proven, in eight to ten
  minutes. No counter holds the cost between 16 returns and 90, so
  the gate builds that case once in every chain. In the gate: a
  repair of the verifier's model of a record argument, which moves
  four verdicts of the library from trusted to proven.
- **`tools-cli.md`, `tools-modules.md`**: a file given alone takes
  its directory's route through the compiler (#1343): of 2,169
  one-file programs the two differed in an `oak vet` verdict for 13
  and in an `oak prove` verdict for 65, and differ for 12 after, the
  test files of `examples`. It refuses two things that built as a
  file and that its own table did not hold; the gate's sweeps found
  them. Q73 is new: what a file given alone is, the manifest above
  it first.
- **`release.md`**: for two and a half hours of the night the host
  held every freshly built program six to eight seconds before its
  first run; the gate runs twelve programs at once in the steps that
  build and run since, and `oak test`'s liveness limit, which is
  wall time, fails under such a wait. A chain that passes every step
  but one test lands nothing.

In the afternoon of 2026-12-04:

- **Every inventory with a gate**: twelve classes more, found by day
  and each run on the tip before it was written down. **35 of 55
  classes are closed.** The stack that had not landed is in: operators
  over literals (#1350), the layout of an indexed instance (#1348), a
  generic function declared in a body (#1351), the follow-up of a
  file and its directory (#1355), with a repair of the native
  verifier's model (#1360).
- **`language-types.md`, `language-memory.md`**: an arm of a match
  that the checker reports unreachable was not checked, and when the
  scrutinee was assigned in between it is the arm that runs: **safe
  code reaches undefined behavior on the default build** (C's own
  division, and a read of storage whose scope has ended). Every arm
  is checked by a change for the next chain (#1359); narrowing that
  ends where the name is assigned is in work. Q75 is new: what the
  checker does with code it has judged cannot run.
- **`backends-c.md`**: the C emitter complements a widened operand at
  its own width (5 for the 64-bit value on the default build); the
  lowering does not enter the body of a function literal (an inferred
  64-bit local is cut to 32 bits on every build); the Metal emitter
  and the Lean extraction read a refinement's constructor by its
  spelling. Each has a repair written or in work.
- **`backends-native.md`**: five classes of the lane, four found by a
  front-end table that runs every lane: a conditional typed by its
  first arm, an operator typed by a literal on its left, a helper
  expanded without its result type, a refinement's value laid out as a
  sum type (a proven unit wrong at the boundary to C), and **a
  refinement named like a conversion, for which `--verified` built a
  wrong program with a `proven` unit**. Four of the five have
  repairs in the gate; the fifth is written. A unit whose type or
  width the verifier does not know is to be left to C.
- **`prover.md`**: **`oak prove` decides a false theorem on the
  default path in two new classes**: its Go half reads a constructor
  by its spelling (both engines agree), and at `u128` it applies a
  minus at its operand's width. The half of the first that is in
  `asm/` is repaired and in the gate; the rest is on branches of the
  prover session, eight in all, which wait on the owner's word.
- **`tools-cli.md`**: a session prints a large unsigned value as a
  negative number; a small change is written.
- **`release.md`**: a chain lost one test because a change to an
  example had not been searched for its readers; a stack is landed
  layer by layer, each merged to the tree the chain gated; the gate
  builds the native case of ninety conditionals once in every chain.

In the evening of 2026-12-04:

- **Every inventory with a gate**: four classes more, each run on the
  tip before it was written down, and a chain of thirteen changes
  landed. **47 of 59 classes are closed.** Since then no change runs
  the whole `compiler` package on its own branch: the host checks
  every new executable one at a time, and the chain is that run.
- **`language-types.md`, `language-memory.md`**: every arm of a match
  is checked (#1359) and narrowing ends where the name may change
  (#1363); a type parameter is read by its scope (#1358). **No way
  for safe code to reach undefined behavior on the default build is
  known on the tip.** One arm is still unread, that of a variant an
  instance of a generic function excludes. Q76 and Q77 are new.
- **`backends-c.md`**: the optimizer's rewrites keep the checker's
  types (#1361), the lowering enters a function literal's body
  (#1365), the complement is applied at the checker's type (#1366).
  A callee and a storage type by the checker's binding are in the
  gate (#1374). The Metal realization of a kernel applied an operator
  at Metal's type and cut a 64-bit index before its check (#1373, in
  the gate).
- **`backends-native.md`**: the five classes of the day are closed
  (#1367 to #1371) and a sixth, found that evening, with them (#1372:
  a signed narrow value compared with a negative constant, in a unit
  the witness check passed). A seventh is in the gate (#1377: an
  integer literal converted to a float from its low 32 bits). **A
  loop witness drew every input from one fixed set of nineteen small
  values** (#1375 widens it), and **nothing of the lane's checks
  reaches a function with an effect**.
- **`prover.md`**: nine branches of the prover session wait on the
  owner's word; the half of the forty-fifth class in `asm/` is
  repaired (#1368).
- **`tools-cli.md`**: a session and an assertion spell an unsigned
  value unsigned (#1364). A command ended by a time limit or a signal
  could leave a scratch directory behind (nineteen places; #1376, in
  the gate).
- **`release.md`**: a chain of four failed two tests that no name
  pattern of their author's gate reached; before a chain the fix
  effort runs the twins of the new cases and the census with its
  switch on; a stack of thirteen was landed layer by layer.

In the night of 2026-12-04:

- **Every inventory with a gate**: six more changes landed, gated as
  a chain of nineteen that passed every step, and two classes more
  were found, each run on the tip's code before it was written down.
  **53 of 61 classes are closed.**
- **`backends-c.md`**: a call is read as the checker bound it and a
  checked type is spelled by one rule, in the C emitter, the Lean
  extraction and the Metal emitter (#1374: the forty-first,
  forty-second and forty-sixth classes). The Metal realization of a
  kernel writes a conditional and a block at the checker's type and
  checks a 64-bit index in 64 bits (#1373). Two more of that
  realization are open and in work: two locals of a kernel written
  as one Metal name (14 for 107 on the device), and a buffer of
  `Bool` that has four bytes an element on the host and one on the
  device. Q78 is new: what a `Bool` is in memory.
- **`backends-native.md`**: a loop witness draws the edges of a
  parameter's type and the constants a comparison reads (#1375); a
  named conversion's operand has the type its name states (#1377: an
  integer literal was converted to a float from its low 32 bits); a
  function with a float result declares the registers it writes
  (#1378).
- **`language-types.md`**: in work, each with its agent's table on
  the tip: a value of type `never` that flows into an expected type
  stops 141 of 323 generated programs that `oak vet` accepts; a
  type declared under a primitive type's name is read as the
  builtin where a type is written and as the declaration by two
  readers of the layout (232 of 2,529 rows are not as the checker
  reads them).
- **`tools-cli.md`**: a scratch path is made and recorded in one
  step, and a command that has begun to end makes none (#1376: 150
  rows over 21 places). In work: nine calls of the commands start a
  program outside the supervisor, so the program outlives a command
  that was ended, and `oak protocol --conform` does not end on a
  signal until its programs do (a repair is written, #1380); a
  command writes its output over a file it has read in 121 of 260
  cells of its agent's table.
- **`release.md`**: the first chain run under the rule that a chain is a
  change's whole run passed every step, nineteen changes in 103
  minutes where the chain before took 153 beside the agents'
  runs. Six changes landed in the chain's order, each squash held
  to the chain's merge of its layer; a head that had moved after
  its chain by tests and wording alone landed after its own test
  file and the documentation tests ran on the merged tree. **The
  gate had run the whole `compiler` and root packages with the
  interrupt ignored**, so four subtests that send one had skipped
  in every chain; repaired, and they pass on the tip. Five tables
  of single programs released at once after the chain slowed
  every run about three times: the host checks one new executable
  at a time.

In the night of 2026-12-04 to 2026-12-05:

- **Every inventory with a gate**: nine changes landed in the
  morning, gated as one chain that passed every step, after two
  chains were lost to tests of the `compiler` package that walk the
  whole corpus. Fourteen classes more were found, each run on the
  tip's code before it was written down. **59 of 75 classes are
  closed.**
- **`backends-c.md`**: the Metal realization of a kernel writes a
  program's names under a prefix, reads the host's layout and reads a
  call as the checker bound it (#1387: four classes). Open: a function
  value named like a macro of the C library is replaced by the macro
  in every C build (a first change is pushed, #1393); a name the
  compiler declares for the host form of a kernel is one a program
  can spell (1 for 42, or a program that does not end); a call the
  compiler generates is captured by the program's refinement (a trap
  for 42; a repair is made).
- **`backends-native.md`**: a body that nothing types is left to the
  C backend (#1382); a builtin type's name is read as the builtin
  (#1384). Made and not gated: the lowering's reader of a
  refinement's guard goes by the checker's binding where a call
  carries one; a trap witness runs the input that a refuted trap
  obligation names.
- **`language-types.md`**: a `try` is judged by the checker and a
  value of type `never` is built (#1385); a builtin's name is placed
  as the checker read it (#1386). Open, each with a repair pushed or
  in work: a derive, the TLA+ module of a protocol and the module
  pass read a builtin type's name as the declaration; one text has
  two verdicts by the package it stands in; a `try` over the
  package's own `Result` is refused outside the root. Q79 is new:
  whether `()` has a placement.
- **`model-checking.md`** and the prover's inventories: the
  interpreter reads `name[i]` as a variant of a type where a type
  has the name of a parameter, and decides a library call by the
  scope the call runs in; `oak prove` gives a wrong verdict in both
  modes through each (repairs pushed, #1396 and #1394). Twelve
  branches of the prover session wait on the owner's word.
- **`tools-cli.md`**: every program a command starts goes through
  the supervisor (#1380); a command does not write over what it read
  (#1383); a signal ignored at the start stays ignored (#1388). Not
  assigned: a quit signal ends a command with a stack dump and
  leaves its scratch.
- **`release.md`**: the quick run on a chain's merge is a script and
  runs the tests of the `compiler` package that walk the corpus or
  the tree; the chain starts when it has passed. Each layer's merge
  of the tip is held to the chain's merge of that layer, and the
  tip's tree after the ninth landing is the chain's last tree.
