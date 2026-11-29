# Oak v1.0.0 readiness review: documentation accuracy and the 1.0 documentation set

Reviewer: `docs-consistency`. Snapshot: `specification` @ `6152059b`. Every reproduction was re-run with
`$OAK_HEAD` (`40d236d3`); documentation text was re-read at `origin/specification` @ `da15f551`, the
newest commit when this was written. "Reproduces at head" below means both.

All scripts and raw results are in `probes/docs-consistency`
(`$WORK`): `scripts/extract_vet.py`, `scripts/extract_vet_all.py`, `scripts/build_passing.py`,
`scripts/completions.py`, `scripts/linkcheck.py`, `scripts/status_check.py`, `scripts/spec_index.py`,
`scripts/spec_sections.py`; results in
`results-snapshot.json`, `results-head.json`, `results-all.json`, `build-snapshot.json`, `build-head.json`,
`completed/results.json`, `linkcheck.json`, `status_check.json`.

## 1. Scope covered

**Read in full:** `README.md`, `docs/spec/README.md`, `docs/spec/LEGACY_RECONCILIATION.md`,
`docs/spec/STABILITY.md`, `docs/spec/10-syntax.md`, `docs/spec/30-adts-patterns.md`, `docs/RELEASING.md`,
`book/README.md`, `book/SUMMARY.md`, `examples/checkpoint/README.md`.
**Read in part:** the text around every failing block in `20-types.md`, `50-borrowing.md`,
`60-effects-allocation.md`, `83-modules.md`; the first 100 lines of `83-modules.md`; the header and 15 rows
of `STATUS.md`; the first lines of all 19 legacy top-level documents and of `docs/LANGUAGE_MODEL.md`,
`docs/SEMANTIC_ARCHITECTURE.md`, `docs/SYNTAX_DIRECTION.md`; `typechecker/spec_syntax_docs_test.go`,
`run_file_cli_test.go:35-47`, `docs_tables_test.go` (outline), `compiler/derive.go:395-440`.

**Ran:**

- The extraction script the assignment asks for: 160 fenced `oak` blocks from the ten named sources, each
  in its own directory, `oak vet` with a 180-second timeout, four jobs; the same run with `$OAK_HEAD`.
- A second pass over the 71 blocks that pass `vet`: `oak build --emit-c`, `cc -std=c11 -fsyntax-only`, and
  build plus execute for blocks with a `main`. Both binaries.
- 36 "completed" variants of spec fragments (the document's lines verbatim plus the smallest context), with
  `vet`, `build` and execution. Both binaries.
- The modules chapter's nested-module, generic-package and sealed-import examples inside a real `oak.mod`
  tree.
- The same extraction over every `docs/spec/*.md`, `docs/*.md`, `stdlib/*.md` and four READMEs (234 blocks).
- Every shell command in `README.md` that is safe to run, in a scratch copy of `examples/`; the safe
  commands of `docs/RELEASING.md`; the build and put/get commands of `examples/checkpoint/README.md`.
- A link and path-reference checker over 228 markdown files, with a sanity test of the checker itself.
- A mechanical check of every file, Go test function and Lean module named in `STATUS.md` (191 rows), then
  a closer look at 14 rows.
- A check that every spec section cited from non-test Go source exists.

**Did not get to:** `go build` of the CLI (the coordinator's `$OAK` is that build), `go test`, `lake build`,
`make -C lib/rpc native`, the `git tag`/`git push` lines of `RELEASING.md`, the Node and Wasmtime commands
and `release.sh` of Checkpoint, external (`http`) links. Failing blocks outside the six assigned chapters
got a coarse automatic triage and a look at the 32 that needed one, not a line-by-line classification.
The prose of `stdlib/README.md` (1,737 lines) was not checked against the library beyond its six blocks.
`docs/notes/` (54 files) was only link-checked.

One process note: the Checkpoint README's `store=$(mktemp -d)` lines create directories under the system
temporary directory, not `$WORK` (macOS `mktemp -d` ignores `TMPDIR`). I removed the two I created. The
repository snapshot is untouched (`git status --porcelain` prints nothing).

## 2. What is solid

- **The README's own examples and commands work.** All four `oak` blocks vet, emit compilable C, and the
  three with a `main` run with status 0. Every command I could run exits 0 except one that returns 42 by
  design (finding 10).
- **Relative links.** 474 relative links in 228 files: none broken, no broken anchor. (The checker's two
  hits, `56-kernels.md:476` and `95-extraction.md:410`, are prose that looks like a link.)
- **The spec index has no dangling entry**; every file it names exists.
- **`STATUS.md` names real things.** All 66 named Go test functions exist; all 239 Lean references resolve
  (two by namespace, `Oak.Stdlib.Tensor` in `TensorLaws.lean`); 688 of 690 named files exist once example
  paths are set aside.
- **Go source cites real spec sections.** 203 distinct chapter-and-section citations in non-test Go
  (messages and comments); every chapter exists and 202 sections have a matching heading (the exception
  is a comment, `codegen/codegen.go:4734`, citing `20-types.md` section 12.2).
  `python3 $WORK/scripts/spec_sections.py $REPO`.
- **The modules chapter's examples work in their intended setting.** `module units { }`, `package pair[T,
  N: u32]` with `import(...)[u8, 3]`, and a sealed import build and run with status 0 inside an `oak.mod`
  tree (`$WORK/modtest`), at snapshot and head.
- **Most syntax-chapter fragments are honest fragments.** 19 of the 22 fragments in `10-syntax.md` compile,
  and run where they have a `main`, once the obvious context is supplied.
- **A seed for an example gate exists.** `run_file_cli_test.go:35-47` extracts and runs the README's
  `hello.oak`; `typechecker/spec_syntax_docs_test.go` ties about ten blocks of `56-kernels.md` and
  `10-syntax.md` to the parser and checker.
- **The head binary changes nothing here.** All 160 blocks, the 71 build checks and the 36 completed
  variants have identical results at `40d236d3`.
- `examples/checkpoint/README.md`: the native and WASI builds and the put/get sequence work as written
  (with Zig 0.16.0, although the README asks for 0.15.2); `get` on an empty store exits 3 as its table says.

## 3. Findings

### F1. Documentation examples are not compiled: 44% pass `oak vet` as written and 32% reach compilable C

Severity **high**. Status **CONFIRMED**, reproduces at head.

```
. .../review/env.sh docs-consistency
python3 $WORK/scripts/extract_vet.py $REPO $WORK/blocks $OAK $WORK/results-snapshot.json --jobs 4 --timeout 180
python3 $WORK/scripts/build_passing.py $WORK/results-snapshot.json $OAK snap $WORK/build-snapshot.json
```

| Document | `oak` blocks | pass `vet` | fail | fragment | stale or wrong | compiler bug | emit C and compile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `README.md` | 4 | 4 | 0 | | | | 4 |
| `TOUR_OF_OAK.md` | 48 | 20 | 28 | 3 | 25 | | 6 |
| `book/**` (5 files with blocks) | 9 | 8 | 1 | 1 | | | 8 |
| `stdlib/README.md` | 6 | 5 | 1 | | 1 | | 4 |
| `docs/spec/10-syntax.md` | 42 | 16 | 26 | 22 | 4 | | 13 |
| `docs/spec/20-types.md` | 13 | 11 | 2 | | 2 | | 9 |
| `docs/spec/30-adts-patterns.md` | 10 | 2 | 8 | 6 | | 2 | 2 |
| `docs/spec/50-borrowing.md` | 11 | 1 | 10 | 8 | 2 | | 1 |
| `docs/spec/60-effects-allocation.md` | 7 | 2 | 5 | 5 | | | 2 |
| `docs/spec/83-modules.md` | 10 | 2 | 8 | 7 | | 1 | 2 |
| **Total** | **160** | **71** | **89** | **52** | **34** | **3** | **51** |

No block timed out. "Fragment" means the block was never meant to stand alone: an elision (`...`), a list
of type notations, a signature without a body, a use of names declared in an earlier block, an import
that needs a module, or a form the text itself calls conceptual or not frozen. "Stale or wrong" means it
fails even after the obvious context is added, so the document has to change. "Compiler bug" means the
text is right by the spec and the compiler rejects it.

Of the 71 blocks that pass `vet`, 16 are refused by `oak build --emit-c` (15 with `OAK-T0501`, a global
whose initializer is not a compile-time constant or has no annotation; 1 with `OAK-T1501`) and 4 more emit
C that does not compile (finding 4). So `oak vet` is not a sufficient gate for examples.

Across all current documentation (`docs/spec/*.md`, `docs/*.md`, `stdlib/*.md`, READMEs) the figure is 91
of 234 blocks passing `vet` (39%); in `docs/spec` alone 78 of 201, spread over 37 of the 82 files. The
whole specification contains five complete programs (blocks with a `main`); one of them does not compile
(F2, item 6).

Why it matters: 1.0 freezes the language these chapters define. Nothing ties their examples to the
compiler, so each chapter drifts the next time the parser or checker changes. The seed tests cover about
ten blocks.

### F2. Current, non-legacy documents contain examples the compiler rejects

Severity **high**. Status **CONFIRMED**; every item reproduces at head, and the text is unchanged at
`da15f551`.

Reproduction for any item: `cd $WORK/blocks/<doc>/L<line> && $OAK vet snippet.oak` (assigned set) or
`$WORK/blocks-all/...` (other chapters); completed variants are in `$WORK/completed/<name>/snippet.oak`.

| # | Block | What it shows | Compiler | Fix |
| --- | --- | --- | --- | --- |
| 1 | `docs/spec/20-types.md:143`, `:229` | `fn length2[T: XY](value: T): f32`, `fn copy[T: Reader & Writer](x: T): ()` | `parse failed: expected next token to be '(', received [` | `length2[T: XY]: (value: T): f32 = ...` (passes), or the compatibility form `fn [T: XY] length2(...)` (passes) |
| 2 | `docs/spec/40-records.md:52`; `70-strings.md:79`, `:85`, `:153`; `05-ergonomics-and-cost.md:71`; `50-borrowing.md:245` | the same `fn name[T](...)` spelling | same parse error | same |
| 3 | `docs/spec/25-type-inference.md:100`, `:190` | `map(xs, fn x => x * 2)`, `parse := fn bytes => decode(bytes)` | `parse failed: expected next token to be '(', received IDENTITY` | no such lambda form exists; `10-syntax.md` §3c says an untyped literal's parameters "default to `i32`", which also contradicts the chapter's claim that they are inferred |
| 4 | `docs/spec/10-syntax.md:838` (§8) | `p := Point { x: 1, y: 2 }` for the `f32` struct declared two blocks earlier | `OAK-T0000: integer literal 1 in floating-point context f32; spell it 1.0` | write `1.0`, `2.0` |
| 5 | `docs/spec/10-syntax.md:503` (§3c) | `total := apply(fn(x: u32): u32 = x * 2, total)` | `OAK-T1003: variable total already declared` | `total = apply(...)` (builds and runs) |
| 6 | `docs/spec/50-borrowing.md:589` (§8e, "implemented"), a complete program | `i32(doms[2].count)` on a `u32` | `OAK-T0000: cannot widen u32 to i32 ...` | `i32_bits_u32(doms[2].count)` (builds; runs and returns the count, 1) |
| 7 | `docs/spec/92-ffi.md:526` (§2.7) | `device_buffer: (id: u32): c.Ptr = c.extern(...)` | `OAK-F0101: parameter id must have a c.* type` (the chapter's own §2.3 rule) | `c.UInt32` at the boundary (then it checks) |
| 8 | `docs/spec/10-syntax.md:200` (§2c) | a top-level `xs` beside `sum3: (xs: [3]u32)` | `OAK-T1003: parameter 'xs' already declared in outer scope` | put the bindings in a function (builds, runs) |
| 9 | `docs/spec/10-syntax.md:890` (§10) | `unsafe { p.* = value }` | parse error; neither `p.*` nor a `*T` type parses (also `50-borrowing.md:11`) | remove or mark as direction (also reported by `syntax-frontend`) |
| 10 | `stdlib/README.md:85` | the `rings` example | `OAK-B0102` (reported by `stdlib-core`) | rewrite |
| 11 | `docs/LANGUAGE_MODEL.md:83`, `:181`, `:201`, `:235`, `:307`; `docs/SEMANTIC_ARCHITECTURE.md:80`, `:171`, `:193`, `:252` | `Ok(T)` payloads, `protocol VirtualIrq` / `state Idle`, `IrqId[N]: type = u16 where value < N`, backtick attributes | parse errors and `OAK-T0602` | these files were last changed 2,491 and 968 commits ago (F12) |
| 12 | `docs/SYNTAX_DIRECTION.md:107` | a call with a trailing comma, "is one expression" | `parse failed: expected list item` | reported by `syntax-frontend` |

Items 1 and 2 are in chapters `STABILITY.md` marks frozen (`20-types.md`, `40-records.md`, `70-strings.md`).

### F3. The only introduction, `TOUR_OF_OAK.md`, teaches a language the compiler does not accept

Severity **high**. Status **CONFIRMED**, reproduces at head.

28 of 48 blocks fail `vet`; 6 of 48 reach compilable C. 25 failures are stale syntax, at lines 53, 238, 247,
262, 307, 363, 387, 401, 576, 599, 613, 631, 654, 679, 694, 707, 725, 745, 760, 837, 859, 959, 990, 1003,
1030. Examples: `str: package = import("strings")` and `import("a", "b")` (line 53, both named as superseded
in `LEGACY_RECONCILIATION.md:31`); `Option[T]: type = Some[T] | None` (387); `Color := Red | Green | Blue`
(401); `bool` (725); bare `Ok` as a value (307); `Reader: interface = { Read([]u8) -> ReadResult }` (654);
`*T` pointers (760); record subtyping `Employee <: Named` (837); typecase over `any` (959). Lines 118, 227
and 479 are fragments or alternatives listed in one block.

Its banner says "where the tour and a chapter disagree, the chapter wins" and points to "the README's key
features", a section the README no longer has. Nothing else introduces the language: the README has 15
lines of "Language essentials" and `book/` is a conceptual companion (F12). `LEGACY_RECONCILIATION.md:20`
already says the tour "should be regenerated only from normative syntax after consolidation"; the tour
was last changed 1,433 commits ago.

### F4. Inventory: where documents and the implementation disagree

Severity **high** as a set (several rows are compiler bugs owned by other reviewers). Status **CONFIRMED**
for the rows marked "this review"; the others are folded in from finished reports and not re-derived.

| Where | Document says | Implementation | Source |
| --- | --- | --- | --- |
| `83-modules.md:537` §6.6 | `point_hash: (v: Point): u64 = derive.hash` over `struct { x: i32, y: i32 }` | `OAK-T0000: __derive_hash_Point:0:6: cannot widen i32 to u64`; unsigned fields work; `compiler/e2e_modules_test.go:644-651` pins only unsigned members | this review; also `adt-patterns-records` F10 |
| `30-adts-patterns.md:69`, `:90` §3 | payload defaults `Less: i8 = -1`, `Less := -1` | `parse failed: expected next token to be 'INT', received INT`; `= 2` and `:= 2` pass | this review; also `adt-patterns-records` |
| `20-types.md:983` §12.1 | `route: (table: [4]Handler, ...)` with `Handler` undeclared | `vet` passes; emitted C fails: `unknown type name 'oak_Handler'` | this review; root cause is known decision (b) |
| `stdlib/README.md:501` | `Task` with `SListHook`, `DListHook` (not imported) | `vet` passes; C fails: `OAK_UNSUPPORTED_RECORD_LAYOUT(oak_Task)` | this review; same root cause |
| `TOUR_OF_OAK.md:204` | four definitions of `add` | `vet` passes; C fails: `redefinition of 'oak_add'` | this review; same class as `cli-dx` (duplicate `main`) |
| `TOUR_OF_OAK.md:527` | `Unit: type = {}`, `value: Unit = {}` | `vet` passes; C fails: `OAK_UNSUPPORTED_RECORD_LAYOUT(oak_Unit)` | this review; same class as `type-system` (`20-types.md` §5.1) |
| `10-syntax.md` §11 | `oak fmt` "should support at least `--style=layout`, `--style=explicit`" | `oak help fmt` lists only `-l`, `-w` | this review; also `syntax-frontend` |
| `10-syntax.md` §3 vs `LEGACY_RECONCILIATION.md:68-84` | §3: "Both return spellings are accepted: `:` and `->`" and four canonical examples use `->`; reconciliation: "function declarations use `: T`" | both parse | this review |
| `STABILITY.md` row "Derived declarations" | cites `30-adts-patterns.md` | that chapter never mentions `derive` (0 matches); the text is `83-modules.md` §6.6 | this review |
| `docs/spec/README.md` "Formal verification layout" | `spec/lean/`, `spec/tla/` | there is no `spec/tla`; `spec/` holds `lean`, `lean-sail*`, `litmus`, `oak`, `sail`, `stateright`, `tamarin`, `wasm-core` | this review |
| `20-types.md` §5 vs §5.1 | nominal versus structural records | the chapter has two sections numbered 5.1 (lines 139, 154) | `type-system`; numbering from this review |
| `20-types.md` | `int`, `uint`, `ptr`, `uptr`; README lines 143-147 describe them | cannot be compiled | `type-system` |
| `25-type-inference.md` §3a | an index "is `u32`" | any integer admitted | `type-system` |
| `STABILITY.md` | match expressions, sum types, records frozen | several specified forms fail in C or miscompile | `adt-patterns-records` |
| `92-ffi.md` §2.6 vs `30-adts-patterns.md` §10 | one fixed ADT layout versus "does not prescribe one fixed ABI" | | `adt-patterns-records` |
| grammar | `->` and `=>` arms, bare capitalized variant patterns, `:=`, `= default` | accepted, undocumented (`10-syntax.md` §1 now admits `->` arms at `da15f551`) | `adt-patterns-records` |
| `stdlib/VERIFICATION.md` | package evidence | 19 packages have no row; one row cites an unrelated test | `stdlib-core` |
| `115-tooling.md:51` | "nothing is written outside the paths a command names or the module cache" | false | `cli-dx` |
| `oak help exit-codes` | statuses | disagree with observed ones | `cli-dx` |
| `STABILITY.md` | marks by surface | no row for the CLI, `import(testing)`, the data model, the C dialect | `cli-dx` |
| `125-verification.md` near line 1027 | an axiom audit | `prove/lean.go` does not perform it | formal-claims review |
| `STATUS.md` rows marked proved | bounds-check elision, borrowing, C arithmetic, rings | Lean models the Go code does not follow | formal-claims review |
| `82-package-semver.md` | visibility | contradicts itself | formal-claims review |
| production plan G9 vs `docs/checklists/performance.md` | whether benchmarks gate CI | contradict | formal-claims review |
| `README.md` "Networking" | "Oak gRPC clients and servers, HTTP/1.1–3, TLS, QUIC" | 487 lines of bindings over Go libraries; reworded and moved to `stdlib/net/*` at head | `lib-networking` |
| spec | `main`'s signature and result | unspecified | `stdlib-hosted` |
| spec and AST | doc comments | no form exists; `oak doc` cannot document a standard-library package; 43% of 1,166 public declarations have a comment | `cli-dx`, `stdlib-core` |

### F5. The change-control mechanism `STABILITY.md` promises does not exist

Severity **high**. Status **CONFIRMED**, unchanged at `da15f551`.

`STABILITY.md:14` defines frozen as: "The surface changes only with a migration note in the owning spec
file's `## Changes` section". `STABILITY.md:15` and `:68` say changes are announced in "the design log".

```
$ grep -l -E '^#{1,3} Changes' docs/spec/*.md | wc -l
0
$ git ls-files | grep -i -E 'design[-_ ]?log'        # nothing
$ git ls-files | grep -i -E '(^|/)(CHANGELOG|CHANGES|HISTORY|RELEASE_NOTES)'   # nothing
```

No spec file has a `## Changes` section, no design log is in the tree (one stray mention, "design log
0080", `60-effects-allocation.md:399`), and there is no changelog. After the snapshot, commits on
`specification` edited `10-syntax.md` §1 (match-arm arrows) and §6 (sum-type declarations), which belong
to two frozen rows, with no note anywhere (`git diff 6152059b origin/specification -- docs/spec/10-syntax.md`).
`docs/RELEASING.md:12-14` leans on the same promise ("the migration note STABILITY requires").

Why it matters: this file is the text of the compatibility promise. A user cannot tell what changed in a
frozen surface between two commits, and the project cannot tell whether it kept its word.

### F6. Verification words mean different things in different places, and `proved` is defined as "Lean checked"

Severity **high** (freeze, and the maintainer's direction). Status **CONFIRMED**.

- `oak prove` verdicts: `decided`, `refuted`, `proved`, `open` (`prove/prove.go:36-40`, `prove/lean.go:21`).
  `125-verification.md:248`: "`proved` | Lean checked the theorem's statement ... The compiler never awards
  this rung on its own". `:598`: "a theorem is not 'verified'".
- Native per-body verdicts: `proven`, `trusted`, `witnessed` (`asm/verify_verdict.go:48-54`); `--verified`
  demands `proven` (README line 193).
- `STATUS.md` legend: P is "stated formal properties are mechanically proved/model-checked", about a model,
  not the implementation.
- `50-borrowing.md`: an index is "proven" when its bounds check is discharged.
- `book/README.md:44-56` uses a third scale: Executed, Proven, Design.

Counts in `docs/spec`: `proven` 527, `proved` 243, `decided` 231, `verified` 138, `validated` 50. `proven`
dominates `94-assembler.md` (322) and `proved` dominates `125-verification.md` (19 to 3), so the two words
are used for two different things one letter apart, and both differ from the P column.

The contract a user needs to read is hard to find: `125-verification.md` (1,468 lines), `126-verification-chain.md`
and `85-discipline.md` are not in the spec index (F7), and there is no guide (F11).

What a native replacement needs here: a definition of `proved` that names the checker's obligations and
not Lean; a `STATUS.md` legend whose M, P and R can be satisfied by statements in Oak (`spec/oak/*.oak`) and
by `oak prove`; and a sweep of the text. Lean is named 621 times in 64 of the 82 spec files, Sail 215 times
in 19, TLA+/TLC/Apalache 55 times in 9, and `docs/spec/README.md:113-115` declares Lean "the primary proof
layer" and TLA+ the tool for temporal properties.

### F7. The spec index lists 44 of 81 documents

Severity **medium**. Status **CONFIRMED**, unchanged at `da15f551` (0 matches for `125-verification`).

`docs/spec/README.md` "Authoritative documents" names 44 files. Two more (`110-testing.md`, `115-tooling.md`)
appear only as unlabeled bullets at the end of the file, after "Proof/code relationship". 35 files are not
mentioned at all, among them `125-verification.md`, `126-verification-chain.md`, `85-discipline.md`,
`55-parallelism.md`, `65-machine-memory.md` through `68-sequential-consistency.md`, `95-extraction.md`,
`114-temporal.md`, `120-io.md`, `121-object-store.md`, `STABILITY.md` and `LEGACY_RECONCILIATION.md`. Full
list: `python3 $WORK/scripts/spec_index.py $REPO`. The index puts `71-codecs.md` after `83-modules.md`. Chapter numbers repeat: 69 (2 files), 91 (9), 94 (15), 95 (2). The index was last
edited 190 commits ago.

There is no reading path for a user. The directory is 41,203 lines; `94-assembler.md` alone is 11,185. The
16 chapters a programmer needs (10, 20, 25, 30, 35, 40, 50, 60, 70, 83, 85, 92, 110, 112, 115, 125) total
about 11,700 lines and are not distinguished from the 66 target, backend and proof chapters.

### F8. Section numbers repeat, and compiler messages cite them

Severity **medium**. Status **CONFIRMED**.

- `20-types.md`: two sections 5.1 (lines 139, 154) and two sections 12 (867 "Formal obligations", 881
  "Refinement types"). `10-syntax.md:69-71` cites "`20-types.md` §12" for `OAK-T0801` and `OAK-T0602`.
- `90-backend.md`: two sections 9 (330, 421) and two sections 10 (355, 584). `10-syntax.md:223` and `:530`
  cite §10 and §9.
- `115-tooling.md`: two sections 4 (132, 142). `94-assembler.md`: two sections 9.x (9536, 9625).
- Out of order: `10-syntax.md` (2d before 2c), `93-simd.md` (6 before 5), `90-backend.md` (9 after 11).

Reproduction: `python3 $WORK/scripts/spec_sections.py $REPO`.

158 string literals in non-test Go cite `docs/spec/<chapter>.md`, about 140 of them with a section number;
34 chapters are cited from Go source overall (for example `(docs/spec/85-discipline.md section 3)` in the
`oak vet` output quoted under "Outside my scope"). The
`docs/` tree is not embedded in the binary and release archives do not carry it, so a user of an installed
`oak` is pointed at a path that exists only in a checkout. See freeze risk 4.

### F9. Legacy documents: 19 files and 8,180 lines at the repository root, 15 without a banner

Severity **medium**. Status **CONFIRMED**.

| File | Lines | Last commit | Banner | In reconciliation table | Referenced from | Recommendation |
| --- | ---: | --- | --- | --- | --- | --- |
| `SPEC.md` | 1,498 | 2026-09-12 | yes | yes | `IMPLEMENTATION_SUMMARY.md`, `TOUR_OF_OAK.md` | move to `docs/history/`; the name invites misuse |
| `ADT_AND_PATTERN_MATCHING.md` | 429 | 2025-12-08 | no | yes | nothing | move |
| `tags_and_phantoms.md` | 739 | 2025-12-08 | no | yes | nothing | move; keep until the attribute syntax is decided |
| `TAGGING_AND_LABELING.md` | 330 | 2025-12-08 | no | yes | nothing | move, same reason |
| `type_universe.md` | 333 | 2025-12-06 | no | yes | nothing | move |
| `INTRUSIVE_STRUCTURES.md` | 243 | 2025-12-05 | no | yes | nothing | move; its benchmark role belongs in an example |
| `borrow_checker.md` | 465 | 2025-12-06 | no | yes | nothing | move |
| `STRINGS_ENCODING_SPEC.md`, `STRINGS_INTEGRATION.md`, `STRINGS_UTF16_UTF32_SPEC.md` | 485 | 2025-12-06 | no | yes | nothing | move |
| `C_BACKEND_SPEC.md` | 836 | 2026-09-10 | no | yes | nothing | move |
| `json_lexer.md` | 1,132 | 2025-12-05 | no | yes | nothing | move, or turn into an example |
| `VARIABLE_SYNTAX.md` | 60 | 2025-12-04 | no | yes | nothing | delete |
| `TOUR_OF_OAK.md` | 1,055 | 2026-09-12 | yes | yes | nothing current | replace (F3), then move |
| `REPL_FEATURES.md` | 148 | 2025-12-04 | no | yes | nothing | move |
| `FEATURES_COMPLETE.md`, `IMPLEMENTATION_STATUS.md` | 20 | 2026-09-07 | yes (pointer stubs) | yes | `TOUR_OF_OAK.md` | delete |
| `IMPLEMENTATION_SUMMARY.md` | 191 | 2025-12-05 | no | yes | nothing | delete |
| `README_old.md` | 216 | 2025-12-10 | no | **no** | nothing | delete |

(`BENCHMARKS.md` is current and referenced; it stays.)

Contradictions with the spec, read directly: `SPEC.md:128-130` "Visibility is Go-style, by capitalization"
and `README_old.md` "a capital letter will indicate a public type" against `83-modules.md` §1 ("never
infers visibility from capitalization"); `SPEC.md:147` `fn main() -> i32` and `:432` `Type::Variant`
against `10-syntax.md` §1; `VARIABLE_SYNTAX.md` "Variables declared without initialization are set to
`NULL`" and "Type checking is not yet implemented" against `10-syntax.md` §2; `borrow_checker.md` promises
"Python-style negative indices"; `IMPLEMENTATION_SUMMARY.md` calls `SPEC.md` a "Complete specification";
`C_BACKEND_SPEC.md` promises "No macro metaprogramming" while the C for the README's five-line `demo.oak`
is 504 lines using `OAK_INLINE` and similar macros.

How far along is `LEGACY_RECONCILIATION.md`: the mapping is complete for 18 of the 19 files; ten conflicts
are recorded as resolved; retirement, its own "Cleanup policy", has happened for 2 files (the two pointer
stubs). The file was last changed 2026-09-09, 1,803 commits ago, and has drifted: its return-syntax
decision contradicts `10-syntax.md` §3 (F4); and of its 11 "remaining unresolved design decisions", at
least four now have chapters (protocol and typestate syntax in `112-protocols.md`, marked stabilizing; FFI
representation in `92-ffi.md`; shift semantics in `10-syntax.md` §3b; `rune`, which its own table row calls
decided).

Why it matters: `SPEC.md`, `C_BACKEND_SPEC.md` and `borrow_checker.md` present themselves as specifications
in the first directory a reader opens. A new user, or an AI agent working in the repository, learns
retired syntax from them, and only four of the nineteen say they are superseded.

### F10. Shell commands: all work; three rough edges

Severity **low**. Status **CONFIRMED**.

| Command | Result |
| --- | --- |
| `git clone --branch specification https://github.com/SCKelemen/oak.git` | not run; URL matches `git remote -v`; the repository is public and `specification` is its default branch (`gh repo view`) |
| `go build -o build/oak .` | not re-run under load; `$OAK` is this build |
| `oak version`, `oak help` | exit 0 |
| `oak build -o build/demo demo.oak`; `./build/demo` | exit 0; exit 0 |
| `oak build --emit-c -o build/demo.c demo.oak` | exit 0 |
| `oak run examples/modules` | **exit 42**, prints nothing |
| `oak run hello.oak`; `oak run hello.oak -- -v` | `hello, world`, exit 0 |
| three `--verified` builds | exit 0; static ELF aarch64, static ELF RISC-V, Mach-O arm64; `./build/demo-macos` exits 0 |
| `oak build --target core/wasm32 -o build/demo.wasm demo.oak` | exit 0, 86 bytes |
| `oak prove laws.oak` | `decided add_commutes`, exit 0 |
| `oak prove examples/verification_quantum.oak` | `oak prove: 9 decided`, exit 0 |
| `oak vet examples/modules`; `oak test --run '^TestEpoch$' examples/time`; `oak test --list examples/testing` | exit 0 |
| `go test ...`, `lake build`, `make -C lib/rpc native` | not run |
| `RELEASING.md`: `oak --version` | `oak version v0.0.0-20261128223123-6152059ba905` |
| `RELEASING.md`: `shasum -a 256 -c SHA256SUMS --ignore-missing` | works (shasum 6.02); replaced by an `awk` filter at head |
| `RELEASING.md`: `git tag`, `git push` | not run |

1. `README.md:67` presents `oak run examples/modules` as "Run a package from the repository". It exits 42
   silently, which reads as a failure. Say so, or make the example print.
2. The first `oak prove` on a machine prints four C compiler warnings (13 lines) from an internal
   `program.c` before the verdict (also in `cli-dx`). Reproduced with a cold `OAKCACHE` and `TMPDIR`, at
   snapshot and head.
3. `RELEASING.md:30` said "The repository has a license. It has none yet; the first public release needs
   one", against the maintainer's decision. **Fixed at head by `e7d4dba0`.**

Also seen, owned by `cli-dx`: with `demo.oak` and `hello.oak` in one directory the file forms work, and
`oak build -o build/pkg .` fails in C with `redefinition of 'oak_main'` while `oak vet .` exits 0.

### F11. Most of the documentation a 1.0 user expects does not exist

Severity **high**. Status **CONFIRMED** by search (`git ls-files` for `CONTRIBUTING`, `CHANGELOG`, `INSTALL`,
`SECURITY`, `book.toml`, `mkdocs.yml`; `gh api repos/SCKelemen/oak/pages` returns 404; the repository has
no homepage URL). Detail and sizes are in section 5.

### F12. Three more document sets are stale and carry no warning

Severity **medium** for `docs/`, **low** for the book. Status **CONFIRMED**. The branch has 2,743 commits.

- `docs/LANGUAGE_MODEL.md` (last changed 2,491 commits ago): 8 of 9 blocks fail; `docs/SYNTAX_DIRECTION.md`
  (2,570); `docs/COMPILER_ARCHITECTURE.md` (2,494) and `docs/COMPILER_API.md` (1,778), which no markdown
  file references; `docs/SEMANTIC_ARCHITECTURE.md` (968): 0 of 5 blocks pass.
  `SEMANTIC_ARCHITECTURE.md:7` calls `LANGUAGE_MODEL.md` "the normative language model", against
  `docs/spec/README.md:3` ("This directory is the normative specification").
- `book/` (17 files, 1,400 lines, last changed 2026-09-07, 2,089 commits ago). It is a conceptual essay on
  hierarchies, not a tutorial, and neither `README.md` nor the spec index links to it. Eight of its nine
  blocks compile. Stale statements: `book/hierarchies/intrusive.md:92` ("`unlink[T, N]` ... does not
  monomorphize yet", though "Generic functions" is a row with ✓ under S, I and T in `STATUS.md` and
  `stdlib/README.md:494` documents reusable intrusive lists over embedded hooks);
  `book/structures/constructing-guarantees.md:182` ("the language's
  future protocol/typestate axis"); `book/README.md` describes Oak as "compilation to readable C, and a
  Lean 4 proof gate".

### F13. `STATUS.md`: 64 of 170 implemented-and-tested rows name no test

Severity **medium**. Status **CONFIRMED**. `python3 $WORK/scripts/status_check.py $REPO`.

191 rows; 170 claim I and T. For 64 of them the evidence cell names no test file and no test function, so
the T mark cannot be checked from the row. They include "ADTs", "Pattern matching", "Exhaustiveness",
"Effects", "C backend", "Generic functions", "Conditionals via `?`". `compiler/status_inventory_test.go`
snapshots row names and marks, not evidence.

Sample of 14 rows across areas; implementation and tests exist for all, with these mismatches:

| Row (line) | Result |
| --- | --- |
| Conditionals via `?` (84); ADTs (133); Exhaustiveness (136); Effects (164); C backend (174); Variadic trailing parameters (177) | implemented and tested (`typechecker/pattern_analysis_test.go`, `compiler/e2e_effects_test.go`, `compiler/e2e_variadic_callable_test.go`, `serialize/golden_cases.go` and 234 golden files, ...) but the row names none of them |
| Effects (164) | one sentence, while the feature now spans `e2e_effects_test.go`, `e2e_effect_rows_test.go`, `e2e_effects_ffi_test.go` |
| ADTs (133) | the row itself says "Old payload/default/tag meanings still need compiler reconciliation", beside ✓ marks and a frozen mark in `STABILITY.md` |
| TLA+ conformance checker (152) | names `protocol_cmd_test.go`, which does not exist; the file is `internal/protocolcmd/protocolcmd_test.go` |
| IO port (155) | cites `docs/notes/oak-requests-2026-09-13.md`, which does not exist (also cited at `121-object-store.md:8`) |
| Unsafe boundary (163) | consistent (I is "partial"; `compiler/e2e_unsafe_block_test.go`, `borrowchecker/unsafe_test.go` exist) |
| Located assertion traps (105); Extent facts (108); Kernels (204); Bounded quantifiers (215); Theorems and `oak prove` (216); `path` package (233) | named files and all named tests exist |

One more dangling reference from the link checker: `126-verification-chain.md:1891` names
`asm/x86_64_verify.go` inside a deferred plan; no such file exists.

Why it matters: the README sends readers to this matrix as "the evidence". A mark that cannot be traced
to a test from its own row is a claim, and 1.0 will be judged on these claims.

### F14. Terms are used inconsistently and there is no glossary

Severity **medium**. Status **CONFIRMED**. `git ls-files | grep -i -E 'glossary|terminology'` finds nothing.

| Term | Observation |
| --- | --- |
| `Option` / `Optional` | `Option[` 38 times in `docs/spec`, 29 in `stdlib/*.oak`; `Optional[` 5 times, all in `75-standard-library.md` and `STATUS.md`, as the architecture's name. README line 221 and two `STABILITY.md` rows call the migration "direction". Known decision (c) |
| view / span / slice | the types are view (`[]T`) and span (`[*]T`); "slice" names the operation (`subslice`, 94 uses; `slice(xs, a, b)` in `50-borrowing.md:239`), is never defined, and the tour's section is "Arrays, Slices, Views, and Spans" |
| package / module | `83-modules.md` defines a module as the `oak.mod` tree and a package as a directory, then §3.5 uses the word `module` to declare a package ("`module name { declarations }` declares the package"); `oak doc` documents "a module or package"; `110-testing.md:439` says "the testing module" |
| effect / capability / authority | "effect" is the clause vocabulary (`60-effects-allocation.md`, 0 uses of "capability"); "capability" appears only in `75-standard-library.md` (12) for values and ports that grant host access; "authority" (286 uses) is the borrow and resource word. The README mixes them ("capability-based IO", "resource parameter authority", "effect clauses") without saying how they relate |
| proved / proven / decided / verified | see F6 |
| `string` / `Str[Utf8]` | `70-strings.md:26` says `string: type = Str[Utf8]`; `Str[` 22 times in the spec, 5 in the book, 0 in `stdlib/*.oak` |
| evidence scales | S/I/T/M/P/R in the spec; Executed/Proven/Design in the book |

Why it matters: the first three rows are names in the language or the library, so they have to be settled
before the freeze; the rest decide whether the frozen reference can be read without the source code.

## 4. Freeze risks

1. **The verdict words of `oak prove` and of native validation.** The command line is a surface (per
   `RELEASING.md:16-17`), so `decided`, `refuted`, `proved`, `open`, `proven`, `trusted`, `witnessed` are
   read by scripts and cannot be renamed after 1.0. Decision: define them without naming an engine, and
   remove the `proved`/`proven` collision. Recommendation: keep the four theorem verdicts; define `proved`
   as "a proof accepted by the checker named in the output"; rename the per-body verdict `proven` to
   `validated`; reserve "verified" for the `--verified` build policy.
2. **`Option` versus `Optional`.** A public type name in every signature. Recommendation: keep `Option`
   (what ships, 29 uses in the library, 38 in the spec) and delete the `Optional` direction from
   `75-standard-library.md`, `STATUS.md:73` and `STABILITY.md`.
3. **The `module` keyword for nested packages** (`83-modules.md` §3.5). After the freeze, "module" means
   both the versioned tree and an inline package forever. Recommendation: spell it `package name { }`, or
   leave nested packages out of the 1.0 cut; decide with the `modules-packages` reviewer.
4. **Spec file names and section numbers are a de facto interface.** 158 message strings cite them (F8).
   Restructuring the spec into a user reference (section 5) breaks those citations, and an installed binary
   cannot follow them today. Decision: choose a stable reference scheme before the reference is
   reorganized: a versioned URL, or `oak help spec <id>` with the text embedded. Recommendation: stable
   section identifiers (not ordinals) plus a versioned site URL printed in messages.
5. **The definition of "frozen" and its change procedure** (F5). The promise's wording becomes part of
   1.0. Recommendation: one `CHANGELOG.md`, a rule that a pull request touching a frozen chapter adds an
   entry, and a CI check for it.
6. **Documented aliases.** Whatever the frozen reference shows as accepted stays accepted. Today the
   chapters show `fn name(...)`, `fn [T] name(...)`, `->` for a declaration's result, and (at head) `->`
   in match arms. Recommendation: the reference documents one canonical form per construct and lists every
   kept alias once, in a compatibility appendix; the rest are removed before the freeze (owned by
   `syntax-frontend`).
7. **A doc-comment form and the output of `oak doc`,** if the API reference is generated from source
   (section 5). Both become surfaces the day they are documented.

## 5. Gaps vs. a 1.0 user's expectations: the minimal documentation plan

Documentation can always be added after 1.0. The parts that cannot wait are the ones that state the
promise (reference, CLI manual, changelog), the gate that keeps them true, and the proving guide, which
the maintainer's direction makes essential.

| | Needed | Exists today | Minimum for 1.0 | Size | Must precede 1.0? |
| --- | --- | --- | --- | --- | --- |
| a | One user-facing language reference | 82 spec files, 41,203 lines; index covers 44 of 81; 16 user chapters (about 11,700 lines) mixed with 66 target and proof chapters; 39% of blocks pass `vet`; no grammar | A four-part index (language; library and tools; targets and backends; evidence and proofs). The 16 chapters cleaned: normative text first, provenance (pilot names, dates, Go file names; `125-verification.md` alone cites 20 Go files and 87 Lean names) moved to notes; a grammar appendix; examples under the gate | L | yes |
| b | A tutorial | `TOUR_OF_OAK.md` (stale); `book/` (conceptual, stale in places, unlinked) | A new tour of 12 to 15 short chapters, about 1,500 to 2,000 lines, every block compiled: first program, values, functions, `?`, records, sum types and matching, arrays/views/spans and borrowing, generics and shapes, effects and discipline, modules, the library, testing, proving, C interop, targets | M | yes |
| c | A standard-library API reference generated from source | `stdlib/README.md`, 1,737 hand-written lines; `oak doc` cannot document a library package; no doc-comment form; 43% of 1,166 public declarations commented | A doc-comment form; `oak doc` for every package with Markdown or HTML output; every public declaration of the v1 package cut commented, enforced in CI | L | yes for the comment form and the lint; the rendered site can follow |
| d | Installation and getting started per operating system | README: build from source with Go; `RELEASING.md` has a checksum line | `docs/install.md`: macOS arm64, Linux arm64, WASI toolchain, from source, prerequisites per route, first program, test and proof, uninstall; run in the release workflow | S | yes, with the first tag |
| e | A tooling manual | `115-tooling.md` (168 lines); `oak help`; `testrunner/README.md` (142), `editors/vscode/README.md` (19), `playground/README.md` (107); `oak help environment` lists 13 variables while the binary reads about 40 (`cli-dx`, `compiler-pipeline`) | A command reference generated from the command tree with a drift check; pages for build and targets, caches and environment, exit codes, testing, formatting, editor support, module commands | M | yes: the CLI is frozen |
| f | Migration notes and a changelog | none (F5) | `CHANGELOG.md` from `v0.1.0`; one page "moving old source to 1.0" (`fn` forms, arm arrows, `Option`, conversions); release-note template | S, then continuous | yes |
| g | A guide to proving with Oak | none; `125-verification.md` and `112-protocols.md` are contracts, not guides; README has 12 lines | "Proving with Oak", about 800 to 1,200 lines: stating a theorem; what each verdict means and does not mean; the discharge ladder and its budgets; reading a counterexample; quantifiers; laws; protocols with invariants, fairness and liveness; `--verified` builds and per-body verdicts; the trusted base, stated as a table; expected speed; a page for readers coming from TLA+, Lean, Stateright and Sail. Ten or more examples proved in CI with the expected verdict asserted | M now; L as native replacements land | yes |
| h | A contribution guide | none; 10 lines in the README; `docs/checklists/` (2,333 lines) | `CONTRIBUTING.md`, about 200 lines: build, test tiers, how a feature lands (spec, code, tests, status row), golden regeneration, review checklists, conventions | S | no |
| i | A website | none; no GitHub Pages; the playground is a local prototype | A static site built in CI from the same Markdown, versioned by tag, with a link check | M | no, but soon after |
| | A glossary | none | one page, about 60 terms | S | yes (it fixes names) |

Rough total for the items marked "yes": two L, three M, four S, and they depend on decisions (questions 1
to 5 in section 8).

## 6. Debt and maintainability

- 289 markdown files, 87,465 lines; tests cover about ten code blocks; `docs_tables_test.go` checks only
  that spec tables are rectangular.
- Normative chapters interleave rules with history. Provenance markers (pilot names, "ask 7", "finding
  F21", dates) and Go file paths sit inside rules: `50-borrowing.md` and `92-ffi.md` have nine such markers
  each; `10-syntax.md` cites `compiler/try.go`, `parser/return.go`, `compiler/closures.go` in normative
  paragraphs.
- `STATUS.md` rows are single table cells up to several thousand characters, so a change to one fact is an
  unreadable diff, and 64 rows name no test (F13).
- The spec index, section numbers and chapter numbers are maintained by hand and have all drifted (F7, F8).
  `scripts/spec_index.py` and `scripts/spec_sections.py` in `$WORK` are 30 and 45 lines and could become
  the tests DOC-04 asks for.
- Two evidence scales (spec and book) and two status documents of record (`STATUS.md`, `stdlib/VERIFICATION.md`).
- 19 legacy files at the root make the first directory listing misleading (F9).
- Example blocks are written in three styles (top-level statements as in a REPL, declarations, complete
  programs) with no marker saying which; 15 of the 16 build failures in F1 come from the first style.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| DOC-01 | Compile every documentation example in CI | F1, F2 | A Go test (grown from `typechecker/spec_syntax_docs_test.go`) walks every fenced block in `README.md`, `docs/**`, `stdlib/*.md`, `book/**` and the tour. Info strings: `oak` must pass `oak build --emit-c` and a C syntax check, and run with status 0 when it has a `main`; `oak fragment` must check after the context named beside it; `oak reject=OAK-Xnnnn` must fail with that code; `oak-sketch` is unchecked and rendered with a caption. Zero unannotated blocks; `vet` alone is not accepted as the check | M | P0 | duplicate-definition and unknown-type fixes (`cli-dx`, `type-system`) |
| DOC-02 | Correct the twelve groups of wrong examples | F2 | Each block in the F2 table compiles under DOC-01 or is retagged `oak-sketch` with a sentence saying it is direction | S | P0 | DOC-01 |
| DOC-03 | Replace `TOUR_OF_OAK.md` with a compiled tour | F3 | `docs/tour/` with 12 to 15 chapters; every block passes DOC-01; README links to it; the old file leaves the root | M | P0 | DOC-01 |
| DOC-04 | Complete and test the spec index | F7, F8 | The index lists every file in `docs/spec` in four parts; a test fails when a file is unlisted, an entry is missing, a chapter has two headings with one number, or a cited section does not exist; the layout diagram matches `spec/` | S | P0 | |
| DOC-05 | A user-facing language reference | gap a | The 16 user chapters carry no Go path or pilot provenance in normative paragraphs; each section shows its stability mark; a grammar appendix exists (`syntax-frontend` SF-05); all examples pass DOC-01 | L | P0 | DOC-01, DOC-04, questions 1 to 5 |
| DOC-06 | Make the change-control promise real | F5 | `CHANGELOG.md` with an Unreleased section; CI fails a pull request that changes a chapter marked frozen without a changelog entry; `STABILITY.md` points at the changelog, cites `83-modules.md` §6.6 for derive, and gains the rows `cli-dx` lists | S | P0 | |
| DOC-07 | Retire the legacy corpus | F9 | The root holds `README.md`, `BENCHMARKS.md`, `CHANGELOG.md`, `CONTRIBUTING.md`; 14 files move to `docs/history/` with a three-line banner naming the successor; 5 are deleted (`VARIABLE_SYNTAX.md`, `FEATURES_COMPLETE.md`, `IMPLEMENTATION_STATUS.md`, `IMPLEMENTATION_SUMMARY.md`, `README_old.md`); `LEGACY_RECONCILIATION.md` is brought up to date or folded into the history index | S | P0 | DOC-03 for the tour |
| DOC-08 | "Proving with Oak" guide | F6, gap g | The guide exists with the contents in section 5; ten or more examples run under `oak prove` in CI with the expected verdict asserted; `125-verification.md`, `126-verification-chain.md` and `112-protocols.md` are in the index | M | P0 | question 1, DOC-01 |
| DOC-09 | Glossary and a terminology lint | F14, F6 | `docs/spec/GLOSSARY.md` defines the terms in F14 and F6; a test rejects, inside `oak` blocks and prose, the spellings the decisions retire (`Optional[` or `Option[`, lowercase `bool`, `Type::Case`, `fn name[`) | S | P0 | questions 1 to 3 |
| DOC-10 | Generated standard-library reference | gap c | `oak doc --package <p>` works for every library package and emits Markdown; every `pub` declaration in the v1 cut has a doc comment (CI lint); `stdlib/README.md` becomes an overview | L | P0 | doc-comment form (`cli-dx`), the v1 package cut |
| DOC-11 | Install and first-steps guide | gap d | `docs/install.md`; its command sequences run in the release workflow on both ARM64 hosts | S | P0 | first tag |
| DOC-12 | Tooling manual with a generated command reference | gap e | `docs/cli/` generated from the command tree; CI fails on drift; eight hand-written pages; `115-tooling.md` has unique section numbers and line 51 is corrected | M | P0 | `cli-dx` decisions |
| DOC-13 | `STATUS.md` evidence audit | F13 | Every row with ✓ under T names at least one existing test; `status_inventory_test.go` also checks that named files, tests and Lean modules exist; the two dangling references are fixed | M | P1 | formal-claims review |
| DOC-14 | README corrections | F10, F4 | The exit status of `oak run examples/modules` is stated or zero; the `int`/`uint` paragraph and "nominal records" follow the `type-system` outcome; links to tour, install and proving guide; a test checks that each command and flag in the README's `sh` blocks exists | S | P0 | DOC-03, DOC-08, DOC-11 |
| DOC-15 | `CONTRIBUTING.md` | gap h | Present and linked from the README | S | P1 | |
| DOC-16 | Documentation site | gap i | Built and link-checked in CI; published per tag; messages can cite its URLs (freeze risk 4) | M | P1 | DOC-04, DOC-05 |
| DOC-17 | Refresh or retire `docs/` architecture documents and the book | F12 | Each of the five `docs/*.md` files and `book/` either passes DOC-01 and is linked from the index, or moves to `docs/history/` | S | P1 | DOC-01 |
| DOC-18 | Engine-neutral verification text | F6 | `docs/spec/README.md` no longer names Lean as the primary layer; the `STATUS.md` legend admits Oak-native statements and proofs; a list of the 64 files naming Lean, with the claim each rests on, is kept beside the native-replacement plan | M | P1 | the native-replacement roadmap |

## 8. Open questions for the maintainer

1. **What do `proved`, `proven`, `decided` and "verified" mean in 1.0, given that Lean is to be replaced?**
   Recommended: freeze the four theorem verdicts with engine-neutral definitions, rename the per-body
   `proven` to `validated`, keep "verified" for the build policy only (freeze risk 1).
2. **`Option` or `Optional`?** Recommended: `Option`; drop the migration.
3. **Does `module name { }` stay as the spelling of a nested package?** Recommended: no; use `package`, or
   defer the feature.
4. **Is the specification the user's reference, or will there be a second document?** Recommended: one
   text, reorganized into four parts with stable section identifiers; a second reference would drift the
   way the tour did.
5. **How should compiler messages refer to the specification** once it is reorganized and shipped binaries
   have no `docs/` directory? Recommended: stable identifiers and a versioned site URL.
6. **Legacy documents: move or delete?** Recommended: move 14 to `docs/history/` with banners, delete the
   five that hold nothing unique.
7. **Which aliases does the frozen reference document** (`fn` forms, `->` results, `->` arms)? Recommended:
   one canonical form each and a short compatibility appendix; decide with `syntax-frontend`.
8. **Where does the changelog start?** Recommended: at `v0.1.0`, with one "before the first tag" entry that
   lists the syntax a pre-tag user must change.
9. **Does the book stay?** Recommended: keep it as "Concepts" after a refresh of its three stale
   statements, linked from the index; it is not the tutorial.

## Outside my scope

- **`oak vet` accepts files `oak build` rejects.** 16 of the 71 vet-clean documentation blocks: 15 with
  `OAK-T0501` (`x := u32(0)` or a call as a top-level initializer) and one with `OAK-T1501`
  (`big: int = 16rFF_FF_FF_FF`; `type-system` has this one). Reproduction:
  `printf 'x := 16rFF_FF_FF_FF\n' > b.oak; oak vet b.oak` exits 0; `oak build --emit-c -o b.c b.oak` prints
  `error[OAK-T0501]: 1:1: global x needs a type annotation for static storage`. Head: same.
- **A Go type name in a user diagnostic.** Vetting `83-modules.md` §3.5 as a single file prints
  `error[OAK-T0000]: [type error] unknown statement type: *ast.ModuleDeclaration`
  (`$WORK/blocks/docs_spec_83_modules_md/L0174`). Head: same.
- **Errors located in synthesized code.** `derive.test_generate` without `import(testing)`
  (`testrunner/README.md:86`, `110-testing.md:702`) reports
  `__derive_test_generate_Cmd:0:58: undefined variable: test_range`.
- **The unknown-type fallback produces misleading errors.** `40-records.md:333` with `Ring` undeclared:
  `offset_of: tagged union Ring has the fields tag and payload`.
- **`oak vet .` on a user package prints warnings about the standard library's own loops**
  (`warning[OAK-D0103]: stdlib.oak:830:5: loop in id_pool_allocate has no statically evident bound`),
  seen in a directory holding only the README's `demo.oak` and `hello.oak`.
