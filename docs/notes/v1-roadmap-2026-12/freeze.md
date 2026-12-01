# The language freeze: what remains

Stream **freeze**: the road map's workstream L (rows L1 to L11), gates G19 (decided surface) and G5
(compatibility), the 26 work items of the report `language-design-freeze` (LDF-1 to LDF-26), and the decision
register: the road map's section 6 (Q1 to Q37) merged with every report's questions for the maintainer.

Tree: `specification` @ `98c4b0fb3` (`S/perf2/snapshot`), compiler `S/bin/oak-perf2`. Scratch:
`S/roadmap/freeze-work/`. `S` is
`S`.

**Status of this file: complete** (2026-12-01). Sections 1 to 8 in the brief's shape; the decision register
is section 5.

## 1. Finish line

What must hold at v1.0 for this stream, in the road map's words and made checkable.

**G19 Decided surface.** "The decision register (§6 and the review) is closed. One grammar is normative and
the parser accepts no other. Future words are reserved. A feature gate and an enforced language version exist.
`STABILITY.md` has a row for every surface and no row contradicts behavior." Checkable as six conditions:

| # | Condition | Check |
| --- | --- | --- |
| G19.1 | The register is closed | Every row of section 5 of this file is DECIDED or OVERTAKEN, each with a commit or a dated statement of the owner. |
| G19.2 | One normative grammar | `10-syntax.md` holds a lexical grammar, an EBNF and one precedence table; a test derives the parser's accepted productions and fails on one the grammar lacks; `compiler/syntax_contract_test.go` has no `compatibility` row; `oak fmt` output is a fixed point for every file in the tree. |
| G19.3 | Future words reserved | A declaration named by any word of the reserved list is a coded error; the list is in `10-syntax.md`; a test holds the list and the scanner's table together. |
| G19.4 | A feature gate | A surface marked experimental is refused without an opt-in in `oak.mod` (or a flag for a single file), by a stable code; `oak vet` lists what a build uses. |
| G19.5 | An enforced language version | A module whose `oak` line is newer than the toolchain is refused with a message that names both versions; `oak mod init` writes the toolchain's version. |
| G19.6 | `STABILITY.md` complete and true | A row for every surface a program can write; a test fails when a row has no conformance file or when a gate name is missing; no row marked frozen has an open defect in the reverify tables. |

**G5 Compatibility.** "G19, plus a `## Changes` rule enforced in CI." Checkable: a change to a file that a
frozen row of `STABILITY.md` names fails CI unless the same change adds an entry under that chapter's
`## Changes`; release notes and an API snapshot of the standard library are committed per release and compared.

**The release candidate** (road map section 5): "used by Oak OS and the database for one cycle without a change
to a frozen surface".

**Explicitly after 1.0** (additive, so they need not gate): `for` loops, `continue`, compound assignment
(LDF-24); stored closures (LDF-25); contracts, loop invariants, ghost code and quantifiers over large domains
(LDF-26, stage C3 of workstream C where Q1 leaves it); tuples, named and default arguments, raw pointers,
threads; field parameters, a prefetch hint and const-length spans (L11's second sentence). Each is additive
only if the words and tokens it needs are reserved at 1.0, which is why L1 is first.

## 2. Where it stands at `98c4b0fb3`

None of G19's six conditions holds. What changed since the review is beside the freeze, not in it: the fix
effort closed the soundness holes whose repair would have been a breaking change later (the signed index,
the refined literal, unknown type names, duplicate declarations, the two meanings of `int` between `oak prove`
and `oak build`), and every syntax error now has a code and a place. The freeze itself has not started: no
word is reserved, no spelling is removed, no gate or version check exists, and `STABILITY.md` marks the same
seven rows frozen. Every one of the eleven rows of workstream L waits on at least one decision of the owner,
so the stream's critical path is the decision register (section 5), not code. The three rows the road map
put in v0.2 because "each later release makes them dearer" (L1 to L3) are all open.

**Counts.** Items listed: 40 (rows L1 to L11; LDF-1 to LDF-26, of which 13 are inside an L row; 3 added in
section 3 as X1 to X3). DONE 0, PARTLY 15, OPEN 20 (3 of them after 1.0 by design), DECISION 5, OBSOLETE 0,
NOT DETERMINED 0. No row is done in full; 19 parts of rows are (section 7). The decision register (section 5)
holds 424 questions (the road map's 37, the reviews' 363, and 24 raised this week) merged into 181 rows; its
counts are in section 5.1.

**Method.** State is from the tip compiler (`S/bin/oak-perf2`, 98c4b0fb3) on the review's probes
(`R/probes/language-design-freeze/p/`, cited as `q05`) and on seven new ones
in `S/roadmap/freeze-work/p/` (cited as `z01` to `z07`), one build at a time, and from reading the snapshot.
The verifiers' table at `712782a3` (`reverify-2026-11-30/verify-stdlib.md`, rows `language-design-freeze` F1
to F7) agrees with every run here.

**G19, one sentence.** Not met in any part; the pieces that exist are listed below.
**G5, one sentence.** Not met: `CHANGELOG.md` exists and `STABILITY.md` defines "frozen" by it, but no rule
in CI ties a change to an entry, and there is no API snapshot, release-notes directory or change process.

### 2.1 What of G19 exists at the tip

| Condition | Holds? | What exists | Evidence at `98c4b0fb3` |
| --- | --- | --- | --- |
| G19.1 The register is closed | No | Section 6 of the road map holds Q1 to Q37 with recommendations and no answers. Two are implemented and wait to be ratified (Q2; the annotated half of Q4). | Section 5 of this file |
| G19.2 One normative grammar | No | Syntax errors carry a code and `file:line:col` (`OAK-P1001` to `OAK-P1007`; #871, #907). A file holds declarations only (`OAK-P1007`, #1054). REPL directives are refused in a file (`OAK-P1003`, #871). 96 syntax fixtures, each classified. `docs_spec_integrity_test.go` compiles fixed spec examples and holds section headings unique. | `docs/spec/10-syntax.md` (1,200 lines): no hit for `EBNF`, `::=`, "precedence table", "lexical grammar"; sections run 2, 2a, 2b, 2d, 2c, 2e; "The parser also accepts `->` in a match arm for compatibility" (§1). Probes: `f05` (seven spellings of one function) exit 7; `f02` (`->` arm), `f03` (bare variant) exit 2; `g14` (`Less := 5`, `One: 1`) exit 1; `z06` (`x: i32 = 1 y: i32 = 2` on one line) is accepted. `compiler/syntax_contract_test.go`: 9 `syntaxCompatibility` rows, 56 canonical. `oak help fmt`: `-l`, `-w` only. |
| G19.3 Future words reserved | No | `@` is not a token, which reserves it in effect; nothing states it. | `token/token.go`: the same 15 keywords. `q05` (a function `if`, variables `for else continue match let const mut loop in`) exit 55; `q06` (`theorem where requires ensures invariant ghost lemma async await yield …`) exit 136; `z01` (`my__name`, a local `return__value`) exit 0; `z07` (types `u5` and `bits`, a function `spawn`) exit 0. `h04`: `OAK-P1005: h04_attr.oak:3:1: @`. |
| G19.4 A feature gate | No | Nothing. | `m2`: `OAK-M0112 … oak.mod:3: unknown directive "experimental"`. `grep -i experimental` over `compiler`, `modules`, `parser`, `typechecker`, `internal/modcmd`: two code comments. |
| G19.5 An enforced language version | No | The `oak` line is parsed and validated. | `m1` (`oak 99.0.0`) builds; `m3` (no line) builds. `modules/manifest.go:147-153` is the only place `Manifest.Oak` is named. `internal/modcmd/manifest.go:44` writes the constant `oak 0.1.0`. |
| G19.6 `STABILITY.md` complete and true | No | A test ties each row to an evidence file and each evidence entry to a row (`compiler/source_surface_contract_test.go`, `TestSourceSurfaceInventoryHasStrongestEvidenceLane`). Rows added since the review: the CLI, the testing library, the language server, the data model, eight library packages. | 46 rows: 7 frozen, 32 stabilizing, 7 direction. No row names `while`, `defer`, function literals, operators, the pipeline, interfaces, methods, `unsafe`, the entry point or layout blocks; `theorem` and `quantifier` appear once, inside the protocols row. The seven frozen rows are the review's seven, the views-and-spans row among them. No sentence on soundness fixes. |
| G5 A `## Changes` rule in CI | No | `CHANGELOG.md` (133 lines, one "Unreleased" section); `STABILITY.md` defines frozen and stabilizing by it. | No file under `.github` names `CHANGELOG` or `## Changes`. No `docs/releases`, no `docs/process`, no committed API snapshot, no workflow that runs `oak mod diff`. |

## 3. Remaining work

State is one of PARTLY, OPEN, DECISION. "Waits on" in the Depends column names rows of section 5. Sizes are
the road map's. Rows are in the order of section 4. An LDF item that is a source of an L row is inside that
row; the LDF items that belong to another stream's row are listed after L11 under their own id, with the road
map row in the Source column, so that they merge with that stream.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| X1 | Close the decision register | G19 condition 1; not in section 4 of the road map | DECISION | The owner answers the rows of section 5 in the order of 5.2; each answer is recorded in the road map's section 6 with the date, and the chapter's "not settled" sentence is replaced. 17 such sentences stand in eight chapters today (`10-syntax.md:925,982`; `20-types.md:442,548,713`; `30-adts-patterns.md:109,168`; `40-records.md:582,711`; `50-borrowing.md:421`; `83-modules.md:185`; `90-backend.md:464,543,839,900,990`; `112-protocols.md:911`). | S per sitting, five sittings (5.2) | none | Every row of section 5 is DECIDED or OVERTAKEN with a commit or dated statement; `grep -n "not settled\|not decided\|not yet normative\|if supported\|later finalized" docs/spec/{10,20,30,40,50}-*.md docs/spec/83-modules.md docs/spec/90-backend.md` is empty | — |
| X2 | Put this week's decisions into the road map | The fix ledger, the prover session and the library session (5.4) | OPEN | 24 decisions raised since Q37 was written are in no section of the road map: N1 to N16, P1, P2, LB1 to LB6 of 5.4. Two more that the stream's first rows wait on were never in section 6: W1 (which words are reserved) and V1 with V2 (what the `oak` line means; which surfaces are experimental). | S | none | Section 6 of the road map has a row for each | The coordinator's notes for #1145, #1137, #1150 and #1170 are queued behind their merges |
| L1 | Reserve future words, the proof words, `__`, `@`, the width names and the concurrency words | LDF-1, RL-2, TP-11, SF-12, SF-13, ISA-01, CS-03 | OPEN | All of it. One list in `10-syntax.md`; the scanner rejects each word as a declared name with one code; `__` inside a user identifier is rejected; `u<N>`, `i<N>` and `bits` cannot be declared; the names of builtins cannot be declared (Q23). At the review no file used any of the words as a name. At the tip six declarations do, in five files: a public function `yield` (`stdlib/syncnative.oak:48`, from the `sync` package of this week), a local `match`, two parameters `loop`, a parameter `invariant` (`stdlib/testing/laws.oak:606`), a local `assume` (`prove/solver/lower.oak:4100`). `bits` is a parameter or field name on 131 lines and a package (`stdlib/bits.oak`), so it can be reserved in type position only (grep over the 595 `.oak` files of `stdlib`, `lib`, `examples`, `spec`, `prove`, `benchmarks`, `regressions`). | S | W1 (the list), Q23 | `q05`, `q06`, `z01`, `z07` fail with the reserved-word code; a test holds the list in `10-syntax.md` and the scanner's table together; the six declarations are renamed and every other `.oak` file in the tree builds unchanged | — |
| L3 | Feature gates and an enforced language version in `oak.mod` | LDF-9, LDF-10, MP-08 | OPEN | All of it: a table of surfaces and marks in the compiler; `experimental <name>` in `oak.mod` and `--experimental` for a single file; a coded error without it; `oak vet` lists what is used; the `oak` line required, written by `oak mod init` from the toolchain, and refused when newer than the toolchain; `edition` and `toolchain` reserved as directives. | M | V1 (what the line means), V2 (which surfaces are experimental), V3 | `m1` is refused with both versions named; `m2` builds with a note; `c15` without the line fails with the gate's code; a test fails when a gate name is absent from `STABILITY.md` | — |
| L2 | One grammar: a statement separator; superseded spellings removed with a fixing formatter; a normative lexical grammar, EBNF and precedence table; file scope holds declarations only | SF-01, SF-04 to SF-10, SF-14, LDF-3, LDF-14, LDF-18, APR-12, DG-11, DS-15, ECH-10 | PARTLY | Done: file scope (SF-04, DG-11, ECH-10). Left: the separator (SF-01; `z06`, `n04`); numeric literal rules (SF-06: `1u32` is two tokens, `017` is decimal, `0o17` is `0` then `o17`); source text policy (SF-07, not re-run); removal of the spellings of GR1 with a rewrite (`oak fmt --fix` or a fix command) and the six stale examples (still present); layout blocks in or out (GR2); the line-break rule (SF-10); variant capitalization (SF-14, LDF-14: `f08` still accepts `color: type = red \| green`); grammar corners (DS-15); the written grammar (SF-05, LDF-18). | M, and L if the fixing formatter is the full formatter of SF-17 | Q5, GR1 to GR10; L1 first, so that removed spellings and reserved words are one migration | `parser/statement_separator_test.go` of SF-01; no `syntaxCompatibility` row in `compiler/syntax_contract_test.go`; `10-syntax.md` holds an EBNF and one precedence table and a test parses every `oak` block of `docs/spec`; `oak fmt -l stdlib lib examples` is empty | #1145 (every diagnostic has a place) touches the same messages, not the grammar |
| L4 | One integer default; the machine-sized names decided; the index rule; constant overflow | LDF-5, TS-01, TS-04, TS-12, CB-07, targets T1, T2, DH-05, ECH-3 | PARTLY | Done: a proof and a build agree on `int` (#904; `z03` is `decided` and `b03` exits 1); annotated `int`, `uint`, `uptr`, `byte`, `rune` build (`f0d3dbc5`; `b02`, `u01` exit 0); the signed-index hole (`b13` traps). Left: `x := 5` is an `int` that is not an `i32` (`b01`); `int(5)` and `uint(5)` pass `vet` and fail in the C compiler (`z05`); any integer type indexes (`b08`); `x: u8 = 200 + 100` is 44 (`b07`); the data-model row of T2; the length rule (Q29). | M | Q4, I1 (index), I2 (constant overflow), Q29, N8, N15, Q36 | TS-04's: either `x := 5; twice(x)` for an `i32` parameter is accepted or the literal is refused with a fix-it; `z05` builds or is an Oak diagnostic; `b08` is refused for the signed index; `b07` is an error; one sentence each in `20-types.md` and `25-type-inference.md` | #1170 (array lengths of 2^32 and more) is in the merge gate |
| L5 | Core types as language items, found by identity; the `Option` rename settled before `try` freezes | LDF-4, SC-02, DS-13 | OPEN | All of it. `try` reads `Result[…]` or `Option[…]` as spelled (`i02`, `i03`); a user's own `Result` works with `try` (`w01` exit 52); `u32_checked_add` with no `Result` declared passes `vet` and fails in C (`i04`); `Option` conflicts with a library export under `import(std)` (`i05`). `Ordering` exists as a core type (`84-cmp.md`). In `stdlib/*.oak`: 64 uses of `Option`, 1 of `Optional`. | M | CT1 (the name), CT2 (which names the language owns); S1 of stream S | LDF-4's: the four names resolve by declaration identity without an import; `i04` builds or is an Oak diagnostic; a user declaration of one of them is an error | — |
| L6 | Results that must be used | LDF-6, crypto C3 | OPEN | All of it. `h06` builds in the default and the strict profile and `oak vet` records nothing. The road map's landed log counts 49 statements in the tree that the rule would report, none without an effect. | M | U1 (every non-unit result, or `Result` and marked functions) | `h06` prints two `OAK-D0104` warnings and fails under `--profile strict`; `_ =` silences; the standard library builds clean | — |
| L7 | Interfaces and receiver methods gated or finished; declared constraints on public generics | LDF-8, SC-10 | OPEN | All of it. `c08`, `c09`, `c15`, `c16` fail as in the review, with new wording (`no method or function m for T`). Searching takes a comparator since `dd41df20`; sorting has none: a sort of a record with an `operator(<)` works (`r01` exits 40), and without one the errors are still reported inside `<stdlib>/sort.oak` (`r02`). | M | M1 (the 1.0 polymorphism model); L3 if gated | Either the four probes build and run with a test whose generic body calls the method, or all four fail with the gate's code; SC-10's: a sort of a record without an ordering is one error at the user's call | #1137 (generic bodies with a function literal, a quantifier or `T.Variant(v)`); `sam/elements-and-arguments` |
| L8 | The execution model stated as single-threaded; atomics in a compiler-known library | CS-03, CS-04 | PARTLY | Done: a qualified `atomic` package exists (`89-atomic.md`, a stabilizing row). Left: no chapter states single-threaded execution or what foreign threads and interrupt handlers may share (`grep -i single-threaded` in `55`, `65`, `66`: no hit); `spawn`, `async`, `await`, `yield` are not reserved (L1), and `syncnative.yield` is now a public function; whether the flat `atomic_*` names go (CS-04's second half). | S | RT3 (thread model), RT4 (flat names) | CS-03's and CS-04's | The library session's `sync` package raises the question in practice |
| L9 | The entry point, traps and exit status specified | LDF-13, hosted H2, WASM-06 | PARTLY | Done: `90-backend.md` §3a; a missing `main`, a `main` with parameters and a result the entry code cannot return are `OAK-C0201` to `OAK-C0203` (#869; `g11`, `g08`). Left, and written as undecided in §3a: which result types 1.0 keeps (`g09` `Bool` exits 1, `g10` `u64` exits 2), and the status range (`g07` 300 exits 44, `g13` 256 exits 0); what a trap promises (RT1); what exhausting the stack means (N4). | S | RT2 (`main`), RT1 (traps), N4 | H2's: an e2e test pins that 256 cannot exit 0; WASM-06's: exit codes 0, 42, 300 and -1 compared natively and under Wasmtime | #1150 (stack probes) landed tonight as `31ac9122` and left N4 |
| L11 | The requests from library work that shape signatures | Requests R1 to R10, SC-04, SC-15, NET-02, BO-2 | PARTLY | Done: a span lent as a view (`view(s)`, `f0d3dbc5`; `z04` exits 10; the implicit form is still refused, `k07`); region contracts of function values (borrowing F3 is FIXED at `712782a3`). Left: a mutable borrow of one record (request R10); function values that read the caller's storage (request R4); an index type bound to its array (request R8); callback effect contracts (NET-02: handler rows widened by `6ba124e4`, no rule written); a comparator or key for sorting (SC-15). | M | O1 (one-element span or a parameter mode), K1 (callback effects) | SC-04's, NET-02's, SC-15's | `sam/view-slice-owner` (the owner of an inline sliced view) |
| L10 | `STABILITY.md` rewritten with a row per surface; undecided text removed; a change log with a CI rule; API snapshots and release notes as a compatibility gate; a change process for 1.x | LDF-11, LDF-12, DOC-06, APR-15, BO-11, PE-11, TP-09, CIR-13, RH-14 | PARTLY | Done: `CHANGELOG.md` and the reference to it; rows for the CLI, the testing library, the language server and the data model; the row-to-evidence test; unique section numbers in `20-types.md`. Left: rows for the language surfaces of 2.1; the six frozen rows demoted or their conditions written (BO-11: the views-and-spans row is still frozen); the soundness sentence (V4); `theorem`, refinements, quantifiers, laws and the `oak prove` contract (PE-11, TP-09); the hedged sentences of LDF-12 (five of the review's remain, twelve "not settled" were added); the CI rule; committed API snapshots and `docs/releases/<tag>.md` (CIR-13); `docs/process/changes.md` (RH-14). | S for the document, M for CIR-13, M for RH-14 | V4, V2, V1; last, because it records the other rows | DOC-06's, CIR-13's, RH-14's; the test of 2.1 extended to fail on a surface without a row | The owner's direct pushes this week: a changelog, a spec index and glossary, each with a test |
| LDF-2 | Messages for words from other languages | Road map T3 | PARTLY | Done: codes and places (`a02`: `OAK-P1005: a02_for.oak:3:13`); no REPL text in a file's errors. Left: the message. `if` is "undefined variable: if" (`a01`), `continue` the same (`a03`), `for` prints `..`, a character literal prints `'` (`b12`), `+=` is "expected an expression, found '='" (`n08`). | S | L1 | One diagnostic that names the Oak spelling for each of `a01`, `a02`, `a03`, `n08`, `b12`, `f10`, `a05` | #1145 |
| LDF-7 | Tail calls decided at compile time | Road map A11 | PARTLY | Done: the conditional shape is lowered (`j03` exits 0 at `--opt 0`; it was 139). Left: cycles the backend does not lower (Q25); the note of `OAK-D0101` still says "the strict profile requires" in a default build (`j02`). | S | Q25, ED4 (non-tail recursion absent from 1.0) | No accepted program records `OAK-D0102`; the note names the profile in force | — |
| LDF-15 | No checker-accepted form may fail in the C compiler | Road map A13 | PARTLY | Done: a function-typed result builds (`c04` exits 5); a failing `static_assert` is `OAK-R0302` (`d12`); a redeclared builtin builds (`q04`, by Q23's present rule). Left: `i04` and `z05` reach the C compiler (L5, L4); a payload default is accepted and ignored (`g03`); `UserId: type = u32` is accepted and no value of it can be made (`f07`, `g04`). | S | Q4, CT2, GR1 | `i04`, `z05`, `g03`, `f07` each end in an Oak diagnostic or a running program | `sam/elements-and-arguments` closes other leaks of the same gate (G12) |
| LDF-16 | Proof-surface rules | Road map C0 | OPEN | All of it: `125-verification.md` has no sentence on a specification context or on which theorems may be called; `oak help prove` still reads "decided, proved by Lean, refuted, or open"; the quantifier's two meanings (run time and proof) stand in `10-syntax.md` §3e. | S | Q3, Q2 (ratify), P1 (a kind word for invariants), L1 | LDF-16's | The prover session (statuses and `--json`) |
| LDF-17 | `static_assert` decided by Oak, over named constants too | Road map B6 | PARTLY | Done: Oak decides it on every lane (#886; `d12`). Left: a named constant is refused (`d13`: `OAK-T0000 … must be a compile-time constant over size_of/align_of/offset_of, literals, and operators`). | S | none | `d13` builds | — |
| LDF-20 | Small reconciliations of the specification and the checker | Not in section 4 | OPEN | A unit value `()` does not parse (`n03`); `20-types.md` §11.1 and §11.3.4 against `b04` and `b15` (Q36); the message for a named constant as an array length (`d09`) and for a runtime string `+` (`d02`). | S | Q36 | LDF-20's | — |
| LDF-21 | Close #48, #80, #110; rewrite #50 | Not in section 4 | OPEN | All six issues the review named are open and untouched since September (`gh issue view`, 2026-12-01: #48, #50, #80, #107, #110, #113). | S | none | The tracker matches `k01` to `k04` | — |
| LDF-22 | Documentation comments | Road map S9 (SF-16, SC-11) | OPEN | `oak doc` prints `pub add: fn(i32,i32)->i32` for a commented declaration and no comment (run at the tip on a two-line module). | S to M | GR6 (comment forms) | The comment block above a `pub` declaration appears in `oak doc` | The owner's CLI manual |
| LDF-23 | Non-exhaustive public sum types | Road map S2 ("an open-ADT policy") | DECISION | Nothing exists. | M | K2 | A marked type requires a wildcard arm outside its module | — |
| LDF-19 | Conformance files per frozen row | Road map T5, A18 | PARTLY | Exists: the row-to-evidence test, 96 syntax fixtures, the regression corpus of #854. Left: one accepted and one rejected fixture per normative rule of a frozen row, run on the C, native and WASI lanes. | L | L10's rows; the lanes of A18 | LDF-19's | — |
| X3 | The release candidate's cycle | Road map section 5, v1.0-rc | OPEN | Oak OS and the database build against the candidate for one cycle with no change to a frozen surface. Cannot start before every row above is done. | one release cycle | every row above | No entry under a frozen chapter's changes between the candidate and v1.0 | — |
| LDF-24 | `for`, `continue`, compound assignment | After 1.0 | OPEN | Additive once L1 reserves the words. | M | L1 | LDF-24's | — |
| LDF-25 | Stored closures with justified storage | After 1.0 | OPEN | `c03` is still `OAK-T0401`. | L | borrowing items of stream A | LDF-25's | — |
| LDF-26 | Contracts, loop invariants, ghost code, quantifiers over large domains | After 1.0 unless Q1 puts stage C3 before it | OPEN | Stage C3 of workstream C. The prover session names it as what `bsearch` needs. | XL | Q1, LDF-16 | LDF-26's | — |

## 4. Order

The stream is short in work and long in decisions. In work it is about twelve S, ten M and one or two L
before 1.0. None of it can start before a decision, and five rows (L1, L2, L4, L6 and part of L9) reject
programs that compile today, so they should land together, early, with one rewriting tool.

**Step 0. Decisions (the owner).** X1, in the five sittings of 5.2. Four answers cannot wait for the stream:
Q17, Q18, V10 and V4 are fixed by the first tag, and `v0.1.0` is in flight. X2 runs beside it.

**Step 1. The cheap breaking changes, as one migration (v0.2).** In this order, because each is the next
one's input and a user should migrate once:

1. L1 (S), after W1 and Q23. LDF-2 (S) rides on it: a reserved word is where the message for `if`, `for`
   and `continue` comes from.
2. L2 (M): the separator (Q5), then the removal of spellings with `oak fmt --fix` (GR1 to GR10), then the six
   stale examples, then the written grammar (SF-05, LDF-18), which can only describe what is left.
3. L4 (M), after Q4, I1, I2 and Q29. The road map puts L4 in v0.5; it belongs here, because the default
   literal type is in every program and Q4 is where the fix effort stops most often (`z05`, #1081's 29
   cells).
4. L6 (M), after U1. Also v0.5 in the road map; it rejects programs under the strict profile, so every
   release before it adds statements to discard (49 in the tree today).

In parallel with 1 to 4, on other code: L3 (M; `modules/manifest.go` and a table in the checker), LDF-17
(S), LDF-20 (S), LDF-21 (S), LDF-7 (S, with stream A's row A11), LDF-15 (S, with A13).

**Step 2. What the library cut needs from the language (before v0.5's cut; the work is v0.3 to v0.4).**
L5 (M; needs CT1, CT2 and stream S's S1), L11 (M; needs O1 and K1), LDF-23 (M; needs K2), L7 (M; needs M1,
and L3 if the answer is "behind the gate"). These four are the freeze stream's side of stream S: S2, S5, S6
and S7 cannot fix a signature before them.

**Step 3. The statements (v0.3 for the proof surface, v0.5 for the rest).** LDF-16 (S) with stage C0;
L8 (S) and L9 (S) after RT1 to RT4 and N4; LDF-22 (S to M).

**Step 4. The record (v0.5).** L10: the rows, the soundness sentence, the CI rule (S); the API snapshots
and release notes (CIR-13, M); the change process (RH-14, M). LDF-19 (L) runs from step 1 on, a file per
rule as each rule is decided, and closes here.

**Step 5. The freeze (v1.0-rc).** X3: one cycle of Oak OS and the database on the candidate.

**Critical path to G19:** X1 → L1 → L2 (with the grammar) → L10 → LDF-19 → X3. L3 is off the path only
because it has no predecessor but V1 and V2; G19 needs it all the same.

**By release.**

| Release | The road map says | This inventory says |
| --- | --- | --- |
| v0.1.0 | Q17, notices, tag protection | Also V10 (the Go packages become a module API at the tag), V4 (the soundness sentence) and Q18 |
| v0.2 | L1 to L3 | L1, L2, L3, and L4 and L6 moved here; LDF-2, LDF-7, LDF-15, LDF-17, LDF-20, LDF-21 |
| v0.3 | — | LDF-16 with C0; L5 |
| v0.4 | — | L7, L11, LDF-23 |
| v0.5 | L4 to L10, G19, G5 | L8, L9, L10, LDF-19, LDF-22; G19 and G5 are checked here |
| v1.0-rc | Every gate | X3 |
| after 1.0 | — | LDF-24, LDF-25, LDF-26 |

**Total by size, before 1.0.** S: 12 (X2, L1, L8, L9, LDF-2, LDF-7, LDF-15, LDF-16, LDF-17, LDF-20, LDF-21,
and the document of L10). M: 10 (L2, L3, L4, L5, L6, L7, L11, LDF-23, CIR-13 and RH-14 inside L10), and
LDF-22 at S to M. L: 1 (LDF-19), or 2 if L2's fixing formatter is the full formatter of SF-17. XL: none.
After 1.0: one M, one L, one XL. The decisions are not in these sizes.

## 5. Decisions needed

### 5.1 The register in numbers

424 questions: the road map's 37, the reviews' 363 (`ALL-OPEN-QUESTIONS.md`, 40 reports), and 24 raised
this week (16 by the fix effort, 2 by the prover session, 6 by the library session). Every one of the 363
is in exactly one row below (checked by script: `S/roadmap/freeze-work/gen.py`). Merged, they are 181 rows.

| | Rows | Questions |
| --- | --- | --- |
| OPEN | 153 | 374 |
| LANDED: a change implements one answer and no statement of the owner was found | 16 | 32 |
| DECIDED: by the road map's own text outside section 6, or by `STABILITY.md` | 5 | 9 |
| OVERTAKEN | 2 | 2 |
| Not determined here | 5 | 7 |
| Total | 181 | 424 |

No row of section 6 has an answer recorded. The nine decided questions are decided by the road map's other
sections (the evidence statement of section 1, gates G14 and G18, "What must be Oak, and when", "Not part of
the v1 promise") and by the frozen `?` row. The owner's own decisions of 2026-11-28 (the two commitments, no
license file, the first tag is `v0.1.0`) were never questions of the review.

112 of the reviews' questions were already inside a Q row; 251 were in no section of the road map.

### 5.2 The order to decide them in

Ranked by the work each releases, by whether the answer breaks programs, and by how fast waiting gets
dearer. The four the fix effort keeps running into (Q4, Q5, Q6, Q1) are all in the first six, so the
register agrees with it. It adds two that are not in section 6 at all and that the road map's first three
rows wait on: which words are reserved (W1) and what the `oak` line and the gate mean (V1, V2).

| Order | Decide | Releases | Breaking | What waiting costs |
| --- | --- | --- | --- | --- |
| 1 | **Q4**, with I1 (index types), I2 (constant overflow), Q29 and N8 (lengths), N15 (unannotated globals), Q36 (widening) | L4; the largest open leak of G12 (`z05`, #1081's 29 cells, `Atomic[byte]`); SF-06; the data-model row; the name of the mathematical integer for C3 | Yes, in every direction | The tree already moved once without the answer: `f0d3dbc5` made the annotated names build while the recommendation was to reserve them. Every release adds `x := 5` and `int` in users' code. |
| 2 | **Q5**, with GR1 (spellings), GR2 (layout), GR3 (literals), GR9 (capitalization) | L2 whole: the separator, the removal, the formatter, the written grammar; T6's reference; K7 | Yes | Nearly free today: 5,385 declarations are in the canonical form against 13 with a `->` result and 50 `fn name(` lines in eleven example files. After a release, a migration of users' code. |
| 3 | **W1**, with Q23 (builtin names) | L1; LDF-2; C0 (the proof words); E1 (the width names); L8 (the concurrency words); everything section 1 lists as additive after 1.0 | Yes | Not in section 6. A word a program has taken cannot be reserved; `if`, `for`, `const`, `requires`, `invariant` are legal names today. At the review no file in the tree used one. Three days later six declarations do, one of them a public library function (`syncnative.yield`). |
| 4 | **V1 and V2**, with V3 | L3; through the gate, L7, GR2, Q15 and S3; every warning added after 1.0 | No | Not in section 6. Without the version line the first new strict-profile warning after 1.0 is a break, and without the gate "frozen" has no boundary. |
| 5 | **Q6** | A8; the one soundness defect of the borrow area that still reproduces (borrowing F7, `l01`); resource-typed library signatures; the `terminal` line | Yes | A terminal obligation cannot be added to a frozen library protocol. |
| 6 | **Q1**, with LB1 | C3, C4, C5; what v0.4 is; whether v1 is four months of proof work or fifteen | No | By the week: about 40 Lean modules were added in three days, each one more to retire. |
| 7 | **Q7**, with Q8 and LB6 | All of stream S (S1 to S9); the API baseline; what an archive carries | Leaving a package out later is breaking | Fifteen package changes landed since the review without a tier. |
| 8 | **CT1 and CT2**, with Q20 and Q32 | L5; the freeze of `try`; S1 | Yes | The reports disagree on the name (`Option` or `Optional`); the rename has not started (64 uses against 1), so "keep" is free today. |
| 9 | **Q16**, with Q2 (ratify) and Q22 | B4; the oracle of the lane differential (A18, G10); C1 | No | Until one semantics is named, every lane disagreement is two defects or none. |
| 10 | **M1**, with O1 and U1 | L7, L11, L6; declared constraints (SC-10); every cursor-taking and failure-returning library signature | The signatures are, once cut | They are what the library cut needs from the language; each is cheap before the cut and impossible after. |

**Before the first tag, whatever else:** Q17 (the name fixes the module path), V10 (the Go packages become
an API), V4 (the soundness sentence applies only to tags made after it), Q18.

**Free to ratify in the first sitting** (the change is on the tip and the review recommended it): Q2, GR14,
I8, I10, I11, O2, O7, ED10, ED11, PS27, PS28, PS29, PS34, and the five of N14. RT4 and PS6 landed in part.

**The five sittings.** Every open row is in one. (1) The surface: orders 1 to 3, with the rest of GR and
I, M2, Q19, Q21, Q31, Q35, N5, N6. (2) The promise: order 4, with V4 to V10, Q10, Q12 to Q15, Q17, Q18, PS1,
PS2, TL1 to TL5, Y1, Z1 to Z5, N1 to N3, N7, N9, N13. (3) Resources, effects, run time: order 5, with O3 to
O6, ED1 to ED9, Q24, Q25, RT1 to RT9, N4, N10, N11. (4) Proofs: orders 6 and 9, with Q3, Q37, P1, P2, PS4 to
PS26, Q9, Q11, N12, N16. (5) The library: orders 7, 8 and 10, with K1 to K7, LB2 to LB5, Q26 to Q28, Q30,
Q33, Q34.

### 5.3 The road map's section 6, as it stands

State: OPEN (no answer), LANDED (a change on `specification` implements one answer; no statement of the owner was found), DECIDED, OVERTAKEN. "Also asked by" gives the review questions merged into the row, by report and question number (abbreviations in 5.6).

| # | Decision | Also asked by | State at `98c4b0fb3` | Blocks | What each answer costs; is it breaking | Recommendation |
| --- | --- | --- | --- | --- | --- | --- |
| Q1 | How much of the Lean replacement gates v1.0 | RL 1, RL 2, RL 5, RL 6, RL 7, FE 4, FE 5, PE 3, SH 4, SH 8, SC 5, TP 3 | **OPEN.** The direction was set on 2026-11-28 (road map section 1); the scope was not. Since then about 40 Lean modules were added for the library (LB1) and `feat(lean)` commits continue. | C3, C4, C5 (before 1.0 or after); what v0.4 holds; G15's sentence; RL-22 (the kernel's anchor); S9 (a law file per package, native or Lean); LDF-26; LB1; E6 | The recommended scope is C0 to C2 (the review's estimate: four months) plus C4 for four checkers. Deleting `spec/lean` before 1.0 adds C3 and C5 (XL each; nine to fifteen months in all). Not a break of the language. It gets dearer by the week, not by the release: every Lean module added is one more to retire. | The road map's: C0 to C2, plus C4 for pattern coverage, borrow admission, the type lattice and extents; the rest a legacy check with a sunset. Decide LB1 with it. |
| Q2 | Does a trap make a theorem false | PE 1, CP 4, FE 1, AR 5 | **LANDED.** Implemented in every rung since #1043 (a trapping body is `refuted` at its input with the default solver, `go`, `oak`, `sat`, `self`). The prover session asks only for ratification. | LDF-16 (the quantifier's two meanings in `10-syntax.md` 3e); B9 (what the false-theorem corpus asserts); `125-verification.md` section 2 | Yes costs one sentence in two chapters. No means undoing #1043. Verdicts only; no program breaks. | Ratify: yes, in every rung; an over-approximated trap is `open`. |
| Q3 | Is a theorem callable code | LDF 12, TP 1, RL 3 | **OPEN.** `125-verification.md` has no sentence on a specification context. A theorem compiles as a function today. | LDF-16; C0 (the reserved proof words need a context to be legal in); C3 (specification data and functions); LDF-26; P1 | 'Yes, always' forbids non-executable forms in a theorem for good, or forces a second declaration kind later. 'Yes for today's fragment, with a specification context' is a paragraph now. Restricting callability after 1.0 breaks tests that call theorems. | The road map's: yes for today's fragment, with a specification context where non-executable forms may later be legal. |
| Q4 | The machine-sized integers and the default literal type | TS 1, CB 3, DH 3, ECH 3, TP 6, LDF 3, TXT 4 | **OPEN.** Half overtaken. Annotated `int`, `uint`, `uptr`, `byte`, `rune` build since `f0d3dbc5` (`b02`, `u01` exit 0), and a proof and a build agree on `int` since #904. Still: `x := 5` is an `int` that is not an `i32` (`b01`); `int(5)` and `uint(5)` pass `vet` and fail in the C compiler (`z05`). In the tree: 0 annotated uses in `stdlib`, `lib`, `examples`, `spec`, `prove`; 10 bindings of a bare literal in all `.oak` files, none in the tour or the proving guide. | L4, LDF-5; LDF-15 and A13 (`z05` is a G12 leak); the 29 cells #1081 left; D9 of the requests note (`Atomic[byte]`); SF-06 (literal rules); T2 of targets (the data-model row); E1 (the width names); TP 6's name for the mathematical integer (C3); the tour's chapter 2 | Reserve the names: remove what `f0d3dbc5` made build, S. Keep them: a width per target in `20-types.md`, the conversions, and `int` on every lane, M. The literal: refuse a context-free literal (10 fixtures change) or default it to `i32`, S either way. Breaking in every direction, and dearer each release: a user's first program writes `x := 5`. | Decide first. Keep `byte` and `rune` as the aliases they now are; reserve `int`, `uint`, `ptr`, `uptr` until a width per target is specified; refuse a context-free integer literal with a fix-it (that keeps both `i32` and a real `int` open). |
| Q5 | Statements separated by a newline or `;`, and one dialect | SF 1, LDF 1 | **OPEN.** `z06`: `x: i32 = 1 y: i32 = 2` on one line is two statements; `a: u32 = 1u32` is `1` then `u32`; `0o17` is `0` then `o17` (`n04`). syntax-frontend F1 REPRODUCES at `712782a3`. | L2 (SF-01, SF-06, SF-10); SF-05 and LDF-18 (no grammar can be written without statement termination); SF-17 (the formatter); GR1 | Yes is M: the parser, and a migration the review measured as no line of the corpus. No leaves a deleted operator or `=` a different valid program, and the grammar not locally decidable. Breaking; every release adds source written without separators. | Yes. |
| Q6 | The default mode of an unmarked resource parameter; implicit drop | BO 1, BO 4 | **OPEN.** `l01` builds and exits 2 (a helper closes the handle, the caller closes it again). `terminal Closed` does not parse (`l03`). borrowing F7 and F9 REPRODUCE at `712782a3`. | A8 (BO-5, BO-6); G11's open item; every resource-typed library signature (S2, S6, S7); L11 (`Buffer` custody); NET 6 | `borrowed` is a checker change, S to M, and rejects helpers that consume without a `via` line. The `terminal` spelling is S in the parser plus a line on each library protocol. Breaking, and impossible to add compatibly once library protocols are frozen. | The road map's: `borrowed`; no implicit drop in 1.0; `defer` is the cleanup form; add the `terminal` line. |
| Q7 | The standard-library cut | SC 1, SC 7, CR 1, CR 8, TXT 2, TXT 5, CS 4, CS 5, DH 1, DH 9, DS 7, ECH 1, HO 1, HO 7, MP 6, PERF 8 | **OPEN.** `import(std)` is still the flat prelude. Fifteen package changes landed since the review (#891 to #1138: `crdt`, `intrusive`, `filters`, `uuid`, `sync`, `bufio`, `testing/*`, `strided`, `canon`, `kernels`) with no tier. | S1, S3, S4, S5 to S7, S9; L5 (the prelude); T4 and CIR-13 (an API baseline per package); R4 (what an archive carries); V3 | The decision is free. Each package inside the promise costs a reference, a law file and the naming migration (S2, S9). Taking a package out after 1.0 is breaking, and the set grows weekly. | The road map's. |
| Q8 | Networking in the standard library | NET 1, NET 2, NET 3, NET 4, NET 6, NET 7, NET 8, CIR 7 | **OPEN.** Not re-run. `stdlib/net` is on the tip; its externs' effects were corrected in part (`6ba124e4`, `e6ab8f66`). | S4, S8; R4 (third-party notices, a cgo archive per target); Q9 | Outside the promise is free. Inside adds about 561,000 lines of bound Go to the compatibility and security surface. | The road map's: outside the promise. |
| Q9 | Are hosted programs in the verified profile at 1.0 | HO 4 | **OPEN.** No host facility exists under `--link oak` (road map G6). | S6 (hosted H13); G6's sentence; the v1 evidence statement | Yes puts the host boundary (L) before 1.0. No is a sentence. | The road map's: closed programs only at 1.0; the host boundary first in 1.x. |
| Q10 | Is `core/wasm32` in the promise | WA 1, WA 2 | **OPEN.** `CHANGELOG.md` calls it experimental. | R3; linear memory in the direct emitter; G2's sentence for Wasm | No is free. Yes makes its exports, flattening and traps promises and puts linear memory (L) before 1.0. | No. |
| Q11 | The scope of the instruction-set model at 1.0 | ISA 1, ISA 4, ISA 6, ISA 7, ISA 8 | **OPEN.** No Oak file describes an instruction (road map G17). The road map's rows E3 to E5 already assume the recommended scope. | E3 to E6; G17's sentence; RL 7 under Q1 (the Sail bridges end with Sail) | A64 as emitted is L. RV64, system state and the litmus check before 1.0 add L to XL. | The road map's. |
| Q12 | Tiers and hosts | TG 1, TG 2, TG 3, TG 4, TG 6, CIR 4, TI 5, DS 3 | **OPEN.** Archives are arm64 only; the whole suite runs on linux/amd64 only (road map G1, G4). | R1, R2, R4; G1; which hosts the per-commit ledger covers | amd64 as tier 1 through C costs an archive and a CI lane that exists. Leaving it out leaves the full suite on a host outside the promise. | The road map's. |
| Q13 | Signing and notarizing the macOS archives | CIR 3 | **OPEN.** Not re-run. | R4 | A developer identity and a step in the release workflow. | Decide before v0.2, as the road map says. |
| Q14 | The default optimization level | CB 6, CLI 6, OPT 3, PERF 1 | **OPEN.** Not re-run at the tip. | F4; T1 (the CLI contract); TI-01 (one flag set for build and test) | About 8% of build time for level 2 (the performance report). Changing a default after 1.0 changes every user's build. | The road map's: 2 for `build` and `install`, 1 for `run` and `test`. |
| Q15 | Is `--native` in the promise | OPT 1, OPT 2, N 1, N 2, N 5, PERF 5, MS 5 | **OPEN.** Not re-run. | A15; T1; a `STABILITY.md` row for the native lane (L10) | A preview is a row in `STABILITY.md`. Promising it puts all of A15 before 1.0. | The road map's: `--verified` is; `--native` is a preview until only `proven` selects a body. |
| Q16 | Is the interpreter the normative reference | OPT 6, CP 3, PE 6, SH 7, N 3, DS 2 | **OPEN.** The specification still names the interpreter (`10-syntax.md` 3d). | B4; A18 (which lane is the oracle of the differential); G10's sentence; C1 | Naming one executable semantics is a sentence, then B4 (M). | The road map's. |
| Q17 | The name | RH 1, RH 3, LE 7 | **OPEN.** The editor extension's publisher is `oak-lang` at the tip (`editors/vscode/package.json`), which is the recommended identifier in use, not a decision. | R4 (the first tag fixes the module path); T9 (publishing the extension); R6 | Free until `v0.1.0` is pushed; a rename after that is a new module path. | Decide before the first tag. |
| Q18 | The basis for the tables generated from Arm's XML | RH 2, ISA 2 | **OPEN.** No `docs/third-party.md` at the tip. | E2; R4; the first tag | Record the position (S) or regenerate from a redistributable source (M). | Before the first tag. |
| Q19 | `==` on function values and on register handles | — | **OPEN.** Builds and runs today; the lanes disagree on a literal evaluated twice. `30-adts-patterns.md` 14.1 says not settled. | A13 and G10 (a lane disagreement that is legal today); B4 | Refusing is S and rejects programs. Keeping means defining identity and making the interpreter agree, M. | Refuse both in 1.0. |
| Q20 | `==` on instances of generic sums and records | — | **OPEN.** Refused (`OAK-T0601`). | L5 and S1 (the first comparison a user of `Option` writes) | M to implement. Additive, so it can also follow 1.0. | Implement before the freeze. |
| Q21 | Nested binding patterns | APR 1 | **OPEN.** `vet` and `build` refuse (`OAK-C0301`); `oak prove` evaluates. | A2 | Lowering is M. Dropping them from the pattern algebra is breaking and removes what library tests use. | Lower them. |
| Q22 | May `oak prove` decide a theorem about a program that `oak build` refuses; shapes as values | TS 4, APR 4 | **OPEN.** The split is what the tip does since #1057 and #1053. | A13; B4, B6; `20-types.md` sections 5 and 5.1 (L10) | Keeping the rule costs a line in the verdict. Shapes constraint-only is what every lane runs today; admitting them as values later is additive. | The road map's. |
| Q23 | Are the names of builtins reserved | — | **OPEN.** `q04` builds and exits 0: a package's own `len`, `assert` and `u32_bits_i32` take the calls (#1064). | L1; TP-11; C0 | A few lines on top of #1064. A reserved name can be released later; a name programs have taken cannot be reserved. | Reserve them before the freeze. |
| Q24 | Which machine operations need `unsafe` | EF 3 | **OPEN.** `arm64.mmio_unsafe_*` needs it since #1067; system-register writes, `eret` and TLB invalidation do not. | A10; G11's open item | Wraps 19 uses in `examples/hypervisor/` and 54 in tests. The rule rejects programs, so it cannot come after the freeze. | The road map's. |
| Q25 | Tail cycles the backend does not lower | ECH 4 | **OPEN.** Recorded as `OAK-D0102` since #1074; the conditional shape is lowered (`j03` exits 0 at `--opt 0`). | A11; LDF-7 | Lowering the rest is M. Making the record an error rejects programs. | Lower them, or make the record an error outside an opt-in. |
| Q26 | Passing a variable argument to a C function | CB 7 | **OPEN.** Bound with its fixed parameters or refused since #1082. | T8 | The binding form is M and additive. | The binding form. |
| Q27 | The REPL as a filter | — | **OPEN.** A piped session reads on after an error and exits 1 (#1076). | T1; TL1 | S. | Stop at the first error when standard input is not a terminal. |
| Q28 | Import rules for a single file | DG 3, LE 4, ECH 2 | **OPEN.** A single file is held to the package rules since #1101. `83-modules.md:185`: 'unused import is not settled'. | T2; T3 (DG-10); S1 | S. An error turned into a warning later is compatible; the reverse is not. | The road map's. |
| Q29 | The largest type; whether a length is a `u32` | LDF 11, TG 5 | **OPEN.** `OAK-R0306` since #1104. #1170 (in the merge gate) refuses what has no `u32` to hold a length (`OAK-R0307`). `90-backend.md:900` says the two bounds are not settled. | L4 (T2 of targets); N8; A14 | Saying a length is a `u32` is a sentence and one refusal. Widening lengths later touches every library signature and is not compatible. | The road map's, and freeze `u32` lengths as a stated limit. |
| Q30 | Whether `oak vet` lists the standard library's own warnings | DG 8, APR 9, CLI 7 | **OPEN.** Each line names its file since #1108. | T3; DS-13 | S. | The road map's. |
| Q31 | Markers on a generic function | — | **OPEN.** `20-types.md:713`: not settled; accepted and ignored. | A12 | Refusing is S and rejects programs that declare them. | Refuse the three until each specialization can carry them. |
| Q32 | Type arguments that nothing gives | — | **OPEN.** Refused where code is generated since #1107; `30-adts-patterns.md:109` and `20-types.md:442` say not settled. | A13; L5 (`Option.None`) | Requiring the annotation for every command is S and rejects programs `oak prove` runs today. | The road map's. |
| Q33 | Cross targets: processor names, drivers, the float ABI | TG 7, TG 8, TG 9 | **OPEN.** #1095 landed the driver changes; names are zig's. | R2, R5 | M. A processor vocabulary is a name surface that cannot be renamed after 1.0. | The road map's. |
| Q34 | The build cache and the compiler behind it | — | **OPEN.** `OAK_CC_ENV` exists since #1100. | B7; T1 (the environment-variable surface) | S. | The road map's. |
| Q35 | A list literal without an expected type | — | **OPEN.** The C lane builds what the interpreter ran since #1112; `90-backend.md:839` says not settled. | `10-syntax.md` 2c (L2, L10); A13 | An owned `[N]T` changes the type of `a := [x, y]`; that is breaking once programs pass such a binding around. | An owned `[N]T`. |
| Q36 | Conversions the specification and the checker read differently | LDF 19, AR 1 | **OPEN.** `b04`: `d: i64 = b` with `b: u32` is refused; `b15`: `f32` into `f64` is refused; same-signedness integers widen with no constructor. | L4; LDF-20; `20-types.md` 11.1 and 11.3.4 | Making the checker follow the text only accepts more programs. Removing a widening later is breaking. | Write down which positions widen without a constructor; then either answer is compatible. |
| Q37 | A law the prover refutes | — | **OPEN.** A refuted law is still consumed by the build (`e6ab8f66`). | B6; C0 (laws as obligations); S9 | One prover run in a strict build. Making a refuted law an error rejects programs that declare false laws. | The road map's; the prover session agrees. |

### 5.4 Raised since Q37 was written, and in no section of the road map

N rows are from the fix effort's ledger, P rows from the prover session (the prover session's input, section 5), LB rows from the library session (the library session's input, sections 2, 3 and 6).

| # | Decision | Raised by | State at `98c4b0fb3` | Blocks | What each answer costs; is it breaking | Recommendation |
| --- | --- | --- | --- | --- | --- | --- |
| N1 | The order of phases when `oak vet` and `oak build` stop at different errors | #1145 (ledger, 2026-11-30 evening) | **OPEN.** On one file `oak vet` stops at `OAK-R0305` and `oak build` at `OAK-B0109`, because the inliner's source check gates borrows first. | A3 (`vet` and `build` judge one program); T3 (which error a user sees first); the conformance suite (T5), which must say which error a rejected program gets | One fixed order for every command is S once A3 moves the inliner. If the first diagnostic is part of the promise, the order cannot change after 1.0. | One order for every command, and say in `15-diagnostics.md` that only the set of errors is promised, not the first. |
| N2 | Three plain errors that need a code: `source is not valid UTF-8` for a single file, the fluent-call advice, an import that conflicts with a library export | #1145 | **OPEN.** `i05` at the tip: `import: declaration "Option" conflicts with a standard library export`, with no code. | T3 (one registry, every error coded); G8's 59% figure | S; taking a code is the rule of `15-diagnostics.md` 2.2. | Assign three codes. |
| N3 | A defect in `oak.mod` as shown in the editor | #1145 | **OPEN.** Not re-run. | T9 | S. | Publish it on the manifest's first line. |
| N4 | What exhausting the stack means; and, with it, targets without probes (Darwin built by zig, freestanding), how the host's compiler is identified, and the minimum compiler (gcc 8, clang 11) with no opt-out | #1150 (landed as `31ac9122`); MS 6 | **OPEN.** `-fstack-clash-protection` for every driver for a Linux target; nothing was run for Linux. `90-backend.md:464`: 'not settled'. | L9 (the trap contract); R2 (a named, tested set of C compilers); G11 (stack overflow as defined behavior); ED4 | 'A trap, with probes required on tier-1 targets' makes the compiler floor part of the promise. Leaving it undefined leaves one reachable undefined behavior in safe code (a deep non-recursive call chain). | A trap on tier-1 targets; say which targets have no probe and exclude them from the safe-subset claim. |
| N5 | A capture of a binding declared with a type parameter, in a generic body | #1137 (in the merge gate) | **OPEN.** Refused with its own diagnostic; building it means running the capture pass on each specialization. | A12; L7; LDF-25 | Refusing now and admitting later is additive. | Keep the refusal for 1.0. |
| N6 | A function declared inside a body (generic or not) | #1137 | **OPEN.** Passes `oak vet`, runs in a session, and the C calls an undeclared name. | A13 (G12: an accepted program that fails in C); L2 (whether the grammar has local function declarations at all) | Refusing is S and removes a form from the grammar before it is frozen. Lowering it is M. | Refuse it in 1.0; a function literal bound to a local is the form. |
| N7 | One code (`OAK-T1007`) for the four reasons a generic function is not specialized; an applied argument where the syntax holds one name | #1137 | **OPEN.** Not re-run. | T3 | S. Codes are part of the promise (`admit` in `oak.mod` names them). | One code a reason. |
| N8 | Array lengths of 2^32 and more: is such a type legal, and what is the length of a run-time slice with bounds of 2^32 or more | #1170 (in the merge gate); ledger 16:05 | **OPEN.** Before #1170, `len(a)`, `view(&a)`, `span(&a)` and `a[:]` over 2^32 or more elements gave the count modulo 2^32. #1170 refuses what has no `u32` to hold the length (`OAK-R0307`); a slice with run-time bounds still gets its length modulo 2^32. | L4; Q29; G11 (a wrong length is a bounds hole) | Refusing every array type of 2^32 or more elements is one check and closes the run-time case too. Keeping them needs a trap on the slice, whose cost the fix measured. | Decide with Q29: a length is a `u32`, and a longer array type is refused. |
| N9 | A function whose body's value failed is not held to its result type; a refused declaration still binds its name | #1108 | **OPEN.** Not re-run. | T3 (follow-up errors) | S. | Keep both: fewer follow-up errors. |
| N10 | A type that stores, by value, a record holding a view, when that record is declared above the type and points back at it: keep the refusal (`OAK-B0109`) or the order dependence; confirm `40-records.md` 13a | #1106 | **OPEN.** Newly refused; the other declaration order was already refused. | A7; A9 (declaration order must not matter) | The refusal rejects a program `oak prove` decided on the tip. The alternative is a hole. | Keep the refusal. |
| N11 | A typed temporary of a refinement on the result side only | #1118 | **OPEN.** Not re-run. | A3; A6 | S. | Confirm with Q36. |
| N12 | Keep or remove the by-name variant lookup for unchecked source, and `SetArithmeticWidths` | #877 | **OPEN.** Not re-run. | B3 (variants resolved by checked type) | Removal is S once no caller evaluates unchecked source. | Remove. |
| N13 | `oak build ./...` writes every program into the working directory, so directories of one name collide | #1066 | **OPEN.** Stated as still true in the landed log (T2). | T1, T2 | A flag surface: where outputs go cannot change after 1.0. | Refuse a pattern that builds more than one program without `-o` naming a directory. |
| N14 | Behavior changes that landed with a note 'for the owner to know': `Table[T, N]` without a kind is `OAK-T1004` and `xs: u8[4]` is no longer read as `[4]u8` (#1062); `size_of` of a type the layout model cannot place is `OAK-R0303` (#1046); `Option[any]` and a `never` payload are refused for every command (#1053); bounds of 1 MiB a line and 10,000 nested calls in a session (#1076); the weakened invariant of the `SimWalRecovery` example (#881) | ledger lines 42, 567, 756, 874, 998 | **LANDED.** Each is on the tip; none is confirmed. | X1 | Each rejects programs that built before; reversing one after a release is a second break. | Confirm all five. |
| N15 | Is an unannotated global allowed at all | #936 | **OPEN.** `g := u8(65)` builds since #835; `g := 65` is refused. | L4; I9 | Refusing every unannotated global is S and matches the rule that a module boundary needs an explicit contract (`25-type-inference.md` section 4). | Refuse it: a global is a contract. |
| N16 | Whether to narrow the remaining refusal of a guarded store at a data-dependent index | #903 | **OPEN.** Not re-run; the prover session's area. | B1; C1 | Only accepts more theorems. | Leave to the prover session. |
| P1 | A kind word for invariants: `name: invariant (s: XState, d: XData) { ... }`, where today a theorem is read as a protocol invariant by its parameter list | the prover session, section 5 (`types-as-proofs` F7) | **OPEN.** `125-verification.md` 2a reads a theorem as an invariant candidate when its parameters are the projected state and data. | B6 ('invariants declared explicitly'); LDF-16; L1 (the word `invariant` is also wanted for loop invariants: PS9); TP-07; D5 | A contextual word in the kind slot is additive beside `theorem`. Changing what an existing theorem means (no longer an invariant unless spelled so) is breaking for every protocol law in `spec/oak`. | Yes, and reserve `invariant` in L1 for both uses. |
| P2 | A `concurrent` check that reads an operation's NaN: fail or warn | the prover session, section 5 | **OPEN.** Not re-run. | D5; the `testing/consistency` checkers | S. | Fail, as `oak prove` does. |
| LB1 | Forty Lean refinement proofs of library packages against G15: (a) treat them as the oracle the native system must re-derive; (b) stop adding Lean for the library and wait for C0 to C2; (c) scope Q1 so that library refinement proofs may cite Lean at 1.0 | the library session, section 2 | **OPEN.** Proof changes #1005 to #1177 for `crdt`, `intrusive`, `filters`, `uuid`, `sync`; each is Lean over `*Extracted.lean`. | G15; C0 ('no new Lean without a native twin'); S9; Q1 | (b) stops proof work on the library until C2. (c) leaves G15 unmet for the library. (a) keeps the work and adds a debt of one native twin a module. | (a) for what exists and (b) from now on: C0's rule is 'no new Lean without a native twin'. |
| LB2 | Seven defects of contract the proofs found, with fixes held: `seq_merge` leaves a stale index; `seq_merge` returns `Ok` above 2^31 - 1 nodes; `rb_try_erase` does not return for a foreign hook; `hash_try_erase` tests `prev != i`, not membership; `sem_release`, `rw_read_enter`, `wg_add` assert overflow after the fetch-add; `dots_apply_delta` can wrap a `u32` counter; `ormap_counter_inc` replaces only the first own entry | the library session, section 3, items 1 to 7 | **OPEN.** Each has a kernel-checked instance in the named module. | S2 (the failure convention); A17; the stabilizing rows these packages would take | Each fix changes behavior of a package nobody depends on yet. After the cut each is a compatibility question. | Fix all seven now; none is a design choice. |
| LB3 | Documented, unchecked preconditions that hang or corrupt in normal mode (`heap_erase` of an absent element, `rb_build_sorted` with a repeated hook, `list_merge` with `dst == src`, `hash_insert` of a member, and others): is this inside 'safe code' | the library session, section 3, item 8 | **OPEN.** Not re-run. | G11 (what the safe subset claims of a library function); S2; K2 | Checking each is a run-time cost in a hot structure; not checking leaves corruption reachable from safe code. | A library function inside the promise traps or returns an error on every input; unchecked forms carry a name that says so. |
| LB4 | Land or drop `sam/crdt-seq-slab` | the library session, section 6 | **OPEN.** Not looked at. | S4 | None to the language. | The library session's to recommend. |
| LB5 | Keep or drop `uuidsimd` | the library session, sections 4 and 6 | **OPEN.** Measured at 4x in one run and 1.18x in another, under load. | S4; F7 (a number measured on a quiet machine) | None to the language. | Measure once on a quiet machine, then decide. |
| LB6 | Where `crdt` sits in the layering (the codec split) | the library session, section 6 | **OPEN.** Not looked at. | S1, S4 (package layers are a stabilizing row) | An import path is frozen with the package. | Decide with Q7. |

### 5.5 The reviews' questions that are in neither

W words, GR grammar, I integers and types, CT core types, U results, M polymorphism, O ownership, ED effects and discipline, RT run time, V versioning and the promise, PS the proof surface. K (library), TL (tools), Y (modules) and Z (targets, release, governance) are grouped by the road map row they block, because they are other streams' to act on; a state in brackets after a question differs from the row's. ND: not determined here. A prefix has two letters where one would read as a row of the road map (streams B, D, F, R, S, T) or as a gate (G); in the Blocks column a one-letter id with a number is always the road map's.

| # | Question | Asked by | State at `98c4b0fb3` | Blocks | Breaking if decided later | Recommendation |
| --- | --- | --- | --- | --- | --- | --- |
| W1 | Which words are reserved now | SF 10, DG 5, ISA 3 | **OPEN.** `q05`, `q06`, `z01`, `z07` build. Four reports give lists that differ: control words (SF, DG, LDF), proof words (RL-2, TP-11), width names (ISA-01), concurrency words (CS-03). In the tree at the tip: `yield` is a public function of `syncnative`; `match`, `loop`, `invariant`, `assume` are locals or parameters in four more files; `bits` is a name on 131 lines and a package; no identifier holds `__`; none of the other words is used. | L1; LDF-2; LDF-24; C0; E1; L8 | Yes. Six renames today, none at the review: the cost has started to grow. | One list: `if else match for in continue loop let const mut var`, `requires ensures invariant decreases ghost lemma axiom assume`, `async await yield spawn`, identifiers containing `__`, and `@`; `u<N>`, `i<N>` and `bits` in type position only. |
| GR1 | Which duplicate spellings go: `fn name(` for plain functions, colon-less definitions, `-> T` results, `->` arms, bare variant patterns, payload defaults and literal tags, `Name: type = u32` | SF 5, DOC 7, DH 2, APR 7, APR 8 | **OPEN.** All accepted at the tip (`f05`, `f02`, `f03`, `g03`, `g14`, `f07`). In the 410 `.oak` files of `stdlib`, `lib`, `examples`, `spec`, `prove`, `benchmarks`: 5,385 declarations in the canonical form; 13 with a `->` result (four files); 50 `fn name(` lines in eleven files of `examples/`, four of them under `examples/hypervisor`; 4 `->` arms in two dead examples; no colon-less definition. | L2 (SF-08, LDF-3, APR-12); SF-05; SF-17; T6 (what the reference documents) | Yes. Nearly free today: the corpus is one dialect but for about 70 lines. | Remove all of them except the receiver-method `fn` form, with a rewriting formatter. |
| GR2 | Are indentation-delimited blocks in the 1.0 promise | SF 2, LE 3 | **OPEN.** 0 layout-style bodies in the corpus (review count). No row in `STABILITY.md`. | L2 (SF-09); T9 (LE-16); SF-05 | Removing them later is breaking; they double the grammar that has to be written down. | Out of the promise: direction, or behind the gate of L3. |
| GR3 | Keep the `16rFF` radix form; the numeric literal rules | SF 3 | **OPEN.** `16rFF` accepted (`b11`); `017` is decimal 17 (`o01`); 0 radix literals in the corpus. | L2 (SF-06) | Yes. | `0x`, `0b`, `0o` only; reject a leading zero. |
| GR4 | What source text may contain: a byte-order mark, bidi controls, a lone CR, raw NUL, non-ASCII identifiers | SF 4, DG 9 | **OPEN.** Not re-run. | L2 (SF-07) | Tightening later is breaking. | ASCII identifiers for 1.0; one leading BOM skipped; the rest rejected by name. |
| GR5 | May a string literal contain a newline | SF 7 | **OPEN.** Not re-run. | L2 (SF-05) | Yes. | No. |
| GR6 | Comment forms and the documentation-comment convention | SF 8, CLI 9 | **OPEN.** `oak doc` prints no comment for a commented `pub` declaration (run at the tip). | LDF-22; S9 (a generated reference); SF-16 | Dropping `/* */` later is breaking; the convention itself is additive. | `//` only; the comment block above a declaration is its documentation. |
| GR7 | One import spelling | SF 12 | **OPEN.** Not re-run. | L2; S1 | Yes. | Quoted paths; unquoted only for `std` and `testing` while they last. |
| GR8 | The precedence of `try` | SF 13 | **OPEN.** `try` is legal only as a whole initializer today. | SF-05 (the precedence table) | No, while `try` stays out of operand position. | Decide before `try` is allowed in an operand; a prefix operator. |
| GR9 | Are variant names required to be capitalized | SF 9 | **OPEN.** `f08`: `color: type = red \| green` is accepted and `.red` then reads as a field accessor. | L2 (SF-14, LDF-14) | Yes. | Yes, checked at the declaration. |
| GR10 | Does `module name { }` stay as the spelling of a nested package | DOC 3 | **OPEN.** Not re-run. | L2; T4 | Yes. | Defer the feature behind the gate of L3. |
| GR11 | Is 'an arm is an expression, a block is an expression' final (#50) | APR 2 | **OPEN.** A braced arm takes statements; a bare arm cannot be an assignment (`a05`). #50 is open. | L2; LDF-21 | Allowing a bare assignment arm later is additive. | Yes; close #50. |
| GR12 | Is the formatter's output covered by the promise | SF 11 | **OPEN.** `oak fmt` changes whitespace only. | L10 (a `STABILITY.md` row); SF-17 | No. | No, and say so. |
| GR13 | Does `?` stay the only conditional | LDF 2 | **DECIDED.** `STABILITY.md` marks the row frozen, and has since before the review. What is open is only the reservation of `if`, `else`, `match` (W1). | W1 | - | Keep; reserve the three words. |
| GR14 | Top-level statements in files | SF 6 | **LANDED.** #1054: a statement at the top level of a file is `OAK-P1007`. | - | - | Ratify. |
| I1 | Which types may index; a refinement over a signed base as an index proof | TS 2, TP 5, MS 2 | **OPEN.** `b08`: `i32`, `u8` and `u64` indexes are accepted. The hole is closed (`b13` traps; type-system F1 is FIXED). | L4 (TS-01's rule); A5; C4 (a signed index puts a quantifier in every index obligation) | Yes: rejects programs that index with a signed integer. | Unsigned fixed-width only. |
| I2 | Is `x: u8 = 255 + 1` the value 0 or an error | TS 7, AR 2 | **OPEN.** `b07` exits 44. type-system F16 REPRODUCES. | L4 (TS-12) | Yes. | An error, like any literal that does not fit. |
| I3 | A shift count that is a compile-time constant in any spelling is checked statically | AR 3 | **OPEN.** Not re-run. | A4 | Yes, slightly. | Yes. |
| I4 | Shadowing: do match binders and function-literal parameters count | TS 8 | **OPEN.** Not re-run. | L2; A7 (the borrow checker is keyed by name) | Yes for match binders. | Binders count; a literal's parameters do not. |
| I5 | How large is `Bool` in a record | DS 1, PERF 7 | **OPEN.** Road map row F8 lists it. | F8; L10 (the data-model row) | Layout is observable through `size_of`. | One byte. |
| I6 | Is the ADT layout frozen as `92-ffi.md` 2.6 for all ADTs, with declaration order as ABI | APR 3 | **OPEN.** Not re-run; APR-15 is not in the landed log. | L10 (APR-15); T8 | Niche layouts cannot be introduced later except by opt-in. | Yes. |
| I7 | May code outside a package create the zero value of its opaque type | APR 5, LDF 18 | **OPEN.** `z: geo.Point` on a foreign `pub(opaque)` type builds and runs (exit 10). | A8 (APR-11); S2 (opaque state records) | Yes. | No. |
| I8 | Record composition in 1.0 | APR 6 | **LANDED.** A composed record as a value is refused where code is generated (#1053); the syntax is one of the nine compatibility rows. | L2 (GR1) | - | Ratify, and put the syntax behind the gate. |
| I9 | Are parameters assignable; are globals mutable by default | EF 6, LDF 4, LDF 5 | **OPEN.** Not re-run at the tip; no chapter states either. | L10; N15; O1 | Immutable by default later is breaking. | Keep both, state them, reserve `const`, forbid cross-package writes by rule. |
| I10 | A literal in a refined context | TS 3 | **LANDED.** `e02`: `OAK-T0603 … literal 14 is outside the refinement Slot`. | - | - | Ratify. |
| I11 | `any` and `never` in annotations | TS 5 | **LANDED.** `OAK-T0901` for every command (#1053). | - | - | Ratify. |
| CT1 | `Option` or `Optional` | DOC 2 | **OPEN.** The reports disagree: DOC says keep `Option` and drop the migration, SC-02 says rename. In `stdlib/*.oak`: 64 uses of `Option`, 1 of `Optional`. `try` reads the name as spelled. | L5; S1; `try` (it cannot freeze before the name) | Yes: a rename after 1.0 touches every signature. | Keep `Option`: the migration has not started and the name is what `try` reads. |
| CT2 | Which names the language owns, and what is in scope with no import | LDF 7, SC 2 | **OPEN.** `i04` and `i05` at the tip. | L5 (LDF-4, DS-13); S1 | Yes: programs may declare their own `Result` today (`w01`). | `Result`, `Option`, `Overflow`, `Ordering`, by identity, always in scope. |
| U1 | Is 'a non-unit result must be used or discarded with `_ =`' a language rule | LDF 8, CR 4 | **OPEN.** `h06` builds in both profiles. `85-discipline.md` plans `OAK-D0104`. | L6; S7 (crypto C3) | Yes under the strict profile, which rejects every warning. | Yes, for every non-unit result. |
| M1 | The 1.0 polymorphism model; must exported generics state what they need | LDF 6, TS 6, DH 8 | **OPEN.** `c08`, `c09`, `c15`, `c16` fail; `r01` works through an operator binding. | L7 (LDF-8, SC-10); A12; S2; N5 | Removing interfaces later is breaking; adding them is not. | Templates, operator bindings, `derive` and shape constraints; interfaces and receiver methods behind the gate. |
| M2 | Do operator definitions ship | LDF 17 | **OPEN.** No row in `STABILITY.md`. The library's sort depends on them. | L10; S2 (SC-15) | Removing later is breaking. | Ship as stabilizing. |
| O1 | A mutable borrow of one record, or the one-element span as the convention | DS 4, SC 6, LDF 20 | **OPEN.** Request R10 of the library note: confirmed missing. | L11; S2 (SC-03 renames nothing before it); every cursor-taking signature | The feature is additive; the library signatures frozen without it are not. | Decide before the cut; a parameter mode if it fits, else freeze the convention knowingly. |
| O2 | Do function types carry region contracts | BO 2 | **LANDED.** borrowing F3 is FIXED at `712782a3`: such a function cannot become a value. A region-carrying function type is left for 1.x. | - | Carrying regions later is additive. | Ratify. |
| O3 | Is aliasing, not only lifetime, part of the 1.0 safety contract | BO 3 | **OPEN.** Not re-run. | A7; `50-borrowing.md` section 13 | No. | Yes, stated. |
| O4 | Should #831's narrowing stand for 1.0 | BO 8 | **OPEN.** Not re-run. | A7 | Replacing it by tracking only accepts more. | Ship the narrowing. |
| O5 | May an extern write Oak globals by default | DH 4 | **OPEN.** Request R11 of the library note is the same question from the other side. | A10 (a stated rule for what a foreign function may touch) | Yes. | No; opt in per declaration. |
| O6 | Does `unsafe` excuse the `Buffer` rules | BO 6 | **ND.** borrowing F6 is FIXED at `712782a3`; the `unsafe` case was not re-run here. | A7 | Yes. | No. |
| O7 | Span to view | BO 5 | **LANDED.** `view(s)` lends a named span as a view (`f0d3dbc5`; `z04` exits 10). The implicit form is refused (`k07`). | - | An implicit reborrow at arguments later is additive. | Ratify the explicit form. |
| ED1 | Does `Memory.Allocate` mean 'takes memory from the host' only | EF 1 | **OPEN.** Not re-run. | A10; S2 | The meaning of `forbids { Memory.Allocate }` cannot change later. | Yes. |
| ED2 | Should strict be able to cover dependencies | EF 7, MP 9 | **OPEN.** Not re-run. | T4; Q30 | No. | A whole-program report in `oak vet`; an opt-in root directive. |
| ED3 | Is a strict-accepted loop allowed to wrap its counter | EF 5 | **ND.** A11 has six landed rows; not re-run here. | A11 | Yes: rejects loops strict accepts. | No. |
| ED4 | Is non-tail recursion absent from 1.0 | EF 8, LDF 9, DH 7 | **OPEN.** `j02` is `OAK-D0101` in the default profile, with a note that names the strict profile. No chapter says it plainly. | LDF-7; T6 (the tour); N4 | Relaxing later is additive. | Yes, stated. |
| ED5 | Keep the global-cursor elision rule | MS 4 | **ND.** A5 has four landed rows; not re-run here. | A5 | No. | Withdraw it. |
| ED6 | Is bounds-check elision part of the language or an optimization; what the C lane may elide | MS 1, MS 3 | **OPEN.** Road map row A5 adopts the restriction and then discharge; no chapter freezes 'out of range traps' and nothing else. | A5; L10 | No. | An optimization. |
| ED7 | Should the inliner remain a source rewrite before type checking | OPT 5, AR 8 | **OPEN.** It still is, with typed boundaries and a guard since #1118. Road map row A3 says after type checking. | A3; N1; N11 | No. | The road map's row A3. |
| ED8 | Should the 12-line inlining rule stay in the specification | OPT 7 | **OPEN.** Not re-run. | L10 | No. | No. |
| ED9 | Does `a[i()] = v()` evaluate the index first | AR 7 | **ND.** The landed log says an index that is a call was still evaluated twice at `1086c07e`; not re-run. | A1 | Evaluation order is observable. | Yes. |
| ED10 | Closed or open effect vocabulary | EF 2 | **LANDED.** Closed since #914 (`OAK-E0106`). | - | - | Ratify. |
| ED11 | May a rowed binding be reassigned | EF 4, TS 9 | **LANDED.** type-system F10 is FIXED at `712782a3`. The two reports recommended opposite answers; which one landed was not re-run. | - | Forbidding can be relaxed; the reverse cannot. | Ratify whichever landed. |
| RT1 | What a trap promises: message, signal, status, and whether its order or identity is observable | EF 9, N 8, OPT 4, PERF 6, MS 7 | **OPEN.** `oak help exit-codes` documents 133 for a trap under `oak run`. Road map row F8 lists trap timing. | L9; F8; A15; N4 | Scripts depend on it after 1.0. | One located line on hosted lanes; termination by the platform's trap; first trap in evaluation order is the reference, and a lane may differ only where no effect lies between two traps. |
| RT2 | What `main` may return, and the status range | LDF 10, HO 3, WA 5, ECH 7 | **OPEN.** Landed in part: #869 refuses a missing `main`, parameters and a result the entry code cannot return, and its note asks the owner to confirm. `Bool` and `u64` results are accepted (`g09`, `g10`); 256 exits 0 (`g13`). `90-backend.md:543` says not decided. The reports disagree: `()` or `u8` (HO), any integer modulo 256 (WA). | L9 (LDF-13, H2, WASM-06) | Narrowing later is breaking. | `()`, `u8` and `i32`; an `i32` outside 0..255 traps on every target. |
| RT3 | Does 1.0 have a thread model | CS 2 | **OPEN.** No chapter states single-threaded execution. A `sync` package landed (#895). | L8 (CS-03); S4 (`rings`, `sync`) | A statement only. | No; single-threaded, with the rule for foreign threads. |
| RT4 | Atomics as a library or as flat builtins | CS 3 | **LANDED.** A qualified `atomic` package is a stabilizing row (`89-atomic.md`). Whether the flat `atomic_*` names go was not re-run. | L8 (CS-04) | Removing flat names later is breaking. | The library, and remove or reserve the flat names. |
| RT5 | Is `acquire` the stronger form (`LDAR`) or C11's | CS 1 | **OPEN.** A16 is not in the landed log. | A16 | The stronger form can be weakened later, not the reverse. | C11's. |
| RT6 | Is MMIO an AArch64 feature or a language feature | CS 6 | **OPEN.** Not re-run. | L10 (chapters 95 to 101 are stabilizing); Q24 | Yes if `arm64.mmio_*` is frozen. | Do not freeze `arm64.mmio_*`. |
| RT7 | Should a hosted target reject privileged instruction functions | CS 7 | **OPEN.** Not re-run. | A13 | Yes. | Yes. |
| RT8 | Does herd7 stay | CS 8 | **OPEN.** Not re-run. | E; R1 | No. | A nightly oracle. |
| RT9 | `min_num(x, sNaN)`: NaN or `x` | AR 6 | **ND.** Not re-run. | A (float semantics on every lane) | Observable. | NaN. |
| V1 | Is the `oak` line a minimum language version that toolchains enforce; how new warnings reach strict modules | LDF 15, MP 4, DG 4 | **OPEN.** `m1` builds. | L3 (LDF-10, MP-08); RH-14; every warning added after 1.0 (U1, Q25, Q30) | Without it the first new strict warning after 1.0 is a break. | Yes: required, enforced, and it selects the language version per module. |
| V2 | Which surfaces are experimental at 1.0 | LDF 16 | **OPEN.** No list exists outside the review. | L3; L10; M1; GR2; Q15 | Moving a surface out after 1.0 is breaking. | The list of the freeze report's 4.6. |
| V3 | How a package is marked experimental | SC 4 | **OPEN.** `m2`: `experimental` is an unknown directive. | L3; S3; Q7 | A path prefix is frozen with the first release. | An `x/` prefix and the same `experimental` line as language features. |
| V4 | What 'frozen' promises when a soundness fix rejects a program | BO 7, LDF 14 | **OPEN.** No sentence in `STABILITY.md`. The fix effort has rejected accepted programs about a dozen times since the review (N14). | L10; every remaining item of stream A that rejects programs | It must be written before the first tag to apply to it. | Nothing: write the exception. |
| V6 | Are instance symbols and `oak_` names ABI | CP 2 | **OPEN.** Not re-run. | T8; L10 | Yes. | Only `pub` non-generic functions, under a documented scheme. |
| V7 | Is reproducibility promised | CP 5 | **OPEN.** Not re-run. | R4 | No. | Yes for `--link oak`; for the C path given the same compiler. |
| V8 | Does a theorem decided in 1.0 stay decided in 1.x | PE 5, PP 1 | **OPEN.** Not re-run. | B9; F6; L10 (TP-09) | It is a promise about the prover, which will change the most. | Yes for a syntactically defined fragment. |
| V9 | The support window for 1.x | CIR 9, RH 8 | **OPEN.** No document. | RH-14 | No. | The newest minor; security fixes to the previous one for 90 days. |
| V10 | Is any Go package part of the promise | CIR 5, CP 1 | **OPEN.** `compiler`, `typechecker`, `parser`, `borrowchecker`, `codegen`, `prove` are still top-level packages. | T7; R4 (a tag makes them a Go module API) | A pushed tag fixes it. | No; move them under `internal/` before the first tag. |
| V11 | Is the C lane, and the host C compiler, inside the verification claim | CB 1, FE 6, SH 5 | **DECIDED.** Road map section 1, 'What v1.0 will claim': the lanes are held to one semantics by a differential gate, and the trusted boundary names the host C compiler on the C lane. | - | - | - |
| PS1 | What `decided`, `proved`, `proven` and 'verified' mean once Lean is not on the path; the status vocabulary | DOC 1, FE 2, TP 7, MC 6 | **OPEN.** `oak help prove`: 'decided, proved by Lean, refuted, or open'. | B5; C0 (RL-1); LDF-16; L10 (PE-11, TP-09); T1 | Status words are a CLI surface; `--json` already carries them. | Four engine-neutral verdicts; rename the per-body `proven`; 'verified' for the build policy only. |
| PS2 | Are `oak protocol`, `--solver` and the Lean flags frozen surface | CLI 5, FE 7, TP 8 | **OPEN.** All present in `oak help prove`. | T1; L10 (PE-11) | A frozen flag for a tool that is to be removed. | No; experimental. |
| PS4 | Quantifier policy in obligations | RL 4 | **OPEN.** Not re-run. | C2, C3 | No. | Quantifier-free obligations; instances explicit in the certificate. |
| PS5 | Do quantifiers exist outside theorems and tests | LDF 13 | **OPEN.** `10-syntax.md` 3e still gives the run-time and the proof meaning. | LDF-16; Q2 | Restricting later is breaking. | No for 1.0. |
| PS6 | May a theorem read or write mutable package state | PE 2, ECH 5 | **LANDED.** Such a row is `open` since #835; whether the checker rejects the body was not re-run. | B3 | Rejecting later is breaking. | Reject in the checker. |
| PS7 | Should a refuted theorem fail `oak test` | DH 5 | **OPEN.** `oak test` reports the count of theorems and does not discharge them (#862). | B6 | A new failure after 1.0. | Yes. |
| PS8 | Can CI tell false from unknown: distinct exit statuses | PE 4, DH 10 | **OPEN.** `oak help exit-codes`: 1 for 'a refuted or open theorem'. | B8; T1 | Exit statuses are frozen with the CLI. | Yes, before the freeze. |
| PS9 | Where loop invariants live | DH 6 | **OPEN.** No syntax (`e06` in the review). | C3; L1 (the word); P1 | Syntax; additive only if the word is reserved. | On the loop. |
| PS10 | What happens to an obligation the prover cannot decide | TP 2 | **OPEN.** Q37 is one case of it. | A5 (a removed check is a discharged obligation); C4; Q37 | A rule that rejects programs under strict and `--verified`. | One rule: default keeps the run-time check, strict and `--verified` reject, `admit` records. |
| PS11 | Does `laws { associative }` remain the spelling of the floating-point regrouping permission | TP 4 | **OPEN.** Not re-run. | Q37; `order` blocks (direction) | Yes if laws ship. | No. |
| PS12 | The default engine; whether the Go twin's cross-check stays on for users; whether the Go kernel is permanent | PP 2, SH 2, SH 3 | **OPEN.** Default `--solver oak` with `--cross go` (help text). Road map row B10 keeps one kernel with a Go twin. | B10; F6 | No. | Oak engines with certificates by default; the twin in CI; `internal/lrat` kept as the second checker. |
| PS13 | How much nonlinear arithmetic 1.0 promises | PP 3 | **OPEN.** A word-level rung decides ring identities in the Go ladder (prover session, section 1). | C1; V8 | No. | Ring identities and constant multipliers; the rest best effort with a reason code. |
| PS14 | Are certificates from an external solver acceptable in the 'native' story | PP 4 | **OPEN.** Not re-run. | B10; G15's wording ('no external prover') | No. | Yes: the kernel is native, search is untrusted. |
| PS15 | Protocol checking at 1.0: bounded reachability only, or inductive proofs too | PP 6 | **OPEN.** Road map rows D2 and D8. | D2, D8 | No. | Compiled explicit-state search at 1.0; k-induction after. |
| PS16 | Protocol semantics: ordered or nondeterministic lines; `fair step` over a payload | MC 1, MC 4 | **OPEN.** Road map row D3 lists the four decisions as text to write; `112-protocols.md` was not re-read. | D3; D7 (the TLA+ export matches or goes) | The meaning of every protocol declaration. | Ordered lines; keep existential fairness and add `fair each step`. |
| PS17 | Does the TLA+ export survive TLC's retirement | MC 3 | **OPEN.** `CHANGELOG.md` lists `oak protocol --tla` and `--conform`. | D7; PS2 | A frozen flag for a retired tool. | One release as an experimental export. |
| PS18 | Where a user goes for model checking: `oak prove` or `oak test` | MC 5 | **OPEN.** Not re-run. | D2, D4 | CLI surface. | Both doors, one engine, one trace format. |
| PS19 | Is the downstream OS corpus part of the v1 gate | MC 7 | **OPEN.** Not re-run. | D7 | No. | Five ported modules here as the acceptance corpus. |
| PS20 | The default exploration budget | MC 8 | **OPEN.** `EX_STATES` is 65,536 (prover session, section 3). | D2; F6 | A default. | 10 million states once compiled, with a time budget. |
| PS21 | Tamarin's role | MC 9, CR 7 | **OPEN.** Not re-run. | G15's wording; R1 (required jobs) | No. | Not a 1.0 goal; out of the required set. |
| PS22 | Is P allowed on a `STATUS.md` row whose theorem is about a hand-written model | FE 3 | **OPEN.** Road map C0 lists the rewording. | C0 | No. | Only as `P(model)`. |
| PS23 | May the standard library ship a `trusted` assembly unit on a tier-1 target | ISA 5 | **OPEN.** Not re-run. | E; S7 | No. | No. |
| PS24 | A documented budget flag for `--verified` | DS 6 | **OPEN.** Not re-run. | A15; T1 | A flag. | Yes. |
| PS25 | May `--verified` trust a cached verdict | CLI 11, CP 6, N 4 | **OPEN.** Road map G13: '`--verified` accepts a cached verdict its owner rewrote'. | B7; G14 | No. | Only re-checkable certificates; a release build verifies fresh. |
| PS26 | Is the solver compiled on first use or shipped built | CLI 10, PP 7, SH 6 | **OPEN.** `--solver-module`: 'solver.wasm … beside the oak executable' exists for one mode. | B8; R4 (what an archive carries) | No. | Shipped. |
| PS27 | Should the proof machinery or the language move on `Result` | DS 5 | **LANDED.** The Go ladder lowers checked forms to `Result[T, Overflow]` (#1121); the Oak twin is open. | - | - | Ratify. |
| PS28 | Budget units: steps define the verdict, wall-clock only aborts | PP 5 | **LANDED.** `--timeout` exits 124 with no verdict (#873). One wall-clock effect remains: which variable order wins the race changes the reported node count (prover session, section 3). | B3 | - | Ratify. |
| PS29 | Is `static_assert` an Oak-level check | AR 4 | **LANDED.** #886; `d12` is `OAK-R0302` at the tip. | - | - | Ratify. |
| PS30 | Speed targets | RL 8 | **DECIDED.** Gate G18 of the road map states them. | - | - | - |
| PS31 | Is 'decided on all N reachable states' acceptable without a certificate | MC 2 | **OVERTAKEN.** Gate G14 requires a certificate for every settled row. | - | - | - |
| PS32 | What 1.0 claims about self-hosting | SH 1 | **DECIDED.** Road map section 4 C, 'What must be Oak, and when': 'the review's recommendation, adopted here'. | - | - | - |
| PS33 | Should bounds, exhaustiveness and loop obligations gate the build at 1.0 | SH 9 | **DECIDED.** Road map section 1, second claim, and rows A5 and C4. | - | - | - |
| PS34 | Do theorems belong in test files | TI 3 | **LANDED.** `oak prove <dir>` proves them (#862). | - | - | Ratify. |
| K1 | What effects a handler or callback may perform | NET 5 | **OPEN.** Handler rows were widened (`6ba124e4`); no rule is written. | S8 (NET-02); L11 | Every callback-taking signature. | An unrowed handler for the general case and a rowed variant. |
| K2 | Are public error ADTs closed for good | HO 2 | **OPEN.** Nothing exists. | S2; LDF-23; LB3 | Adding a variant to a frozen type is breaking without it. | An open marking that forces a wildcard arm outside the module. |
| K3 | Library conventions: short names everywhere; drop package-name prefixes; where realization packages live and how one is selected | SC 3, HO 8, SC 8, HO 5 | **OPEN.** Not re-run. | S2, S6 | Names are frozen with the cut. | Short names; `<port>/native` and `<port>/sim`; module replacement per command. |
| K4 | Text: offset-based or view-based API; `string` or `[]u8` parameters; the Unicode version across 1.x; leap seconds and base64 padding; the float spelling | TXT 1, TXT 3, TXT 6, TXT 7, TXT 8 | **OPEN.** Text still cannot be stored in aggregates (`d03` in the review; #107 open). | S5 | The shape of every text signature. | Decide with #107 before any text package is frozen. |
| K5 | Crypto and randomness: the default source of secret bytes; one home for SHA-256; constant time; SP 800-90A conformance | CR 2, CR 3, CR 5, CR 6 | **OPEN.** Not re-run. | S7 | Package paths and signatures. | The crypto report's. |
| K6 | Hosted runtime: path strings or directory capabilities; no time-zone database; simulated realizations as large as native ones | HO 6, HO 9, HO 10 | **OPEN.** Not re-run. | S6 | A capability parameter cannot be added after 1.0. | Capabilities; no zones in 1.0; equal geometry. |
| K7 | Examples: which lanes each must pass; the six dead examples | ECH 6, ECH 8 | **OPEN.** `examples/bytes`, `io`, `unicode`, `intrusive_scheduler.oak`, `main_scheduler.oak`, `record_composition.oak` are still in the tree; they hold every `->` arm of the corpus and six of the eleven files that use `fn name(` (the others are `examples/atomic_counter.oak` and four files of `examples/hypervisor`). | T6; L2 (GR1: they are what a removal has to migrate) | No. | Delete the six; a generated lane table for the rest. |
| TL1 | The command line: remove `oak file.oak` and `--file`; bare `oak` prints help; no `-v`; which environment variables are stable; success output; the REPL in the promise; flags that cannot apply; `--debug` with `--native` | CLI 2, CP 7, CLI 3, CLI 4, CLI 8, CP 8, CLI 12, CLI 1, WA 10, N 9 | **OPEN.** At the tip bare `oak` starts the REPL and `oak help` still documents the single-file mode, `--file` and `-v`. | T1 | Every one is a frozen surface. | The cli-dx report's answers. |
| TL2 | Testing: the clause-less test package; what identifies a failure; the default seed; which `oak test` flags are promised; whether a second implementation must pass the conformance suite; exit status when nothing ran | TI 1, TI 2, TI 4, TI 6, TI 7, TI 8 | **OPEN.** Not re-run. | T5; LDF-19 | Formats and flags of the testing freeze. | The testing report's answers. |
| TL3 | Editors: is editor support in the promise and for which editors; what a package is when a directory holds unrelated files; when proofs run in the editor; where library sources live for go-to-definition | LE 1 (landed), LE 8, LE 2, LE 5, LE 6 | **OPEN.** A stabilizing row for `oak lsp` and `editors/vscode` exists in `STABILITY.md`. | T9 | The package rule is shared with the command line. | The lsp report's answers. |
| TL4 | Documentation: the specification as the user's reference; how messages cite it; legacy documents; where the changelog starts; the book | DOC 4 (landed), DOC 5, DOC 6, DOC 8 (landed), DOC 9 | **OPEN.** A tour (12 chapters), a proving guide, a CLI manual and `CHANGELOG.md` (one Unreleased section before `v0.1.0`) were pushed by the owner this week. | T6 | No. | The docs report's answers. |
| TL5 | Diagnostics: is the text layout promised; which unit is `column`; renumbering codes once; the exit status of an internal error | DG 1, DG 6, DG 2 (landed), DG 7 (landed) | **OPEN.** One meaning a code and a registry with a rule for taking one (`15-diagnostics.md` 2.1, 2.2); exit 70 with `OAK-I0001` (#874). | T3; N1; N2 | Codes are in `oak.mod` (`admit`). | Promise codes, primary positions and a JSON schema; not the layout. |
| Y1 | Modules: a pin that hashes content; two majors of one module in a build; the SemVer level as a minimum; `internal` as a reserved segment; a nested `oak.mod`; `compat`/`upgrade` beside `try`; the format version of `api.json`; theorems, refinements and effects in the API; a registry | MP 1, MP 2, MP 3, MP 7, MP 8, MP 11 (landed), TP 9, MP 5 (landed), MP 10 (decided) | **OPEN.** modules-packages F7 and F8 REPRODUCE at `712782a3`; F2, F3 and F6 are FIXED (the snapshot holds effects, refinements, theorems and laws; `e548d423`). The road map's section 1 puts a registry outside the promise. | T4; L3 (MP-08) | The manifest and the snapshot are frozen formats. | The modules report's answers. |
| Z1 | Backends and targets: a named, tested set of C compilers; root `pub` functions as C exports and user names in emitted C; the macOS deployment target; static-PIE for Oak-linked Linux executables; whether a freestanding object exports `main`; the `oak_host_*` hook set | CB 2, CB 4 (landed), CB 5 (landed), N 6, N 7, TG 10, TG 11 | **OPEN.** #938: one injective mapping for names; a root `pub` function with a reserved name is exported as `oak_0_<name>`, and its note asks the owner to confirm. #1150 sets a compiler floor (N4). | R2, R5; T8 | Symbol names and the host boundary are ABI. | Confirm #938; `export("...")` only; one deployment target; `oak_main` only. |
| Z2 | Wasm: the feature level and stack of a WASI build; what `oak run` gives a WASI guest; embedding; a hosted playground; preview 2, components, threads | WA 3, WA 4, WA 6, WA 7, WA 8, WA 9 (decided) | **OPEN.** The road map's section 1 puts preview 2 and the Component Model outside the promise. | R3 | An artifact contract. | The wasm report's answers. |
| Z3 | Performance policy: is benchmark CI a gate; which hardware defines the numbers; what 1.0 promises about compile time | PERF 2, PERF 3, PERF 4 | **OPEN.** Not re-run; a second measurement at the tip is in flight. | F7 | No. | Deterministic counters gate; wall-clock blocks a release only. |
| Z4 | Repository and process: direct pushes to the default branch; CI capacity; `go install`; renaming `specification` to `main`; where security reports go; rewriting history; what agent sessions may do; a second owner; `experiments/verification-poc` | CIR 1, CIR 2, CIR 6, CIR 8, RH 4, CIR 10, RH 5, RH 6, RH 9, RH 10 | **OPEN.** Direct pushes continue (the brief lists this week's); the branch is `specification`; no `SECURITY.md`. | R6; R4 (a branch name is in every link after the first tag) | A rename is free until the first tag. | The governance reports' answers; rename before `v0.1.0`. |
| Z5 | Issues and pull requests the reviews asked about: close #48 and #110; #108; take the fix out of #745; #792 and #793; #829 | TS 10, CS 9, APR 10 (landed), CP 9 (nd), LE 9 (nd) | **OPEN.** #48, #50, #80, #107, #110 and #113 are open and untouched since September (`gh issue view`, 2026-12-01). The exhaustiveness fix of #745 is in (adt-patterns-records F3 FIXED). #792, #793 and #829 were not looked at. | LDF-21 | No. | Close the four stale issues; rewrite #50. |
| Z6 | The `license` field of the editor extension | RH 7 | **OVERTAKEN.** `editors/vscode/package.json` at the tip has no `license` field; the project carries no license file by decision (`e7d4dba0`). | - | - | - |

### 5.6 Abbreviations of the reports

APR `adt-patterns-records`, AR `redteam-arith-types`, BO `borrowing-ownership`, CB `c-backend`, CIR
`ci-release`, CLI `cli-dx`, CP `compiler-pipeline`, CR `stdlib-crypto`, CS `concurrency-systems-surfaces`, DG
`diagnostics`, DH `dogfood-hosted-apps`, DOC `docs-consistency`, DS `dogfood-systems`, ECH
`examples-corpus-health`, EF `effects-discipline-memory`, FE `formal-estate`, HO `stdlib-hosted`, ISA
`replace-sail-isa`, LDF `language-design-freeze`, LE `lsp-editors`, MC `replace-tla-modelcheck`, MP
`modules-packages`, MS `redteam-memory-safety`, N `native-arm64`, NET `lib-networking`, OPT `optimizer`, PE
`prove-engine`, PERF `performance`, PP `prover-performance`, RH `repo-hygiene-governance`, RL `replace-lean`,
SC `stdlib-core`, SF `syntax-frontend`, SH `selfhost-strategy`, TG `targets-rv64-cross`, TI `testing-infra`,
TP `types-as-proofs`, TS `type-system`, TXT `stdlib-text`, WA `wasm`. "SF 3" is question 3 of that report's
"Open questions for the maintainer", as numbered in `synth/ALL-OPEN-QUESTIONS.md`.

### 5.7 Freeze risks that never became a question

`synth/ALL-FREEZE-RISKS.md` holds the 40 reports' freeze risks. Twelve reports' risks were consolidated at
the review into the freeze report's register (its 4.4, rows C1 to C43) and are in the rows above. The other
28 were read here by title. Most restate a question that is in a row above. These do not: each is a surface
that a release would fix by accident, and each belongs to the contract of the road map row named. None needs
the owner unless the row's owner cannot settle it.

| Road map row | Surfaces no question covers | Reports (freeze-risk number) | To settle |
| --- | --- | --- | --- |
| R4, R6: the first tag | What is in the tree at the tag (tracked executables, a jar, the Arm-derived tables), because the module zip keeps it; the archive's layout | RH 3, RH 4; CIR "Tags" | Before `v0.1.0`, with Q17, Q18, V10 and V4 |
| T1: the command-line contract | Where `oak build` writes by default; the text of `oak version`; the positional pseudo-flags (`--packages`, `--args`); `-` for standard input and output; `--cases` meaning three things | CLI D6, D7, D8, D16; PP 4; MC R6 | In T1's golden test; `-` is a reservation and so belongs with W1 |
| B8: the prove command | Row text and counters that embed engine internals; environment switches that change verdicts; the bounded quantifier's cost model; the stream format between the Go and the Oak solver; a C compiler as a prerequisite of `oak prove` | PP 2, 5, 7; SH "Go-to-Oak stream", "The C compiler as a prerequisite"; MC R9 | In `--json`'s schema (TP-09); text and counters outside the promise (V8) |
| C0, B5 | Witness strings in proof records that carry a Lean theorem name; the shape of the Lean statement (`forall fuel, f fuel = some true`); the projection's format | FE 5; DS 7; RL R6 | With LB1 and PS2 |
| T3: diagnostics | The error limit; levels; the Go package `diagnostic` | DG "Error limit", "Levels", "`diagnostic` package shape" | With TL5 and N1 |
| T4: modules | Package naming (name equals last segment); the cache layout, `.oakdigest` and `vendor/modules.txt`; lexical details of the manifest; the module path as identity with no registry | MP 7, 10, 11, 12 | In the manifest's grammar, which L3 touches anyway |
| T8: the C interface | The exported layouts of `string`, views and spans; `// @source` and `// @signature` in emitted C; `(section: ...)` | CB 3; CP "metadata in emitted C"; DS 8 | With Z1 and I6 |
| T9: editors | The `oak lsp` invocation and its flags; setting names; language ids; the extension's identity; proof verdicts as diagnostics | LE 1, 3, 4, 5, 6; RH 7 | With TL3; the identity with Q17 |
| A11: discipline | `while i < len(v)` fails the strict profile's loop shape | DS 12 | With ED3 |
| A15: the native lane | The `native:` lines on standard error; `OAK_VERIFY_*`, `OAK_NATIVE_*`, `OAK_OPT_*`; the verdict cache's format; symbol naming; `94-assembler.md` section 9 as normative text | N (ten surfaces) | Moot at 1.0 if Q15 makes `--native` a preview |
| E, R5: assembler units | A unit's header accepts `: T` and `-> T`; which instructions a unit may use; pseudo-instruction names; feature names in `dispatch { }`; file suffixes and the `arch` directive; the `arm64` namespace | CS R7; ISA 2, 3, 5, 6, 7 | The first is one more spelling for GR1; the rest with Q11 and Q33 |
| S8: networking | Module path, handle types, error conventions, generated names and limits of `lib/rpc` | NET F2 to F12 | Moot at 1.0 if Q8 keeps networking outside the promise |
| `83-modules.md` | "Whole-program, one translation unit" as a stated design | PERF | State whether separate compilation may follow in 1.x; it is additive if nothing promises the opposite |

## 6. Risks and unknowns

- **The critical path is the owner's time.** 153 rows are open and none of section 6 is answered. The work
  behind them in this stream is a dozen S, ten M and one L, much of it parallel; the decisions have no size. Batching by sitting (5.2)
  and ratifying the 16 landed rows first is the only way G19's first condition closes.
- **The tree answers questions by moving.** `f0d3dbc5` made the annotated machine-sized names build while
  Q4's recommendation was to reserve them. Fifteen library package changes landed with no tier (Q7), a
  `sync` package with no thread model (RT3), and about 40 Lean modules against G15 (LB1). Each makes one
  answer dearer without anybody having chosen it. 32 questions are in the LANDED state for this reason.
- **The first tag is in flight.** Four answers are fixed by it: Q17, Q18, V10, V4.
- **Reserving words has started to cost.** At the review no file of the tree used a word of W1's list as a
  name. At the tip six declarations do, and one is a public function of a package that landed this week.
- **Fixes reject programs with no written exception.** The fix effort has made accepted programs errors
  at least a dozen times (N14 lists five that were flagged for the owner; others in the landed log are #869,
  #914, #1053, #1054, #1057, #1067, #1081, #1084, #1101, #1104 and #1107).
  That is right before a tag and is formally a break after one, until V4 is written into `STABILITY.md`.
- **Several migrations, or one.** L1, L2, L4 and L6 each reject programs. Landed in four releases they are
  four migrations. No rewriting tool exists: `oak fmt` changes whitespace only, and the full formatter
  (SF-17) is an L.
- **Writing the grammar may find more to decide.** Since #831 the parser tells a declaration from an
  expression by scanning without a bound. An EBNF may show productions that need a decision that is in no
  list; SF-05 is sized M on the assumption that it does not.
- **The promotion rule has no witness here.** `STABILITY.md` promotes a row when "a second project" has used
  it for a release. Whether Oak OS and the database build against the tip was not determined (section 8),
  and features in frozen rows are not used by the tree itself (`return`, `defer`, operators: the freeze
  report's F12).
- **One word, two uses.** The prover session wants `invariant` as a kind word (P1); the reviews want it for
  loop invariants (PS9). One reservation in L1 serves both, but only if L1 lands before either.
- **This stream's rows that other streams hold.** LDF-7 (A11), LDF-15 (A13), LDF-16 (C0), LDF-17 (B6),
  LDF-19 (T5, A18), LDF-22 (S9) and LDF-23 (S2) close only when the other stream's row does.

## 7. Done since the review

No row of workstream L and no LDF item is done in full. These parts are.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| L2: SF-04, DG-11, ECH-10 | A file holds its package clause, imports and declarations; a REPL directive in a file is a syntax error | #1054, #871 | Landed-log rows "A14, L2". At the tip `f04` and `c11` print `OAK-P1003` and no REPL text; syntax-frontend F5 and F6 are FIXED at `712782a3` |
| L2: SF-02 | A syntax error keeps its position and code through every command | #871 | `a02` at the tip: `OAK-P1005: a02_for.oak:3:13`; syntax-frontend F2 FIXED |
| L2: SF-03 | A statement the parser cannot finish is a syntax error, not a drop | #907 | Landed-log row A14; syntax-frontend F4 FIXED |
| L4: TS-03 (B2) | A proof and a build agree on `int` | `ffa06553`, #904 | `z03`: `decided int_wrap` with `--solver go`; `b03` exits 1; type-system F3 FIXED |
| L4: the hole of TS-01 | A signed index needs a lower bound before its check is removed | #838, #846 | `b13` exits 133 at the tip (it read out of bounds in the review); type-system F1 FIXED |
| L4: CB-07, targets T1, DH-05, ECH-3, the annotated half | Annotated `int`, `uint`, `uptr`, `byte`, `rune` build | `f0d3dbc5` | `b02` and `u01` exit 0 at the tip |
| A6: TS-02 | A literal outside a refinement is an error | #848 | `e02` at the tip: `OAK-T0603 … literal 14 is outside the refinement Slot` |
| A9: TS-05 | An unknown type name is an error | not traced to one change | `b10`, `z02` at the tip: `OAK-T1002 … unknown type u12`; type-system F5 FIXED |
| A13: CP-04, DG-04 | A second declaration of a name is an error | #835 | `c18`, `c19` at the tip: `OAK-T1003 … already declared in this package` |
| L9: part of LDF-13 and H2 | A missing `main`, a `main` with parameters and a result the entry code cannot return are diagnostics; `90-backend.md` §3a | #869 | `g11` (`OAK-C0201`), `g08` (`OAK-C0202`) at the tip |
| L11: SC-04, request R3 | A named span is lent as a view by `view(s)` | `f0d3dbc5` | `z04` exits 10 at the tip |
| L11: BO-2 | A function whose region is not the elision of its type cannot become a value | not traced to one change | borrowing F3 FIXED at `712782a3`; not re-run here |
| B6: part of LDF-17, TP-04, AR-09 | `static_assert` is decided by Oak on every lane | #886 | `d12` at the tip: `OAK-R0302 … the left side is 8 and the right side is 5` |
| A11: part of LDF-7 | The conditional shape of self tail recursion is lowered | `02bfada7`, `ff9a2309`, #1009 | `j03` exits 0 at `--opt 0` (139 in the review) |
| A13: part of LDF-15 | A function whose result is a function type builds | not identified | `c04` exits 5 at the tip (a C error in the review) |
| L10: part of DOC-06 | `CHANGELOG.md`, and `STABILITY.md` defines its marks by it | the owner's direct pushes | Both files at the tip |
| L10: part of LDF-12 | Section numbers in `20-types.md` are unique | not identified | `grep` at the tip; `TestSpecSectionHeadingsAreUnique` in `docs_spec_integrity_test.go` |
| L10: part of LDF-11 | Rows for the CLI, the testing library, the language server and the data model; a test from each row to an evidence file | not identified | `STABILITY.md` (46 rows); `compiler/source_surface_contract_test.go` |
| T3: the freeze report's F17 | No REPL text in a file's errors; the widening error no longer names `__inl1_arg0` | #871, #1118 | `c11`, `b15` at the tip |

## 8. Not determined

- **Whether Oak OS and the database build against the tip**, which is what the promotion rule of
  `STABILITY.md` and the release candidate (X3) rest on. Neither repository was looked at.
- **The source-text items of SF-07** (a byte-order mark, bidi controls, a lone CR, raw NUL), **a newline in a
  string (GR5), shadowing by match binders (I4), a constant shift count (I3):** not re-run at the tip; their
  rows in 5.5 say so.
- **Seven review questions** (rows O6, ED3, ED5, ED9, RT9 and two of Z5): the area has landed changes and the
  specific case was not re-run.
- **Which change made a function-typed result build** (`c04`), made unknown type names errors and added
  the rows and the test of `STABILITY.md`: the behavior is on the tip; the commit was not traced.
- **The freeze risks of 28 reports were read by title** (`ALL-FREEZE-RISKS.md`), not in full: 5.7 lists
  the ones that looked uncovered. A risk whose title reads like a covered question and is not one may be
  missing.
- **Decisions in the ledger before its last 1,500 lines** were read only where a line names the owner
  (lines 42, 138, 222, 309, 312, 496, 567, 607, 649, 756, 781, 802, 874, 998). A decision recorded there in
  other words may be missing from 5.4.
- **`112-protocols.md` was not re-read** for the four semantic decisions of row D3 (PS16), and
  `60-effects-allocation.md` was not re-read for the effect questions (ED1, ED10, ED11).
- **The default optimization level at the tip** (Q14) and the WASI and target rows (Z1, Z2) were taken from
  the landed log, not run.
