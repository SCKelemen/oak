# Language and types: what remains

Stream `language-types`: the work items of four review reports
(`type-system` TS-01..19, `adt-patterns-records` APR-1..25,
`syntax-frontend` SF-01..21, `redteam-arith-types` AR-01..17; 82 items),
the rows of road map §4 that cite them (A2–A6, A8–A10, A12–A15, A17, A18;
also B1, B2, B4, B6 and L1, L2, L4, L10, which other streams own) and
their open questions. State is at `specification` @ `98c4b0fb3`
(2026-11-30 23:09). Evidence marked "own run" is a run of the reviewer's
probe on 2026-12-01 with the compiler built from that commit,
`S/bin/oak-perf2`,
on darwin/arm64. Probe names (`s/h08`, `q/u17`, `r11`) are files under
`R/probes/<report>/`. Programs written
for this inventory are cited as `mine/<name>` and are in
`S/roadmap/language-types-work/mine/`;
the run logs are in
`S/roadmap/language-types-work/logs/`
and the working notes in
`S/roadmap/language-types-work/notes.md`.
"Verifier" is the row of
`R/reverify-2026-11-30/verify-language.md`
or `verify-redteam.md` beside it (at `712782a3`), or of the evening run
in `reverify-2026-11-30-evening/` (at `69d33c94`).

## 1. Finish line

What must hold at v1.0 for this stream, in the road map's words (§3), with
the stream's share made checkable.

**G10 One semantics.** "The interpreter, the C lane at every optimization
level, the native lane and the WASI lane agree on values and output over
the corpus and over generated programs, checked on every commit. A verdict
names the source body it judged." For this stream:

- Every reproduction of the arithmetic red team (`probes/redteam-arith-types/repro`,
  29 programs) and of the pattern report (`probes/adt-patterns-records/p`)
  that builds returns the specified value on `oak prove`, C at `--opt 0`
  and `--opt 3`, `--native` and, where the target admits it, wasm.
- Three generators are tests in the tree and run on every commit: the
  match differential (APR-5: random closed ADT universes, analyzer
  against brute force, every lane selects the same arm, 10k cases under
  60 s), the arithmetic differential over the paths that bypass the
  helpers (AR-14: groups `mixed32`, `impl`, `k`/`g` variants, `pub` and
  private, against an oracle that never saw the compiler), and the
  type-system soundness corpus (TS-16: checker verdict, no later-stage
  failure, expected exit status).

**G11 Safe subset.** "No known way for safe code to reach undefined
behavior. Emitted C is clean under AddressSanitizer and
UndefinedBehaviorSanitizer over the corpus and the committed probe sets. A
removed check is a discharged obligation." For this stream:

- The signed-index and refinement-introduction holes stay closed: the
  regression cases `type-system/f01-*`, `f02-*` pass on the `build` and
  `sanitize` lanes (TS-01, TS-02).
- Each bounds check the compiler removes is an obligation at machine types
  that `oak prove` discharged, and a signed-index case is refuted (TS-19).
- A `pub(opaque)` type cannot be compared, zero-initialized, measured or
  composed outside its package (APR-11).

**G12 Fail-closed front end.** "No program the front end accepts fails in
the C compiler; no input makes the compiler panic, hang or drop source
text silently." Checkable form for this stream:

- Over the four probe corpora (1,556 `.oak` files) no program passes `oak vet`
  and then fails in the C compiler, or in code generation without an
  `OAK-` code and a position.
- No input makes `oak vet` crash. Every input of
  `probes/syntax-frontend/h` and `s` finishes within a stated bound: one
  diagnostic in under 1 s for the three depth cases, parsing stops after a
  fixed number of syntax errors, and time(2n)/time(n) is below 2.5 for the
  eight generators of `syntax-frontend` F8 (SF-11).
- A statement or expression the parser cannot finish is a diagnostic
  (SF-03, held by `FuzzParse`).

**The share of G19 (decided surface) these reports feed**, through L1, L2,
L4 and L10: one grammar is normative and the parser accepts no other
(SF-01, SF-05 to SF-10, SF-14, APR-12); future words and `__` are reserved
(SF-12, SF-13); the integer model, the index rule and constant overflow
are decided and implemented (TS-01, TS-04, TS-12; Q4); `STABILITY.md` has
a row for the lexical surfaces and no row for patterns, sums or records
that behavior contradicts (SF-05, APR-15).

**The share of G13** (true verdicts) from the arithmetic red team: B1
(AR-07), B2 (TS-03), B4 (AR-01), B6 (AR-09).

**Explicitly after 1.0** (the review's P2, or "can follow compatibly"):
or-patterns, guards, ranges, destructuring, field defaults, record update
(APR-25); byte literals and `\u{…}` (SF-21); zero-initialized ADT
constructors for C consumers (APR-24); a constant index past a static
extent as a compile error and the linear literal chain (TS-18). `core/wasm32`
scalar coverage (AR-15) is outside the promise if Q10 is answered as
recommended. A formatter's output is not part of the promise
(`syntax-frontend` question 11), so SF-17 can ship after the grammar is
frozen without breaking it.

## 2. Where it stands at `98c4b0fb3`

The defects are mostly closed and the rules are mostly not decided. Every
critical and high finding of the four reports is fixed except two that
wait on the owner (the statement separator, Q5; the machine-sized
integers, Q4). The verifiers' tables hold 36 rows for these reports; the
other findings and the reports' debt items were run here for the first
time, and most of them are open. What the tip still
lacks is of three kinds. First, the tests that would keep the fixes fixed:
none of the three generators the reports asked for is in the tree, and
the regression corpus holds 71 cases where these reports have about 1,550
probe programs. Second, the last fail-closed leaks: six shapes still pass
`oak vet` and fail in the C compiler or in code generation, one of them
(an identifier the C compiler refuses) found by this inventory, and the
parser's work is unbounded on hostile input. Third, the whole of the
freeze share: statements need no separator, no future word is reserved,
the grammar is not written down, and 24 of the reports' questions about
the lexical, pattern and integer surface have no answer and no row in the
road map's register. Five rows (TS-08, APR-9, APR-13, APR-14 and the
nested binding of APR-2) were closed, in whole or in part, by refusing on
the compiled lanes programs the reviewers had marked must-accept: shapes
as values, record composition, empty struct values, nested binding
patterns. `oak prove` still decides theorems about two of these shapes
(own run); that split is Q22.

**Counts.** Items listed: 85 (the 82 work items and X1 to X3). Done 31.
Partly 18. Open 29. Decision 7. Obsolete 0. Not determined 0 as whole
items; seven acceptance clauses and four other facts could not be
checked and are in section 8.

| Report | Items | Done | Partly | Open | Decision |
| --- | ---: | ---: | ---: | ---: | ---: |
| `type-system` | 19 | 8 | 7 | 3 | 1 |
| `adt-patterns-records` | 25 | 8 | 6 | 9 | 2 |
| `syntax-frontend` | 21 | 3 | 2 | 12 | 4 |
| `redteam-arith-types` | 17 | 12 | 3 | 2 | 0 |
| In no report (X1–X3) | 3 | 0 | 0 | 3 | 0 |
| **Total** | **85** | **31** | **18** | **29** | **7** |

By the review's priority, of the 82: P0 52 (25 done, 12 partly, 9 open,
6 decision); P1 26 (6 done, 6 partly, 13 open, 1 decision); P2 4 (all
open).

**The rows of road map §4, for this stream's items only.**

| Row | State | This stream's items in it |
| --- | --- | --- |
| A2 | Partly | APR-1, APR-3 done; APR-2 lacks nested bindings (Q21); APR-23 open |
| A3 | Done | AR-06 |
| A4 | Done | AR-02, AR-03, AR-04 |
| A5 | Partly | TS-01's hole closed; the second half (TS-19) open |
| A6 | Done | TS-02 |
| A8 | Open | APR-11 |
| A9 | Partly | APR-6, APR-8, TS-05, TS-06 done; APR-4 lacks the fail-closed assertion |
| A10 | Done | TS-09 |
| A12 | Done | TS-07 (and TS-11) |
| A13 | Partly | TS-08, APR-7, APR-10, APR-14, AR-05 done; TS-10, APR-9, APR-13 partly; AR-12, X1, X2, X3 open |
| A14 | Partly | SF-02, SF-03 done; SF-11 open |
| A15 | Done | AR-10 |
| A17 | Done | AR-08 |
| A18 | Partly | TS-16 and AR-14 partly; APR-5 open |
| B1, B2, B4, B6 | Partly | TS-03, AR-09, APR-18 done; AR-07 and AR-01 lack one clause each |
| L1 | Open | SF-12 waits on the word list; SF-13 partly |
| L2 | Open | SF-04 done; SF-01, SF-09, SF-14, APR-12 wait on the owner; SF-05 to SF-08, SF-10 open |
| L4 | Partly | TS-04 and TS-01 partly; TS-12 waits on the owner |
| L10 | Open | APR-15 |

**The review's 41 open questions of these reports.** Nine are answered by
what landed (listed at the end of section 7). Eight are carried by a road
map decision: Q4 (`type-system` 1, 2), Q5 (`syntax-frontend` 1, 5), Q21
(`adt-patterns-records` 1), Q22 (`type-system` 4; `adt-patterns-records`
4, 6). The other 24 have no number in the road map; section 5 groups them
as LQ1 to LQ18.

**The gates.**

- **G10.** No lane disagreement is known in this stream at the tip. Of
  the 29 arithmetic reproductions, 27 behave as specified on the C lane
  (own run; `r11` does not build, AR-12, and `r21` tests a claim the
  specification no longer makes, AR-13), the ten critical and high ones
  on every lane (verifier), and the pattern probes named in the
  acceptance criteria return their expected values. Nothing
  in the tree would find the next one: APR-5 is not written, AR-14's
  generator is not ported, and `core/wasm32` refuses the mixed-width
  programs outright (AR-15).
- **G11.** The two critical holes of this stream (a signed index under an
  upper-bound guard, a refinement entered without its check) are closed
  and held by corpus cases on the build and sanitizer lanes. A removed
  check is still the result of an analysis, not a discharged obligation
  (TS-19), and three of the four opaque-type holes are open (APR-11).
- **G12.** For the review's type-system corpus the gate's first clause
  now holds: no probe passes `oak vet` and fails in the C compiler, where
  37 labelled probes did at the review. It does not hold in general: six
  shapes pass `oak vet` and fail in C or in code generation at the tip
  (`int(5)`; `[4294967296]u8`;
  `Opt[[4]u8]`; an array of function values; a generic function as a
  value; an identifier with a joiner, a combining mark or a fullwidth
  letter). The second clause does not hold: 15 of the 168 hostile inputs
  of the syntax review run past 20 s, time is quadratic in three of the
  four generators measured, and there is no limit on depth or on the
  number of errors (SF-11). No input crashed the compiler in the roughly
  950 programs run for this inventory.
- **G19, this stream's share.** One item is done (a file holds
  declarations and imports only, SF-04). Statements need no separator, no
  word is reserved, the three variant forms and five superseded spellings
  parse, `10-syntax.md` has no grammar, and `STABILITY.md` is unchanged.
- **G13, this stream's share.** Done but for one rule and one theorem: a
  constant shift count written as an expression is not checked statically
  (AR-07), and one true 32-bit multiplication theorem is `open` (AR-01).

## 3. Remaining work

One row per item that is not done: 51 of the 82 work items and three
items (X1 to X3) that are in no report's list and that G12 needs. Rows are
in the order of road map §4: A, then the rows of B and L that cite these
reports, then the reports' items that no row of the road map cites. "P1"
and "P2" in the Source column are the review's priority where it is not
P0 (P1: should precede 1.0; P2: 1.x). "Own run" as in section 7.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A2 / APR-2 | Lower nested variant and literal payload patterns, nested bindings, top-level bindings and string literals on the C lane | `adt-patterns-records` F1, F6 | PARTLY | Done (#833, `02bfada7`): `n2`, `n3`, `n4`, `b1`–`b4`, `e21` give 210, 128, 2, 5, 7, 3, 123, 5 (own run); the string `/* match expression */` is no longer in `codegen/`. Left: a name bound under a nested variant (`n5`, `.Some(.Some(n))`) is refused (`OAK-C0301`, #1057) where the criterion wants 41. | M | Q21 (recommended: lower them) | `n5` exits 41 on the C lane and with `--native` | — |
| A2 / APR-23 | One shared match lowering in the IR; the native lane accepts nested patterns | `adt-patterns-records` §6; P1 | OPEN | Own run: `oak build --verified n2.oak` stops at "left to the C backend: the payload pattern .Some(true)". The C lane has four match emitters in use (`emitMatchReturn`, `emitMatchStatement`, `emitMatchExpressionInline`, `emitBoolMatchReturn`) and three that nothing reaches (`emitMatchExpression`, which has no caller, and `emitADTMatch` and `emitScalarMatch`, called only from it; `codegen/codegen.go:5222–5360`). | L | APR-2 | `--verified` builds `n2`; one C emitter for matches | — |
| A5 / TS-19 | Each elided bounds check is an obligation `oak prove` discharges at machine types | `type-system` §6; A5 second half, C4; P1 | OPEN | Elision is still the extent analysis (`STATUS.md` row "Extent facts / bounds-check elision": "implemented subset"); road map G11 state: "bounds elision that still rests on pattern matching". `oak build --sanitize=elision` keeps the removed checks; nothing generates an obligation. | L | G18 (the prover is on the build path), B4 | One generated obligation per elided check, discharged; a signed-index case is refuted | — |
| A8 / APR-11 | Close the opaque-type holes | `adt-patterns-records` F11 | OPEN | Own run of `mods/`: outside the package `p == q` builds and exits 42 (`eq`), `p: geom.Point` without an initializer builds and exits 5 (`zero`), `static_assert(offset_of[geom.Point](y) == u32(4))` builds (`layout`). `compose` is refused, with `OAK-T0901` (a composition), not `OAK-M0110`. Field read, write, construction and match are `OAK-M0110`. | M | The owner's answer on zero values (section 5, LQ9) for `zero`; none for `eq` and `layout` | `mods/eq`, `zero`, `layout`, `compose` each report `OAK-M0110` | — |
| A9 / APR-4 | Exhaustiveness fails closed when coverage is unreliable | `adt-patterns-records` F3 | PARTLY | Done: the payload-type fix (`typechecker/pattern_analysis.go:98`), `u4`, `u5` are `OAK-T0201`. Left: `emitMatchAnalysisDiagnostics` returns without a diagnostic when `!analysis.Reliable` and trusts that pattern checking reported something (`pattern_analysis.go:411`); no assertion makes "unreliable and no error" an error. | S | — | A checker assertion: an unreliable analysis with no reported error is an error; a test that injects one | — |
| A13 / TS-10 | Duplicate declarations and reserved builtin names | `type-system` F13, F14 | PARTLY | Done: two functions of one name are `OAK-T1003` (`s/h07`, #835); a function named like a primitive type is `OAK-T1003` (`builtin_shadow2`, #1064). Left: two declarations of one type name are accepted (`s/h08`, own run, exit 0); a user function named `u8_trunc_u32` replaces the builtin (`builtin_shadow` exits 7), which #1064 made the rule and Q23 asks to reverse. | S | Q23 for the builtin names; none for the duplicate type | `s/h08` and `last/builtin_shadow.oak` rejected by `oak vet` | — |
| A13 / APR-9 | Record composition: implement for structs or reject | `adt-patterns-records` F8 | PARTLY | Done by refusal (#1053): `r3`, `r3b` are `OAK-T0901`. Left: `examples/record_composition.oak` is still tracked and does not parse (own run: 14 errors); a composition written struct-first (`r3c`, `struct { z: i32 } & Point2`) is reported as `OAK-P1007` "an expression cannot stand at the top level". | S | Q22 for whether composition is implemented later | The example builds or is removed; `r3c` is refused as a composition | — |
| A13 / APR-13 | Empty structs: nominal identity and emission | `adt-patterns-records` F12 | PARTLY | Done (#1053, `c9441469`): `take(b)` is `OAK-T1101 expected EmptyA, got EmptyB` (`r11`); an empty struct works as a phantom argument (`a/k25` exits 0). Left: an empty struct value is refused (`OAK-T0901`, "no compiled lane represents a zero-sized value"), so `take(a)` cannot exit 3 as the criterion asks; by the landed log (#1053) `oak prove` and the REPL still run such values (Q22). | S if the refusal stands; M to represent zero-sized values | Q22 | `r11` with `take(a)` exits 3, or `40-records.md` §11 says an empty struct is a marker only | — |
| A13 / AR-12 | Array lengths outside `u32` | `redteam-arith-types` 12; Q29 | OPEN | Own run: `big: [4294967296]u8` passes `oak vet` and fails in the C compiler ("initializer for aggregate with no elements requires explicit braces"), with or without the `len(view(&big))` of `r11`. | S | Q29 | `r11_bigarray.oak` fails in the checker with a positioned error | #1170 (`sam/array-length`) in the merge gate: emits the zero value, `OAK-R0307` for `len`, `view`, `span` and constant slices of 2^32 elements and more |
| A13 / X1 | A generic function used as a value | `type-system` F12 (in no work item's criterion). G12 needs it: `vet` passes and `build` fails with no code | OPEN | Own run: `f := identity` (`q/q04`, `q05`) passes `oak vet`; `oak build` stops with `codegen: inferred callable f has no supported C signature`, no code, no position. | S | — | `oak vet` refuses it with a code and a position, or it builds | Not assigned. The ledger names "function values on the C lane" as the batch after `sam/elements-and-arguments` |
| A13 / X2 | Element and argument kinds the C lane cannot emit; generic bodies it does not specialize | Road map G12 state, from the lists of #1106, #1081, #1112, #1102 | OPEN | Own run: `o: Opt[[4]u8]` and `fs: [2](u32) -> u32 = [one, two]` pass `oak vet` and fail in the C compiler (`incomplete type 'void'`). A generic body that holds a function literal is refused with a reason that names something else (`mine/genlit.oak`: "cannot instantiate apply: type arguments must be mangleable concrete types", `OAK-T0000`); the road map lists a quantifier in a generic body beside it, which was not run. A marker on a generic function is accepted and ignored (Q31, not run). | M | Q31 for the markers | No program of the two lists passes `vet` and fails in C; each unspecialized generic has a reason (`OAK-T1007`) | `sam/elements-and-arguments` (assigned, in work); #1137 (`sam/generic-bodies`) in the merge gate |
| A13 / X3 | An Oak identifier the C compiler refuses | New, found with the tip compiler; the review's F11 ran `oak vet` only. G12 needs it | OPEN | Own run (`mine/id_*.oak`): an identifier holding U+200D, U+200C, U+0301 (`café` in NFD) or U+FF41 (fullwidth `a`) passes `oak vet` and fails in the C compiler ("character <U+200D> not allowed in an identifier"). `café` in NFC, Cyrillic `а` and Greek `λ` build and exit 0. | S | The identifier policy (section 5, LQ4) decides which are refused; escaping them in the emitted C needs no decision | The eight `mine/id_*.oak` programs build and run, or are refused by `oak vet` with a named diagnostic | — |
| A14 / SF-11 | Bound the front end's work | `syntax-frontend` F8, F9 | OPEN | Own run, `oak vet`: `fn_nested` 5,000 / 10,000 / 20,000 takes 2.9 / 10.9 / 43.7 s and prints 49,999 diagnostics; `colon_paren` 10,000 / 20,000: 8.0 / 33.5 s; `struct_open` 10,000 / 20,000: 5.4 / 21.3 s. Of the 168 inputs of `h/`, 15 hit a 20 s limit and none crashes; `052_try_chain_100000` prints 100,000 diagnostics. The parser has no tree-depth limit and no error limit (no such name in `parser/`, `layout/`, `compiler/modules.go`). The three stack-overflow inputs were not run (section 8). | M | — | One diagnostic in under 1 s for `030_parens_3000000`, `035_unary_2000000`, `075_long_dot_chain`; parsing stops after a fixed number of errors; `parser/scaling_test.go` holds time(2n)/time(n) below 2.5 for the eight generators | — |
| A18 / APR-5 | Match differential test | `adt-patterns-records` F1–F3 | OPEN | No such test in the tree. The match tests are fixed programs (`e2e_match_arms_test.go`, `e2e_match_nested_test.go`, `e2e_match_catchall_test.go`, `match_lowering_test.go`) and 19 corpus cases. | M | APR-2 for nested bindings | Random closed ADT universes and arm lists: the analyzer's verdict equals brute force; C, native and interpreter select the same arm; 10k cases under 60 s | — |
| A18 / TS-16 | The probe corpus as a gate | `type-system` T3 | PARTLY | Done (#854, #938): `regressions/` holds 185 programs, 32 of them from this report (and 19, 5 and 15 from `adt-patterns-records`, `syntax-frontend` and `redteam-arith-types`), the ledger is empty, and `ci.yml` runs it in the `packages-rest` shard with missing lanes as failures. Left: the corpus has 32 cases where the report has 323 probes, and no `reject/` and `accept/` split with expected exit statuses. Own run of the whole probe directory at the tip (327 files): of 274 must-reject, 247 are rejected by the checker, 25 are accepted and run, 2 are refused in code generation and none fails in C; of 47 must-accept, 31 run and 16 are rejected. At the review, of 271 must-reject: 199, 38, and 34 that failed after the checker; of 47 must-accept: 25 ran, 19 were rejected and 3 failed after the checker. | S | TS-04, TS-10 and TS-12 decide the expected verdict of the integer-model, duplicate-declaration, shadowing and constant-overflow probes | `TestSoundnessCorpus` over `reject/` and `accept/`: checker verdict, no later-stage failure for accepted programs, expected exit status | — |
| A18 / AR-14 | Differential corpus over the paths that bypass the helpers | `redteam-arith-types` §6 | PARTLY | Done: 15 fixed corpus cases for findings 1–9; `solver_scalar_differential_test.go` (#835) holds the prover's scalar terms to a masked-integer oracle that enumerates every input. Left: the generator itself (`probes/redteam-arith-types/lib`, about 900 lines of Python) is not a Go test; no generated program covers `mixed32`, `impl`, the `k` and `g` variants or `pub` against private on C, native, wasm and the interpreter. `compiler/fuzz_differential_test.go` predates the review and generates helper-path programs only. | M | — | The new test fails on the review's snapshot for findings 1–4, 6, 7, 10 and passes on the tip | — |
| B1 / AR-07 | Trap parity in the provers; constant shift counts | `redteam-arith-types` 7 | PARTLY | Done (#837, #845, #855, #1043): `r06`, `r20`, `r23` are `refuted` at the trapping input in every solver mode (verifier). Left: `u8(1) << u8(8)` and `u8(1) << (4 + 4)` pass `oak vet`, build and trap at run time (own run, 133); only a bare literal count is `OAK-T1503`. | S | Section 5, LQ13 (is a constant count in any spelling checked statically) | `u8(1) << u8(8)` is a compile error | — |
| B4 / AR-01 | Mixed-width operations in the shared term lowering | `redteam-arith-types` 1 | PARTLY | Done (#841): verifier 1 FIXED on C, native, verified and three solver modes. Own run of `h3/laws.oak`: 10 false theorems `refuted`, 3 true ones `decided`, and `u_mul32` (true) `open` at the node budget, so 13 of the 14 verdicts the criterion names. Left: `u_mul32`, which is stream C1's multiplication; the harness groups `mixed32` and `impl` were not re-run (section 8). | S (the harness run) | C1 for `u_mul32` | The 14 theorems get the verdicts in their comments; 0 native and 0 bit-level mismatches in `mixed32` and `impl` | — |
| L1 / SF-12 | Reserve future keywords | `syntax-frontend` §4.5 | DECISION | Own run: all 67 words of `h/153` and `h/154` (`if else for match let var const mut in as is enum …`) are accepted as local and as global names. | S after the list is decided | Section 5, LQ8 (which words) | The decided words are rejected as identifiers with a targeted message; none is used in the corpus | — |
| L1 / SF-13 | Unspellable generated names; `__` rejected by the lexer | `syntax-frontend` F19 | PARTLY | Done: a user variable `return__done` no longer collides with the return lowering (own run of `mine/h01x.oak`: exit 0, the right value). Left: `a__b` is accepted in single-file mode (`t/i12`); in a package it is `OAK-M0108`, and the message prints the name as `"a.b"` and the reserved sequence as `.`. | S | — | `return__done: Bool` is rejected at the identifier in both modes with the reserved-identifier code | — |
| L2 / SF-01 | Require a statement separator | `syntax-frontend` F1, F7 | DECISION (Q5) | Own run: `c: i32 = a b` builds and exits 1 (`j06`); two declarations on one line (`j01`), `x = 1 x = 2` (`j13`) and `a: u32 = 1r0` (`j05`) are accepted. No `parser/statement_separator_test.go`. | M | Q5 | A statement that begins on the line where the previous one ended, without `;`, is a coded parse error; the corpus parses unchanged; the deletion study leaves no survivor that passes `vet` and changes behavior | — |
| L2 / SF-05 | Normative lexical grammar, EBNF and precedence table | `syntax-frontend` F13 | OPEN | `10-syntax.md` has no lexical grammar, no EBNF and no precedence table (one line of prose, "Precedence is Go's"). No test parses every `oak` block of `docs/spec` (`TestFixedSpecExamplesCompile` is a fixed list). `STABILITY.md` has no row for identifiers, literals, comments, operators, layout or statement termination. | M | Q5 and section 5, LQ3 to LQ8 | `10-syntax.md` defines source text, comments, identifiers, keywords, every literal form, precedence, statement termination and an EBNF; a test parses every block; `STABILITY.md` has the rows | — |
| L2 / SF-06 | Numeric literal rules | `syntax-frontend` F7, F14 | OPEN | Own run: `1u32` in a function is "undefined variable: u32"; `1r0` is 1 followed by a statement `r0` (`j05`); `0755` is accepted (`q/e11`); Arabic-Indic digits are digits (`m09`); `-9223372036854775808` does not fit `i64` (`m08`, `a/k02`). No `scanner/number_forms_test.go`. | S | SF-01; section 5, LQ5 | A digit-initial run of digits and letters is one token, rejected when malformed; one separator rule; ASCII digits only; the `i64` minimum is expressible | — |
| L2 / SF-07 | Source text policy | `syntax-frontend` F10, F11 | OPEN | Own run: a BOM is `OAK-P1005` whose message is the invisible character; a lone CR, bidi controls in a comment or string, ZWJ and ZWNJ in an identifier, `café` in NFD beside NFC, and a raw newline in a string are accepted by `oak vet`. Four of these identifier forms then fail in C (X3). | S | Section 5, LQ4 | Named diagnostics for a BOM, a lone CR, bidi controls, ZWJ/ZWNJ, raw NUL, non-NFC identifiers; messages name the code point; one test per case | — |
| L2 / SF-08 | Remove superseded spellings | `syntax-frontend` §4.11, F17 | OPEN | Own run (`mine/legacyforms.oak`, `mine/prefixtype2.oak`, `q/d01`–`d13`): the colon-less definition `add(l: u32, r: u32): u32 = …`, `fn sub(…): u32 l - r` with a bare-expression body, `->` as a declaration's result and the prefix form `type Meters: type = struct { … }` build and run; `->` in match arms and the untyped `fn(a, b)` literal parse; `import` in an expression position is `OAK-T0000 unknown expression type: *ast.ImportExpression`. The six stale examples and two golden sources still do not parse (30, 87, 56, 14, 1, 17, 9 and 5 errors). | M | Q5 ("one dialect"); section 5, LQ6 | Each removed form is a parse error that names the replacement; the corpus is migrated; CI parses every `examples/**/*.oak` | — |
| L2 / SF-09 | Layout: exclude from 1.0, or finish it | `syntax-frontend` F10 | DECISION | Own run: tabs in indentation and a dedent to no enclosing column pass the parser as before (`h/022`–`024`, `q/l01`, `q/l06`); `STABILITY.md` has no row for layout. | S to exclude; L to finish | Section 5, LQ3 | `STABILITY.md` marks layout "direction" and `oak vet` notes each synthetic brace; or tabs and bad dedent are rejected and every block kind has a layout form | — |
| L2 / SF-10 | Complete the line-break rule | `syntax-frontend` F12 | OPEN | Own run: `q/e01_block_after_ident` (a `{` on the line after `y := x`) is `OAK-P1001 expected next token to be ':', received '='`. | S | SF-01 | A line that begins with `{`, `&` or `^` after a complete expression starts a statement; `e01.oak` parses; §4a updated | — |
| L2 / SF-14 | Variant capitalization | `syntax-frontend` F15 | DECISION | Own run: `Color: type = red \| green` is accepted at the declaration and `.red` is "field accessor .red requires a unary function context" (`t/m04`). | S | Section 5, LQ7 | A lowercase variant name is rejected at its declaration; one definition of "uppercase" | — |
| L2 / APR-12 | Settle and enforce pattern and variant grammar | `adt-patterns-records` F15, F16 | DECISION | Own run: `\| Less: i8 = 9` parses (`r13`); `\| Less := 9` builds and exits 7 (`r14`); literal tags `\| Ok: 200` build and exit 2 (`r15`); a bare capitalized pattern `\| Circle(r) ->` is accepted (`e12`); arms take `->` and `=>`. | S | Section 5, LQ6 | One arrow, one variant-pattern spelling, the three variant forms rejected; `oak fmt` migrates; `30-adts-patterns.md` §4 lists exactly what parses | — |
| L4, A5 / TS-01 | Unsigned-only indexes | `type-system` F1 | PARTLY | Done (#838, #846): the hole is closed. `oob_write`, `oob_read`, `oob_loop`, `signed_guard_index` keep their check and trap (own run, 133; corpus `type-system/f01-signed-index-store`). Left: the criterion wants them rejected by `oak vet` with a new code; a signed index is still admitted (`i32_index` exits 2). | S | Q4 ("indexes are unsigned") | The five programs are rejected by `oak vet` with a new code | — |
| L4 / TS-04 | Machine-sized integers and the default literal type | `type-system` F4 | PARTLY | Done (`f0d3dbc5`, #1118): an annotated `int`, `uint`, `ptr` or `uptr` local builds and runs (`int_local`, `uint_local`, `ptr_local` exit 0); an `int` parameter called with a literal builds (exit 7, right). Left, own run: `int(5)` and `uint(5)` pass `oak vet` and fail in C (`call to undeclared function 'oak_id_int'`); `x := 5; twice(x)` for an `i32` parameter is `OAK-T1101` (`a/k26`, and `int_to_i32`, `int_assign_i32`, `int_return`); `int + i8` and `uint + u8` narrow to the fixed width (`int_narrow_i8` exits 45; `s/s06` is accepted); a shift on `uint` is "width 0" (`a/k24`). linux/arm64 and wasm32 were not built. | M | Q4 | `x: int = 5` builds and runs on the three targets, or the four names are rejected with a code; `x := 5; twice(x)` is accepted | — |
| L4 / TS-12 | Constant overflow and shadowing rules | `type-system` F16, F14 | DECISION | Own run: `x: u8 = 200 + 100` builds and is 44 (`s/l_folded_literal`); a match binder shadows a local (`h06`, exit 5), a function-literal parameter shadows a local (`h12`), a local may be named `u32` (`h11`), a type parameter may be named like a declared type (`h15`). `25-type-inference.md` §3a and `20-types.md` record neither rule ("shadow" does not occur in either). | S | Section 5, LQ1 and LQ2 | The decision is in both chapters and `s/l_folded_literal`, `s/h06` follow it | — |
| L10 / APR-15 | Reconcile `30` §10 with `92-ffi` §2.6; correct the `STABILITY` and `STATUS` rows | `adt-patterns-records` freeze risks 1, 2 | OPEN | `30-adts-patterns.md` §10 still says the ADT "does not prescribe one fixed ABI". `STABILITY.md` still marks match expressions, sum types and records frozen, and still says the checked arithmetic forms "join as stabilizing when merged" (`type-system` question 10). Chapters 45 and 80 carry no direction mark. | S | Section 5, LQ11 | The two chapters agree; the rows are corrected; `compiler/status_inventory_test.go` updated | — |
| TS-13 | Zero-field nominal structs | `type-system` F9; P1 | PARTLY | Done (#1053): `t1/e01`–`e04` are rejected with the nominal reason (`expected Marker, got Other`; `expected Marker, got ()`) beside `OAK-T0901`; `a/k25` exits 0. Left: protocol markers still carry a dummy field (`compiler/protocols.go:1797`, `compiler/protocol_static.go:40`; `112-protocols.md:335`). | S | — | Protocol markers drop the dummy field | — |
| TS-14 | Generic inference and nested instances | `type-system` F11, F12; P1 | PARTLY | Done (#853, `c9441469`, per the verifier's row F5): `q/q11` (`Box[Option[u8]]`) and `q12` exit 0. Left, own run: `max(w, 2)` with `w: u64` is "type parameter T bound to both u64 and int" (`lit_infer`, `lit_infer_rev`); `unwrap_or(a, 9)` is `expected Option[int], got Option[u8]` (`q08`); an interface method through `T: I` is "no method or function m for T" (`q06`). | M | Q4 for the type of a context-free literal | `q/lit_infer`, `lit_infer_rev`, `q08`, `q06` exit 0 | — |
| TS-15 | Assign stable codes | `type-system` F15; T3; P1 | PARTLY | Done (#1077): the registry in `15-diagnostics.md` §2.1 has the 14 codes that had no row. Left: `tc.addError(` has 314 call sites in `typechecker/*.go` (302 at the review) beside 88 coded and 109 typed ones; recursive types, the instantiation limit and "bound to both" print `OAK-T0000`; no test fails when the negative corpus prints it. | M | — | `grep -c 'tc\.addError(' typechecker/*.go` is 0; a test fails if the negative corpus prints `OAK-T0000` | #1145 (every diagnostic has a place) landed after the tip as `8b72edf9`; it is about positions, not codes |
| TS-17 | Collapse the type relations and parsers | `type-system` §6; P1 | OPEN | `.Equals(` has 39 call sites in `typechecker/` outside tests (38 at the review); three type-expression resolvers remain (`parseTypeExpression`, `parseTypeExpressionNonIntersection`, `parseTypeExpressionInEnv`) and a fourth in `codegen/codegen.go:5559`. | M | — | `Type.Equals` has no call site outside its implementations; one resolver | — |
| TS-18 | Small fixes | `type-system` F17; P2 | OPEN | Own run: `xs[3]` on `[3]i32` traps at run time (`s/z10`, 133); `lchain_32000.oak` checks in 4.81 s (4.97 at the review); a variadic function type prints `fn(u32, []u32) -> u32 (type 1 of the 2 spelled this way)`, not its marker. | S | — | A constant index out of range is a compile error; `lchain_32000` under 0.5 s; variadic types print their marker | — |
| APR-16 | `derive.hash` for signed members; `Ordering` in std; hash stability; format grammar | `adt-patterns-records` F10; P1 | PARTLY | Done: `Ordering` is in the core prelude (`84-cmp.md`, `83-modules.md` §6.6). Left, own run: `d3` and `q3` still fail (`__derive_hash_S: cannot widen i32 to u64`); §6.6 gives the format by two examples and says nothing about the stability of hash values. | S | — | `d3` builds and hashes equal records equally; §6.6 has the grammar and says hash values are not stable | — |
| APR-17 | `Name: type = Primitive`: reject or implement | `adt-patterns-records` F14; P1 | DECISION | Own run: `UserId: type = Id[User]` is accepted and `UserId(5)` is "undefined variable: UserId" (`m9`); `Meters + Meters` is refused (`m6`). | S | Section 5, LQ10 | `m9` builds with a documented constructor, or the declaration is an error | — |
| APR-19 | Pattern diagnostics | `adt-patterns-records` F18; T3; P1 | PARTLY | Done: `e02` shows one `OAK-T0201` (#909); the redundancy warnings of `e08` have positions (3:5, 5:5); file parse errors no longer mention the REPL (#871); a negative literal pattern says "expected a pattern, found '-'". Left: `oak build` prints no warning for `e08` (own run, uncached build); an unknown record field and tag errors print `OAK-T0000` (`r9b`, `m3b`). | S | Section 5, LQ14 (does `oak build` print warnings) | `e08` shows two positioned warnings under `oak build` | — |
| APR-20 | Negative integer literal patterns | `adt-patterns-records` §5; P1 | OPEN | Own run: `e22` and `t/m07` are `OAK-P1001 expected a pattern, found '-'`. | S | — | `e22` exits 1 | — |
| APR-21 | Close #80, #174, #50; delete dead emitters; remove tracked binaries; retire four legacy documents | `adt-patterns-records` §6; P1 | OPEN | No `TestIssue80…` or `TestIssue174…`. `git ls-tree 98c4b0fb3` shows the Mach-O files `main`, `repro`, `repro2`, `repro3`, `variants` at the root. The four legacy documents and the three dead emitters are in the tree. | S | — | The two named tests exist; no Mach-O at the root | — |
| APR-22 | Native nested-pattern model and coverage certificates | `adt-patterns-records` §6; C4; P1 | OPEN | `spec/oak/patterns.oak` is still flat bit sets over `u8`; nothing emits or checks a coverage certificate. | L | APR-5 | `oak prove spec/oak/patterns.oak` decides nested-pattern laws; `oak vet` validates a certificate per match | — |
| APR-24 | Zero-initialize ADT constructors | `adt-patterns-records` F20; P2 | OPEN | Own run (`mine/ctor.c`): the constructor is `oak_Wrap res; res.tag = oak_Wrap_tag_Nil; return res;`. | S | — | The bytes of an exported payload-free variant are zero from C | — |
| APR-25 | Or-patterns, guards, ranges, destructuring, field defaults, record update | `adt-patterns-records` §5; P2 | OPEN | Own run: `e23`–`e27`, `r6`, `r7`, `v2`, `v3` are parse or type errors. | L | SF-05 | Per-feature spec and tests | — |
| SF-15 | Trailing commas; separators between record fields | `syntax-frontend` §4.8; P1 | OPEN | Own run: a trailing comma is rejected in call arguments, array and typed-array literals, parameters, type arguments and type parameters (`q/c01`–`c08`); `struct { x: u32 y: u32 }` is accepted (`q/c09`). | S | — | Every comma list accepts one trailing comma; `struct { x: u32 y: u32 }` is rejected | — |
| SF-16 | Doc comments | `syntax-frontend` §4.7; S9; P1 | OPEN | Own run: `oak doc . add` prints `pub add: fn(u32,u32)->u32` and not the comment above the declaration. | M | SF-05 | The parser attaches the comment block; `oak doc` and LSP hover print it | — |
| SF-17 | A formatter | `syntax-frontend` F16; P1 | OPEN | Own run: `oak fmt` has `-l` and `-w` only; a file with wrong indentation and spacing is printed unchanged; `f2/mls.oak` is "left alone: formatting would change the syntax tree". | L | SF-01, SF-08, SF-16 | Re-indents and normalizes, keeps comments, idempotent and AST-preserving on every `.oak` file; `--check`, stdin, LSP formatting | — |
| SF-18 | Error recovery | `syntax-frontend` F18; P1 | PARTLY | Done (#1057): messages say "identifier" and name the token they stand on (`1.5.5` is "expected an identifier, found '5'" at 2:16). Left, own run: a missing `)` gives 2 diagnostics, `whlie` gives 3 and the first is on the next line, a missing `,` in parameters gives 3. | M | SF-02, SF-04 (both done) | The twelve typo cases yield one diagnostic each on the edited line | — |
| SF-19 | One front-end entry point | `syntax-frontend` §6; P1 | OPEN | `parser.New(` is called at 26 places in 21 files outside tests; the rule of #1054 is not applied by law files, the playground or the language server (landed log). | S | — | One `Parse(file, mode)`; a lint test forbids `parser.New(scanner.New(` elsewhere | — |
| SF-20 | Executable front-end specification in Oak | `syntax-frontend` §10; P1 | OPEN | No file of `spec/oak/` states token classes, the layout decision or the statement boundary. | L | SF-05 | The three are Oak functions with theorems; CI compares the Go front end with them on the fuzz corpus | — |
| SF-21 | Byte literals, `\u{…}`, or-patterns, negative literal patterns | `syntax-frontend` §5; P2 | OPEN | Own run: each is a parse error (`q/e04`, `q/p32`, `t/m07`). | M | SF-05 | Specified and tested; each is additive | — |
| AR-15 | wasm: implicit widening and checked arithmetic | `redteam-arith-types` 14; P1 | OPEN | Own run, `--target core/wasm32`: `wid32` is "OptIR function wid32 produced u32, checked return is u64"; `u8_saturating_add` and `u8 + u16` are refused. The C lane runs all three. The refusals carry no code. | M | Q10 (is `core/wasm32` in the promise) | `wid32` builds on wasm or is a checker error on every lane | — |

## 4. Order

Releases are the road map's (§5). Steps 1 and 2 need no decision and can
start now; step 3 is the owner's and gates steps 4 to 6.

1. **Close the fail-closed leaks (v0.2, G12).** In parallel, each
   independent of the others:
   - land what is in the gate or in work: #1137, `sam/elements-and-arguments`
     (X2), and #1170 (AR-12) once Q29 is answered;
   - X1 (a generic function as a value), X3 (identifiers C refuses: escape
     them in the emitted C now, refuse them when LQ4 is answered), the
     duplicate type name of TS-10, the assertion of APR-4, the `eq` and
     `layout` holes of APR-11, the stale example of APR-9: five S and one M;
   - SF-11 (M): an error limit and a depth limit first, the quadratic
     scans after. It is the only part of G12's second clause that is open.
2. **Put the standing gates in the tree (v0.2, G10; road map A18).** In
   parallel with step 1, and before any of steps 4 to 6 lands: the rest of
   the type-system corpus (TS-16, S), the match differential (APR-5, M),
   the arithmetic generator (AR-14, M). #1084 regressed a mixed-width
   comparison, a re-run by hand found it a day later and #1116 repaired
   it; a generator over such operands is what finds the next one.
3. **The owner's answers.** For v0.2: Q5, Q4, Q21, Q22, Q23, Q29, LQ9
   (APR-11), LQ13 (AR-07), and LQ3 to LQ8 with LQ16 (the grammar). For
   v0.5: LQ1, LQ2, LQ10 to LQ12, LQ14, LQ15, LQ17. Q4 is listed with L4
   (v0.5) in the road map, but one G12 leak waits on it, so it belongs
   with the first group.
4. **The grammar chain (v0.2, G19 through L1 and L2).** Sequential, because
   each step changes what the next one parses:
   SF-19 (one front-end entry point, S; first, so that every parser gets
   the rules that follow: law files, the playground and the language
   server do not apply #1054's today) → SF-01 (the separator, M) → SF-10
   and SF-06 (S each) → SF-08, APR-12, SF-14, SF-12, SF-13 (the removals
   and reservations, M and four S; these five are parallel) → SF-07 (S) →
   SF-09 (S, by LQ3) → SF-05 (the grammar written down and a test that
   parses every block of `docs/spec`, M) → the `STABILITY.md` rows
   (APR-15, S; the road map puts L10 in v0.5).
5. **The integer model (v0.2 for the leak, v0.5 for the rest; L4).** After
   Q4, LQ1, LQ2 and LQ13: TS-04 (M) → TS-01's index rule, TS-12, AR-07's
   constant shift (S each, parallel) → the literal inference of TS-14 (M).
6. **Patterns (v0.2 to v0.4).** After Q21: APR-2's nested bindings (M),
   with APR-20 (negative literal patterns, S) beside it → extend APR-5's
   universe to them → APR-23 (one lowering in the IR, L; v0.4) → APR-22
   (coverage certificates, L; C4, v0.4).
7. **Obligations for removed checks (v0.3 to v0.4; A5 second half, C4).**
   TS-19 (L). The road map lists it under A (v0.2), and its own risk list
   says the prover must meet G18 first; it also rests on B4's lowering.
8. **The cut (v0.5).** Parallel, none on another's path: TS-13, TS-15,
   TS-17, APR-13 (by Q22), APR-16, APR-17 (by LQ10), APR-19 (by LQ14),
   APR-21, SF-15, SF-16, SF-18, the harness run of AR-01; then SF-17 (the
   formatter, L, after step 4 and SF-16) and SF-20 (the front end's
   specification in Oak, L, after SF-05). AR-15 only if Q10 says
   `core/wasm32` is in the promise.
9. **After 1.0.** TS-18, APR-24, APR-25, SF-21.

**The critical path.** For G12: step 1, whose longest item is SF-11. For
G19: step 3, then the chain of step 4, three M and ten S in sequence; it
is the longest dependent run in the stream and cannot start before Q5 and
the lexical answers. For G11's last sentence: G18, then TS-19. For G10:
step 2, which nothing blocks and nobody has started.

**By release.**

| Release | Items |
| --- | --- |
| v0.2 | X1, X2, X3, AR-12, TS-10, APR-4, APR-9, APR-11, SF-11; TS-16, APR-5, AR-14; SF-19, SF-01, SF-10, SF-06, SF-08, APR-12, SF-14, SF-12, SF-13, SF-07, SF-09, SF-05; APR-2, APR-20; AR-07; the `int(5)` part of TS-04 |
| v0.3–v0.4 | TS-19, APR-23, APR-22 |
| v0.5 | TS-04 (the rest), TS-01, TS-12, TS-14, APR-15; TS-13, TS-15, TS-17, APR-13, APR-16, APR-17, APR-19, APR-21, SF-15, SF-16, SF-17, SF-18, SF-20, AR-01's harness run; AR-15 by Q10 |
| 1.x | TS-18, APR-24, APR-25, SF-21 |

**Total by size**, for the 54 rows of section 3: 31 S, 17 M, 6 L. Before
1.0, leaving out the four P2 rows and AR-15: 29 S, 15 M, 5 L (TS-19,
APR-22, APR-23, SF-17, SF-20). In flight tonight: two rows, AR-12
(#1170) and X2 (#1137, `sam/elements-and-arguments`).

## 5. Decisions needed

Road map numbers where they exist. LQ1 to LQ18 are the questions of these
four reports that the road map's §6 does not list (the prefix keeps them
apart from the defects D1 to D22 of the requests note); they should be
added to it, because G19 ("the decision register is closed") cannot be checked
against questions it does not hold. "Today" is the behavior at the tip.

**In the road map's register**

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| Q5 | Must statements be separated by a newline or `;`, and is there one dialect? | (a) Require the separator and remove the superseded spellings. (b) Keep juxtaposition. Today `c: i32 = a b` builds and returns `a`. | SF-01, then SF-10, SF-06, SF-08, SF-05, SF-17, SF-20: the whole of L2 | (a), now: the review's census found no same-line statement pair in the corpus (not re-run), and it is the one tightening that cannot follow the freeze. |
| Q4 | The machine-sized integers, the default literal type, the index rule. | (a) Reserve `int`, `uint`, `ptr`, `uptr`; a context-free literal is `i32` or an error; indexes are unsigned. (b) Finish them: conversions, shifts, assignability to `i32`, three targets. Today annotated locals build, `int(5)` fails in C, `x := 5` is an `int` that no `i32` parameter takes. | TS-04, TS-01's rule, TS-14's literal inference, the `int(5)` leak of G12, `Atomic[byte]` (defect D9 of the requests note) | (a). At the tip none of the 377 `.oak` files of `stdlib`, `lib`, `examples`, `spec/oak` and `benchmarks` annotates with one of the four names or calls `int(` or `uint(`; (b) is an M of work for a surface nobody uses. Answer before v0.2, not with L4 in v0.5: one of the six G12 leaks waits on it. |
| Q22 | May `oak prove` decide a program `oak build` refuses; are shapes, compositions and zero-sized values value types? | (a) Keep the split and have `oak prove` say when the program does not build; shapes are constraint-only in 1.0. (b) Refuse for every command. (c) Lower them. Today `oak prove` prints `decided` for a theorem that passes a struct at a declared shape and for one that binds under a nested variant, `oak vet` refuses both files, and the verdict line does not say so (own run, `mine/q22.oak`, `q22n.oak`). | APR-9, APR-13, APR-14's `s3` (a named shape has a `size_of`), the spec text of `20-types.md` §5 and §5.1 | (a), the road map's, on two conditions: `oak prove` prints the restriction with its verdict, and `20-types.md` §5 and §5.1 stop showing as valid an example that does not build. Answer empty struct values in the same decision: a marker only, or a zero-sized value on every lane. Whether law files depend on such values under `oak prove` was not measured, which is why (b) is not recommended here. |
| Q21 | Nested binding patterns (`.Some(.Some(n))`). | Lower them on the C lane, or remove them from the pattern algebra. | APR-2, APR-5's universe, APR-23 | Lower them (the road map's). The interpreter and the library's tests already use them. |
| Q23 | Are the names of builtins reserved? | Reserve (reject a declaration under a builtin's name), or keep #1064's rule that the package's function wins. | TS-10's `builtin_shadow` | Reserve before the freeze; a reserved name can be released later. |
| Q29 | The largest type; is an array length a `u32`? | Say a length is a `u32` and refuse a longer literal in the checker; or admit it and bound `len`, `view`, `span` (what #1170 does). | AR-12 | The road map's: say a length is a `u32` and refuse a longer literal in the checker. By the ledger's description #1170 takes the other branch (it emits the zero value and refuses `len`, `view`, `span` over 2^32 elements), so the answer is needed before it lands. |
| Q19, Q20 | `==` on function values and register handles; on instances of generic sums and records. | Refuse or define identity (Q19); implement or keep `OAK-T0601` (Q20). | Nothing in section 3; both are what APR-10 left | The road map's: refuse Q19, implement Q20 before the freeze. |
| Q31, Q32, Q35, Q36 | Markers on a generic function; type arguments nothing gives; a list literal without an expected type; conversions the specification and the checker read differently. | As the road map states them. | X2 (Q31); the spec text SF-05 freezes (Q35, Q36) | The road map's. Q36 should be answered with LQ12: both are about where a value widens. |
| Q10 | Is `core/wasm32` in the promise? | Yes, or tier-1 Wasm is `wasip1` through C. | AR-15 | No (the road map's). Then AR-15 leaves the 1.0 list; its refusals should still get codes. |

**Not in the register**

| # | Question (report, number) | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| LQ1 | Constant overflow: is `x: u8 = 200 + 100` the value 44 or an error? (`type-system` 7, `redteam-arith-types` 2) | Wrap (today, on every lane since #851), or reject a literal-only expression whose exact value does not fit. | TS-12; L4 | Reject. Every lane already agrees on the wrapped value, so the change is a pure tightening, and only before the freeze. |
| LQ2 | Shadowing: do a match binder, a function-literal parameter, a local named like a primitive type and a type parameter named like a declared type count? (`type-system` 8) | Each: reject, or allow and say so in `20-types.md`. All four are accepted today. | TS-12; four probes of TS-16 | Reject a match binder and a local or type parameter named like a type; allow a function-literal parameter (a literal is a separate function). |
| LQ3 | Is indentation-delimited layout part of the 1.0 promise? (`syntax-frontend` 2) | Mark it direction, or finish it (reject tabs and bad dedent, a layout form for every block). | SF-09; SF-05; SF-17 | Direction. By the review's count nine blocks in five examples use it; adding it later is compatible, tightening it later is not. |
| LQ4 | What may source text contain? (`syntax-frontend` 4) | Identifiers: ASCII only, or UAX #31 with NFC and without joiners. Digits: ASCII only, or any `Nd`. A BOM, a lone CR, bidi controls, raw NUL: skip, reject or accept. | SF-07, X3, SF-06, SF-05 | ASCII identifiers and digits for 1.0, a leading BOM skipped, the rest rejected with named diagnostics. The corpus uses nothing else, it closes X3 by refusal, and widening later is compatible. |
| LQ5 | Numeric literal forms: keep `16rFF`; one separator rule; leading zeros; `0o`; a spelling for the `i64` minimum; the reading of `0xFF.double()`. (`syntax-frontend` 3) | Per form. | SF-06, SF-05 | The review's: remove the radix form (by its count 0 uses against 531 of `0x`), add `0o`, reject leading zeros and misplaced separators, make `-9223372036854775808` fit `i64`. |
| LQ6 | Which duplicate spellings go, and the pattern and variant grammar: `->` in arms, `->` as a declaration's result, the colon-less definition, the `fn` forms, the prefix `type Name: type =`, the untyped `fn(a, b)`; bare capitalized patterns; `Name: T = default`, `Name := literal`, `Name: literal`; one import spelling. (`syntax-frontend` 5, 12; `adt-patterns-records` 7) | Per form: remove with a message that names the replacement, or document. All parse today. | SF-08, APR-12, SF-05, SF-17 | Remove all but the receiver-method `fn` form; `=>` only; `.Case` only; reject the three variant forms; quoted import paths, unquoted for `std` and `testing`. |
| LQ7 | Must a variant name be capitalized at its declaration? (`syntax-frontend` 9) | Yes; or make `.red` resolve. | SF-14 | Yes. A lowercase variant can be declared today and never named. |
| LQ8 | Which words are reserved now? (`syntax-frontend` 10) | The control and binding words of other languages (`if else for match in as is let var const mut continue enum union`), plus what L1 collects from the proof and concurrency reports; or none. | SF-12; L1 | Reserve that list. All 67 candidates are accepted as identifiers today (`h/153`, `h/154`); whether the corpus uses one as a name was not measured, and SF-12's criterion asks for that grep. |
| LQ9 | May code outside a package create the zero value of an opaque type? (`adt-patterns-records` 5) | No (an uninitialized declaration of a foreign opaque type is an error), or yes and say so in `83-modules.md` §6.2. | APR-11's `zero`; the rule "every type has a zero value" | No. |
| LQ10 | `Name: type = Primitive`: a newtype with a constructor, or an error? (`adt-patterns-records` 8) | Reject the declaration; or implement `Name(v)` and arithmetic. Today it is accepted and cannot hold a value. | APR-17 | Reject in 1.0; either later meaning is compatible with a rejection. |
| LQ11 | Is the ADT layout of `92-ffi.md` §2.6 frozen for every ADT, with declaration order as the tag? (`adt-patterns-records` 3) | Freeze one representation and delete the latitude of `30-adts-patterns.md` §10; or keep the latitude and hide layout builtins on ADTs. | APR-15; APR-24 | Freeze it: `size_of` and `offset_of` already make it observable. |
| LQ12 | Is implicit widening of a computed expression part of the language at returns, declarations and arguments, and do floats follow integers? (`redteam-arith-types` 1) | Keep it (and admit it on wasm, and for floats: `(a: f32): f64 = a` is refused today); or require the constructor there and keep operand promotion. | AR-15's choice; Q36; the text SF-05 freezes | Require the constructor for a computed expression; one rule for floats and integers. |
| LQ13 | Is a shift count that is a compile-time constant in any spelling checked statically? (`redteam-arith-types` 3) | Yes; or only a bare literal (today). | AR-07's last clause | Yes. |
| LQ14 | Should `oak build` print warnings? (`adt-patterns-records` 9) | Yes, for the packages named on the command line; or `oak vet` only (today). | APR-19's last clause; ties to Q30 | Yes, with Q30's rule for the library's own. |
| LQ15 | The generics model: templates checked per instantiation, so a generic library function is validated only by its callers. (`type-system` 6) | Confirm; or check templates at declaration. | Nothing in section 3; the text of `82-package-semver.md` and SF-05 | Confirm. Names resolve at declaration and the budget exists (TS-05, TS-07). |
| LQ16 | The small lexical questions the grammar needs: may a string hold a raw newline; block and doc comments; the precedence table as implemented (shifts bind tighter than `+`; a comparison chain is a type error, not a parse error) and the precedence of `try`; trailing commas and separators between record fields; is formatter output in the promise. (`syntax-frontend` 7, 8, 11, 13 and its §4.2; SF-15) | Per question. | SF-05, SF-15, SF-16, SF-17 | The review's: no raw newline; `//` only, and the comment block above a declaration is its documentation; freeze the precedence table as it is and write it down; `try` as a prefix operator; a trailing comma in every list; formatter output outside the promise. |
| LQ17 | Close-outs: issue #50 ("an arm is an expression, a block is an expression"), issues #48 and #110, the `STABILITY.md` line that says the checked arithmetic forms are not merged. (`adt-patterns-records` 2; `type-system` 10) | Close, with the spec sentence. | APR-21, APR-15 | Close them. |
| LQ18 | Does the inliner stay a source rewrite before type checking? (`redteam-arith-types` 8) | Keep it with typed boundaries (what #909 and #1118 built), or move it after checking (road map A3). | Outside this stream: A3 | The optimizer stream's to answer; AR-06 is closed either way. |

The three that block the most work here: **Q5** (seven items: the chain
of L2 and the formatter and front-end specification after it), **Q4**
(TS-04, TS-01, TS-14 and a G12 leak) and **Q21 with Q22** (APR-2, APR-23,
the universe of APR-5, APR-9, APR-13). LQ3 to LQ8 and LQ16 together gate
the written grammar (SF-05), which is the last step of L2.

## 6. Risks and unknowns

- **`oak vet` passing is not the program building, and most of the
  review's syntax probes were judged by `oak vet` or by a parse-only
  driver.** X3 was found only because this inventory built every probe
  that vets. Of the 236 targeted syntax probes run
  (`probes/syntax-frontend/q`, `t`, `e`, `p`, `v`, `r`), only 29 reached
  the C compiler: 172 stop in `oak vet`, most at a name the snippet does
  not declare, and 35 have no `main`. How many accepted lexical forms the
  C compiler would refuse is therefore not known. A census that completes
  each snippet into a program is an S.
- **Refusals as fixes.** Five rows are closed by refusing what the
  reviewers marked must-accept, and the refusals apply to the compiled
  lanes only: `oak prove` decides a theorem about a program `oak vet`
  refuses and says nothing about it (own run, Q22). Freezing in that state
  freezes two acceptance sets.
- **Nothing in this stream guards the fixes yet.** 31 items are done and
  the corpus holds 71 cases for them. The requests note records six
  regressions from fixes since the review (D3 and D4 from #835, D6 and
  D13 from #845, D19 from #914, D21 from #1084), each found by another
  session or by a re-run by hand. Step 2 of section 4 is not started and
  not assigned.
- **The tip moves under the inventory.** `origin/specification` was 22
  commits past `98c4b0fb3` by 00:27 on 2026-12-01, #1145 among them
  (`8b72edf9`); #1137 and #1170 are in the gate. Rows AR-12 and X2 may be
  closed by the time this is read; none of the 22 was run here.
- **A fix in flight takes a branch the register has not decided.** By
  the ledger's description #1170 admits array types of 2^32 elements and
  more and refuses `len`, `view` and `span` over them, where Q29's
  recommendation refuses the type in the checker.
- **The grammar register is larger than the road map shows.** Q5 stands
  for more than twenty separate answers (LQ3 to LQ8 and LQ16, several
  of them one answer per spelling). Step 4 is a chain of thirteen items
  that cannot start without them, and the road map puts it in v0.2
  because each later release makes a breaking change dearer.
- **The fallback code is growing.** `tc.addError(` rose from 302 to 314
  call sites while the fixes landed, and two diagnostics this stream's
  fixes added (the recursive value type, the instantiation limit) print
  `OAK-T0000`. Codes are part of what T3 freezes.
- **TS-19 and APR-22 put the prover on the build path**, so they inherit
  G18 (the road map's own risk). TS-19 is listed under workstream A, which
  v0.2 closes, and G18 is a gate of v0.3.
- **Every run here was on darwin/arm64 with one compiler.** linux/arm64
  and WASI were not run; `--native` and `--verified` were run for three
  programs. The states of sections 3 and 7 are single runs on a loaded
  machine; no state rests on a time except SF-11 and TS-18, whose ratios
  (about 4 for a doubling of the input) do not depend on the load.
- **The verifiers' rows are at earlier commits** (`712782a3` and, for
  seven rows, `69d33c94`). Where a row was not run again here the state
  is the verifier's: LSP ranges (SF-02), the interpreter's behavior for the
  pattern probes, and the lanes other than C for the ten critical and
  high arithmetic findings.

Noticed while running, one line each, none chased:

- `OAK-M0110` help text is built by substitution and reads "that read a
  field ofs the value for you" and "that matchs the value for you".
- `OAK-M0108` prints the identifier `a__b` as `"a.b"` and the reserved
  sequence as `.`.
- The refusals of `core/wasm32` and the code generator's "inferred
  callable f has no supported C signature" carry no code and no position.
- `oak build` served from the cache prints no warnings and says
  `(cached)`; an uncached build of the same file prints none either
  (APR-19).

## 7. Done since the review

31 of the 82 work items. "Own run" is the reviewer's probe with the tip
compiler; exit statuses are the built program's on the default C lane
unless a lane is named. "Corpus" is a case under `regressions/cases/` in
the tree, whose ledger is empty at the tip.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| A6 / TS-02 | Refinement introduction closed | #848; #876 for `span_as`, `view_as` | Verifier F2 FIXED. Own run: `rf_literal`, `rf_param_literal`, `rf_write` are `OAK-T0603`; `rf_arith`, `rf_identity` are `OAK-T1101` (`expected type Slot, got u16`, so `Slot + Slot` is a `u16`); `rf_arith_direct` keeps its check (133); `s/f01` (`s: Slot = 5`) is accepted, which the criterion allows. Corpus `type-system/f02-*` (4 cases). |
| B2 / TS-03 | One data model for every command | `ffa06553`, #904; #1116 for the comparison beside it | Evening verifier FIXED at `69d33c94`. Own run: `x: int = 2147483648` is `OAK-T1501` from `vet` and from `build`; `oak prove intw2.oak` is `refuted`, the binary exits 7; `intcmp.oak` is `decided` and exits 0. |
| A9 / TS-05 | Unknown type names are errors; forward references resolve | #853, `c9441469`, #1062 (arity), #1107 | Verifier F5 FIXED. Own run: `u02`–`u10`, `q/u11`–`u15`, `u18` each print `OAK-T1002` (`u06`, `u08`, `u11`, `u14` after a consequential `OAK-T1101`); `fwd01`, `fwd02` exit 0; `s/g07`, `g08` are `OAK-T1004` at the annotation. |
| A9 / TS-06 | Well-formed value types | `0fb7e7e3`, #1053, `c9441469` | Verifier F7, F9 FIXED. Own run: `s/i01`–`i06` are one diagnostic each naming the cycle, no crash; `y03`, `y09`, `y11`–`y13`, `y16` are `OAK-T0901`; `y04`, `y06` refused ("never has no zero value"). |
| A12 / TS-07 | Instantiation budget | `0fb7e7e3` | Own run: `q03_poly_recursion` refused at once, "generic instantiation depth limit (32) exceeded while instantiating grow". The code is the fallback `OAK-T0000` (TS-15). |
| A13 / TS-08 | Shapes and composition: lowered or rejected | #1053 | By refusal, which the criterion allows. Own run: `a/k23` `OAK-T1101`, `a/k12` `OAK-T0901`, `s/r04` `OAK-T1101`; none reaches C. `20-types.md` §3.2 and §5.1 say so (verifier). The language decision is Q22. |
| A10 / TS-09 | Assignment into rowed slots checked | `15f8e3ea`, #914 | Own run: `s/x03` `OAK-E0105` at 7:3, `s/x07` at 8:12. |
| A12 / TS-11 | Hygienic instance names | #835, #882; #1057, #1108 for the spelling | Own run: `q/u16` and `u19` refused with the two types kept apart (`expected Idx[Thread], got Idx_Thread`; `expected IrqId[4], got IrqId_4`); `q/u17` builds and exits 0. Corpus `type-system/f13-user-function-named-like-instance`. |
| A2 / APR-1 | Arms of a unit function chained | #833 | Verifier F2 FIXED. Own run: `w1`, `w2`, `w5`, `w6` exit 14, 1, 5, 42. `TestE2EMatchArmsSelectExactlyOne`; corpus `adt-patterns-records/f02-*`. |
| A2 / APR-3 | Unsupported pattern shapes refused by Oak | #1057 | Own run: every probe of APR-2 runs right or is `OAK-C0301` with a position (`n5` at 8:19, from `oak vet`; the verifier's row has the same from `oak build`); none reaches the C compiler. |
| A9 / APR-6 | Type declarations resolved in two passes | `c9441469`, #853 | Own run: `f1`, `f2`, `f4` exit 7; `oak test .` passes in `i91/a` and `i91/c`; a misspelled payload type is `OAK-T1002` (TS-05). |
| A13 / APR-7 | Union emission ordered by payload dependency | #1063, #1106 | Verifier F5 FIXED. Own run: `o1`–`o5` exit 1, `f3` exits 7 (the expected values); `u1`, `u2` as written stop at `OAK-T0201`, rightly. |
| A9 / APR-8 | By-value recursive types diagnosed | `0fb7e7e3`; #1057 for the position | Own run: `r8`, `r8b`, `r8c` are one diagnostic each naming the cycle (`Node -> Option -> Node`), no crash, no C error. The code is `OAK-T0000` (TS-15). |
| A13 / APR-10 | `==` on arrays in records; generic instances refused | #1051 | Verifier F9 FIXED. Own run: `d5b` exits 42; `d6` is `OAK-T0601`. Q19 and Q20 are what it left to decide. |
| A13 / APR-14 | Shapes as value types: storage rejected | #1053 | Own run: `s1`, `s2` are `OAK-T1101` in the checker. `s3` (a named shape has a `size_of` and can be an array element) still builds and exits 42; that is Q22. |
| B6 / APR-18 | `static_assert` evaluated in Oak | #886 | Own run: `r5b` is `OAK-R0302 ... the left side is 12 and the right side is 6`, before any C compiler. |
| A14, L2 / SF-02 | Parser ranges and codes reach the CLI and LSP | #871 | Verifier F2 FIXED (LSP range 3:4–3:5). Own run: `typo1` is `error[OAK-P1001]: typo1.oak:3:4`. `compiler/testdata/diagnostics` holds a case for each of `OAK-P1001` to `P1007`. |
| A14 / SF-03 | #822 merged, oracle strengthened | `c7443fc3` (#822), #907 | `parser/fuzz_test.go`: `FuzzParse` fails on a tree with a missing child and no diagnostic, and on a tree whose `String()` panics; the malformed seeds are in `malformedInputs`. Own run: `s01`, `s02`, `s03`, `j12` are `OAK-P1002`. |
| L2 / SF-04 | File mode: no REPL directives, declarations only | #871, #1054, #1101 | Own run: `j08` `OAK-P1007`, `j11` and `s05` `OAK-P1003`; the three typo cases of F18 that printed "unknown REPL command" (a missing `,`, `:` or `]`) print `OAK-P1003 ... not a statement`. |
| A4 / AR-02 | Prefix `^` at the operand's width | #841 | Verifier 2 FIXED on C at both levels, native, verified, wasm and both solvers. Own run: `r02` exits 0. |
| A4 / AR-03 | Literal-only arithmetic never a C `int` expression | #851 | Verifier 3 FIXED. Own run: `r03` exits 0; `x: u8 = 255 + 1` is 0 on the C lane. Whether it should be an error instead is TS-12. |
| A4 / AR-04 | One evaluator for top-level initializers | #851 | Verifier 4 FIXED on five lanes. Own run: `r04`, `r14` exit 0. `h11` on four lanes was not re-run. |
| A13 / AR-05 | Float operands of integer constructors rejected | #899 | Own run: `r05` is `OAK-T1101` at `u8(x)`; `u64(1.5)` is `OAK-T1101` at the literal. |
| A3 / AR-06 | Inliner keeps argument values and order | #835; #908, #1118 | Verifier 6 FIXED. Own run: `r09`, `r16`, `r17`, `r19` and the `pub` controls exit 0. `e2e_inline_boundaries_test.go` runs each helper inlined and as a `pub` call. |
| A17 / AR-08 | Radix literal after a float literal scans | #860 | Own run: `r07` builds and exits 0. `0xFF.double()` still does not parse; that reading is a lexical-grammar decision (SF-05, SF-06). |
| B6 / AR-09 | `static_assert` decided by the compiler on every lane | #886 | Verifier 9 FIXED on C, native, verified, `--link oak`, wasm and `vet`. Own run: `r08` is `OAK-R0302`. |
| A15 / AR-10 | Native lower bound of `iN_trunc_f32` | `16e86ca7` | Verifier 10 FIXED: `r22` exits 0 under `--native` and `--verified`. The harness group `fconv` was not re-run (section 8). |
| AR-11 | Native: array literal of effectful calls; a global named like a C function | #938 for the name; the array literal is not attributed | Own run: `oak build --native` builds `r10` and `r15`, each body `proven`, exit 0. |
| AR-13 | Interpreter carries `f32` as bits; `min_num` beside a signaling NaN specified | #913, #967 | Own run: `bits32`, `bits64`, `order` are `decided` (`bits32` and `order` were `refuted`). `20-types.md` §11.3.5 now says a signaling NaN beside a number "yields the number or some NaN, unspecified", so the fourth theorem is `open` with that reason and `main` exits 8: the probe's fourth claim is no longer a theorem of the language. |
| AR-16 | Bit-level: constant hypotheses propagated | `3173fbd0c` | Own run (`mine/ar16.oak`): `!(a == K1 && b == K2) \|\| a * b == K3` over `u32` is `decided ... by word-level normalization` for `*`, `/` and `%` in under 2 s, and a false K3 is `refuted` with the pinned inputs. |
| AR-17 | C backend: binding catch-all arm in a sum match | #833 | Own run: `r13_match_binding` builds on C and exits 0. `TestE2EMatchCatchAllBinding`; corpus `adt-patterns-records/f06-variant-match-catch-all-binder`. |

Review questions that the landed work answered, for the register:
`type-system` 3 (a literal in a refined context is checked at compile
time, #848), 5 (`any` and `never` are not storage types, #1053), 9 (every
assignment into a rowed slot is checked, #914);
`adt-patterns-records` 10 (the fix of #745 landed alone);
`syntax-frontend` 6 (a file holds declarations and imports, #1054);
`redteam-arith-types` 4 (`static_assert` is Oak-level, #886), 5 in part (a
trapping body is `refuted`, #1043; Q2; a status of its own for a lane
disagreement that `--witness` finds is not in this stream and was not
checked), 6 (`min_num` beside a signaling NaN is unspecified, #967, not
the NaN the review recommended), 7 (an indexed assignment evaluates the
receiver, the index, then the value: `10-syntax.md` §3d). The 1,024-node
pattern budget that `adt-patterns-records` listed as a freeze risk of
#745 is not in the tree.

## 8. Not determined

No item is without a state. These clauses of acceptance criteria, and
these facts, were not checked; each says what was tried.

| What | For | What was tried |
| --- | --- | --- |
| The harness groups: `mixed32` and `impl` (AR-01), `int_u8`, `int_u16`, `int_u32` (AR-02), the `g` lanes (AR-04), `fconv` (AR-10) with 0 mismatches | AR-01 (partly), AR-02, AR-04, AR-10 (done on their reproductions) | Read `probes/redteam-arith-types/lib/run.py` and `gen.py`: the harness needs the review's environment and every lane, and the review reports single groups running for minutes of CPU. Not run. The ten reproductions were run by the verifier on every lane and here on the C lane. |
| `h11` printing the specification row on C, native, verified and wasm | AR-04 | Not run; `r04` and `r14` stand for it. |
| One diagnostic in under 1 s for `030_parens_3000000`, `035_unary_2000000`, `075_long_dot_chain` | SF-11 | The three inputs are not in the probe directory (the largest there are 100,000 deep). Generating them was declined: the review saw each end in a Go stack overflow, which takes about 1 GB before the process dies. A search of `parser/`, `layout/` and `compiler/modules.go` finds no depth limit. |
| The token-deletion study leaves no survivor that passes `vet` and changes behavior | SF-01 | Not re-run: it needs the review's parse-only driver built against the tip. Four of its accepted forms were run directly (`j01`, `j05`, `j06`, `j13`). |
| `x: int = 5` on linux/arm64 and wasm32 | TS-04 | Only darwin/arm64 was built. |
| LSP ranges equal the parser's | SF-02 | The verifier's observation at `712782a3`; no LSP session was run here. |
| The interpreter's arm selection for the pattern probes | APR-1, APR-2 | `oak prove` was run on one theorem of this kind (`mine/q22n.oak`, decided); the probes themselves have no theorems. |
| A quantifier in a generic body; a marker on a generic function | X2, Q31 | The probe written for the quantifier did not parse (its author's error); the marker forms were not tried. The function-literal case was run. |
| Whether a law file of the tree depends on a shape, a composition or an empty struct as a value under `oak prove` | Q22 | Not measured. It decides whether option (b) of Q22 costs anything. |
| The states of issues #48, #50, #80, #110, #174 on GitHub | APR-21, LQ17 | Not looked up; the tree has no test named for #80 or #174. |
| Which change made `r10` build under `--native` and which removed the `return__done` collision | AR-11, SF-13 | `git log --grep` over the commits since 2026-11-28 for the message and the construct; nothing conclusive. Both are observed at the tip. |
