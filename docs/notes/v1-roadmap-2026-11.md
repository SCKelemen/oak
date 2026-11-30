# Oak v1: what remains

Opened 2026-11-28. Rewritten 2026-11-29 after a readiness review of
`specification`. This note says what v1 is, what the review found, what must
hold before v1.0 is tagged, and the order of the work. It builds on the
[production plan](production-arm64-wasm-2026-11.md), whose gates G1–G9 it
reuses unchanged, and on [STABILITY](../spec/STABILITY.md) (what will stay),
[STATUS](../spec/STATUS.md) (what exists) and [RELEASING](../RELEASING.md).
The review's findings by area are summarized in
[v1-review-2026-11.md](v1-review-2026-11.md), and its full reports are in
[v1-review-2026-11/](v1-review-2026-11/README.md). Requests and defects that
library work raised after the review are in
[library-language-requests-2026-11.md](library-language-requests-2026-11.md).

Sizes: **S** is up to two days, **M** up to two weeks, **L** up to two
months, **XL** more. A work item cites the review report and item it comes
from (for example `CB-01` is item 1 of the C backend report, and
`hosted H1` item 1 of the hosted-runtime report), where the reproduction and
the acceptance test are written out.

## 1. What v1 is

v1.0 makes two commitments. The project owner set both on 2026-11-28.

1. **A compatibility promise.** Programs written against the frozen language,
   the standard library's v1 packages, the `oak` command line and the `oak.mod`
   format keep compiling and behaving the same across 1.x on the supported
   targets: darwin/arm64 and linux/arm64 executables, and WebAssembly through
   WASI preview 1. A frozen surface changes only with a migration note and a
   major version ([STABILITY](../spec/STABILITY.md) §"The three marks").
2. **Native verification.** Oak is to have very good performance, a very good
   type system, very good testing infrastructure and a very good proof system.
   Oak's own type system and derived proofs replace Lean, Apalache,
   Stateright, TLA+ and Sail, and they are fast. The proof work is therefore
   the point of v1, not a track beside it. This reverses decision 2 of the
   first version of this note.

Also decided: the project carries no license file
(`e7d4dba0`), and the first tag is `v0.1.0`.

### What v1.0 will claim

A release states its evidence in these terms and no stronger ones.

- Every theorem reported as settled is backed by a certificate that a kernel
  written in Oak checked and that an independent checker can re-check.
- Every bounds check the compiler removed, every match it accepted as
  exhaustive, and every loop the strict profile certified is a discharged
  obligation, not the result of an unchecked analysis.
- The interpreter, the C lane, the native lane and the WASI lane are held to
  one executable semantics by a differential gate that runs on every commit.
- No claim rests on an external prover, model checker or instruction-set
  model.
- The trusted boundary is named: parsing, type checking and borrow checking
  in the Go bootstrap compiler; the host C compiler on the C lane; the
  operating system, loader and hardware.

Not part of the v1 promise: amd64 beyond a tier decision (§6, Q12), RV64, the
freestanding boards, WASI preview 2 and the Component Model, a package
registry, threads, and a compiler written in Oak (§4 C, "What must be Oak").

## 2. What the review found

Forty reviewers each took one area of the repository at `6152059b` and
re-ran their reproductions at `40d236d3`. Five verifiers then re-ran the 191
critical and high findings at `da15f551`: 184 reproduce, 5 were fixed in the
meantime, 1 was overstated and 1 could not be run. The headline cases were
run once more at `92d24b79`. The reports hold 804 work items, 449 of them
marked as preceding v1.0 before duplicates are merged. Six conclusions shape
this plan.

1. **The safe subset is not yet safe on the default build.** Safe code can
   read and write out of bounds on the C lane through twelve distinct defects
   in bounds-check elision, in operands the C emitter writes twice and in
   refinement integrity, and through string literals emitted with open-ended
   escapes.
   The borrow checker accepts programs that return a view of a dead local or
   write an owner while a read-only view is live. Several ordinary forms are
   miscompiled: nested payload patterns, a match ending a unit function, a
   helper that writes a global, `^` on narrow integers, arithmetic in global
   initializers, two generic functions whose instance names collide.
2. **Oak has several semantics, and nothing compares them.** The interpreter
   is the reference `oak prove` evaluates; the C lane, the native lane, the
   Lean extraction and the TLA+ export each differ from it somewhere. A
   theorem is reported `decided` while every compiled lane returns another
   value; the native verifier reports `proven` against a body the inliner
   already rewrote; `oak prove` treats `int` as 64 bits and builds as 32. The
   term lowering shared by the native backend, its validator and the
   bit-level decider extends mixed-width operands wrongly, so the three agree
   with one another and are wrong together: `--verified` links a program
   that computes `i64(0) + i32(-1)` as 4294967295 with every body reported
   `proven`, and the decider settles a theorem that is false at `-1`.
3. **The prover's verdicts cannot be relied on yet.** False or trapping
   theorems are reported `decided` or `proved` on five independent paths
   (obligation rows folded by name, shift counts, the Lean projection,
   quantifier binders in the Oak-written prover, protocol variants resolved
   through an unordered map), and verdicts and the solver executable are read
   from unauthenticated files in the temporary directory. The bit-level rung
   decided none of about 45 false theorems in the prover review's battery,
   but it rests on the lowering of item 2.
4. **Most Lean proofs are about models the implementation does not follow.**
   About 60% of the 5,086 hand-written Lean theorems concern a hand-written
   model or a transliteration of Go. Every hole in item 1 sits in code those
   models do not describe, and `STATUS.md` marks seven such features proved
   or refined. Replacing Lean therefore cannot be a port: the native system
   has to prove things about the implementation's own terms, or check a
   certificate for each compilation.
5. **The surface to freeze is not decided.** The reports raise about 360
   questions only the owner can answer. The accepted grammar is far larger
   than the documented one, no future keyword is reserved, there is no
   feature gate and no enforced language version, and six of the seven
   surfaces `STABILITY.md` marks frozen are contradicted by their own chapter
   or by behavior.
6. **Much is solid, and the plan keeps it.** The native lane agreed with the
   C lane at run time on the whole 82-program corpus; the mixed-width cases
   of item 2 are the exception found. Every access the compiler does
   not claim to have proven traps on both lanes. Run-time integer arithmetic,
   conversions and float semantics matched an independent model at every
   width. SHA-256, BLAKE3, CRC-32C, HMAC, HKDF and the DRBG match their
   references. UTF-8, path, URL and JSON decoding had no mismatch against
   reference vectors. The resource-flow analysis handled 16 of 20 probes
   correctly. Rebuilds are bit-identical and verifier budgets are step
   counts. The native protocol checker reproduced every state count of the
   Stateright pilot. Oak-compiled solver code runs as fast as its Go twin or
   faster.

One part of the review did not run: the adversarial security review of the
toolchain. Its hardening items below come from the other reports.

## 3. The bar

A release is v1.0 when the production gates G1–G9 and the gates below hold on
the release commit.

| Gate | Requirement | State on 2026-11-29 |
| --- | --- | --- |
| G10 One semantics | The interpreter, the C lane at every optimization level, the native lane and the WASI lane agree on values and output over the corpus and over generated programs, checked on every commit. A verdict names the source body it judged. | No such gate. The regression corpus (#854) holds 104 of the review's reproductions and checks them on the front end, the C lane, the sanitizers and `oak prove` when someone runs it; nothing runs it, or a lane differential, on every commit. Every corpus case passes at `2910a38e`. Three defects found on 2026-11-30 are what such a gate would have caught. The specialization of a generic function dropped parts of its template, so an `order left` reduction and a store whose value can return computed wrong values without a diagnostic (#1102). A list literal whose first element is a constant zero was an empty view on the C lane (#1112). And an inlined call takes its argument's type where the callee declares a wider result, so `n := wide(b)` wrapped at eight bits on every compiled lane, `--verified` included, while `oak prove` decided the theorem about it (#1118). A fourth was a regression from one of the fixes: #1084 narrowed an operand of a mixed-width comparison, which the second re-run found a day later (#1116). Since then the fix effort's own gate builds and runs 1,193 of the reviewers' programs with the compiler before and after a change and compares what they return. That is a first piece of this gate, run by hand. |
| G11 Safe subset | No known way for safe code to reach undefined behavior. Emitted C is clean under AddressSanitizer and UndefinedBehaviorSanitizer over the corpus and the committed probe sets. A removed check is a discharged obligation. | All 23 critical and high findings of the red team are fixed on the C lane, under the sanitizers and with `--native` at `2285984a` and again at `712782a3`, and so are the eleven critical backend findings ([re-run](v1-reverify-2026-11-29.md), [second re-run](v1-reverify-2026-11-30.md)); the corpus's memory-safety, borrow and type-system cases pass on every lane. A view or span over a field that a packed record leaves unaligned is refused (#1047). A register made from an address needs `unsafe` and is a recorded assumption (#1067). Open: `borrowing-ownership` F7 (an unmarked resource parameter consumed twice, Q6), the machine operations that still need no `unsafe` (Q24), and bounds elision that still rests on pattern matching. The tail-call defects D16 and D17 are closed: the shapes they named upstream (`02bfada7`, `ff9a2309`), and the two those rules missed by #1009, which decides by the borrow checker's loan owner. |
| G12 Fail-closed front end | No program the front end accepts fails in the C compiler; no input makes the compiler panic, hang or drop source text silently. | A missing or ill-shaped `main`, a name the generated C uses, a recursive value type and a statement the parser cannot finish are diagnostics now (#869, #938, `0fb7e7e3`, #907), and so are a statement at the top level of a file (#1054), `==` on operands the C compiler cannot compare (#1051), a layout builtin over a type with no placement (#1046) and a name bound under a nested variant pattern (#1057). A compiler panic is one `OAK-I0001` line (#874). Type-argument counts are checked (#1062), the nested payloads of a generic sum are instantiated (#1063), private functions are internal to the emitted C (#1064), and values with no compiled representation are refused by `vet` and `build` alike (#1053). A record the C lane cannot lay out is refused and a valid program no longer makes the C compiler print (#1084). An unannotated binding is declared with the type the checker gave it, a string among them, and a binding of `()` is refused where code is generated (#1081). The four leaks found after the re-run are closed: a type argument that nothing determines is a diagnostic (#1107), a type named behind a view before its declaration compiles (#1106), a type over the target's size limit is refused (#1104), and an unannotated list literal has storage (#1112). Open, from those changes' own lists: an array length of 2^32 or more written as a literal, an array inside a generic sum's argument (`Opt[[4]u8]`), a list literal of function values, a function literal or a `forall` in a generic body, and a marker on a generic function that is accepted and ignored (Q31). Annotated machine-sized names (`int`, `uint`, `uptr`, `byte`, `rune`) build since `f0d3dbc5`; the conversions `int(5)` and `uint(5)` still pass `oak vet` and fail in the C compiler (Q4), and statements still need no separator (Q5). |
| G13 True verdicts | A false or trapping theorem is never reported settled, in any solver mode or file form. A corpus of false theorems is a release gate. Everything stated is checked: theorems in test files, laws, `static_assert`. | Every false or trapping theorem the review found `decided` is `refuted` or `open` with `--solver oak`, `go`, `self` and `sat` at `2285984a` ([re-run](v1-reverify-2026-11-29.md)); `--solver wasm` and the Lean check of `prove-engine` F3 did not run. Theorems in `*_test.oak` are proved (#862), `static_assert` is decided by Oak (#886), and a proof and a build share one data model (#904). A body that traps is `refuted` at the trapping input with the default solver, `go`, `oak`, `sat` and `self` (#1043), and a true invariant that is not inductive is `open` (#1019). Open: `--verified` accepts a cached verdict its owner rewrote; no corpus of false theorems gates a release (B9). |
| G14 Certified verdicts | Every settled row carries a certificate a kernel written in Oak checked. Caches hold certificates or are bound to the compiler's content hash, live in an owner-checked directory, and are never the only basis of a `--verified` build. | SAT verdicts are certified by two kernels. Diagram and enumeration verdicts are not. Verdict and solver caches are plain files in the temporary directory. |
| G15 Lean replaced | No claim in the v1 evidence statement cites Lean. `oak prove` and its statuses name no external tool. See Q1 for how much of `spec/lean` must be gone. | 96 of 104 proved rows in `STATUS.md` cite Lean. The native corpus is 264 finite-domain theorems. |
| G16 Model checkers replaced | Safety, liveness under fairness, deadlock and reachability are checked natively with replayable counterexample traces. TLC, Apalache and Stateright are not run by any workflow. | A native explicit-state checker exists and matches Stateright's counts; it is nondeterministic on one path, reports a non-inductive invariant as refuted, and names a state without a trace. |
| G17 Sail replaced | The instructions the compiler emits have one description in Oak source from which the validator's semantics are taken. Sail is not run by any workflow. | No Oak file describes an instruction. One instruction has about a dozen descriptions across Go, Lean and Sail. |
| G18 Fast proofs | Deterministic budgets in CI: the native law suite cold in 60 s, certificates alone in 10 s, one obligation in 1 s at the 95th percentile, 1 million protocol states per second. `oak prove` accepts a time limit and stops when told to. | 0.11 s warm floor. Multiplication stops at 10 bits; `x * y == x * y` over `u64` is open. 5,000–11,000 states per second. No time limit. |
| G19 Decided surface | The decision register (§6 and the review) is closed. One grammar is normative and the parser accepts no other. Future words are reserved. A feature gate and an enforced language version exist. `STABILITY.md` has a row for every surface and no row contradicts behavior. | None of these hold. |

Where the production gates stand:

| Gate | State | Left for v1 |
| --- | --- | --- |
| G1 Target CI | `arm64-hosts.yml` has no green run on `specification`. Hash, crypto and hosted-runtime tests run only on x86-64. About 10% of tests skip on the main lane. | A green run of the whole suite on a tier-1 host for every commit, with a per-commit ledger showing each test passed on some lane. |
| G2 Agreement | Superseded in strength by G10. | Nothing beyond G10. |
| G3 Known failures | The corpus's known-failure list (`regressions/ledger.txt`) is empty at `2910a38e`: all 287 lane checks of its 104 cases pass. Findings without a corpus case are in no list, and several compiler-package tests are red on the tip. | An empty list. |
| G4 Releases | The draft-release workflow exists; `v0.1.0` is not tagged. Archives are arm64 only. | Tag, archives for the hosts Q12 decides, signing if Q13 says so. |
| G5 Compatibility | 7 surfaces frozen, 22 stabilizing, 4 direction; no release notes yet; no change control exists. | G19, plus a `## Changes` rule enforced in CI. |
| G6 Hosted runtime | Works for a command-line program through the C lane on all three targets. No host facility exists under `--link oak`. `io` can open a file read-only since `a371c0cf`; the operation that creates what it opens, paths over 63 bytes and `stat` at 4 GiB are open (`stdlib-hosted` F2). | A general file package; Q9 decides whether hosted programs are in the verified profile at 1.0. |
| G7 Standard library | Five qualified packages are stabilizing. The flat prelude injects 77 names. Two naming regimes and five failure conventions coexist. | Workstream S. |
| G8 Diagnostics and tooling | 59% of emission sites use a fallback code; syntax errors reach the user without position or code. | Workstream T. |
| G9 Performance | The one CI threshold has 650–1,300× headroom. Type checking is quadratic in declarations. | Workstream F. |

## 4. The work

Ten workstreams. A and B come first because nothing proved means anything
until the program that runs is the program that was judged. C, D and E are the
replacements. F (performance), L (language), S (standard library), T (tools)
and R (targets, CI, releases) run beside them. Item IDs here (A1, C2, L3) are
this note's; the Sources column gives the reports' IDs.

### A. One semantics, sound by default (G10, G11, G12)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| A1 | Emit every operand once on the C lane: indexed stores, owned-array slices, call-indexed fields, match scrutinees, global reads beside effectful siblings. | CB-01, CB-06, MS-W1 | M |
| A2 | One match lowering: nested payload and literal patterns, catch-all binders, arms of unit functions, a binder that shares the name of the declaration it initializes. Refuse unsupported shapes with an Oak diagnostic until it lands. | APR-1–3, CB-04, DS-01 | M |
| A3 | Inline after type checking and by effect: globals, atomics and argument order are respected, and `vet` and `build` judge one program. | optimizer W1, AR-06, DG-03, effects W11 | M |
| A4 | Literals and constants: string literals as numeric initializers; constant-context arithmetic folded by the reference evaluator; `^` truncated to the operand width; inferred declarations typed by the checker; byte-pack offsets wrap. | CB-02, CB-03, CB-05, TXT-01, hosted X1, AR-02–AR-04, optimizer W2 | S each |
| A5 | Bounds-check elision fails closed. First restrict C-lane elision to static extents, constants under a minimum length and the plain unsigned counted loop. Then make every removed check a discharged obligation and demote the extent analysis to a source of hints. | TP-02, FE-7, SH-07; the holes: TS-01, TP-01, effects W1, MS-W2–W7; MS-W17 | S, then L |
| A6 | Refinement integrity: literals and arithmetic checked where a refined value is introduced; `span_as` and `view_as` cannot place a value outside a refinement or read padding. | TS-02, MS-W8, MS-W9 | M |
| A7 | Borrow checker: provenance by binding identity; borrows carried by a match scrutinee and by `try`; region contracts for function values; `Buffer` custody on the flow analysis; fail closed on borrow-carrying operands. | BO-1–4, BO-9 | M each |
| A8 | Resources: the default mode of an unmarked parameter (Q6), retention through globals, terminal states and the drop rule, the opaque-type holes. | BO-5, BO-6, APR-11 | M |
| A9 | Exhaustiveness and declarations: the payload-type fix from #745; fail closed when coverage is unreliable; type declarations resolved in two passes; unknown type names are errors; recursive and uninhabited storage types rejected. | APR-4, APR-6, APR-8, TS-05, TS-06 | M |
| A10 | Effects: callees resolved by checked type, failing closed; clauses kept through specialization and checked on methods; assignments to rowed places checked; a closed effect vocabulary; machine and foreign trust recorded as assumptions, with a stated rule for what a foreign function may touch. | effects W2–W7; TS-09; CS-07; DG-13; DH-04 | M each |
| A11 | Discipline: a sound loop recognizer; one fail-closed walker; recursion through function values, methods and literals; tail calls decided at compile time. | effects W8–W10, optimizer W8, LDF-7, ECH-4 | M |
| A12 | Generic instances: injective identity and names; instantiation at generic types; an instantiation budget. | CP-01, MS-W10, TS-07 | M |
| A13 | No accepted program fails in the C compiler: reserved names and escaping; user, libc and helper namespaces separated; duplicate declarations; the shape of `main`; `return` inside a loop in a module package; shapes and record composition lowered or rejected. | CP-03, CP-04, CB-08, CB-09, CLI-05, DG-04, TS-08, TS-10, APR-7, APR-9, APR-10, APR-13, APR-14, LDF-15, DH-01, DS-03, DS-09, AR-05, ECH-2, ECH-11 | M |
| A14 | Front end fails closed: no silent drops; an internal-error path instead of panics; bounded work on hostile input; parser diagnostics with positions and codes; #822 merged with a stronger oracle. | SF-02, SF-03, SF-11, DG-01, DG-02, CS-06, ECH-8 | M |
| A15 | Native lane: the five rejections of valid programs and a per-function fallback; only `proven` selects an optimized body; the verifier's reference model agrees with the language; a verdict names the pre-rewrite body it compared. | N-01–N-03, N-08, optimizer W4, optimizer W6, AR-10, DS-07, ECH-1 | M each |
| A16 | Memory model: coherence and an irreflexive happens-before; one `acquire` mapping across the spec and both lanes. | CS-01, CS-02 | M, S |
| A17 | Library and target defects the review confirmed: one-slot rings, `host_write` reporting success on failure, the WASI page shim, `SimWalRecovery`, `float_parse`, slice helpers of imported records, the linux/riscv64 dispatch probe, tail calls in Core Wasm, a WASI link that fails closed. | SC-07, SC-08, hosted H1, H5, H10, TXT-10, targets T3, WASM-03, WASM-04, DS-08, AR-08 | S each |
| A18 | The standing gates: emitted C under both sanitizers at `-O0` and `-O2`; a lane differential on values and output over the corpus and generated programs; a build mode that keeps and asserts every elided check; the review's probe sets committed as regression suites; a lane harness that compares output and keeps every program. | CB-11, MS-W11, MS-W12, BO-7, BO-8, BO-10, APR-5, optimizer W3, N-03, SH-08, TS-16, AR-14 | M each |
| A19 | Defects and regressions found after the review, D1–D18 of the requests note: the interpreter's atomic cells reduced to their carrier; an atomic operation charged only with the cell it is given; four regressions from #835 and #845 (an unannotated integer binding on the C lane, `oak prove` on functions that return an instance of a generic type, two stale golden files, 21 theorems of the native law suite no longer decided); a signed atomic load read as unsigned on the native lane; a panic on a zero-length array of records that hold a cell; atomic cells of alias and refined carriers that reach C as `void`; untyped zero values in a record that holds a cell; a zero-length array field that fails in C. | [requests](library-language-requests-2026-11.md) D1–D18, SC-20 | S each |

A18 is what keeps the rest fixed. Without it the same classes of defect
return with the next hundred commits.

### B. A prover whose verdicts are true (G13, G14)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| B1 | One trap semantics in every rung: a trap refutes a theorem (Q2). The exhaustive evaluator checks shift counts against the operand width; the Oak enumerator evaluates trap roots under every binder; the witness treats a signal as refutation. | PE-02, PE-03, CLI-01, CP-02, FE-1, AR-07, DH-09 | M |
| B2 | One data model for every command, so a proof and a build cannot disagree about `int`. | TS-03 | S |
| B3 | Deterministic verdicts and deterministic effort: variants resolved by checked type; the same theorem costs the same number of nodes on every run; a non-inductive invariant is `open`, never `refuted`; obligations folded by provenance, with `__` reserved; theorems are pure; measured constants are symbolic; empty and recursive domains handled. | MC-01, MC-02, PE-01, PE-04, TP-03, PE-09, RL-3, CIR-11, ECH-5 | S each |
| B4 | One lowering from Oak to terms, shared by `oak prove` and the per-body verifier, correct on mixed-width operands and implicit widening, and held to the interpreter and the C lane by A18; one front end on the proof path. Enumerated rows agree with the compiled program by default. | ISA-04, SH-06, PE-06, DS-02, AR-01 | M |
| B5 | Statuses that name no tool. A Lean check is not success by default; `--check` reports the axioms a statement used. | RL-1, PE-07, FE-2, SH-05, N-05, DS-06 | S |
| B6 | Everything stated is checked: theorems in test files, laws as obligations, `static_assert` evaluated by Oak, invariants declared explicitly, a refuted theorem fails the gate. | TI-03, TP-04, TP-05, TP-07, TP-10, AR-09, DS-04, DH-22 | M |
| B7 | Caches: one owner-checked root under `OAKCACHE`; keys use the compiler's content hash; `--verified` verifies fresh or accepts only re-checkable certificates; builds are staged privately before they are cached. | CLI-02, CLI-03, CP-08, N-04, PE-08, PP-07, optimizer W7, TP-17, targets T16 | M |
| B8 | A command fit for CI: `--json` with a version, distinct exit statuses for false and unknown, package patterns and qualified imports, a time limit and cancellation, fuel for the witness pass, one deterministic step budget with reason codes, the solver shipped prebuilt. | PE-10, CLI-08, CLI-09, MC-08, PP-03–PP-06, PP-08, RL-6, SH-01, SH-02, SH-04 | M each |
| B9 | A soundness regression corpus as a release gate: the false-theorem battery in every solver mode and both file forms, and a 50-run determinism test. | PE-05, RL-21 | M |
| B10 | Certificates for every settled row, checked by one kernel with a Go twin; an evidence class per row and `--require certificate`. | RL-7, SH-03, SH-04, SH-11, ISA-09 | L |

### C. Native proof beyond the bit level: replacing Lean (G15)

The design the review recommends: refinement types grow into a verifier of
contracts and lemmas whose obligations are quantifier-free; a certificate
checker of at most about 2,000 lines of Oak is the kernel; induction enters
only through a loop rule and a recursive-lemma rule; proofs run over a
function's own lowered terms, so no extraction step is trusted; analyses that
stay in Go emit a certificate for each compilation.

| Stage | Content | Lean it retires | Sources | Size |
| --- | --- | --- | --- | --- |
| C0 Surface | Reserve the proof words; tool-neutral statuses; a porting ledger with a CI check; no new Lean without a native twin; a deletion rule; the speed gate; `STATUS.md` reworded so "proved" on a hand-written model says so. | none | RL-1, RL-2, RL-4, RL-5, RL-19, RL-20, FE-3–FE-5, LDF-16 | M |
| C1 Finite closure | The decider takes Oak's own constructs (`Result` and `Option` locals, fixed arrays, constant tables, `u128`, checked arithmetic); bounded unrolling with a proved trip bound; a word-level pre-pass and a polynomial normal form, so multiplication no longer needs bit-blasting. | 6,175 generated checks and 1,204 hand-written theorems | RL-11, RL-12, TP-06, SC-13, ISA-03, PP-01, PP-02, DS-05, DH-12 | L |
| C2 Certificates, arithmetic, lemmas | B10; bit-precise linear arithmetic; a proved theorem usable as a hypothesis. | The arithmetic class (732 theorems) and the Lean rung of `oak prove` | RL-7, RL-8, RL-10 | L |
| C3 Specification and induction | Contracts, loop invariants and variants, erased specification data and functions, generic lemmas. | Rewriting and induction classes (2,604 theorems), library laws first | RL-14–RL-16, DH-11; the P1 items of the proof-surface report | XL |
| C4 Proofs about the implementation | Certificates for pattern coverage and borrow admission; index, exhaustiveness and loop obligations derived from the checker's typed terms; deciders single-sourced in Oak. | 24 refinement modules and the models they refine | RL-17, FE-7, SH-07 | XL |
| C5 Kernel and machine models | The kernel's own proof; machine models after workstream E. | Solver, CNF and LRAT proofs; AArch64, RV64 and Wasm models | RL-22, RL-23 | XL |

The library carries a `laws.oak` beside each v1 package from C0 on; no
`stdlib/*.oak` file states a theorem today.

**What must be Oak, and when.** The review's recommendation, adopted here:
the kernel and the encoders are Oak source before 1.0; the checkers whose
"yes" the compiler relies on (bounds elision, exhaustiveness, loop bounds,
effects) either emit an obligation the prover discharges or become small Oak
checkers; borrow checking is the first front-end checker to be rewritten in
Oak, in 1.x; parsing, type checking and code generation stay in the Go
bootstrap compiler through 1.x and are the declared trusted boundary.
Self-hosting the compiler before 1.0 would cost about 95,000 lines for the C
lane alone and would prove nothing by itself.

### D. Native model checking: replacing TLC, Apalache and Stateright (G16)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| D1 | Counterexample traces and lassos, written as artifacts `oak test --replay` runs. | MC-03 | M |
| D2 | One compiled exploration engine in Oak, shared by `oak prove` and `oak test`: packed states, a fingerprint set, parallel search, a state limit separate from `--cases`. | MC-04, MC-10, MC-14, PP-10 | L |
| D3 | The four semantic decisions written into `112-protocols.md`: first enabled line, sequential effects, projected names, payload fairness. The TLA+ export either matches them or is removed. | MC-05 | M |
| D4 | Choice-arity and state-hash hooks in the test host, so simulation can explore exhaustively. | MC-06 | M |
| D5 | Property forms: deadlock, reachability, action properties; the inductive step for refined payloads and state equality. | MC-07, MC-09 | M |
| D6 | A benchmark suite (two-phase commit, Paxos and Raft at small bounds) with a CI gate. | MC-11 | M |
| D7 | Retire Stateright; pin TLC, then replace it; port the downstream TLA+ modules that are to be claimed. | MC-12, MC-13 | S, then M |
| D8 | Bounded checking with k-induction, then IC3; symmetry reduction. | P1 items of the model-checking report | L |

### E. Native instruction-set models: replacing Sail (G17)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| E1 | Reserve `u<N>`, `i<N>` and `bits` as type names. | ISA-01 | S |
| E2 | A redistributable source for encodings and system registers, and upstream notices retained in derived source where the terms require them (§7). | ISA-02, RH-02, RH-03 | M |
| E3 | `isa/arm64` in Oak for the instructions the compiler emits: about 100 mnemonics in 190 operand shapes, with state, `encode`, `decode`, `step` and a law file. | ISA-05 | L |
| E4 | A bridge suite holding every modeled form to today's verifier; then validation of the encoded bytes, decoded by the model. | ISA-06, ISA-07 | M each |
| E5 | The Go path executor takes each instruction's term from the model; the hand-written semantics are deleted. | ISA-08 | L |
| E6 | Retire the Arm-side Sail material and the generated decoder batches. | ISA-15, ISA-16 | S |

RV64, system-level state, IEEE floats in the model and a native check of the
memory-model litmus tests are 1.x (Q11).

### F. Performance (G9, G18)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| F1 | Type checking and emission linear in program size. | PERF-1, PERF-2, CP-05 | M |
| F2 | Start-up and rebuild cost: standard-library text prepared at build time; the front end skipped when nothing changed. | PERF-3, PERF-4 | M |
| F3 | Unused code eliminated on tier-1 targets. | PERF-6 | S |
| F4 | The default optimization level decided and available everywhere, `oak test` included (Q14). | PERF-7, optimizer W5 | S |
| F5 | Native validation cost: budgets that escalate from small, structural hashing before any diagram, shared work across candidates, compositional call summaries. | PP-09, CP-10 | L |
| F6 | The prover's budgets of G18, measured in deterministic counters. | PP-05, PP-06, RL-20, CIR-12 | M |
| F7 | A deterministic performance gate in `ci.yml` (work counters, a scaling ratio, sizes, residual bounds checks), and a nightly wall-clock run on tier-1 hardware with a public page. | PERF-8, PERF-9 | M each |
| F8 | Trap timing specified; `Bool` one byte or unspecified. | PERF-13, PERF-17, CB-10, DS-10 | S |
| F9 | The size of a token. `token.Token` is 96 bytes, 48 of them six 64-bit positions, and every syntax node holds its tokens by value. Measured on 2026-11-30, when a change under review added one pointer to it: eight bytes more cost 3.3 to 5.9% of the bytes one check allocates, on the largest Oak package in the tree and on two 1.6 MB files. The change was reworked to keep 96 bytes. Positions as 32-bit integers would take 24 bytes off every token. | measured 2026-11-30 (#1145) | M |

### L. The language freeze (G19, G5)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| L1 | Reserve future words, the proof words, `__`, `@`, the width names and the concurrency words. | LDF-1, RL-2, TP-11, SF-12, SF-13, ISA-01, CS-03 | S |
| L2 | One grammar: a statement separator; superseded spellings removed with a fixing formatter; a normative lexical grammar, EBNF and precedence table; file scope holds declarations only. | SF-01, SF-04–SF-10, SF-14, LDF-3, APR-12, DG-11, DS-15, ECH-10 | M |
| L3 | Feature gates and an enforced language version in `oak.mod`. | LDF-9, LDF-10, MP-08 | M |
| L4 | One integer default; the machine-sized names decided (Q4); the index rule; constant overflow. | LDF-5, TS-01, TS-04, TS-12, CB-07, targets T1, T2, DH-05, ECH-3 | M |
| L5 | Core types as language items, found by identity; the `Option` rename settled before `try` freezes. | LDF-4, SC-02, DS-13 | M |
| L6 | Results that must be used. | LDF-6, crypto C3 | M |
| L7 | Interfaces and receiver methods gated or finished; declared constraints on public generics. | LDF-8, SC-10 | M |
| L8 | The execution model stated as single-threaded; atomics in a compiler-known library. | CS-03, CS-04 | S |
| L9 | The entry point, traps and exit status specified. | LDF-13, hosted H2, WASM-06 | S |
| L10 | `STABILITY.md` rewritten with a row per surface; undecided text removed from chapters to be frozen; a change log with a CI rule; committed API snapshots and release notes as a compatibility gate; a written change process for 1.x. | LDF-11, LDF-12, DOC-06, APR-15, BO-11, PE-11, TP-09, CIR-13, RH-14 | S |
| L11 | The requests from library work that shape signatures, decided before the library cut: a span reborrowed as a view, a mutable borrow of one record, function values that read the caller's storage, an index type bound to its array. Field parameters, a prefetch hint and const-length spans follow 1.0. | [requests](library-language-requests-2026-11.md) R1–R10, SC-04, SC-15, NET-02, BO-2 | M |

### S. The standard library cut (G7)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| S1 | A prelude of the core types only; one import form; no flat `import(std)` in the promise. | SC-01, MP-09, TXT-03, ECH-7 | M |
| S2 | One naming convention, one failure convention with an open-ADT policy, opaque state records, read-only access through a span. | SC-03–SC-05, SC-09, TXT-04, hosted H6, H7, H9 | M each |
| S3 | A stability tier in the registry and a mechanism for experimental packages. | SC-06, CS-05 | M |
| S4 | The cut itself, recorded: core, text, hosted, crypto, networking (Q7, Q8). | crypto C1, TXT-11, NET-01, WASM-01 | S |
| S5 | Text: the substring representation decided with #107; read operations stop trapping; tables and scanner internals private. | TXT-02, TXT-05, TXT-06, TXT-08, TXT-09 | L |
| S6 | Hosted runtime: a general file package; the entry point; one realization-selection mechanism; a host boundary the Oak linker can bind (Q9). | hosted H3, H8, H13, H15, H17, H18, DH-03 | L |
| S7 | Crypto and randomness: opaque state, failures that cannot be dropped, `uuid` decoupled from the non-cryptographic generator, a wipe that survives optimization, official vectors in CI. | crypto C2–C5, C7, C9, TXT-07 | M |
| S8 | Callback effect contracts decided before any callback-taking signature freezes. | NET-02 | M |
| S9 | Documentation comments and a generated reference; a law file per v1 package. | SC-11, SC-12, CLI-10, DOC-10 | L |
| S10 | Target constants the library needs, the cache-line size first: `rings` pads to 64 bytes and an Apple M4 has 128-byte lines. | [requests](library-language-requests-2026-11.md) R5 | S |

### T. Tools and contracts (G8, G5)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| T1 | The command-line contract recorded and pinned by a golden test: the legacy single-file mode and `--file` removed, bare `oak` prints help, `-v` dropped, signals forwarded, exit statuses distinct, the environment-variable surface frozen. | CLI-06, CLI-07, CP-07, CP-09, N-06 | M |
| T2 | `build` of a package without `main` checks and does not link; a file and the directory that holds only that file are one program to every command. | CLI-04, ECH-6 | M |
| T3 | Diagnostics: one code registry with a uniqueness test; positions on every error; JSON output; lint levels; messages for words from other languages. | DG-05–DG-10, DG-12, LDF-2, DS-14 | M each |
| T4 | Modules: pins that hash content and are enforced after the first download; transitive download; the major-version rule; a minimum-bump rule; an API snapshot that is total, versioned and carries effects, refinements and theorems; the `internal` rule, nested manifests, vendoring, and a baseline gate for the standard library's API. | MP-01–MP-07, MP-10–MP-15, TP-08, DH-02 | M each |
| T5 | Testing: one C flag set for build and test; `oak test` on WASI; failures that name a source location; the formats and flags of the testing freeze; a conformance suite a second implementation could run. | TI-01, TI-02, TI-06–TI-08 | M each |
| T6 | Documentation: every example and every documentation block compiled and run in CI; the tour replaced; a user-facing reference; a guide to proving with Oak; install and command manuals. | DOC-01–DOC-05, DOC-07–DOC-09, DOC-11, DOC-12, DOC-14, DH-06, DH-07, ECH-9 | L |
| T7 | The Go API boundary: packages moved under `internal/` before a tag promises them. | CP-06, CIR-14 | S |
| T8 | The C interface: the `c.*` conversion table completed; the generated header treated as a product. | DS-11, DS-12 | M |
| T9 | Language server and editors: the extension starts the server; a crash boundary; one package rule shared with the command line; every diagnostic of the module published and kept current; analysis off the request loop with a front-end cache; hover, definition and completion from the checked model; theorem verdicts shown in the editor; the extension built and published from CI. | LE-01, LE-03–LE-16 | M each |

### R. Targets, CI and releases (G1–G4, G6)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| R1 | Green CI on tier-1 hosts for every commit, darwin included, the whole suite on one of them, and a per-commit ledger; nightlies that run and report; a guard against tests that silently do not run. | TI-04, TI-05, TI-09, N-07, crypto C6, hosted H4, CIR-04–CIR-06 | M |
| R2 | A tier policy, `oak targets`, every registered target either covered or pruned, and a named, tested set of C compilers. | targets T4, T9, CB-12 | M |
| R3 | The WASI artifact contract pinned: feature level, stack size, exports. | WASM-02, WASM-05 | M |
| R4 | Releases: a commit is qualified before it is tagged; the pipeline passes end to end; archives for the hosts Q12 names carry the notices third-party code requires, with attestations; a release is tied to a completed formal run on its commit. | targets T5, FE-6, CIR-07–CIR-09, RH-01, RH-08, RH-09 | M |
| R5 | Processor names owned by Oak; the freestanding link contract written. | targets T6, T7, T10 | M |
| R6 | Repository protection and process: rulesets for the default branch and `v*` tags; one required check behind a merge queue; a read-only workflow token, pinned actions and digest-pinned downloads; security features on and a security policy; tracked build outputs removed; rules for agents and a claim mechanism, so two sessions cannot take one branch or worktree. | CIR-01–CIR-03, CIR-10, CIR-15, CIR-16, RH-04–RH-07, RH-10, RH-11 | S each |

## 5. The releases

Releases are checkpoints on the workstreams, not phases: the workstreams run
in parallel, and each release names the gates that must hold.

| Release | Meaning | Must hold | Main content |
| --- | --- | --- | --- |
| v0.1.0 | The first tag (in flight). | Host tests pass on both ARM64 hosts; the commit is qualified before it is tagged, because a pushed tag is a permanent Go module version. | R4 and R6 as far as the tag needs them (Q17, notices, tag protection). Release notes list the confirmed findings of this review as known failures. |
| v0.2 | Sound by default. | G10, G11, G12, G13; G1–G3. | Workstream A; B1–B9; the cheap breaking changes of L (L1–L3), made now because each later release makes them dearer. |
| v0.3 | The native proof core. | G14, G18. | B10; C0–C2; D1–D6; E1–E4; F1–F7. |
| v0.4 | The replacements. | G16, G17; G15 as Q1 scopes it. | C3 and the part of C4 that Q1 puts before v1; D7; E5, E6. |
| v0.5 | The cut. | G19; G5–G9. | L4–L10; S; T; R. |
| v1.0-rc | The freeze. | Every gate. | A release candidate used by Oak OS and the database for one cycle without a change to a frozen surface. |
| v1.0 | | | Tag and publish. |

Stages C0–C2 are estimated at about four months and the whole replacement of
Lean at nine to fifteen; the estimates are the review's and are uncertain.
The ledger of C0 replaces them with a burn-down.

## 6. Decisions

Decisions only the owner can make, with the review's recommendation. The
review holds about 340 more, each with a recommended answer.
Q19 to Q36 came out of the fixes: each is a place where a fix stopped short
because the answer is a rule of the language. Their recommendations are the
fix effort's, not the review's.

| # | Decision | Recommendation |
| --- | --- | --- |
| Q1 | How much of the Lean replacement gates v1.0. | C0–C2, plus C4 for pattern coverage, borrow admission, the type lattice and extents. The rest of `spec/lean` stays as a legacy check outside the v1 evidence statement, with a sunset in 1.x. The alternative, deleting `spec/lean` before v1.0, adds C3 and C5. |
| Q2 | Does a trap make a theorem false? | Yes, in every rung; an over-approximated trap is `open`. |
| Q3 | Is a theorem callable code? | Yes for today's fragment, with a specification context where non-executable forms may later be legal. |
| Q4 | The machine-sized integers and the default literal type. | Reserve `int`, `uint`, `ptr` and `uptr`; reject a context-free literal or default it to `i32`; indexes are unsigned. |
| Q5 | Statements separated by a newline or `;`, and one dialect. | Yes. The corpus already uses one dialect; the change breaks no line of it. |
| Q6 | The default mode of an unmarked resource parameter; implicit drop. | `borrowed`; no implicit drop in 1.0, `defer` is the cleanup form. |
| Q7 | The standard-library cut. | Core data structures, text without `json` and `protobuf`, the hosted command-line set, `hash` digests and OS entropy. Keyed cryptography, rings, kernels, `tensor` and networking are experimental. |
| Q8 | Networking in the standard library. | Outside the promise: `stdlib/net` binds about 561,000 lines of Go libraries and no protocol logic is Oak. |
| Q9 | Are hosted programs in the verified profile at 1.0? | State that the verified profile covers closed programs, and schedule the host boundary (S6) first in 1.x, unless verifying hosted programs is the headline. |
| Q10 | Is `core/wasm32` in the promise? | No. Tier-1 Wasm is `wasip1` through C. |
| Q11 | The scope of the instruction-set model at 1.0. | The A64 instructions the compiler emits. RV64, system state and the memory-model litmus check are 1.x. |
| Q12 | Tiers and hosts. | linux/amd64 tier 1 through the C lane, with a host archive; it is where the whole suite runs today. Windows explicitly out. |
| Q13 | Signing and notarizing the macOS archives. | Decide before v0.2. |
| Q14 | The default optimization level. | 2 for `build` and `install`, 1 for `run` and `test`. |
| Q15 | Is `--native` in the promise? | `--verified` is; `--native` is a preview until only `proven` selects a body (A15). |
| Q16 | Is the interpreter the normative reference? | Name one executable semantics (B4) and hold every lane to it; today the specification names the interpreter. |
| Q17 | The name. Homebrew core already has `oak` (another language using `.oak` files) and `oakc`, both installing an `oak` binary; `oak` is taken on npm, crates.io, PyPI and JSR. This repository has carried the name since June 2019 and the other Oak, by its own account, since July 2021, but the package names are held by the other projects. | Decide before the first tag: keep the name and choose distribution identifiers, or rename. A tag fixes the module path. |
| Q18 | The basis for the tables generated from Arm's XML. | Record it, or regenerate from a redistributable source (E2), before the first tag. |
| Q19 | `==` on function values and on register handles. Both build and run today: a function value compares by identity on the C lane at every level, with `--native` and under `oak prove`. The lanes disagree on a function literal evaluated twice and on two accessors of one field (equal when compiled, unequal in the interpreter), and identity of two functions with one body depends on what a C compiler or linker folds. `30-adts-patterns.md` section 14.1 describes this as not settled. | Refuse both in 1.0: a theorem about function identity is about the build, not the program. If kept, define identity and make the interpreter agree. |
| Q20 | `==` on instances of generic sums and records (`Option[u8] == Option[u8]`). Refused today (`OAK-T0601`); the equality functions exist per concrete type and extending them is feasible. | Implement before the freeze: it is the first comparison a user of `Option` writes. |
| Q21 | Nested binding patterns (`.Some(.Some(n))`). The pattern algebra admits them and the interpreter evaluates them; the C lane does not lower them, so `vet` and `build` refuse (`OAK-C0301`). | Lower them (A2); do not shrink the pattern algebra. |
| Q22 | May `oak prove` decide a theorem about a program that `oak build` refuses? Since #1057 a restriction of the compiled lanes is reported by `vet` and by every command that generates code, and not by `oak prove` or the REPL, so nothing that ran in the interpreter stopped running. The same question covers record shapes as values, which a fix in review (#1053) treats the same way: `20-types.md` sections 5 and 5.1 disagree on whether a struct value flows into a position typed by a shape, the interpreter implements the flow and the C lane does not. | Keep the rule, and have `oak prove` say with its verdict when the program does not build. For shapes: constraint-only in 1.0 (`sum[T: u8_ab]`), which every lane runs today; implicit specialization can follow without breaking it. |
| Q23 | Are the names of builtins reserved? Since #1064 a function a package declares under a builtin's name (`assert`, `len`, `atomic_load_relaxed`) is what a call of that name means in the package, and the builtin is not reachable there: the resolution order `83-modules.md` section 3.4 already stated. The review (TS-10) expected the declaration to be rejected. | Reserve them before the freeze. A reserved name can be released in 1.x without breaking a program; a name programs have taken cannot be reserved. The rejection is a few lines on top of #1064. |
| Q24 | Which machine operations need `unsafe`. The `arm64.mmio_unsafe_*` constructors do since #1067, as `96-aarch64-mmio.md` section 2 had announced. System register writes, `eret` and TLB invalidation need none and no chapter says they should; requiring it wraps 19 uses in `examples/hypervisor/` and 54 in tests. | Decide before the freeze, because the rule rejects programs. Require it for what can redirect control or remap memory (`eret`, TLB invalidation, writes to the translation and vector-base registers); leave reads alone. |
| Q25 | Tail cycles the backend does not lower: functions that differ in the number or types of their parameters, a cycle through a method. Since #1074 they are recorded (`OAK-D0102`) and a build prints the record; at `--opt 0` such a cycle still overflows the stack. | Lower them, or make the record an error outside an explicit opt-in. A warning that comes before a crash is the weakest of the three. |
| Q26 | Passing a variable argument to a C function. Since #1082 a variadic function is bound with exactly its fixed parameters or refused. The options: a binding form with a marker after the fixed parameters and extra `c.*` arguments at each call; fixed-arity C shims in a support file; or letting the compiler's table admit arguments after the fixed ones. | The binding form: it covers third-party libraries and needs no table. Shims work today from a manifest `link` line. |
| Q27 | The REPL as a filter. Since #1076 a piped session reads on after an error, prints prompts and exits 1; a declaration that traps or loops when run stays in the session until `:reset`. | Stop at the first error when standard input is not a terminal, as a script would, and print no prompts there. |
| Q28 | Import rules for a single file. Since #1101 a file that a command compiles on its own is held to the rules a package directory already had: an unused package import is `OAK-M0107` and an `import(std)` after a declaration is `OAK-M0111`. Both built and ran before. Not settled and written so in `83-modules.md` and `110-testing.md`: an `import(std)` none of whose names is used, and the joined source of `oak test`, where a late import inside one file is accepted. | Keep one rule for a file however it is given. Leave an unused `import(std)` alone until the prelude is a package (S1), and hold each file of a test package to the rule once `oak test` parses files one by one. |
| Q29 | The largest type. Since #1104 a type the compiled lanes lay out is refused over the target's limit (`OAK-R0306`): 4294967295 bytes on a 32-bit target, 2^60 - 1 on a 64-bit one, which is what clang lays out. A record field and the layout builtins are still held to 4294967295 bytes on every target, so a 64-bit target has two bounds. Separately, nothing says an array length is a `u32`: `[4294967296]u8` passes `oak vet` and fails in the C compiler as a global or a local. | Keep the target's limit, and make the layout model count in the target's size type so that a 64-bit target has one bound. Say in `20-types.md` that a length is a `u32` and refuse a longer literal in the checker. One limit of 4294967295 bytes everywhere is simpler; on darwin no global of 2 GiB or more loads once it exists, and Linux was not measured. |
| Q30 | Whether `oak vet` lists the standard library's own warnings and infos for a user's program. A five-line program that begins `import(std)` gets 265 lines, all about the library; in the review's probe programs 163,901 of 166,270 lines are the library's. Since #1108 each names its file, so the choice is one comparison. | List what the packages named on the command line produce. Count the library's in one line ("237 recorded assumptions in the standard library"), with a flag to list them; the strict profile still rejects on them. |
| Q31 | Markers on a generic function. `(kernel)`, a `dispatch` clause and a `laws` clause are accepted on a generic function and not carried to its specializations: `oak build --metal` says the program declares no kernels, and the C has no dispatch table. #1102 kept that as it was. | Refuse the three on a generic function until each specialization can carry them. A marker that is accepted and ignored is the worst of the three outcomes. |
| Q32 | Type arguments that nothing gives. Since #1107 `x := Option.None` is refused where code is generated (`OAK-T1005`) and still run by `oak prove` and the REPL; a const parameter on a sum type (`Slot[N: u32]`) is refused there too, and `Slot[8]` everywhere (`OAK-T1006`); a sum type whose payload is a view with a region (`Msg[R]`) is left as it was, and its view variant cannot be built on any lane. | Require the annotation for every command: `x: Option[u8] = .None` works on all of them. Refuse a const parameter and a region on a sum type for every command until sums have instances as records do. |
| Q33 | Cross targets, from #1095: who owns processor names (zig's spellings and RISC-V ISA strings today); which driver is tried first when clang lacks the target's backend; whether a hosted RISC-V build states `-march` and `-mabi` on every driver; the float ABI of a freestanding RISC-V processor with D or V (zig's lp64d is followed, and the companion object says lp64). | State the ISA and the ABI for every driver so that no build rests on a toolchain's default, lp64d where the processor has D, with the companion object following. Processor names are R5. |
| Q34 | The build cache and the compiler behind it, from #1100: `OAK_CC_ENV`, a new variable that names more variables for the key when `OAK_CC` is a wrapper; a compiler replaced behind macOS's `/usr/bin/cc` launcher is still served from the cache, because a cache hit starts no compiler; `PATH` and the locale are not in the key. | Keep `OAK_CC_ENV`. Resolve the launcher's target without starting it and key on that file. Leave `PATH` and the locale out: they would defeat the cache. |
| Q35 | A list literal without an expected type. `10-syntax.md` section 2c says it is rejected; the checker has always typed `a := [x, y]` as a read-only view of the literal's own storage, and since #1112 the C lane builds what the interpreter and `oak prove` already ran. Such a binding cannot be passed to a `[]u8` parameter: the two view types print alike and differ. | An owned `[N]T`: it is what the annotated form means, it can be passed and stored, and it needs no unnamed storage. Until then the specification says what the checker does. |
| Q36 | Conversions the specification and the checker read differently, found while the inliner was fixed (#1118). `20-types.md` section 11.1 says an unsigned value also widens into a strictly wider signed type, and the checker refuses `signed: (v: u8): i32 = v`. `byte(21) + byte(21)` is refused where `x + x` with `x: byte` is a `u8` sum. Separately, the inliner's guard stops the build with an internal error when a boundary does not hold its declared type; the alternative keeps the call. | Make the checker do what section 11.1 says, since the widening loses no value, and give `byte(21)` the type a `byte` binding has. Keep the guard as it is: a boundary that fails is a defect of the pass and should be seen. |
| Q37 | A law the prover refutes. Since `e6ab8f66` `oak prove` states the laws of scalar functions and refutes a false one with a counterexample. The build still consumes it: the program that declares `law_minus_associative` builds, also under `--profile strict`, and exits 9, and `oak vet --profile strict` lists each law as "declared, not checked" and counts no assumption. This is what is left of `types-as-proofs` F4. | A law is an assumption until it is decided. `--profile strict` and `--verified` count an undecided law as a recorded assumption and do not rewrite by it; a refuted law is an error in every profile. The default build consumes a law that is declared and not refuted, and says so. The cost is one prover run in a strict build, which the proof cache carries. |

## 7. Risks

- **Third-party material.** `asm/encodings_gen.go` and `asm/sysregs_gen.go`
  are generated from Arm's ISA and system-register XML, whose files reserve
  all rights and restrict distribution; `94-assembler.md` says nothing from
  that release is committed. The review also reports Arm-derived Sail
  material and 442 generated decoder files copied without the notice their
  BSD-3-Clause-Clear terms require. `stdlib/math.oak` carries fdlibm's
  coefficients without its notice, and the release archives ship Go, gRPC,
  QUIC and other libraries without theirs. E2 and R4 cover these. This needs
  the owner's attention before the first tag, independent of the rest.
- **Velocity against a gate.** About a hundred commits a day land on
  `specification` from several sessions, and most CI runs are cancelled
  before a verdict. Until A18 and R1 hold, a fix can regress unseen.
- **The trusted boundary at 1.0.** Type checking and borrow checking stay in
  Go and outside every proof. The lane differential, the sanitizer gate and a
  dynamic exclusivity monitor are the cover until they are Oak source.
- **A home-grown kernel.** Its soundness rests on two implementations, a
  soundness corpus, and at first the Lean proof of the LRAT checker, which
  Q1 keeps until a native proof exists.
- **Obligations on every build.** A5 and C4 put the prover on the build path,
  so G18 has to hold first.
- **Scope.** The plan lists about a hundred rows before v1.0, standing for
  449 items in the reports. Cutting scope means moving surfaces out of the promise (S3,
  L3), not weakening G10–G14.
- **One implementation.** The Go bootstrap compiler is the only compiler.
  The conformance suite (T5) is the preparation for a second.

## 8. How this note is kept

Work that lands is recorded in the table below, one line per review item, with
the pull request and how it was checked. Update the State column of §3 when a
gate's sentence stops being true. A finding is closed when its reproduction is
in a regression suite and passes on `specification`. Until the review's probe
sets are committed (A18), "re-run" means the reviewer's program was run again
by hand with a compiler built from the named commit, which shows one shape and
not the whole item. "Corpus of #854" means the regression corpus proposed in
that pull request was run against a compiler built from the named commit and
the lanes of the finding's cases passed.

The review's 191 critical and high findings were re-run on 2026-11-29 at
`2285984a`: 106 fixed, 31 fixed in part, 50 reproduce. The
[re-run note](v1-reverify-2026-11-29.md) lists what was left by what it
waited on. They were run again on 2026-11-30 at `712782a3`: 138 fixed, 24
fixed in part, 27 reproduce and 2 could not be run, and no finding that was
fixed has come back. The [second note](v1-reverify-2026-11-30.md) lists what
is left. A targeted run the same evening at `69d33c94`, after 43 commits
that had not passed this effort's gate, found nothing that had come back and
moved four rows: 142 fixed, 21 fixed in part, 27 reproduce and 1 could not
be run. The [third note](v1-reverify-2026-11-30-evening.md) says what it ran.

### Landed since the review

| Row | Review item | What changed | By | Checked |
| --- | --- | --- | --- | --- |
| A1 | CB-01, a store whose index is a global | The index is read once, before the value. An index that is a call is still evaluated twice. | #835 | re-run at `1086c07e` |
| A3 | optimizer W1, a global passed to an inlined callee that writes it | The argument is evaluated before the callee's write. | #835 | re-run at `1086c07e` |
| A4 | CB-05, inferred declarations | The C lane takes the declared type from the checker. That broke unannotated integer bindings (A19). | #835 | re-run at `1086c07e` |
| A4 | TXT-01, hex escapes in string literals | `"\x012"` and non-ASCII bytes keep their bytes. A trigraph in a literal (`"what??!"`) is still replaced by the C compiler, which leaves the object shorter than its recorded length (CB-02). | `b0137e6d` | re-run at `1086c07e` |
| A12 | CP-01, instance names | `pick[u8, u16]` and `pick_u8[u16]` no longer collide. | #835 | re-run at `1086c07e` |
| A13 | CP-04 and DG-04, duplicate top-level names | A coded error, `OAK-T1003`, without a file name. A missing or ill-shaped `main` still reaches the linker. | #835 | re-run at `1086c07e` |
| B3 | PE-01, obligations folded by name | A false theorem beside `<name>__base` and `<name>__step` is `refuted`. | #835 | re-run at `1086c07e` |
| B3 | PE-04, theorems that read package state | The verdict no longer depends on evaluation order: the row is `open`. | #835 | re-run at `1086c07e` |
| A5 | TP-01, bound arithmetic that wraps | The reviewer's program traps. | #835 | reported at `82645c09`, not re-run |
| B1 | PE-03, traps under a quantifier binder | The Oak enumerator refuses such bodies, so guarded ones (`x == 0 \|\| y / x <= y`) are `open` on that path. | #835 | reported at `82645c09`, not re-run |
| B5 | PE-07, a Lean binary that checks nothing | `--lean-binary /usr/bin/true` gives `open`. | #835 | reported at `82645c09`, not re-run |
| A2 | `c-backend` F6 and `redteam-memory-safety` MS-2, the scrutinee of a scalar or literal match | The scrutinee is evaluated once. | #845 | corpus of #854 against `297d02fd` |
| A2 | `c-backend` F12, an ADT match used as an operand or a call argument | It builds; it failed in the C compiler. | #845 | corpus of #854 against `297d02fd` |
| A12 | `compiler-pipeline` F1, instances of generic types | Two instances whose names collided are distinct. A generic function at an instance of a generic type (F3) is still rejected. | #845 | corpus of #854 against `297d02fd` |
| B1 | `prove-engine` F2 and `redteam-arith-types` F7, a shift count at or past the width | The theorem is no longer `decided`. | #845 | corpus of #854 against `297d02fd` |
| A2 | `adt-patterns-records` F1, F2 and F6, `c-backend` F12, `prove-engine` F5 and `dogfood-systems` F1: a match that runs more than one arm, a unit function whose body is a match, a payload binder named like the declaration the match initializes, string literal patterns | Exactly one arm runs, the binder is the arm's own, and string patterns compare contents; the two match theorems of `prove-engine` F5 hold in the built program. | #833 | corpus at `2d7ba437` |
| A1 | `c-backend` F1 and F2 and MS-1 (`redteam-memory-safety`): a store whose index is a call, a slice bound, and the slice under an element read, each evaluated twice | Each is evaluated once, the index before the value. | #836, #872 | corpus at `2d7ba437` |
| A4 | `c-backend` F4 and F5, `redteam-arith-types` F1 to F4: constant arithmetic folded in C's widths, `^x` on `u8` and `u16`, mixed-width comparisons and sums | Folded and promoted in Oak's widths on the C lane, the native lane and in `oak prove`. | #841, #851 | corpus at `2d7ba437` |
| A4 | CB-02 (`c-backend` F3), a trigraph in a string literal | String literals are emitted as byte arrays, so the C compiler reads no escape or trigraph in them. | #857 | corpus at `2d7ba437`; golden files |
| A5 | MS-4 and MS-5 (`redteam-memory-safety`), `type-system` F1 and `effects-discipline-memory` F1: a signed index that loses its check, facts about a global index that survive a call | A signed index needs a lower bound; a call kills the facts in every block form, a call to a user function named like a builtin included. | #838, #846 | corpus at `2d7ba437` |
| A5 | MS-3, MS-6 and MS-9 (`redteam-memory-safety`): three bounds checks removed without a proof (a copied access, a wrapping increment, a minimum with an effectful operand) | The checks stay. | #884 | corpus at `2d7ba437`; the library suite at `59991b7b` |
| A6 | TS-02 (`type-system` F2), a refined type entered without a check | A literal or an arithmetic result enters a refinement through its construction or a compile-time proof (`OAK-T0603`). | #848 | corpus at `2d7ba437`; the library suite at `59991b7b` |
| A6 | MS-10 to MS-12 (`redteam-memory-safety`), refined storage filled at the base type | `span_as` over refined fields, `view_as` to a refinement and `Atomic` of a refinement are refused (`OAK-T0604`); the zero value of a sum with a refined payload is decided. | #876 | corpus at `2d7ba437` |
| A9 | `adt-patterns-records` F3, a nested pattern that leaves variants uncovered | Rejected as not exhaustive (`OAK-T0201`). | not attributed to one change | corpus at `2d7ba437` |
| A9 | `type-system` F5, a type name that nothing declares | An error where the name is written; it reached the C compiler as an undeclared type. | #853 | corpus at `2d7ba437` |
| A10 | `effects-discipline-memory` F2 and F3, a forbidden effect reached through an inferred binding or a generic function | Rejected. A misspelled effect name and four further callee shapes are still accepted (#914, in review). | `15f8e3ea`, `19eb524e` | corpus at `2d7ba437` |
| A13 | `adt-patterns-records` F5, a sum type whose payload is a sum type | The C types are emitted in dependency order. | not attributed to one change | corpus at `2d7ba437` |
| A13, L9 | DG-04, CP-04 and ECH-2, a missing or ill-shaped `main` that reaches the linker | `OAK-C0201` to `OAK-C0203` before any backend runs. Three shapes of `main` are refused; the owner confirms or reverses that. | #869 | its tests at `59991b7b` |
| A14 | DG-02 (`diagnostics` F2), a compiler panic that prints a Go stack | One `OAK-I0001` line that names the phase, exit status 70; `OAK_BACKTRACE=1` adds the stack. | #874 | its tests at its head |
| A17 | SC-07 (`stdlib-core` F1), one-slot MPSC and MPMC rings | Refused by assertion; the law file states the bound. | #852 | its tests at its head |
| A17 | SC-08 (`stdlib-core` F2), a slice of a record from another package | The helper is named by its typedef. #883 adds the acceptance tests over 38 library packages. | #878, #883 | corpus at `2d7ba437` |
| A17 | AR-08 (`redteam-arith-types` F8), a radix literal after a float literal | It scans. `0xFF.double()` still does not parse: which reading wins is a lexical-grammar decision (L2). | #860 | corpus at `2d7ba437` |
| A17 | hosted H1 (`stdlib-hosted` F1, F6), `host_write` reports success for a failed write | It reports the failure. | #864 | its tests at `59991b7b` |
| A17 | hosted H5 (`stdlib-hosted` F5), the WASI page shim | A length or a block the shim cannot map is refused before the allocator sees it. | #880 | its tests at `59991b7b` |
| A17 | hosted H10 (`stdlib-hosted` F10), `SimWalRecovery` fails at seed 11 | The example's invariant is qualified by the fault ledger. The log is unchanged: the pull request records that as the owner's decision. | #881 | 1000 cases of both scenarios at its head |
| A18 | The review's probe sets as a regression suite | `regressions/`, with a ledger of the lanes that still fail: 22, each the subject of an open pull request or an open row. | #854 | strict run at `a2537fb9` |
| A18, G10 | `testing-infra`: tests compiled as C11, builds as C99 | One dialect list for both. | #868 | its tests at `59991b7b` |
| A19 | D1, D8 and D10 of the requests note, the interpreter's atomic cells | A cell is reduced to its carrier's width and signedness; a zero-length array of cell records and the other fields of such a record are right. | #863 | its tests and the library suite at `59991b7b` |
| A19 | D2 and SC-20 (`stdlib-core` F5), an atomic operation charged with every global | Charged with the cell it is given. A function that reaches a foreign function is still charged with every global (requests note, R11). | #859 | re-run at `59991b7b` |
| A19 | D3, an unannotated integer binding on the C lane | Builds again for `int`; the C lane keeps its earlier type for this case until Q4 is decided. The other platform type names (`b := byte(65)`) still fail (D14). | #867 | corpus at `2d7ba437` |
| A19 | D4, `oak prove` on a function that returns an instance of a generic sum | The interpreter is given the declaration through the checker's record. #875 adds tests and a paragraph of `30-adts-patterns.md`. | `d0141be6`, #875 | tests at `59991b7b` |
| A19 | D7, a signed atomic load read as unsigned on the native lane | Widened by signedness. | #870 | corpus at `2d7ba437` |
| A19, C1 | D13, six law files that lost 21 decided theorems | All 82 are decided again. #903 adds 49 false theorems that no solver mode decides. | `8d0d4466`, #903 | tests at `7cc58fb0` |
| B6 | TI-03 (`testing-infra` F3), theorems in test files that nothing proves | `oak prove <dir>` loads the package as the test runner does. `oak test` reports their count and does not discharge them. | #862 | its tests at `59991b7b` |
| B7 | CLI-02, CP-08, N-04, optimizer W7, PP-07 and PE-08, proof caches in the shared temporary directory | Verdict and solver caches live under `OAKCACHE` in private directories; `oak clean` and `oak env` know them. | #849 | its tests at `59991b7b` |
| B7 | CP-08 (`compiler-pipeline` F1, F19, F23), a build that compiles into its output path | The C compiler writes a staging file; the output appears complete or not at all. | #850 | its tests at `59991b7b` |
| B8, T | CLI-06 (`cli-dx` F6) and PP-04, children that outlive `oak` | A signal ends what the command started and removes its scratch; `oak prove --timeout` exits 124. `oak test` is not covered. | #873 | its tests at `59991b7b` |
| F | PERF-1 and CP-05 (`performance` F1), generalization that walks every scope for each binding | A type without variables returns at once. Types with variables and forward call chains are still quadratic. | #858 | its tests at its head |
| R | RH-01 (`repo-hygiene-governance` F1), release archives without third-party notices | An archive carries the notices and license texts of what it contains. Nothing about Oak's own terms is added. | #856 | the generated texts compared with their sources |
| A7 | BO-3 (`borrowing-ownership` F5), a borrow carried by a match scrutinee or by `try` | Held in the arms and in the continuation, so a conflicting access is rejected (`OAK-B0105`, `OAK-B0103`). Region elision through a function value (F3) is still open. | #879 | corpus at `7401ebad`; the library suite at `7cc58fb0` |
| A12 | CP-01 (`compiler-pipeline` F3), a generic function at an instance of a generic type | Accepted: an instance is spelled as its application (`Box[u8]`), never as its symbol read back as a name; two types that print alike are spelled apart in diagnostics. | #882 | corpus at `7401ebad`; the library suite at `7cc58fb0` |
| A13 | AR-05 (`redteam-arith-types` F5), an integer constructor applied to a float | Refused at the operand (`OAK-T1101`), naming the trunc, saturating and checked conversions. `u128_*_fN` are admitted and broken on the C lane: the owner defines or rejects them. | #899 | corpus at `7401ebad`; the library suite at `7cc58fb0` |
| A14 | SF-03 (`syntax-frontend` F4), a malformed statement that the parser drops | A statement or expression the parser cannot finish is a syntax error where it stops (`OAK-P1001`, `OAK-P1002`); `FuzzParse` holds the invariant. | #907 | corpus at `7401ebad`; 124 example and specification targets vetted before and after |
| A14, L2 | DG-01 and DG-11 (`diagnostics` F1, F12), SF-02 and ECH-8: syntax errors that lose their position and code | A syntax error keeps the parser's position and code through `oak build`, `vet`, the module loader and the REPL; the phase is `syntax`. | #871 | its tests at `d6330d6a` |
| A17 | TXT-10 (`stdlib-text` F4), `float_parse` on long digit strings | The decimal point is placed by every digit read and by the whole exponent; a six-digit exponent is read whole and `1e+-5` is refused. The IPv6 literal grammar of TXT-15 was fixed upstream; #865 adds its tests. | #865, `ec3344fe` | the library suite at `7cc58fb0` |
| A10 | DG-13 (`diagnostics` F15) and what was left of `effects-discipline-memory` F2 and F3 | A `forbids` clause or an effect row that names an effect nothing in the build declares is `OAK-E0106`, with the nearest declared name; callees reached through package-level bindings, pattern binders, functions declared in a body and copies of foreign pointers are resolved or fail closed; a specialization's diagnostic keeps its file. The pull request lists four choices for the owner to confirm. | #914 | corpus (strict) and the library suite at `caece5bb` |
| A11 | post-review: a tail call to a function with a variadic parameter | It stays a call. Lowered to a loop it kept the previous step's argument bundle (exit 87 where the interpreter gives 42) or failed in the C compiler. | #934 | probes and corpus (strict) at `6d2c86d5` |
| A19 | D5 and the residue of D4: a constructor of an instance that has no symbol (`Opt[[2]u8]` beside another type with `Some`) | Decided: the checker records the declaration of every constructor. Proof rows, counterexample records and invariant synthesis no longer follow Go map order. | #877 | its tests and the library suite at `caece5bb` |
| A19 | D14, an unannotated binding of a `byte` or `rune` value on the C lane | Builds again: the binding is declared with the alias's carrier (`u8`, `u32`). The annotated forms and `uint`, `ptr`, `uptr` wait on Q4. | #936 | corpus (strict) at `f5d97699` |
| B6 | TP-04 (`types-as-proofs` F3) and AR-09 (`redteam-arith-types` F9), `static_assert` decided by the C compiler | Oak decides each claim before any backend, in its own arithmetic and layout model (`OAK-R0302`), the same on every lane; the interpreter answers layout queries; the C compiler must agree with the layout model or the C build stops. A claim the C lane would compute otherwise is refused. | #886 | corpus (strict) and the library suite at `caece5bb` |
| A7 | `borrowing-ownership` F3, region elision applied to a function-typed parameter | A view returned through a function value cannot outlive the local it borrows. | `7f605829` | corpus (strict) at `2910a38e` |
| A7 | D18 of the requests note, a global conflated with a binding of the same spelling in a callee | A parameter, local, match binding or quantifier binder hides the global of that spelling in the callee's summary; a callee the checker resolved to a value in scope is no longer taken for the program function spelled the same (two such programs were accepted and ran wrongly). | #985, #996 | corpus (strict) and the library suite at `2910a38e` |
| A13 | `c-backend` F11: an Oak name that the generated C already uses (a C keyword, a library macro or function, a helper of the emitter), and two element types whose spellings mangle alike | Value names and symbol names each have one injective mapping, and the names an FFI declaration binds are refused where they meet a name of the generated C. A root `pub` function with a reserved name is exported as `oak_0_<name>`; the owner confirms or refuses that. | #938 | corpus (strict) and the library suite at `cdd42e69`; no golden file changed |
| A18 | The regression corpus | No known failures: 104 cases and 287 lane checks pass in strict mode with an empty ledger. | #938 (the last six lines) | strict run at `2910a38e` |
| B2 | TS-03 (`type-system` F3), a proof and a build that disagree about `int` | Every command that names no target checks under the host target's data model, and an inferred `int` binding is stored at `int`'s width in the interpreter: `oak prove` no longer decides what the built program contradicts. What `int` is stays with Q4. | `ffa06553`, #904 | corpus (strict) and the library suite at `82f29ecf` |
| B8 | CLI-06, follow-up: the build's staging directory and the solver's private directory outlived a signal | Recorded as scratch and removed on a signal and at a time limit. `oak test` handles no signals yet. | #911 | its tests twice at `db19c5f6` |
| A3 | The inliner after #909: a unit helper that ends in a statement, and a name declared with two types in sibling blocks | A helper without a tail expression is expanded only where its call is a statement (the inlined tree ran `bump` nine times for `nothing: () = bump(3)`), and a name has a type for the pass only when every declaration of it in the function agrees (a `u32` and a `u64` of one name ran at 32 bits: exit 1 for 0). | #908 | inliner tests, corpus (strict) and the library suite at `2285984a` |
| A3 | `diagnostics` 3, `oak build` type-checking the inlined tree | `vet` and `build` report the same error once. Attributed to the admission test #909 gave the inliner; not bisected. | #909 | re-run at `2285984a` |
| A5 | `redteam-memory-safety` MS-7 and MS-8: an assignment nested in a literal, an index, a slice bound or a payload that the loop-entry kill missed; facts about a `Bool` binding that outlived their branch | One walker finds every assignment and fails closed, and the facts live on the lexical fact stack. The reviewer's programs and six variants trap as specified on all four lanes. | #835, `7f605829` | re-run at `2285984a` |
| A7 | `borrowing-ownership` F2 and F6: `name#N` reborrows the provenance check could not see; `Buffer` consumption checked in one pass | The reborrow bindings are gone and a returned borrow of a local is `OAK-B0113`. A buffer moved in a loop is `OAK-B0111`, and a `disown` in each arm is accepted. | #835 | re-run at `2285984a` |
| A8 | `borrowing-ownership` F8, a `borrowed` parameter kept in a global | Refused (`OAK-B0114`). The default mode of an unmarked parameter (F7) waits on Q6. | `64cd141b` | re-run at `2285984a` |
| A9 | `type-system` F7 and `adt-patterns-records` F7, a value type that contains itself | Refused by the checker, which names the cycle (`recursive value type Chain has infinite size (Chain -> Option -> Chain)`); the form that crashed the compiler is a diagnostic. One form is reported without a position. | `0fb7e7e3` | re-run at `2285984a` |
| A9 | `adt-patterns-records` F4, type declarations that depend on their order | Declarations are ordered before they are checked, so a forward reference to a record resolves to the record. | `c9441469` | re-run at `2285984a` |
| A10 | `type-system` F10 and `effects-discipline-memory` F4, a value with an effect row replaced after the row was checked | An assignment to a binding, parameter or field whose type carries a row is checked against it (`OAK-E0105`). | `15f8e3ea`, #914 | re-run at `2285984a` |
| A10 | `effects-discipline-memory` F9, an `effects` clause on a function with an Oak body | Checked against the body (`OAK-E0107`). | `ff9a2309` | re-run at `2285984a` |
| A11 | `effects-discipline-memory` F10, F11 and F12: loops the strict profile passed without a bound, loops in expression positions, recursion through a function value, a method, a payload or a literal | The strict profile refuses each with its reason (`OAK-D0103`, `OAK-D0101`). `85-discipline.md` §3 still lists loop shapes the recognizer now refuses. | `ff9a2309` | re-run at `2285984a` |
| A11 | `effects-discipline-memory` F13 and part of `optimizer` F5, self tail recursion that overflowed the stack at `--opt 0` | Lowered to a loop at every level, and mutual recursion runs under `--native`. Mutual recursion whose functions name their parameters differently still overflows at `--opt 0`. | `0a89f9a0`, `02bfada7` | re-run at `2285984a` |
| A12 | `type-system` F6, polymorphic recursion that never finished | Instantiation has a depth limit (32) and the program is refused in 0.02 s. | `0fb7e7e3` | re-run at `2285984a` |
| A14, L2 | `syntax-frontend` F5, REPL directives accepted in a source file | A directive in a file is a syntax error (`OAK-P1003`). | #871 | re-run at `2285984a` |
| A15 | `redteam-arith-types` 10, a wrong trap at the lower bound of `i32_trunc_f32` under `--native` | The native bound is -2^31 inclusive, as on the C lane; `--verified` builds the program. | `16e86ca7` | re-run at `2285984a` |
| B1 | `prove-engine` F2, `compiler-pipeline` F2, `cli-dx` 1 and `redteam-arith-types` 7: a theorem whose body traps | The interpreter traps on a shift count at or past the operand's width (#837), so no mode prints `decided`. #1043 makes the verdict `refuted` at the trapping input with the default solver, `go`, `oak`, `sat` and `self`, as `125-verification.md` §3 says. | #837, #845, #1043 | re-run at `2285984a`; #1043 by its author's tests |
| B3 | `replace-tla-modelcheck` F2, a true invariant that is not inductive reported `refuted` | A failing step obligation leaves the candidate `open`; only a failing base or a reachable violating state refutes, in both engines. | #1019 | its author's tests |
| T4 | Parts of `modules-packages` F1, F4, F5 and F6 and of `cli-dx` 8 | A pin is enforced against the cached archive and tree and a symbolic link in a cached module is refused; downloads are transitive and dependency-first; `pack` refuses a local `replace`; `compat` and `upgrade` answer from the snapshot; exported signatures print source names. What is left is in the [re-run note](v1-reverify-2026-11-29.md). | `3caf54e0`, `64cd141b`, `a31f5cb0` | re-run at `2285984a` |
| A10 | D19 of the requests note, a regression from #914: `OAK-E0106` for the effects the language itself defines | The classes declared in every build are read from the table the semantic IR builds its effects from, so `forbids { Memory.MMIOWrite }` is accepted again, and a test walks every effect constructor. An instance in a clause (`Memory.MMIOWrite[u32]`) is one syntax error that says a clause names a class. Machine effects are still not charged to builtins in the `forbids` check (`effects-discipline-memory` F7). | #1039 | probes before and after, corpus (strict), an unchanged `oak vet` sweep of the examples and the library suite at `4d175d5c` |
| B6, A12 | The re-run's `size_of[Option[u8]]()` refused, and the corpus case of `compiler-pipeline` F3 | A layout builtin asks about any type the layout model places: an instance of a generic record or sum at any nesting, an array, view or span of these, a refinement, an alias, `Bool`, an atomic cell. One with no placement (a `string` and what holds one, `[4]int`, a zero-length array) is refused with the model's reason (`OAK-R0303`, or `OAK-R0302` in a claim) and is no longer left to the C compiler's `sizeof`. | #1046 | 54 queries agree between claims, the C lane and the interpreter; corpus (strict), an unchanged `oak vet` sweep and the library suite at `3694855f` |
| A11 | D16 and D17 of the requests note, the shapes the upstream fixes left: a tail call that passes a view of a field of a local record, or of a pattern binder over a local view (exit 22 for 42); a call that only shares the function's name | A tail call keeps its frame when the borrow checker finds an argument that borrows it, decided by the loan's owner and not by the argument's spelling, and self recursion is recognized by the checked binding, not by the name. | #1009 | its tests, corpus (strict), an unchanged `oak vet` sweep and the library suite at `3694855f` |
| A13, G11 | `c-backend` 9, a view or span over a field of a packed record | The borrow is refused where the record's layout does not align the array for its elements (`OAK-R0304`); byte arrays, arrays of packed records and aligned fields of `struct(packed, align: N)` are borrowed as before. A store that holds its destination's address inside a packed record goes through a pointer typed at alignment 1 (a misaligned store since upstream #1029). | #1047 | programs under both sanitizers at `-O0` and `-O2` (ten by its author, eight by the coordinator), corpus (strict), an unchanged `oak vet` sweep and the library suite at `2db9fddc` |
| A14, L2 | `syntax-frontend` F6, a statement at the top level of a file that was accepted and never run | A file holds its package clause, imports, declarations and `static_assert`; a statement there is a syntax error (`OAK-P1007`) that says where it belongs. A REPL session still runs its statements. The other parsers (law files, the playground, the language server) do not apply the rule yet. | #1054 | its tests, corpus (strict), an unchanged sweep and the library suite at `7ca51398` |
| T3, A14 | The diagnostics defects the re-run noticed: errors without a position, internal names and `%!s(<nil>)` in messages, a syntax error that names the wrong token by its kind, a file name that does not exist for an assertion in a generic library function, `vet` passing a nested binding that `build` refuses | Every node has the range of its token, and line 1, column 1 is a position. The symbol of a specialization prints as the application the source writes. A syntax message names the token it stands on by its text. A token's origin has one reader, so `#line` and assertion messages name the real file. A name bound under a nested variant pattern is `OAK-C0301` from `vet` and `build` alike; `oak prove` still evaluates it (Q21). Two tests hold every case of the diagnostics corpus to a position and to no internal text. | #1057 | its tests, corpus (strict), an unchanged sweep and the library suite at `00226303` |
| A13 | `adt-patterns-records` F9, `==` on a record with an array field and on other operands the C compiler refused | A record or sum compares field by field through one equality function per type, emitted at file scope; an owned array of integers or `Bool` compares element by element; the interpreter compares strings. Operands with no equality are `OAK-T0601`: an instance of a generic sum or record (Q20), a view or span, an array of anything else, `()`, a vector. Function values and register handles compare as before, and `30-adts-patterns.md` section 14.1 says that is not settled (Q19). | #1051 | 1,383 cases agree between the interpreter, the C lane and `--native` (its author); NaN fields, signed zeros and inactive payloads on three lanes (the coordinator); corpus (strict), an unchanged sweep and the library suite at `00226303` |
| B8, T1 | CLI-06, what was left: `oak test` handled no signals | A signal ends the test program, its workers and the compiler it started, and removes the scratch; replay files and campaign state stay. On Darwin a process group is killed until it is empty, because a kill can miss a fork in flight. | #1058 | `internal/childproc` three times, the whole `testrunner` package and the root signal tests at `00226303` |
| B8 | The re-run's counterexamples printed as unsigned bit patterns | Signed parameters print as values, floats in exact hexadecimal with NaN payloads and infinities, and a trapping body is reported at its input. | #1056 | its author's tests |
| B1 | A constant read past a fixed array in a theorem, left `open` | Both lowerings record it as a trap obligation, so the theorem is `refuted` in every mode. | #1059 | its author's tests |
| A13 | `type-system` F5, type-argument counts that nothing checked (`x: Option[u32, u32]`, `x: Option`, `Point[u8]`) | Every type application is held to its declaration's parameters where it is written (`OAK-T1004`): too many arguments, too few, none for a generic type, any for a type that takes none, a type where a constant is declared or the reverse. Two forms that built and that no chapter described are errors now: a parameter without a kind given a constant (`Table[T, N]` used as `Table[u16, 4]`; write `N: u32`, as functions required), and `u8[4]` for `[4]u8`. Const parameters on sum types, `x := Option.None` and `View[u8, u32]` still reach the C compiler. | #1062 | its tests, corpus (strict), an unchanged `oak vet` sweep and the library suite at `5417fed7` |
| A12, A13 | `adt-patterns-records` F5, a generic sum whose payload applies another generic to its own parameter (`oak_T Put;` in the emitted C) | A generic sum is a template: the payloads of an instance are the declaration's under the instance's arguments, at any depth. A generic record that names itself is an error where the compiler overflowed its stack. | #1063 | the same run |
| A13 | `c-backend` 14 and the rest of 11: every function external, two Oak objects that did not link, one header guard for every header, functions named `assert` or `is_valid_utf8` that could be declared and not called | What a program does not export is internal to the emitted C (`OAK_PRIVATE`; `-DOAK_ALL_SYMBOLS` keeps every symbol for a host or a test that needs them), a header's guard carries a digest of what it declares, and a function a package declares under a builtin's name is the function a call of that name means there (Q23). A function named like a primitive type is `OAK-T1003`. | #1064 | the whole `codegen` package, the linkage, header, export and FFI tests, corpus (strict), unchanged build and vet sweeps, the library suite at `90a2a4be`, and the whole `compiler` package at `1af75498` |
| A19 | Three test failures this effort caused and found: #938 escaped a function named `index` to `oak_0_index` after #909 had freed `oak_index` for it; #1064 broke a test that calls private functions of the emitted C by symbol; a test of #1067 held the opposite of #1064's rule for a function named like an atomic builtin | The stale table entry is gone and `pub index` is `oak_index` again; the two tests state what landed. The whole `compiler` package now runs on the tip after each batch of merges, which is how the first and the third were found. | #1078, #1071, #1079 | the whole `compiler` package at `1af75498` and `2f3e29f0` |
| T2 | `cli-dx` 4 and 8, what the direct pushes `ccef6c3a` and `bd1ccdcf` left | `oak build` over a pattern checks a package without `main`, builds the rest and goes on after a failure, under `--link oak` and `--verified` too; `oak run ./...` and `oak install ./...` are usage errors; `oak doc bytes.equal` works. `oak build ./...` still writes every program into the working directory. | #1066 | its tests at `18058309` |
| A10, G11 | `effects-discipline-memory` F7 and F8: machine effects that `forbids` could not see, and a register made from an arbitrary address in safe code | A machine member or builtin is charged with the effect the semantic IR gives it, so `forbids { Memory.MMIOWrite }` rejects a function that reaches `arm64.mmio_write_*`. An `arm64.mmio_unsafe_*` constructor is refused outside `unsafe` (`OAK-B0124`) and recorded inside (`OAK-B0123`): the strict audit of the reviewer's program is no longer "no recorded assumptions". System register writes, `eret` and TLB invalidation are as they were (Q24). | #1067 | its tests, corpus (strict), unchanged sweeps and the library suite at `b9107d24` |
| T3 | The spelling of an instance in the layout, packed-borrow and equality diagnostics (`size_of[Opt_u8]()`, `the packed record Wire_u32`) | An instance is the application the source writes, and a refusal in a template names its instantiation (`size_of[string]() in size[string]`). `OAK-T1101` still prints the symbol. | #1069 | its tests and corpus (strict) at `80b0441f` |
| A13, G12 | `type-system` F8 and F9 and `adt-patterns-records` F8: types the C lane cannot represent | `any`, `never` outside a result, a meet in an annotation and an interface are not value types for any command (`OAK-T0901`). A struct at a declared shape, an anonymous record value, an extensible-record binding, a composed record as a value, a zero-sized value and `==` between two declared records are refused by `oak vet` and every command that generates code (a `values` phase), and are still decided by `oak prove` and evaluated by the REPL (Q22). `oak build --link oak` built the struct-at-a-shape programs before and refuses them now. | #1053 | the whole `compiler` package at `2f3e29f0` with no new failure, corpus (strict), unchanged sweeps |
| B4, B6 | `types-as-proofs` F5, in part | Both lowerings take the saturating and trapping arithmetic forms and the saturating conversions between integers, and the Go lowering takes `==` and `!=` between records, arrays and sum types; ten more of the probe theorems are decided or, where the claim is false, refuted. Open: a `u128` local, a checked form, a refinement-typed field in a record parameter, an index into a global table in a callee, a quantifier body that may trap. | #1072, #1083 | their author's tests |
| B1 | Outside the review: a refinement whose predicate reads a NaN emptied a theorem's domain, so `theorem (p: Neg) { false }` was `decided` | The prover tracks which NaN a claim reads and declines such a domain. | #1065, #1068, #1070 | their author's tests |
| A11 | `optimizer` F5, the part that was left: mutual tail recursion whose functions name their parameters differently overflowed the stack at `--opt 0` | Functions share a trampoline by position and type, whatever each calls its parameters; three functions in a cycle, exchanged names and instances of generic functions are lowered. A cycle the backend does not lower (different parameter counts or types, a method, a variadic parameter, a tail call that borrows its frame) is recorded as `OAK-D0102`, and `oak build`, `run` and `install` print the record (Q25). The interpreter takes no frame for a tail call, so a long chain no longer ends the process. | #1074 | the whole `compiler` package at `aa4a892e` with #1082 (no new failure), corpus (strict), unchanged sweeps |
| A13, T8 | `c-backend` 13: an extern declared under the C symbol itself beside libc's headers, and a variadic C function bound with a fixed arity and called with the wrong convention | An extern is declared as `oak_extern_<binding>`, bound to the C symbol by an assembler label, so no header can conflict with it. A function the C standard or POSIX declares with `...` is declared so when bound with exactly its fixed parameters, and refused otherwise (`OAK-F0117`): `open(path, flags, 0644)` no longer creates a file with a mode taken from the stack. GCC and Clang only; a variadic function outside the table (`shm_open` on Darwin) is still mis-called (Q26). | #1082 | the same run; 40 sanitizer runs by its author |
| A13, G12 | `compiler-pipeline` F5 and `diagnostics` 4, what was left: a record the C lane cannot lay out reached the C compiler, and a valid program made it print warnings | A record with a field that has no placement (`int`, `ptr`, a `c.*` type, a `string`, a zero-length array) is refused before any backend (`OAK-R0305`, by `vet` and every command that generates code; `oak prove` and the REPL still run it). The emitted C for a valid program compiles without a warning: a value statement is a discarded value and a self-comparison is its answer. The corpus fails a case whose build makes the C compiler print. Whether Oak itself should report an unused result is L6: 49 statements in the tree would be reported, none without an effect. | #1084 | the whole `compiler` package at `2689ab2f` (stacked; no new failure of its own), corpus (strict), unchanged sweeps |
| T3 | `diagnostics` 6, codes with two meanings, and no rule for taking a code | One meaning for each code: the second meanings of `OAK-F0110`, `OAK-M0301` and `OAK-T0601` are `OAK-F0116`, `OAK-M0305` and `OAK-T0605`; a function without a definition is `OAK-C0401` and the other reports of the assembler and native lanes are `OAK-C0000` (both printed `OAK-0000`); the scalable-vector locality error is `OAK-S0401`; the language server's `OAK-LSP` is `OAK-C0000`. `15-diagnostics.md` section 2.1 is the registry (150 rows) and section 2.2 the rule for taking a code, and a test parses every package against the table. | #1077 | the whole `compiler` package at `dab018a7` with #1076 (no new failure), `go vet ./...`, corpus (strict) |
| T1 | `cli-dx` 7 and `compiler-pipeline` F6, what was left of the REPL | A generic function is callable; a line that does not parse is one error and the next line is read; a non-ASCII string keeps its bytes; a long line is read once; errors go to standard error and a piped session that had one exits 1 (Q27); an interrupt stops an evaluation; nested calls are bounded in a session and nowhere else. | #1076 | the same run; the session driven through a pipe by the coordinator |
| B1 | Outside the review: with `--lean --check`, Lean proved a theorem whose truth depends on which NaN an operation produces (a claim that the sign bit of `0.0 / 0.0` is clear), from its own floats | A row that Lean upgraded goes back to its previous row, with the reason, when the code the theorem reaches both makes a NaN and reads which NaN an operand is. The projection still gives an operation Lean's NaN; the guard only declines to use such a proof. | #1085 | its author's tests |
| B4, B6 | `types-as-proofs` F5, one more part: a parameter with a refinement-typed field was refused by the bit-level lowering | A refinement resolves to its base scalar, and the predicate of every refined leaf of a theorem's parameter (a record field, an array element, a sum's payload under its tag) is a hypothesis; a predicate the lowering cannot state refuses the theorem. `fifo_two` of `ring_ref` is decided, and three invariants of the Quint golden protocols are decided by induction where they held only on the explored states. | #1086 | its author's tests |
| T4 | `modules-packages` F1 (what was left), F2 and F3: a public struct with a common field type could not be snapshotted or packed, and a refinement's predicate and a theorem's statement were absent from the snapshot | `oak mod api` and `oak mod pack` take a public struct with a `string`, float, view, raw pointer, `c.*`, sum, generic-instance or function field, and a package with a private struct. The snapshot holds refinement predicates and theorem statements, and `oak mod bump` calls a widened predicate or a changed statement a major change. Not re-run: effects and laws in the snapshot. Left: the silent cases of F5, and F7 and F8 (the exact-bump rule and selection across majors). | `df7ab43f` | re-run at `5826d2d2` |
| A11 | `effects-discipline-memory` F10, the text: `85-discipline.md` section 3 still admitted `while i <= bound` and any constant step, which the recognizer refuses since `ff9a2309` when the counter can wrap | The section states the bounded shape as enforced, with the condition under which a counter cannot wrap. The header of `stdlib/normalize.oak` says that a failing call writes nothing, as the function does since `8dbdd166`. | #1089 | twelve loops through `oak vet` at `5826d2d2` |
| A4, A13, G12 | `c-backend` 12, what was left: `s := "hello"` was declared `i32` in the emitted C | An unannotated binding is declared with the type the checker gave it: a string, an instance of a generic sum, a narrowed variant as its sum type, a library type, a function type, and arrays, views and spans of these. A binding of `()` has no storage: `vet` and every command that generates code refuse it (`OAK-C0302`), `oak prove` and the REPL still run it, and a `()` variable named `main` keeps the entry point's message (`OAK-C0201`). Left: a binding of `int` (Q4); a `()` parameter or field; an unannotated binding of an array literal, which fails in the C compiler as it did before. | #1081 | the whole `compiler` package at `708f49b8` (2,102 pass, the eleven old failures and no other), `vet` and build sweeps unchanged; every lane probed by the coordinator |
| R2, R5 | `targets-rv64-cross` F2 and F3: `linux/riscv64` did not compile a program with a dispatched function, and the clang and GNU drivers built another instruction set and float ABI than zig | The dispatch probe declares `syscall` under Oak's own identifier, bound by an assembler label as #1082 binds externs. One function spells a processor for each driver; a processor a driver cannot be told is a build error that names a driver that can. Compiled and linked for `linux/riscv64`, `arm64` and `amd64`; nothing was run, for want of an emulator. | #1095 | the whole `compiler` package at `d0646040` (2,106 pass, the nine old failures and no other); the ELF flags of thirteen cross builds compared by the coordinator |
| B7 | Found by the re-run: the build cache's key did not see the C compiler's environment, so a build under `MACOSX_DEPLOYMENT_TARGET=15.0` was served the binary made under 13.0 | The keys of `oak build`, `run`, `install` and of `oak test`'s harness hold a fixed list of variables for each kind of driver, by name and value, with unset told apart from empty. What the cache's owner can rewrite is untouched. | #1100 | the whole `compiler` and `testrunner` packages on a stack at `32136896`; the deployment-target case re-run by the coordinator |
| A13, G12 | `compiler-pipeline` F5, the rest: an array too large for C in a local, a payload or a global reached the C compiler; found with it, the layout model's size wrapped, so `size_of[[4611686018427387904]u32]()` was 0 and a sum over 4 GiB was laid out with a wrapped size on 32-bit targets | One limit for every type the compiled lanes lay out, the target's (`OAK-R0306`), counted without wrapping; the builtin is `OAK-R0303` where the model cannot count. A 4 GiB global still builds on a 64-bit target (Q29). Two programs whose oversized type was never laid out built before and are refused. | #1104 | the whole `compiler` package at `60cb37df` on a stack; the boundary probed by the coordinator |
| A9, G12 | `type-system` F5, what #1062 left: `x := Option.None` reached C as `oak_Option`; `Slot[8]` on a sum type with a const parameter was read as an array; `View[u8, u32]` became an undeclared type | `OAK-T1005`, `OAK-T1006` and `OAK-T1004`. The first is a restriction of the compiled lanes; `oak prove` and the REPL still run it (Q32). | #1107 | the whole `compiler` package at `3548bf27` (2,125 pass, the nine); every lane probed by the coordinator; a differential over 17,768 programs by its author |
| A9, A18 | `syntax-frontend` F6, what #1054 left: a single file skipped the import rules of a directory, and three golden cases held top-level statements | A file is held to the rules however it is given (`OAK-M0107`, `OAK-M0111`, each at the import with file, line and column); a REPL session may still import before it uses. The golden C has its loop, function and unsafe block. Two kinds of program that built before are refused (Q28). | #1101 | the whole `compiler` package at `c92bf1c3` (2,131 pass, the nine); the whole `testrunner` package; a census of 8,111 test programs by its author |
| T3 | `diagnostics`, what #1057 left: an instance printed as its symbol, a diagnostic in the spliced library with no file, follow-up lines that named something that was not wrong | An instance is printed as written (`drop[u8]`); a library diagnostic names its file and that file's line; a refused expression is one error. In the probe programs: 2,377 symbols and 150,411 unplaced lines to none, 677 follow-up lines gone. Which diagnostics are shown is unchanged (Q30). Not started: errors in generated code and errors built with no position. | #1108 | the whole `compiler` package at `3548bf27` with #1107 (2,130 pass, the nine) |
| A13, G12 | `adt-patterns-records` F5, what #1063 and #1084 left: a view, a `Buffer` or a function type was emitted before the record or sum it names; a function-typed payload was `void`; a record's reference to itself behind a view was not resolved | Forward declarations and an order of definitions (`90-backend.md` section 6c); a function-typed payload is a function pointer; the checker resolves the name. The borrow checker now sees a view stored through a record declared above the type that holds it, which it missed in that order (`OAK-B0109`). | #1106 | the whole `compiler` package at `fe48464d` with #1108 (2,136 pass, the nine); 92 programs built and run by its tests |
| A4, A13, G12 | Beside `c-backend` 12: a list literal without an expected type was emitted as an owned array's braces where its type is a view, a C error, and with a constant zero first an empty view | The literal has storage on the C lane and the view points at it. Of 473 cells its author built and ran, 250 were C errors and 23 wrong results on the tip, 8 and none after. | #1112 | the whole `compiler` package at `9ce65906` with #1108 (2,141 pass, the nine) |
| A9, G10 | Outside the review (D20 of the requests note): the specialization of a generic function copied its template field by field and lost what it did not name | The copy is whole: fourteen differences from the same function written at the type are gone, two of them wrong values without a diagnostic. A test over 34 node kinds fails when a field is added and the copy is not told. A diagnostic about a template's text is printed once. | #1102 | the whole `compiler` package at `6020697e` on a stack (2,157 pass, the nine); the six cases run on the tip and the branch by the coordinator |
| B4, B6 | `types-as-proofs` F5, three more parts | A quantifier body's traps are discharged under its guards, so `first_is_min` is decided (#1094); counterexamples no longer name binders (#1105); a data-dependent loop is unrolled to 4, 16 and 64 iterations and the decider proves it has exited, so a scan, a binary search over two elements and nested loops are decided (#1110). `bsearch_thm` over four elements is `open` on the diagram budget. | #1094, #1105, #1110 | their author's tests, with the whole `compiler` package for #1110 |
| A4, G10 | A regression from #1084, found by the second re-run: a comparison between a binding inferred from an integer literal and a narrower operand was made at the narrower type on the C lane, so `x := 128` above an `i8` of 1 was false | The conversion of a comparison operand is written only where it keeps every value; any other operand is left to C's conversions, as before #1084. | #1116 | the whole `compiler` package at `712782a3` (2,159 pass, the nine old failures and no other); a result differential over 1,193 programs, in which two differ and both are the defect |
| A13, S2 | `stdlib-core` F4, and parts of `type-system` F4, `targets-rv64-cross` F1 and `language-design-freeze` F3 and F5: annotated machine-sized names failed in the C compiler, and a span could not be lent as a view | Annotated `int`, `uint`, `uptr`, `byte` and `rune` build, and `view(s)` lends a named span as a view. The conversions `int(5)` and `uint(5)` still fail in the C compiler, and an unannotated literal is still an `int` that is not an `i32` (Q4). | `f0d3dbc5` | re-run at `712782a3` |
| S8 | `lib-networking` 2, and 3 in part: a handler that logs, allocates or reads a file could not be served, and the networking externs declared fewer effects than they perform | Handler rows are widened and the report's externs declare what they do. The test doubles' externs still under-declare. | `6ba124e4` | re-run at `712782a3` |
| S2 | `stdlib-core` F7, in part: no comparator form | Searching takes a caller's comparator. Sorting has no comparator or key. | `dd41df20`, `876047da` | re-run at `712782a3` |
| T1 | `testing-infra` F2: `oak test` could not build for the WASI target | The harness builds for `wasip1/wasm32`. No test was run there: the machine has no WASI runtime. | `bd1ccdcf` | re-run at `712782a3` |
| A3, G10 | Outside the review (D22 of the requests note): the source inliner put a helper's tail where its call stood and held it to nothing, so `n := wide(b)` took the type of the argument and `n + n` wrapped at eight bits. Wrong on the C lane at every level and with `--native`; `--verified` built it as proven; `oak prove` decided the theorem | A call replaced by its body keeps both typed boundaries: the tail stands only where the place declares the result type, an inferred binding takes that annotation, and elsewhere there is a typed temporary. Every boundary is recorded and held to the checker's types after expansion. A literal at a `byte`, `int` or `uint` parameter no longer becomes a conversion the checker or the C compiler refuses. | #1118 | the whole `compiler` package at `4d80886c` (2,164 pass, the nine old failures and no other); a result differential over 1,193 programs, in which three differ and each was a C compiler error; 52 cells on six lanes by its author |
| B4, B6 | `types-as-proofs` F5, more parts, and the wire theorems of `dogfood-systems` | The decider is handed every generic instantiation the checker recorded, and the Go lowering takes the checked forms and the checked integer conversions as `Result[T, Overflow]`: the ring's `pop_preserves` and `push_pop_empty`, `t_checked`, the DNS header round trip and `endian_le32_round_trip` are decided. Open: a `u128` local, and a binary search over four elements, which needs more nodes than the budget. | #1121 | its author's tests |
| B1, B5 | `prove-engine` F3 (critical): `proved` awarded to theorems whose bodies trap | A proof that depends on an axiom is `open`, and so is a theorem whose source totality is not established; a total control is `proved`. Recorded late: the two earlier re-runs did not run the row for want of Lean, and the compiler of `712782a3` gives the same rows. | #835 | re-run at `69d33c94` with a Lean 4.33.1 binary passed by path; the repository's Lean library was not built |
| T4 | `types-as-proofs` F6: no specification fact reached the API snapshot | The snapshot holds the measured range and each law beside the predicate, the refined result, the theorem and the `forbids` clause. A version that only widens the range and drops the laws is a major change. | `e548d423` | re-run at `69d33c94` |
| T9 | `diagnostics` 5: the language server hid classes of errors | `OAK-M0105` is published in a package of several files, and a borrow diagnostic carries its related location, note and help. | `e548d423` | re-run at `69d33c94` |
| F2 | `compiler-pipeline` F7: a cached build repeated the front end | A cached build of the 5,000-function program spends 0.12 billion instructions where it spent 14.6 billion. Every edit tried was noticed: 17 edit-then-build steps with size and modification time kept, and 18 pairs of a program and its defective successor on four lanes. The fast path is not taken for `--verified`, `--native` or `--verify-fresh`. | `81674d9c`, `0ce65789` | re-run at `69d33c94` |
| B6 | `types-as-proofs` F4, one more part: `oak prove` never stated a law on a function over a scalar type | It states them and refutes a false one with a counterexample. A refuted law is still consumed by the build (Q37). | `e6ab8f66`; #1133 for the documentation | re-run at `69d33c94` |
| B4, B6 | `types-as-proofs` F5, more parts | Eight of the report's ten constructs are decided: an index into a constant table in a callee is decided, and refuted at the trapping input. Still `open`: a binary search over four elements and a `u128` local. | #1129, with #1149 for its cost | re-run at `69d33c94` |
| T4 | `modules-packages` F5, one more part | An unpinned download fails closed. `oak mod edit --require` to a new version still drops the pin silently. | `e6ab8f66` | re-run at `69d33c94` |
| B3 | `replace-tla-modelcheck` F6, more parts: `--solver self` disagreed with the Go ladder and misprinted arrays | Arrays print as the Go ladder prints them, and a full table of reachable states is held. Payload steps remain. | #1131, #1132 | re-run at `69d33c94` |
| S8 | `lib-networking` 3, one more part: the test doubles' externs declared fewer effects than they perform | `forbids { Memory.Allocate, Host.Read, Host.Write }` over `grpctest.enqueue` is refused. The other externs of `stdlib/net` were not audited again. | `e6ab8f66` | the one probe, at `69d33c94` |
