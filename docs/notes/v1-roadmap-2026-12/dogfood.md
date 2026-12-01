# Dogfood: what remains

Stream: what three review reports found by using the language for real work
(`dogfood-hosted-apps`, DH-; `dogfood-systems`, DS-; `examples-corpus-health`,
ECH-), the health of `examples/` and `spec/oak/`, and the open rows of the
requests note (`docs/notes/library-language-requests-2026-11.md`, R1 to R11 and
D1 to D26). The road map has no workstream of this name: its 65 items are
spread over rows of A, B, C, F, L, S, T and R, and each row below names the
road map row it belongs to. Tip: `specification` @ `98c4b0fb3`, compiler
`scratchpad/bin/oak-perf2`, darwin/arm64. Every "ran" below is one command
with that compiler on a copy of the reviewer's program under
`scratchpad/roadmap/dogfood-work/`, the default C build unless a lane is
named, a private `OAKCACHE`.

## 1. Finish line

The stream has no gate of its own. It is the user's view of gates G6, G7, G8,
G10, G12, G13 and G19 and of the release-candidate row of the road map's
section 5. What must hold at v1.0, made checkable:

1. **The review's nine programs build and pass without their workarounds**
   (G12, G10). The four hosted programs (`wc`, `jsonq`, `todo`, `calc`) and
   the five systems programs (DNS codec, ring/pool/list, C interop in both
   directions, the freestanding images, the verified builds) are committed
   as a suite; each builds on C at `--opt 0` to `3`, `--native` and
   `wasip1`, passes `oak test`, and the workarounds the reports list are
   gone from them: `break` for `return` in a loop, a renamed payload binder,
   a match bound to a local before it is an operand, `readdir` before open,
   layout claims moved into a function body.
2. **No accepted program fails in the C compiler or the linker** (G12, the
   road map's words), on the reports' probe sets: `dogfood-hosted-apps/probes`,
   `dogfood-systems/bugs`, and Tables 4 and 5 of `examples-corpus-health`
   (13 matrix rows and 8 standard-library consumers at the review).
3. **A theorem's verdict is about the program that runs** (G10, G13):
   a theorem that the default executable violates cannot be `decided`
   (DS-02); a trap refutes on every rung;
   verdicts do not depend on declaration order (ECH-5); refuted and open
   have distinct exit statuses; a refuted theorem fails the gate the owner
   names (Q37 and DH-22).
4. **Examples are a tested contract** (T6, ECH-9): a test walks `examples/`
   and `spec/oak/` recursively; every entry passes `oak vet`; every entry
   with `main` builds, runs and agrees on C at three levels, `--native`,
   `wasip1` and the interpreter; the exceptions are a list with reasons. One
   example prints, one reads arguments and a file.
5. **Documentation compiles** (T6): every `oak` block of the README, the
   tour, `stdlib/README.md`, the book and the specification chapters a user
   copies from (`92-ffi.md`) is built by a test or marked as a fragment.
6. **A hosted program can be written from the documents** (G6, G7): a
   read-only open, paths of ordinary length, a missing file reported and
   not created, on darwin, linux/arm64 and wasip1; `oak doc` shows the
   standard library; a "command-line program" chapter exists.
7. **The surfaces these reports found undecided are decided** (G19): the
   machine-sized integer names (Q4), `Bool` storage, where `Option` and
   `Result` come from and the flat `import(std)` (S1), one file and its
   directory as one program (T2), the `c.*` conversion table and the
   generated header (T8), the grammar corners (L2), what an extern may
   touch (A10, R11).
8. **The release candidate** (section 5, v1.0-rc): "used by Oak OS and the
   database for one cycle without a change to a frozen surface". Checkable
   form: two named consumer trees outside `examples/` build from a tagged
   release candidate with no local patch to the compiler or the library,
   and their list of language requests for the cycle has no row that
   changes a frozen surface.

Explicitly after 1.0 (the reports' own priorities and the requests note):
field parameters on generics (R1), a prefetch hint (R6), const-length spans
(R9), portable MMIO and device access in Oak-linked images (DS-17, DS-18,
unless Q9 moves), the Cortex-M interrupt and trap surface (DS-22), bounded
recursion, bit fields, a growable collection beyond one `vec`, the direct
Wasm emitter's reach (ECH-13, with Q10).

## 2. Where it stands at `98c4b0fb3`

Eight of the nine programs the two dogfood reports wrote build and pass their
tests at the tip unchanged (`wc` 3 tests, `todo` 5, `calc/mathlib` 5 and its
`app`; the DNS codec 8, `ring` 5, `pool` 4, `ilist` 3; Oak calling C and C
calling Oak both run; the Cortex-M3 object, the Oak-linked image and the
verified pure core build, the last with 12 bodies proven and exit 42; one
probe of the freestanding set, the MMIO UART, now needs the `unsafe` block
that #1067 requires). The ninth, `jsonq`, built at the review and does not
build now: `oak vet` passes and the C compiler stops on
`doc: Buffer[u8] = c.own[u8](p, doc_capacity())`. The review knew the
defect in a narrower form, as a medium finding (a call as the pointer
argument: `effects-discipline-memory` F20, `concurrency-systems-surfaces`
F13); since 2026-11-29 a call as the size fails too, and no re-run or ledger
line follows either form (row N1 below). It is the stream's main finding
about method: these programs are in no suite. Of the workarounds the reports
list, five are no longer needed (`return` in a loop in a module package, a payload
binder named like its destination, a match as an operand, layout claims at
the top level of a proved package, `readdir` before an open) and the rest
still are (a renamed function for `import(std)`, `Option` needing an import,
a match where `==` on `Option` is wanted, a constructor function for a
generic record literal, static buffers kept off host calls, fixed arrays for
want of a growable collection, an explicit stack for recursion). The
reviewers' theorems moved the same way: the DNS codec 14 decided of 15 with
the planted one refuted (13 and 1 open at the review), `mathlib` 8 decided
and 1 open of 10 (6 and 3), the generic-record probe 3 of 3 (0 of 3), the
trap probe refutes both traps (one was `open`), and all 53 rows of
`examples/testing` are decided (11 invariants were `open`). What did not
move: nothing with an input of unknown length or a 32-bit multiply-and-divide
bound decides, the full codec is still refused by `--verified` (3 bodies,
down from 5), verdict lines still differ from run to run, and `oak prove`
still exits 1 for refuted and for open alike. None of the surfaces these
reports said must be decided before a freeze has been decided.

**Counts.** 65 work items of the three reports: 17 done, 23 partly, 23 open,
2 decision, 0 obsolete, 0 not determined. The requests note's 37 rows (R1 to
R11, D1 to D26): 22 done, 3 partly, 8 open (4 of them in the merge gate
tonight, 3 deferred until after 1.0), 3 decision, 1 obsolete. Added by this
inventory: 3 rows (N1 to N3) and the release-candidate row. The verifiers'
tables hold no row for these three reports (their findings were counted
under the owning reports), so every state here is from the landed log, the
tree, or a run made for this file.

**Gates, as these reports see them.**

- G10 (one semantics): the one cross-lane miscompile the reports found
  (DS-01) is fixed and in the corpus; nothing runs the nine programs or a
  lane differential on every commit, and the default `oak prove` still runs
  no compiled witness (DS-02).
- G12 (fail-closed front end): does not hold on the dogfood probe sets. Five
  shapes pass `oak vet` and stop in the C compiler or the linker at the tip:
  `c.own[T](p, f())` and `c.borrow[T](p, f())` (N1, a medium finding of the
  review that has widened), a function declared inside a body (N2, known to
  the fix ledger), `int(5)` and `uint(5)` (Q4),
  `Atomic[byte]` (D9), and a consumer of `timehost` or `objc` at link time.
  Five more rows pass `vet` and are refused by `build` with an Oak diagnostic
  (ECH-11).
- G13 (true verdicts): a trap refutes on both rungs the reports tried and no
  verdict depends on declaration order; refuted and open share exit status
  1, and a refuted theorem fails neither `oak build` nor `oak test` (DH-22).
- G6 (hosted runtime): a read-only open and paths up to 4096 bytes exist on
  the native port (run on darwin here); there is no general file package, no
  whole-file helper, and an Oak-linked program still cannot print.
- G7 (standard library): `Option` and `Result` still need an import, the
  flat `import(std)` still does not compose with a package import, and 55
  files under `examples/` begin with it. A comparator sort, `bufio`,
  `strconv` and `stream` landed.
- G8 (diagnostics and tooling): syntax errors carry file, line, column and a
  code on both routes and `oak doc` shows the library with its comments;
  six user-facing messages still have no code, and `oak vet` of a
  three-line `import(std)` program prints 1,010 lines about the library
  (Q30).
- G19 (decided surface): open for every surface these reports raised: the
  machine-sized names (Q4), `Bool` storage, the prelude, the grammar corners,
  the `c.*` table, the generated header, what an extern may touch.
- Release candidate: neither consumer is in the repository and no job builds
  one against a candidate. Their last request notes are from 2026-09.

### 2.1 Examples and specifications at the tip

One `oak vet` and one `oak build` (C lane) per target, the fix effort's
target lists (every non-test `.oak` file and every directory that holds a
`.oak` file), compiler `oak-perf2`. The fix effort's sweeps of the evening
(`sweep-base58`: 148 targets, 112 accepted; `bsweep-base58`: 112 targets, 33
built) give the same outcome target for target; the tip has one target more,
`spec/oak/constants.oak`, which is accepted.

| | Targets | Pass | What the others are |
| --- | --- | --- | --- |
| `oak vet`, `examples/` files | 58 | 51 | 7 stale files |
| `oak vet`, `examples/` directories | 54 | 26 | 21 test-only packages, 4 stale, 3 not one package |
| `oak vet`, `spec/oak/` files | 29 | 29 | |
| `oak vet`, `spec/oak/` directories | 8 | 7 | the root: 22 separate law files |
| **`oak vet`, all** | **149** | **113** | |
| `oak build`, `examples/` files | 58 | 25 | 24 libraries, 2 need an archive, 7 stale |
| `oak build`, `examples/` directories | 54 | 8 | 16 libraries, 21 test-only, 2 need an archive, 4 stale, 3 not one package |
| **`oak build`, all** | **112** | **33** | |

The 33 that build are 25 distinct programs (8 directories repeat 8 files).
All 25 run and exit with their stated status (42 or 0); the review counted
20. Three of them read standard input and write standard output
(`io/streamcopy`, `io/framecrc`, `text/readlines`), which no example did at
the review.

What the 79 targets that do not build as executables are, and whose they
are:

| Kind | Targets | Outcome | Whose |
| --- | --- | --- | --- |
| Library or package without `main` (`atomic_counter.oak`, `checkpoint`, `crdt`, `hypervisor` (four fragments), `modules/counter`, `modules/geometry`, `networking/echo`, `svc_echo`, `svc_health`, `testing` and six of its packages, `timesim`) | 40 (24 files, 16 directories) | `OAK-C0201`, by design since #869; all 40 pass `oak vet` | Nobody's defect. The sweep asks for an executable. ECH-9's test should build these as objects. |
| Test-only package (`canon`, `intrusive`, `io/framecrc/tests`, `io/streamcopy/tests`, `kernels`, `networking`, `protobuf`, `slices`, `sort`, `strided`, `sync`, `testing/consistency`, `fuzz`, `iotest`, `probabilistic_filters`, `text`, `text/mail`, `text/regex`, `time`, `uuidsecure`, `varint`) | 21 directories | `OAK-M0102 … contains no .oak files` from `vet` and `build`; `oak test --list` finds their tests (441 in the tree, not run here) | Tools: ECH-16 (`oak vet` does not look at `*_test.oak`). |
| Needs an archive (`networking/client`, `networking/server`) | 4 (2 files, 2 directories) | `oak build: missing Oak networking archive … (build it with make -C lib/net native …)`; both pass `vet` | Refused on purpose, with the remedy in the message. Q8 decides whether they ship. |
| Stale syntax (`bytes/bytes.oak`, `io/io.oak`, `unicode/unicode.oak`, `unicode/runes/runes.oak`, `intrusive_scheduler.oak`, `record_composition.oak`, `main_scheduler.oak`, and the directories `bytes`, `io`, `unicode`, `unicode/runes`) | 11 (7 files, 4 directories) | 1 to 87 syntax errors each, now with positions; `main_scheduler.oak` imports the scheduler | Broken. The owner's: port or delete (ECH-9, question 8 of the examples report). Nothing references them. |
| Not one package (`examples`, `examples/strings`, `examples/strings/encoding`; for `vet` also `spec/oak`) | 3 (4 for `vet`) | `examples/strings`: the uncoded fluent-call message (ECH-7); `strings/encoding`: `OAK-T1003 main already declared` (four programs); `spec/oak`: `declaration "Ordering" conflicts with a standard library export` | Layout: one program a directory (ECH-9). The files inside build one by one. |

Not measured here: the other lanes for the 25 programs (`--native`,
`--link oak`, `--verified`, `core/wasm32`, `wasip1`, the interpreter), which
the review had at 20, 8, 3, 0, 20 and 20 of 20; and the 441 example tests.

### 2.2 Real programs in the tree today

- `prove/solver/`: 19 files, 25,815 lines of Oak: the prover's BDD, CNF,
  SAT, LRAT checker, lowering, Lean projection and protocol explorer. Every
  `oak prove` with the default solver builds it through the C lane and runs
  it; every run in this file did.
- `stdlib/`: 124 files, 37,626 lines. The library session's packages of the
  last three days (`bufio`, `stream`, `strconv`, `cmp`, `slices`, `sync`,
  `crdt`, `intrusive`, the comparator sort) have their tests under
  `examples/` (`text`, `slices`, `sort`, `sync`, `crdt`, `intrusive`).
- `examples/`: 160 files, 21,022 lines, 102 of them test files; 25 programs
  that run; 441 tests listed.
- `spec/oak/`: 22 law files at the root and 7 library law packages of one
  file each, 2,271 lines, every file and every package accepted by `oak vet`.
- Smaller: `benchmarks/` 51 files, `asm/selfhost/` 7, `cmd/oakcurl/` 3.
- The reviewers' nine programs (about 2,000 lines) are the only programs in
  reach that were written as a user would, from the documents. They are
  under `reviews/v1-2026-11/probes/`, not in the tree.
- The two consumers the release-candidate row names are outside the tree:
  the OS (hypervisor) pilot, whose requests are
  `docs/notes/os-language-requests-2026-09.md` and whose four fragments are
  `examples/hypervisor/`; and the `dbs` storage engine
  (`docs/notes/dbs-feedback-2026-09.md`), whose port is the `io` ring and
  `examples/checkpoint`. A third, the `ml` pilot, has two request notes.

### 2.3 What a v1 user could not yet write

Each was run at the tip unless it says otherwise.

| # | The program | What happens | Item |
| --- | --- | --- | --- |
| 1 | Text kept in data: a record with a `[]u8` name in an array | `OAK-B0109 cannot store borrowed access in an aggregate` | S5 (`stdlib-text` 2, #107); section 5 of the hosted report |
| 2 | A buffer larger than the stack, declared once and handed to host calls | `OAK-B0102` and `OAK-B0103` at the host call | DH-04, R11 |
| 3 | A collection that grows; `println`; reading a whole file | no such package or function | DH-17, DH-03 |
| 4 | A recursive parser with a depth limit | `OAK-D0101` in every profile | DH-20; bounded recursion is after 1.0 |
| 5 | `opt == .None` | `OAK-T0601`: no equality on a generic instantiation | DS-09, Q20 |
| 6 | A comparator or callback that reads the caller's data; a function declared inside a function | `OAK-T0401` for a literal that captures; the declared form passes `vet` and fails in C | R4, N2 |
| 7 | A package that uses `Option` without importing something; a function named like one of the prelude's exports | `OAK-T1002`; `conflicts with a standard library export` | DS-13, ECH-7 |
| 8 | A proof about a loop over an input of unknown length; a 32-bit bound with `*` and `/` | `open` | DH-11, DS-21 |
| 9 | A verified build of a parser that returns `Result` | refused: 3 bodies not proven | DS-07 |
| 10 | A C binding that takes or returns `long` or `size_t`; a call with a variable argument list | no conversion (`OAK-T0000`); the second is the road map's record under Q26, not run here | DS-11, Q26 |
| 11 | A device driver outside AArch64; an Oak-linked image that touches a device or prints | `#error` from the C compiler; left to the C backend | DS-17, DS-18 |
| 12 | Mutating one record through a reference | `*T` is a syntax error; the idiom is a one-element span | R10 |

## 3. Remaining work

One row per item that is not done, in the order of the road map's section 4.
The ID is the road map's row, with the report's item in parentheses. N1 to N3
are rows this inventory adds; R and D numbers are the requests note's.
"Probes" are under `reviews/v1-2026-11/probes/<report>/`; "mine" is under
`scratchpad/roadmap/dogfood-work/mine/`. Sizes are for what remains.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A1, A13 (N1) | `c.own[T](p, n)` and `c.borrow[T](p, n)` with a call in an argument are emitted as an index into `c.own` | `effects-discipline-memory` F20 (W17, medium) and `concurrency-systems-surfaces` F13, for a call as the pointer; this inventory for the rest: `jsonq` of `dogfood-hosted-apps`, and the shape of `92-ffi.md` line 678's own example | OPEN, and wider than at the review. `oak vet` passes; C: `use of undeclared identifier 'c'` at `__typeof__( c.own[ oak_id_u8 ] ) oak__seq_113 = …`. A compiler from before #835 fails only when the pointer is a call and builds `c.own[u8](p, cap())`; every binary on disk from `7b04876e` (2026-11-29) to `8b72edf9` fails on a call in either argument. With a named pointer and a literal size it builds and runs | The sequencing of a builtin that takes a type argument; corpus cases for both arguments | S | — | `jsonq` builds and its 7 tests pass; `unsafe/u05b_own_call_arg_minimal.oak` and `c.borrow[u8](p, u32(f()))` build and run on the C lane and with `--native` (mine `cown/`) | no; neither finding is in the fix ledger or a re-run table |
| A7 (DS-16) | Region facts through typed literals and constants | DS-16, finding 14 | OPEN: `p5b_typed_bounds` and `p5c_subslice` are `OAK-B0108` | as the item | S | — | the item's | no (`sam/view-slice-owner` is another shape) |
| A10 (DH-04, R11) | What an extern may touch; host edges as writers of every global | DH-04; requests R11 | PARTLY: a bound literal prints (`2c9142b8`); the message says `(argument 2)` and no address. `globalbuf` and `ioglobal` are still `OAK-B0102` and `OAK-B0103`; no message says "host call" | The rule, stated; the extern's `effects` clause read by the borrow checker; the library's edges annotated | M | decision 3 | `globalbuf` and `ioglobal` build; an extern declared as touching globals is still rejected; a global `[1]sync.Mutex` can be locked | no |
| A11 (ECH-4) | Constant-stack tail recursion in every lane, or a refusal | ECH-4, finding 4 | PARTLY: `tail_recursion_deep.oak` gives 64 at C `--opt 0`, on `core/wasm32` and in the interpreter (`0a89f9a0`, `02bfada7`, #1074); `oak build` prints `OAK-D0102` | A cycle the backend does not lower is a warning before a possible crash (Q25). `oak prove` on a tail call that never ends ran until stopped at 90 s: no `open` row, no fuel | M | Q25 | the item's last clause; a cycle with different parameter counts loops or is an error | no |
| A13 (DS-09) | `==` on an instance of a generic sum or record | DS-09, findings 8 and 9 | PARTLY: a match as an operand builds (#845, four probes exit 0); `opt == .None` is refused before C (`OAK-T0601`, #1051) | Equality for an instance | M | Q20 | `bugs/generic-adt-eq/opt_eq.oak` and `own_generic_eq.oak` build and exit 0 | no |
| A13 (ECH-2) | Duplicate top-level declarations | ECH-2, finding 2 | PARTLY: duplicate functions and two `main`s are `OAK-T1003` on both routes | Two types of one name in one file pass `vet` and build (exit 0); the same file in a directory is `OAK-M0103`. One position is named; the file route prints no file name | S | — | the item's | no |
| A13 (ECH-11) | `oak vet` runs every gate | ECH-11, finding 10 | PARTLY: 8 of the 13 rows agree now, and 6 of the 8 library consumers build | 5 rows pass `vet` and are refused by `build`: `OAK-T0501` (a warning for `vet`, an error for `build`; three programs), `OAK-F0108`, `OAK-R0401`. A consumer of `timehost` or `objc` ends in the linker. Fail-in-C markers remain in the emitter | M | ECH-2, Q4 | the item's | no |
| A13 (D9) | `Atomic[byte]` and `Atomic[rune]` | requests D9 | PARTLY: a refined carrier is refused (#876) | `cells: [2]Atomic[byte]` passes `vet`; C: `array has incomplete element type 'void'` | S | Q4 | builds, or `vet` refuses it | no |
| A13 (N2) | A function declared inside a function body | requests R4's family; fix ledger, 2026-11-30 | OPEN: passes `vet`; C: `call to undeclared function 'add5'`, called or passed as a value (mine `rnote/r4c.oak`, `r4d.oak`) | Lower it, or refuse it where code is generated | M | — | the two programs build and run, or `vet` refuses them | queued by the fix effort ("function values on the C lane") behind `sam/elements-and-arguments` |
| A9, A13 (D23, D24) | What a generic body may hold; an opaque field read in a generic function instantiated from another package | requests D23, D24 | OPEN at the tip | land | S | — | the rows' programs | #1137, in the merge gate |
| A13 (D25, D26) | Arrays of 2^32 elements and more; zero values built without bound by `oak prove` and the REPL | requests D25, D26 | OPEN at the tip | land; two values stay unbounded (a span memory read whole, an aggregate parameter) | S | Q29 | the rows' programs | #1170, in the merge gate |
| A15 (DS-07) | Loop coupling for aggregate results; `--verified` on a parser | DS-07, finding 6 | PARTLY: the codec's `--verified` build answers in 15 s (99 s), peak 1.4 GB, with 19 of 22 bodies proven (17) | `scan_result.oak`: `scan` still "agrees with its Oak body on 368 concrete inputs (… the coupling search exceeded its budget)". The image is refused for 3 bodies: `main` (`identifier wrote`), `decode_question` (root trap-domain obligation), `scan_name` (coupling budget). No budget flag; names are printed mangled | L | F5 | the item's | another session: the two-way trap-domain obligation in `asm/verify.go` |
| A15 (ECH-15 a) | The native lane prints the located assertion message | ECH-15 | OPEN: exit 133 and no text with `--native`; the C lane prints `oak: assertion failed at as.oak:3` | as the item | S | — | the same line on both lanes | no |
| A18 (ECH-12) | The lane matrix as the gate | ECH-12, finding 14 | PARTLY: #830 runs `tools/lanes` with the native lanes on both arm64 hosts (a workflow with no green run); `wasm.yml` requires execution | The harness compares exit status only, drops rows, and has no interpreter lane, no `--opt 0` or `3`, no package directories | M | R1 | the item's | no |
| A18 (N3) | The nine dogfood programs as a committed suite | this inventory (finish line 1); section 6 of the systems report | OPEN: they are under `reviews/`, in no test; `jsonq` broke unseen | Commit them with their C sides; build and test each on C at four levels, `--native` and `wasip1`; prove their law files against expected rows | M | N1 | a test fails when one of the nine stops building, stops passing its tests or changes a verdict | no |
| A5, C3 (R8) | A stated bound on indexes stored in a structure, so that checks on stored links can go | requests R8 | OPEN; not re-run | An index type bound to its array, or a record invariant the prover discharges | L | A5, C3; decision 14 | the checks of `rb_insert_fixup` are discharged obligations | no |
| B1, B8 (DH-09) | Uniform trap verdicts; distinct exit statuses | DH-09, finding 15 | PARTLY: division by zero and an index past the end are both `refuted … the body traps at …` (#1043, #1059); the guarded division is decided | Exit status 1 for refuted and for open; two counterexample spellings (`a = 0` and `a=1`); a `Bool` prints `1`; the line does not say which trap | S | — | the item's | owner's direct pushes (`oak prove --json`) |
| B3 (DH-10, DS-23) | Verdict output that does not change between runs | DH-10, DS-23, findings 15 and 22 | OPEN: six runs of `oak prove` on `wc` gave five outputs; of three runs of `oak prove --json dns` the first differs in `"order"` and `detail`. `54119b81` ("deterministic ordering") is in the tip | Report one order, or keep the node count and order out of the line | S | — | twenty runs byte-identical, text and JSON | prover session works in the same code |
| B4 (DS-02) | Tie theorems to the executable | DS-02, finding 2 | OPEN: `--witness` is opt-in and covers exhaustive rows; no line names a semantics. The program of finding 2 is right today only because DS-01 is fixed | Witness by default when a C compiler resolves; sampled cases for bit-level rows; the line says what it is about | M | Q16; A18 | the item's, on a program the C lane gets wrong by construction | no |
| B4 (ECH-14) | The interpreter models host writes | ECH-14, finding 13 | OPEN: `c.span_of requires the native backend; the interpreter cannot call foreign code` | Collect the bytes, return the count | M | ECH-6 | `oak prove` decides a theorem about the exit status of the hello-world | no |
| B5 (DS-06, DH-13) | The Lean statement for a theorem that reaches a loop | DS-06, DH-13, findings 5 and 7 | OPEN: still `… (fuel : Nat) : chunk_is_two_steps x y fuel = some true` over a loop that is `none` at fuel 0. No wrong `proved` follows from it (#835) | Change the statement, or retire the Lean rung of `oak prove` (C2), which makes both items obsolete | M | Q1 | the items', or no `--lean` | the prover session still adds Lean models |
| B6 (DH-22) | Theorem checking in `oak test` | DH-22, finding 16 | DECISION: `oak test` and `oak build` exit 0 on `wc`, whose law file holds a refuted theorem | `oak test` runs the package's theorems and fails on a refuted one | S | decision 8; DH-09 | `oak test` on `wc` fails and names `words_bounded_step_unguarded` | no |
| B8 (DH-14) | `oak prove ./...`; dependencies not proved again; names as written | DH-14, finding 14 | OPEN: `oak prove ./app` lists the dependency's ten theorems under mangled names and exits 1 on them; `./...` is `open ...: no such file or directory`, exit 2 | as the item | M | — | the item's | no |
| C1 (DS-21) | Division and multiplication at word level | DS-21, finding 18 | OPEN: `block_within_storage` and `advance_is_slot` exceed the node budget. (`slot_in_range` is decided by the polynomial normal form, #888.) | as the item | L | — | the item's | prover session |
| C1 (residue of DS-05, DH-12) | A generic record behind a span local in a theorem | finding 5 of the systems report | OPEN: `push_preserves_shape`: "the body contains a local of type [*]Ring[u8, 4]" | Admit it | M | — | `oak prove ring`: 6 decided and the planted one refuted | prover session |
| C3 (DH-11) | Native induction: a loop invariant, or induction over a view | DH-11, finding 6 | OPEN: `chunk_counts_every_byte` and `gcd_commutes` at `u32` are `open`. Bounded unrolling (#1110) decides only loops with a proved trip bound | The syntax, then the rule | XL | decision 16; C1, C2 | the item's | prover session: a control skeleton for loop-exit checks |
| F8 (DS-10) | `Bool` storage | DS-10, finding 11 | DECISION: `Flags` is 12 bytes and a packed `Bool` beside a `u8` 5; `size_of[Bool]()` is admitted now and answers 4; the C asserts `sizeof(Bool) == 4`, so `-fshort-enums` still fails closed. No chapter states the size | One byte as `uint8_t` in the emitter, the layout model, the header and `40-records.md` §6 | M | decision 5 | the item's | no |
| L2 (DS-15, DH-19) | Grammar corners | DS-15, DH-19, findings 13, 19, 20 | OPEN: `T[Args] { … }` is `OAK-P1001` as an argument, `undefined variable` as an initializer and `OAK-P1007` as a function's body; `[3]u8{1, 2, 3,}` is "expected list item"; `h: () -> () = f` declares a function. `fn name(…)` is still accepted beside `name: (…)` | Decide each, then implement | M | decision 12 | the items' | no |
| L4 (DH-05, ECH-3) | The machine-sized names | DH-05, ECH-3, findings 5 and 3 | PARTLY: annotated `int`, `uint`, `uptr`, `byte` and `rune` build and run (`f0d3dbc5`); `int` is 32 bits on the C lane and in the interpreter (#904) | `int(5)` and `uint(5)` pass `vet` and fail in C; `x := 5` is an `int` that is not an `i32`; `ptr` is a type error that names no fixed width; `20-types.md` does not define the names | M | Q4 | the items' | no |
| L5, S1 (DS-13) | Core types in every package | DS-13, finding 16 | OPEN: a package with no import: `OAK-T1002 … ADT type Option not found`; a user's `ring_push`: "conflicts with a standard library export", no code or position; `vet` of `wc` prints 108 library lines of 471 | as the item | M | decision 2; Q23, Q30 | the item's | no |
| L7 (DH-16) | Sorting records; an unmet generic requirement reported at the call | DH-16, finding 12 | PARTLY: `sort.sort_stable_by` takes a comparator (`1be6bb07`); a `Job` sort runs | `sort_span[Job]`: 14 errors in `<stdlib>/sort.oak`, none at the call | M | decision 13 | one error at the call | no |
| L11 (R3) | A span passed where a view is expected | requests R3 | PARTLY: `view(s)` lends a named span (`f0d3dbc5`) | The implicit form is still `OAK-T1101` | S | decision 14 | decided and stated | no |
| L11, S8 (R4) | A function value that reads the caller's storage | requests R4 | DECISION: a literal that captures is `OAK-T0401` | The contract for function values; then ordered containers over the caller's keys | M | decision 14; N2 | a comparator over a local key array builds | no |
| L11, S2 (R10) | A mutable borrow of one record | requests R10; question 4 of the systems report | DECISION: `q: *Queue` is a syntax error; the idiom is a one-element span | A parameter mode or a borrowed-record type, before signatures freeze | M | decision 14 | decided; the library's headers use it | no |
| S1 (ECH-7) | `import(std)` beside a package import | ECH-7, finding 7 | OPEN: the fluent-call message, with no code or position; 55 files under `examples/` begin with `import(std)` | The sugar resolves by the receiver's type, or mixing is a coded error and the examples are ported | M | decision 2 | the item's | no |
| S6 (DH-03) | The v1 file API | DH-03, finding 3 | PARTLY: with `io_op_open_read` (`a371c0cf`) and 4096-byte paths (`0b299995`), a copy of `wc` without its `readdir` check reports a missing file and creates nothing, and counts a 0444 file, `/etc/hosts`, a 187-byte path and an absolute one (darwin; mine `dh03/wc`) | The decision; a file package with whole-file read and write; names of the simulated port (64 bytes); runs on linux/arm64 and wasip1 | M | decision 4 | the item's, on three targets | no |
| S6, S4 (DH-17) | A growable vector over a host buffer; `read_all`; `println` and padded integers | DH-17 | PARTLY: `bufio`, `stream` and `strconv.format_u64` exist | No `vec`, no `println`, no padding, no whole-file read | M | DH-04; Q7 | the item's | library session |
| S10 (R5) | A target constant for the cache-line size | requests R5 | PARTLY: the library writes 128 for `SpscCursor`, `sync.RwMutex` and `sync.Counter`, and `65-machine-memory.md` says why | The constant; the other `rings` records still separate by 64 | S | — | a record aligned by the target's line size | no |
| T2 (ECH-6) | One front end for a file and its directory | ECH-6, finding 6 | PARTLY: unused imports (#1101), syntax errors (#871) and duplicate functions agree | `oak prove FILE` refuses a package import that `oak prove DIR` accepts; `examples/strings/runtime_utf8.oak` passes as a file and fails as a directory; a duplicate type differs | M | ECH-7 | the item's | no |
| T2 (ECH-16) | `oak vet` for tests | ECH-16 | OPEN: no flag; 21 example directories are "contains no .oak files" | as the item | S | — | the item's | no |
| T3 (DS-14, ECH-15 d, f) | Positions and codes on every diagnostic | DS-14, ECH-15 | PARTLY: the five inputs of finding 15 and `OAK-M0107` carry file, line, column and a code | Six messages without a code (the fluent call, two `import:` lines, `wasm: need 1..128 functions`, `oak prove: open ...`, the archive line); a type error on a single file prints `7:21:` and no file; `OAK-P0000` on three inputs; a promoted strict rejection is still labelled `warning` | S | — | a test holds every P and M diagnostic to a position; no message without a code | #1145, in the merge gate |
| T3, T6 (DH-20) | The `OAK-D0101` note; the recursion rule in the README | DH-20, finding 11 | PARTLY: chapter 3 of the tour states the rule | The note still says "the strict profile requires" in the default profile; the README does not mention recursion | S | — | the item's | no |
| T4 (DH-02) | API projection of a generic function that returns a generic record | DH-02, finding 2 | OPEN: `"make": "forall[T].fn(T,T)->()"`; `oak mod diff v1.json v2` says `patch` | as the item | S | — | the item's | no |
| T5 (DH-18) | Test assertions with a location; no artifacts for unit tests | DH-18, finding 17 | PARTLY: `test_check_eq_u32` prints `(got 40, want 41)` | No file or line; `test_check` prints `invariant:7`; a failing unit test writes `testdata/oak/<Test>/<digest>.json` beside the package | S | — | the item's | no |
| T6 (DH-06, DS-24, ECH-17) | Documentation that compiles | DH-06, DS-24, ECH-17 | PARTLY: the new tour (12 chapters, 51 `oak` blocks) is compiled and run by `TestDocsTourCodeBlocks`; the old tour is marked superseded | No sweep of `README.md` (4 blocks; 4 pass `vet`), `stdlib/README.md` (30; 13 pass) or `92-ffi.md` (16; 10 pass); no fragment marker | S | — | every `oak` block built by a test or marked a fragment | owner's direct pushes |
| T6 (DH-07) | A "command-line program" chapter and a `json` section | DH-07, finding 10 | PARTLY: the tour's first chapter prints a line | No chapter for arguments, standard input, a file, standard error, the exit status and printing a number; no `json` section; the host packages are prose without signatures | S | DH-03 | the item's | owner's direct pushes |
| T6 (ECH-9) | Examples are a tested contract | ECH-9, finding 9 | OPEN: no test walks `examples/`; the differential corpus still globs `examples/*.oak`. The 11 stale targets and 3 mixed directories of 2.1 stand; no `examples/README.md`, no `hello` | The walk with its list of exceptions; port or delete; one program a directory | M | decisions 2, 11; ECH-2 | the item's | no |
| T6 (DS-25) | A bootable freestanding example | DS-25 | OPEN: no `examples/freestanding/`; the reviewer's startup, linker script and QEMU line are under `probes/dogfood-systems/04-freestanding` | as the item | S | — | the item's | no |
| T8 (DS-11) | The `c.*` conversion table | DS-11, finding 12 | OPEN: `no conversion constructs c.Long from an Oak value` (`OAK-T0000`) | as the item | M | — | the item's | no |
| T8 (DS-12) | The generated header as a product | DS-12, finding 13 | PARTLY: the guard carries a digest and four exports give four prototypes (#1064); a file that includes it compiles under `-Wall -Wextra -Werror`; two generated headers include together | 1,499 lines with 78 `static` definitions; `u8`, `u32`, `byte`, `rune` and `f32` typedef'd into the includer; the banner says `package main`; nothing says the header is a surface | M | DS-10 | the item's; the header holds declarations only | no |
| R5 (DS-17) | Portable MMIO | DS-17, finding 10 | OPEN: for `freestanding/arm` the C compiler prints `#error "arm64 MMIO register construction requires an AArch64 target"` | After 1.0. Before the freeze only the name is owed: reserve `mmio` (L1) | M | Q11, Q12 | the item's | no |
| S6 (DS-18) | Device access in Oak-linked images | DS-18, finding 10 | OPEN, and further off than at the review: the `unsafe` block that #1067 requires is outside the native subset ("main left to the C backend (*ast.UnsafeBlock)") | After 1.0 | L | Q9 | the item's | no |
| R5, L9 (DS-22) | Interrupt and trap surface for Cortex-M | DS-22, finding 21 | OPEN: an index trap prints nothing on the hosted C lane either (exit 133) | After 1.0; the trap's message belongs to L9 | L | DS-17 | the item's | no |
| R3 (ECH-13) | The direct Wasm emitter admits by reachability | ECH-13, finding 11 | OPEN: `import(std)` and `main = 42`: `wasm: need 1..128 functions` | After 1.0 if Q10 keeps `core/wasm32` out of the promise | M | Q10 | the item's | no |
| L11 (R1, R6, R9) | A field chosen by a generic parameter; a prefetch hint; a span whose length is a const parameter | requests note | OPEN; after 1.0 by the note's dispositions | — | — | — | — | no |
| §5, v1.0-rc | One cycle of use by Oak OS and the database | road map section 5 | OPEN: neither tree is in the repository and no job builds one | Name the two repositories and their pin; a job that builds each from a candidate's archive; one request note a consumer for the cycle | M, then the cycle | every gate | finish line 8 | no |

## 4. Order

The rows above belong to other streams' workstreams; this is the order in
which the user's view gets better, with the release of the road map's
section 5 each step belongs to.

1. **Now, before anything else lands (v0.1.0 window; days).** Fix N1. Land
   what is in the gate (#1145, #1137, #1170). Commit the nine programs as a
   suite (N3) and the walk over `examples/` with its list of exceptions
   (first half of ECH-9): both are cheap, and they are what would have caught
   N1 two days ago. They can start red on a listed set, as the regression
   corpus did.
2. **Decisions, in parallel with step 1 (owner).** 1 (Q4), 2 (the prelude),
   3 (externs), 4 (the file API), 5 (`Bool`), and 12 (grammar corners). Every
   later step that rewrites an example, a document or a library signature
   waits on one of these six.
3. **Sound by default (v0.2: G10, G12, G13).** Independent of each other and
   of step 2 unless noted: N2; ECH-2; ECH-11; ECH-15 a; DS-16; ECH-4 (after
   Q25); DS-09 (after Q20); D9 and the `int(5)` conversions (after Q4). The
   prover's rows: DH-09, DH-10 with DS-23, DH-14, DH-22 (after decision 8),
   DS-02 (after Q16), ECH-14. The gate: ECH-12. From workstream L at this
   release, by the road map's own rule that the cheap breaking changes come
   first: DS-15 with DH-19. ECH-6 is listed under T (v0.5) and should move
   here: the examples gate of step 1 cannot be made strict while a file and
   its directory differ.
4. **The proof core (v0.3: G14, G18).** DS-21 and the residue of DS-05 (C1);
   DS-07 (A15 with F5); DS-06 and DH-13 close when C2 retires the Lean rung,
   or are fixed if Q1 keeps it.
5. **Induction (v0.4).** DH-11 (C3), after its syntax is decided and the
   words are reserved (L1, which the road map puts in v0.2); R8 with it, if
   decision 14 keeps it before 1.0.
6. **The cut (v0.5: G19, G5 to G9).** In dependency order: DS-13 and ECH-7
   (decision 2) → the examples ported and laid out one program a directory
   (ECH-9) → ECH-16. DH-04 (decision 3) → DH-17. DH-03 (decision 4) → DH-07.
   DS-10 (decision 5) → DS-12; DS-11 beside them. DH-05 and ECH-3 (Q4).
   R3, R4, R10 (decision 14) before any signature freezes; R5; DH-16
   (decision 13). Tools: DH-02, DH-18, DH-20, the rest of DS-14, the sweep
   of the documents (DH-06), DS-25.
7. **The release candidate (v1.0-rc).** The two consumers pinned to a
   candidate and built by a job, for one cycle.
8. **After 1.0.** DS-17, DS-18, DS-22, ECH-13, R1, R6, R9.

**In parallel.** Steps 1 and 2. Inside step 3 every row. Steps 4 and 5 are
the prover session's and run beside step 3. Inside step 6 the four chains
are independent of each other.

**Critical path.**

1. Decisions 2 (the prelude and `import(std)`), 1 (Q4) and 4 (the file API):
   the examples, the documents and the hosted packages cannot be written in
   their final form before them.
2. The library cut on those decisions: DS-13, ECH-7, DH-03, DH-17.
3. The examples and the documents rewritten on the cut surface: ECH-9,
   DH-06, DH-07.
4. The examples walk and the nine programs green on every lane, strict:
   N3, ECH-9, ECH-12, ECH-6.
5. One cycle of the two consumers on a candidate.

**Total by size**, for what precedes 1.0 (51 rows): 20 S (two of them in
the merge gate), 27 M, 3 L (DS-07, DS-21, R8), 1 XL (DH-11). After 1.0: 2 M,
2 L and the three deferred requests.

## 5. Decisions needed

Numbered as section 3 cites them.

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| 1 | Q4: what `int`, `uint`, `ptr`, `uptr` are, and the type of a literal without context | Define them with a width for each target and lower them in every lane; or reject them in the checker | DH-05, ECH-3, D9, the G12 holes `int(5)` and `uint(5)`, part of ECH-11 | The road map's: reserve the names, default or reject the context-free literal. Annotated uses build today, so the decision is cheaper than at the review; the conversions and the literal are what is left |
| 2 | Where `Option` and `Result` come from, and whether the flat `import(std)` is in v1 (road map S1 and L5; question 1 of the examples report, 7 of the systems report) | Core types visible in every package and by-path imports only; or keep the flat prelude and make it compose | DS-13, ECH-7, ECH-6, ECH-9 (55 example files begin with `import(std)`), Q30 | Core types in every package with no import; `import(std)` out of the promise and a coded error beside a package import; port the examples once |
| 3 | What an extern may touch (requests R11; question 4 of the hosted report) | Only what its pointer arguments name unless it declares more; or every global, as today | DH-04, DH-17, any blocking `sync` primitive over a global, static buffers in hosted programs | The first: read the extern's `effects` clause |
| 4 | Is the completion-ring port how a 1.0 user reads a file (question 1 of the hosted report; G6; Q9) | The port is the API; or a small file package over it | DH-03, DH-07, DH-17, the example that reads a file | A file package with read-only open and whole-file read and write; the port stays the storage engine's. The read-only operation it needs exists since `a371c0cf` |
| 5 | Is `Bool` one byte in a record and at the C boundary (question 1 of the systems report; road map F8) | One byte; or unspecified | DS-10, DS-12, every record layout that crosses the FFI | One byte, written in `40-records.md` §6 before any layout is promised |
| 6 | Q20: `==` on instances of generic sums and records | Implement; or keep the refusal | DS-09 | Implement: `opt == .None` is the first comparison a user writes |
| 7 | Q25: tail cycles the backend does not lower (question 4 of the examples report) | Lower them; an error outside an opt-in; or the warning | ECH-4 | Not the warning. The tour already says "guaranteed" |
| 8 | Does a refuted theorem fail `oak test`, and a build (question 5 of the hosted report; Q37 for laws) | Fail; warn; or leave to `oak prove` | DH-22 | `oak test` fails on a refuted theorem; an open one warns, and fails under the strict profile |
| 9 | Q16: what `decided` says about the default executable (question 2 of the systems report) | A property of the source semantics, with the compiled witness on by default; or of the interpreter only | DS-02 | The first, stated in the verdict line |
| 10 | Q1, as it bears on `oak prove --lean` | Keep the rung and fix its statement; or retire it with C2 | DS-06, DH-13 | Retire it; until then say in the `open` line that the projection is not provable as emitted |
| 11 | The stale examples, and the lanes an example must pass (questions 8 and 6 of the examples report) | Port or delete seven files; which lanes are required | ECH-9 | Delete `bytes/`, `io/io.oak`, `unicode/`, `intrusive_scheduler.oak`, `main_scheduler.oak`, `record_composition.oak`. Require C at three levels, `--native`, `wasip1` and the interpreter; report `--verified` and `core/wasm32` |
| 12 | Grammar corners (road map L2): `T[Args] { … }`, a trailing comma in an array literal, `h: () -> () = f`, and `fn name(…)` beside `name: (…)` (question 2 of the hosted report) | Each: admit, or reject with a message that names the accepted form | DS-15, DH-19 | Admit the first two; one documented reading for the third with a diagnostic for the other; one function spelling |
| 13 | Must an exported generic state what it needs of `T` (question 8 of the hosted report; road map L7) | Declared constraints; a derived requirement set in the API snapshot; or instantiation-time checking as today | DH-16; the place of every such error | Declared, for `pub` generics |
| 14 | The requests that shape library signatures (road map L11): a span lent as a view without `view(…)` (R3), a function value that reads the caller's storage (R4), a mutable borrow of one record (R10; question 4 of the systems report), an index type bound to its array (R8) | Each: before the cut, or after 1.0 | the signatures of every ordered container and every stateful package | R4 and R10 before the cut; R3's explicit form is enough; R8 with C3 |
| 15 | Q30 and Q23: whether `oak vet` lists the library's own records for a user's program; whether the prelude's and the builtins' names are reserved | as the road map | DS-13's third clause | as the road map: one counted line and a flag |
| 16 | Where loop invariants live (question 6 of the hosted report) | On the loop; in a contract on the function; or not in v1 | DH-11; the words must be reserved before the freeze (L1) | On the loop, discharged for each iteration by the bit-level decider; induction over the length of a view for folds |
| 17 | What "embedded" claims at 1.0 (question 3 of the systems report; Q9, Q10, Q12) | `freestanding/arm64` through C only; or more | DS-17, DS-18, DS-22, DS-25, ECH-13 | Claim `freestanding/arm64` through the C lane; list `freestanding/arm` as "builds and runs C-backed code"; no firmware claim for Oak-linked images |
| 18 | The release candidate's consumers | Which two repositories, at which pin, for how long, and who files their requests | the last row of section 3 | Name them now and build both from every candidate, so that the cycle is a count of days and not a start-up task |

**The reports' 25 questions, each with where it stands.**

| Report | # | Question | Stands |
| --- | --- | --- | --- |
| hosted | 1 | Is the ring port how a user reads a file | open: decision 4 |
| hosted | 2 | Does `fn name(…)` stay | open: decision 12; still accepted |
| hosted | 3 | What is `int` | open: decision 1 |
| hosted | 4 | May an extern write globals by default | open: decision 3 |
| hosted | 5 | Should a refuted theorem fail `oak test` | open: decision 8 |
| hosted | 6 | Where do loop invariants live | open: decision 16 |
| hosted | 7 | Is bounded recursion in v1 | answered in practice: absent, and chapter 3 of the tour says so; the README does not (DH-20) |
| hosted | 8 | Must exported generics state their needs | open: decision 13 |
| hosted | 9 | A growable collection in the cut | open: Q7; none exists (DH-17) |
| hosted | 10 | Does the exit status tell refuted from open | not a decision, work: DH-09 |
| systems | 1 | Is `Bool` one byte | open: decision 5 |
| systems | 2 | Does `decided` claim anything about the default build | open: decision 9 |
| systems | 3 | Is "embedded" a claim about `freestanding/arm` | open: decision 17 |
| systems | 4 | Is `r: [*]T` with `r[0]` the way to mutate a record | open: decision 14 |
| systems | 5 | Should the proof machinery or the language move on `Result` | answered: the decider moved (DS-05 done) |
| systems | 6 | A documented budget flag for `--verified` | open; `oak build` has none (DS-07) |
| systems | 7 | Is the flat `import(std)` part of 1.0 | open: decision 2 |
| examples | 1 | Is `import(std)` in the v1 language | open: decision 2 |
| examples | 2 | May a file and its directory differ | the road map's T2 says no; they still do (ECH-6) |
| examples | 3 | Are `int`, `uint`, `byte`, `rune`, `uptr` v1 types | open: decision 1; all five build when annotated |
| examples | 4 | Is constant-stack tail recursion a guarantee | open: decision 7 |
| examples | 5 | May a theorem body change program state | answered: such an evaluation is `open` (#835; `125-verification.md`) |
| examples | 6 | Which lanes must every example pass | open: decision 11 |
| examples | 7 | The entry-point and exit contract | partly: three shapes of `main` are refused (#869); the low-byte status rule and what a trap looks like on each target are road map L9, open |
| examples | 8 | Port or delete the dead examples | open: decision 11; all seven are still there |

## 6. Risks and unknowns

- **The user's programs are in no gate.** `jsonq` stopped building within a
  day of the review and stayed broken through about a thousand commits and
  three re-runs of the findings, because the re-runs follow the critical and
  high findings and the corpus holds reductions; the defect behind it was a
  medium finding in two reports. A whole program that worked is the cheapest
  regression test there is, and the tree has none of the nine.
- **Nobody owns these items.** The verifiers' tables have no row for the
  three reports. What closed did so because another report's fix covered it;
  what is left (48 of 65) is in no ledger as an item. The requests note is
  the only running list written from use, and it is the library session's.
- **Fixes by refusal narrow what can be written.** Several holes were closed
  by refusing the program, which is right for G12 and leaves the user where
  he was: `==` on `Option` is line 5 of section 2.3 for that reason, and
  DS-18 is further off than at the review because the `unsafe` block that
  MMIO construction now needs is outside the native subset.
- **The examples sweeps count targets, not programs.** 113 of 149 accepted
  and 33 of 112 built read as a quarter and two thirds failing, and are not:
  61 of the 79 that do not build are libraries or test-only packages, and 21
  of the 36 that `vet` refuses are test-only packages. Until ECH-9's walk
  states what each entry is, the number cannot be a gate and will be
  misread.
- **The release-candidate criterion has no mechanism.** The consumers are
  outside the repository and their requests were last recorded in 2026-09.
  The storage engine's evaluation of 2026-09-10 placed Oak in the engine's
  method (a third witness for its fault model) and not yet in its
  implementation; later rounds of the same note record typestate handles,
  borrowed returns and the io port as done, and `oak prove` over larger
  domains and rv64 for Oak bodies as open.
- **Determinism is claimed and not held.** `54119b81` says "deterministic
  ordering" and six identical runs gave five different outputs. A CI gate on
  verdict text (B8, B9) would be flaky today.
- **Half the documents are fragments.** 17 of 30 `oak` blocks in the library
  guide do not stand alone. A doc test without a fragment marker fails on
  them; with one, authors will mark rather than fix.
- **Unknowns of this inventory.** Everything here ran on darwin/arm64 on the
  C lane unless a row names another lane. Nothing was executed on
  linux/arm64 or under a WASI runtime. The machine's load ranged from 23 to
  227, so the only times given are where a row compares with the review's.

## 7. Done since the review

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| DH-01, DS-03 (A13) | `return` in a loop inside a module package | #887 (`244807d2`) | Ran: `bugs/return-in-loop-module` and `probes/ret` build and exit 0 on the C lane; `probes/ret` with `--native` (2 proven) and in the interpreter (a theorem on `main()` decided). `compiler/return_module_names_test.go`. The message now prints `__` |
| DH-08 (S9, T6) | `oak doc` for the standard library | `bd1ccdcf`, #1066 | Ran: `oak doc host host_write_all` prints the declaration as written with its comment, outside a module and in an empty one. `doc_list_stdlib_test.go` |
| DH-12 (C1) | Generic records in the decider | #1121 | Ran: the three theorems of `probes/prove2` and the two interval theorems of `mathlib` are decided |
| DH-15 (T5) | A test harness for wasip1 | `bd1ccdcf` | Ran: `oak test --target wasip1/wasm32` on `wc`: `BUILT …, not run (… no WASI runtime on PATH …)`, exit 0 |
| DH-21 (A7) | A regression test for cross-package name capture | `2c9142b8`; #985, #996 | Ran: `probes/shadow` vets clean. `regressions/cases/post-review/d18-…`, `compiler/e2e_global_binding_effects_test.go` |
| DS-01 (A2) | A payload binder named like the binding it initializes | #833 | Ran: `shadow_same_type.oak` exits 0 at `--opt 0` to `3`; an assignment and a `return` form exit 0. `regressions/cases/dogfood-systems/f01-…` |
| DS-04 (B6) | `static_assert` under `oak prove` | #886 | Ran: `toplevel.oak` → `decided t: all 256 cases`. Requests R7 with it: a theorem that calls `size_of` is decided |
| DS-05 (C1) | Sum types and record equality in the bit-level decider | #1072, #1083, #1086, #1094, #1121, #1129 | Ran: `header_round_trip` decided (169 nodes); the four shapes of `01-wire/scratch` decided |
| DS-08 (A17) | `(section:)` keeps the object | `73e74e6f` | Ran: `.shared` is 32 bytes in the `freestanding/arm64` object at `--opt 0` to `3`; the stores are present (merged into one 8-byte store at `-O2`). The emitter adds `__attribute__((used))` |
| DS-19 (F3) | Function sections on the C lane | `73e74e6f`, #1064 | Ran: the Cortex-M3 object has 506 bytes of text (6,220), two defined functions, no `oak_deque_*`. `build_dead_strip_test.go` |
| DS-20 (C1) | Solver fallback and hints | #888 | Ran: default `oak prove ring` decides `slot_in_range` "by word-level normalization" |
| ECH-1 (A15) | The native lane builds functions that do not return | `4acf5757` | Verifier's row `optimizer` F8, fixed. Ran: `serve.oak`, a loop without exit, an unconditional tail call and `golden/tail_recursion_0_source.oak` build with `--native`; the last three with `--link oak`. `compiler/e2e_native_diverging_test.go` |
| ECH-5 (B3) | Hermetic theorem evaluation | #835 | Ran: the three theorems of `leak.oak` get one verdict (`open`, package state) with both solvers; two theorems on `main()` of `examples/modules` likewise. `125-verification.md` states it |
| ECH-8 (A14) | Positions and codes for syntax errors | #871 | Ran: `error[OAK-P1001]: one.oak:5:3: …` from a file and from its directory |
| ECH-10 (L2) | REPL directives out of the file grammar | #871 | Ran: `:exit` in a file is `OAK-P1003` |
| ECH-18 (B6) | The shipped protocol invariants decided natively and checked in CI | #862; #1072, #1083, #1086 (not bisected) | Ran: the four security test files give 16, 15, 9 and 12 decided and none open; `oak prove ./testing` lists 53 rows, all decided. `testing.yml:36` proves `examples/testing`, not the rest of `examples/` |
| ECH-15 b, c (T3) | `oak build -o x DIR` without `main`; `oak fmt` on an unparsable file | #869; not attributed | Ran: `OAK-C0201`; `oak fmt` exits 1 with "left alone: does not parse" |
| D11 (A13) | A record with a zero-length array field | #1084 | Ran: `OAK-R0305` from `vet` and `build`. `regressions/cases/post-review/d11-…` |
| D12 (A14) | A panic on `[4611686018427387904]Atomic[u8]` | #1104 | Ran: `OAK-R0306` from `vet`; `oak prove` on a file that declares it decides in 0.5 s. The general bound is D26, in flight |
| R2 | A second instantiation of a `[*]T` template | — | Obsolete: did not reproduce (the note) |

D1 to D8, D10 and D13 to D22 of the requests note are done by the note's own
record and the landed log; they were not run again here.

## 8. Not determined

- **The other lanes for the 25 example programs** (`--native`, `--link oak`,
  `--verified`, `core/wasm32`, `wasip1` executed, the interpreter): not run.
  A fresh native validation of the library-heavy examples took minutes of
  processor time each at the review.
- **The 441 tests of `examples/`**: listed with `oak test --list`, not run.
  So "test-only package" in 2.1 says what the entry is, not that it passes.
- **DH-03 on linux/arm64 and wasip1** after the path change `0b299995`: not
  run. The verifier ran the read-only open on all three hosts before it.
- **Which change widened N1**: bracketed between a compiler from before
  #835 and `7b04876e` (2026-11-29 11:31); not bisected, for want of a build.
  `c.borrow_mut[T]` was not tried. The tree's tests that write
  `c.own[f32](own4(), u32(4))` (`compiler/e2e_buffer_fields_test.go`) expect
  a front-end rejection and never reach C, so no test holds the shape.
- **R8**: needs the package author's measurement; not re-run.
- **Whether any fail-in-C marker of the emitter is still reachable**: the
  sites exist (about 45 in `codegen/`); no program run here reached one.
- **`spec/oak` under `oak prove`**: only `oak vet` was run on it here; its
  verdict counts belong to the prover's stream.
- **Whether the six simulation packages should build in an ordinary
  program** (they do now; ECH-11 asked for an Oak diagnostic): the consumers
  were built, not run.
