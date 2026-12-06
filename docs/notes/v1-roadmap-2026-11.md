# Oak v1: what remains

Opened 2026-11-28. Rewritten 2026-11-29 after a readiness review of
`specification`. The state of every item was taken again on 2026-12-01: the
first section below, the State columns of §3, the paragraphs dated
2026-12-01 in §4, and §5 are from that inventory. This note says what v1
is, what the review found, what must hold before v1.0 is tagged, and the
order of the work. It builds on the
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

## Where it stands on 2026-12-01

This section and the State columns of §3 were written from an inventory of
every item. Sixteen readers, one per part of a workstream, each took the
rows of §4 and the work items and open questions of its review reports,
found the state of each at `specification` @ `98c4b0fb3` by reading the
tree and by running the reviewers' programs with a compiler built from that
commit, and ordered what is left. The sessions that work on the prover, on
native validation and on the library each sent their own list of what is
open. The inventories are in
[v1-roadmap-2026-12/](v1-roadmap-2026-12/README.md); this note is their
summary, and where the two differ the inventory is the evidence.

**In short.** The compiler is nearer to sound than it was on 2026-11-28 and
much faster, the native prover decides more and has not been caught
settling a false theorem since the first re-run, and the standard library
has doubled. None of the nineteen gates of §3 holds yet. Four things decide
whether v1 finishes, and only the first is engineering.

1. **The work.** 1,042 entries were inventoried: 186 are done, 277 are done
   in part, 420 are open and 151 wait on a decision. What is left before
   v1.0 is about 320 small items, 230 medium and 45 large (the table
   below; an item that two streams list is counted twice).
2. **The decisions.** The questions of §6, of the reviews and of this week
   are 424, in 181 rows once merged. No row of §6 has an answer recorded.
   Every row of the language freeze waits on at least one answer, and so do
   the standard library's cut, the command line's contract, and how much of
   the Lean replacement v1.0 needs. §6 gives the order: ten first, in five
   sittings.
3. **A gate on commits.** Nothing gates `specification`. CI is stalled:
   each workflow's slot is held by a run that waits for a runner, a verdict
   arrives 9 to 24 hours late for about one commit in two hundred, and 646
   commits have landed since the last green run. The branch is unprotected
   and work lands by direct push from several sessions. The only checks
   that complete are run by hand by the session that merges fixes: the
   whole `compiler` package, the regression corpus, sweeps over the
   examples, and a differential that builds and runs 1,193 programs before
   and after a change. In four days that gate and the re-runs of the
   review's tables found five silent wrong values and a use-after-scope
   read that no test caught, and on one night direct pushes turned four
   tests red and removed, by accident, the link error that had kept a
   simulated entropy source out of a product.
4. **What v1 is to retire is growing.** `spec/lean` doubled in two days,
   from 11,261 theorems to 17,030. Five workflow jobs run TLC, Apalache or
   Stateright where three did, and 28 modules that exist only in TLA+ were
   added. The validator's hand-written instruction semantics grew by 1,500
   lines. Nobody owns workstream E, nobody is working on certificates for
   the verdicts that decide most rows, and only clause verdicts carry one.

| Workstream | Gates | Entries | Done | In part | Open | Decision | Left before 1.0 | Who is on it today |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| A. Language: types, patterns, syntax, arithmetic | G10, G12 | 85 | 31 | 18 | 29 | 7 | 29 S, 15 M, 5 L | the fix effort |
| A. Language: borrows, effects, memory, concurrency | G11 | 89 | 26 | 21 | 29 | 13 | 31 S, 19 M, 3 L | the fix effort |
| A. C backend, optimizer, pipeline | G10, G11, G12 | 93 | 31 | 21 | 18 | 22 | 26 S, 13 M, 2 L | the fix effort |
| A, R. Native lanes, Wasm, cross targets | G10, G11, G6 | 69 | 6 | 16 | 41 | 6 | 30 S, 15 M, 1 L | the native-validation session (the validator only) |
| B. The prover | G13, G14, G18 | 66 | 14 | 24 | 26 | 1 | 16 S, 20 M, 6 L | the prover session |
| C. Replacing Lean | G15, G14 | 96 | 14 | 16 | 47 | 17 | 17 S, 17 M, 7 L | the prover session (stage C1); nobody on C0, C3, C4 |
| D. Model checking | G16 | 38 | 2 | 8 | 17 | 10 | 6 S, 11 M, 4 L, 1 XL | nobody |
| E. Instruction models | G17 | 37 | 1 | 2 | 24 | 10 | 7 S, 5 M, 2 L | nobody |
| F. Performance | G9, G18 | 27 | 5 | 4 | 12 | 4 | 9 S, 10 M, 2 L | nobody (the two fixes landed) |
| L. The freeze | G19, G5 | 40 | 0 | 15 | 20 | 5 | 12 S, 10 M, 2 L | waits on the owner |
| S. Core and text library | G7 | 71 | 10 | 17 | 19 | 25 | 16 S, 16 M, 3 L | the library session (new packages) |
| S. Crypto, hosted runtime, networking | G7, G6 | 59 | 4 | 13 | 32 | 9 | 18 S, 13 M, 2 L | nobody |
| A, S, T. The reviewers' programs and the examples | | 65 | 17 | 23 | 23 | 2 | 20 S, 27 M, 3 L, 1 XL | the fix effort (the nine programs as a suite) |
| T. Command line, diagnostics, testing | G8, G5 | 73 | 13 | 24 | 30 | 6 | 28 S, 12 M, 1 L | the fix effort (diagnostics) |
| T. Modules, editors, documentation | G8, G5 | 76 | 11 | 34 | 26 | 5 | 32 S, 11 M, 2 L | the owner, by direct push |
| R. CI, releases, governance | G1 to G4 | 58 | 1 | 21 | 27 | 9 | 27 S, 17 M | nobody |
| **Total** | | **1,042** | **186** | **277** | **420** | **151** | about 320 S, 230 M, 45 L, 2 XL | |

Eight entries are obsolete or could not be determined. The streams count
alike but not identically: most list their reports' open questions as
entries, and the freeze keeps its questions in the register of §6.

**What is solid.** These held on every run made for this note.

- The safe subset as the red team attacked it: all 23 critical and high
  findings hold on the default build, under both sanitizer recipes, with
  `--native` and with `--verified`, and so do 129 of its programs on the
  default build.
- Verdicts: no false or trapping theorem of the review's battery is
  settled in any solver mode that runs, and the prover written in Oak never
  contradicts the Go one over 267 files of theorems.
- The cache in front of the front end noticed every one of 35 edits tried
  against it, and `--verified` no longer believes a verdict file that was
  edited.
- Speed, measured in instructions: start-up is 6% of what it was, a rebuild
  of an unchanged program costs 118 million where it cost 5 to 29 billion,
  a check of 8,000 functions is linear, and a native build of a call chain
  no longer explodes.
- Eight of the reviewers' nine real programs build and pass their tests,
  five of the workarounds they needed are gone, and more of their theorems
  are decided.

**What is not.** Each of these is assigned or is a decision of §6.

- A view of a block's local could be read after the block ended (found
  2026-12-01; undefined behavior in safe code). Closed the same day
  (#1200).
- A program built on a simulated entropy source or a simulated disk links
  and runs since `73e74e6f`.
- One of the nine real programs did not build (a call as an argument of
  `c.own`). Closed the same day (#1206). The fix effort's gate builds the
  nine before every merge now; nothing in the tree does yet.
- The networking library's critical finding (one idle client stops every
  server built on `http.serve`) was never re-run and is unchanged in the
  source.
- A law that `oak prove` refutes is still consumed by the build (Q37).

What to do, and in which order, is §5.

**Since the inventory.** Everything above is the state at `98c4b0fb3`.
By `e86656bcd`, in the morning of 2026-12-06, with a row in §8 for
each change that landed:

- **Wrong verdicts and wrong values were found in twenty-five classes
  on 2026-12-01, in five more on 2026-12-02, in nine on 2026-12-03,
  in four in the night after, in eighteen on the day of 2026-12-04,
  in fourteen in the night after that, in four on the morning
  of 2026-12-05, in six in its afternoon and evening and in two in
  the night after:
  eighty-seven. Sixty-nine are closed,
  and the verified miscompile is closed for the built program. Three
  are open in the prover and wait on the owner's word for branches of
  the prover session: the provers' half of the program's own `Result`,
  the prover written in Oak taking a name of the program for a
  builtin, and what is left of the miscompile's class. In the first
  and the third `oak prove` still decides a false theorem on the
  default path. One is a decision (Q66). Of the three of indexed sum
  types, found in the afternoon of 2026-12-03, two are closed: a
  zero value that is a variant the type excludes is refused
  (#1340), and a true theorem is no longer refuted with a value the
  type excludes, since the validator and the Go decider read what
  #1340 hands them (#1353). The third, a payload laid out at another
  type than the checker gave it, is closed for the built program
  (#1340) and for the provers (#1348: the instance is laid out,
  and judged, at the checker's type). Four are of operators over
  literals, found that evening by the tables of one change: a
  constant initializer that the C compiler evaluates by its own
  rules (300 where the language wraps to 44), an operator over
  literals in a body whose fold has no value, which is undefined
  behavior in the emitted C, a narrow sum that the native lane
  folds at the width around it (257 for 1), and a literal that no
  context types, compared past the range of `int` (true on one
  lane and false on another). All four are closed (#1354 and
  #1350). Four were found in the night of 2026-12-03 to 2026-12-04;
  all four are closed. They have
  one root,
  which two stops of a build found the same night share: a stage
  of the compiler knows a callee or a type by its spelling, where
  the checker had bound the name to something the program declares.
  The optimizer's identity rewrite removes an operand that traps;
  a local of function type named like a machine-sized integer type
  is called by every built program, where the checker and both
  provers read the conversion; an inferred local or list that
  holds a refinement declared under a builtin type's name is
  stored at the builtin's width (4294967303 is cut to 7, and 300
  to 44); and the borrow checker does not
  see a view in a payload whose type parameter is spelled like a
  type in scope, so that a function returns a view of its own local
  array and the program builds (closed by #1361, by #1374 for the
  second and the third, and by #1358). Eighteen were found on the
  day of 2026-12-04, by the tables of the changes that repair
  those four and by the two sessions beside the fix effort when
  they were asked about their side: fourteen are closed, two are
  in work and two wait on the owner's word. Seven are the native
  lane's: a
  conditional typed by its first arm, an operator typed by a
  literal on its left, a helper expanded without its result type
  (each 7 for 42 under a trusted caller), a refinement's value
  laid out as a sum type (a proven unit that is wrong at the
  boundary to C), and a refinement named like a conversion,
  lowered as the conversion, for which `oak build --verified`
  builds a wrong program with a `proven` verdict; and, found in
  the evening, a signed narrow value compared with a negative
  constant wrongly in a unit the witness check passed (1 for 42),
  and an integer literal converted to a float from its low 32 bits
  in a function with an effect, which the lane never verifies
  (-2.0 for 2^64). Two are the
  provers' Go half: a false theorem `decided` on the default path
  with both engines agreeing, where a constructor is read by its
  spelling, and another at `u128`, where a minus over a narrower
  operand is lowered at the operand's width. Eight are the front
  end's and the kernel emitter's: an arm of a match that the checker reports unreachable
  and does not check is the arm that runs when the scrutinee was
  assigned in between, and safe code reaches undefined behavior on
  the default build through it; the C emitter complements a
  widened operand at its own width (5 for the 64-bit value on the
  default build, where both provers decide the wide one); the
  lowering does not enter the body of a function literal (an
  inferred 64-bit local is cut to 32 bits on every build, and a
  trap is lost); the Metal emitter and the Lean extraction
  read a refinement's constructor by its spelling; the Metal
  realization of a kernel applies an operator at the type Metal
  gives its operands (the device has 4294967284 where the host
  has 8589934580); on the device a 64-bit index is cut to 32
  bits before it is checked (it reads element 1 where the host
  traps); two locals of a kernel are written as one name on the
  device (14 for 107); and a buffer of `Bool` has four bytes an
  element on the host and one on the device. One is the
  session's: a large unsigned value printed as a negative
  number. Fourteen were found in the night of 2026-12-04 to
  2026-12-05 and are the last of the list below: four are
  closed, six have a repair pushed for the next chain, one has
  a repair made, two are in work and one waits on the owner's
  word. Eleven of the fourteen have the root named above, a name
  read by its spelling where the checker had resolved it (in
  one the call is the compiler's own, in two what decides is
  the package the text stands in); two are a name of the
  program meeting a name it could not know of (one that the
  compiler declares, one that the C library defines); and one
  is the launch harness's own.** Not one was in the review's
  battery or in any
  test of the tree. Nine were found by comparing two implementations of
  the language on boundary or generated inputs, two by running what two
  changes had listed as left over, one by a rewritten twin of a
  program, thirteen by reading the compiler for one mistake after it
  had been seen three times (two parts of the compiler each keep a
  table from a name to a declaration, and the two disagree), three by
  the tables of generated programs that the repairs of those were asked
  to make, two by probes that followed from those repairs, one by the
  table of a change about shapes that stop in the C compiler, one
  by asking the owner of a repair for the hand-written body that the
  repair must refuse, three after the corpus was run as a whole on
  the native lane for the first time (two programs it refuses led to a
  theorem over an indexed sum type, and the first programs of the
  change that followed found the other two), four by the tables
  of a change that was asked about one refusal, an initializer the
  emitter cannot evaluate, and took every operator over literals to
  every lane, four by agents that were asked about a spelling:
  two by the one that holds the optimizer's rewrites to the
  checker's types, in its first hour, one by the one that was
  written for the second of those two, in its first table, and one
  by the agent of the layout of indexed instances, when it was
  asked whether any place of its change reads a call or a type by
  its spelling; and eighteen on the day of 2026-12-04: five by the
  rows of the table of 85,625 that the optimizer's change runs on
  every lane (four of them faults of the native lane, which no
  change of that lane had been looking for), two by the first
  table of the change those rows led to, two by the agent of the
  callee's change, one by the agent that was asked to check an arm
  the checker rules out, before its table, and two by the sessions
  beside the fix effort: the prover session when it was sent two
  rows of a front-end table, and the native-validation session
  when it was asked whether every path into its lowering passes
  its one check; and four in the evening: two by the agent of the
  complement's change, on a lane its assignment did not list (the
  Metal realization of a kernel), one by the fix effort, which
  built the program in which the verifier does not decide a shape
  that the native-validation session had read as a refusal, and
  one by the agent of the Metal change when it lowered its cases
  the way the census does; and two in the night, by the same agent
  in the first two programs of its next change, which asks what a
  kernel's names and its buffers are on the device; and fourteen
  in the night of 2026-12-04 to 2026-12-05: two by the sessions
  beside the fix effort, each from one agent's rows (the prover
  session from twelve rows that the default mode left open, the
  native-validation session when it was asked about the same
  name on its lane); six by the agent of the layout under a
  builtin's name, by reading the look-ups its table could not
  see, by running three readers it had listed as read and not
  run, in the rows of the changes that followed, and in modules
  written by hand; five by the agent of the Metal names, two in
  its own tables, one on a lane its table did not look at, and
  two in the first tables of its next change, which asks what
  the compiler's own text does beside the program's; and one
  by the audit of the callees that the stages behind the
  emitters read.
  - An integer converted to `f32` was rounded twice in the interpreter
    and in both provers: a false theorem was `decided` on the default
    path, and a global's initializer was emitted with the wrong constant
    (closed, #1221).
  - An operator with one `f32` and one `f64` operand was not widened on
    the native lane, and the validator's model made the same mistake, so
    **`--verified` built a wrong program with a `proven` verdict**
    (closed, #1229); the prover written in Oak had it too (closed,
    #1231).
  - The interpreter could not convert a `u128` to a float, so `oak vet`
    accepted a global that `oak build` refused (closed, #1240).
  - The Oak prover's lexer read an `f32` decimal literal through `f64`
    (closed, #1252).
  - **The default mode refuted a true theorem**, `is_normal(1.0e-40)`, on
    a row that no cross-check looks at; the validator's model also
    mistyped saturating and trapping calls (closed, #1256).
  - The Oak prover typed a conditional by its operands and not by its
    context (closed, #1257). Two more shapes of it, a conditional under
    a named conversion and a conditional of float literals beside an
    `f32`, on which `--solver self` decided false claims, were found
    and closed by the prover session (#1281, reported by it).
  - The Oak prover read an intrinsic called on literals at `f32` where
    the checker types it `f64`, so `--solver self --cross none` refuted
    the true `is_normal(0x1p-130)`; and it read an `f32` argument beside
    an `f64` in a float intrinsic (`copysign`, `total_order`, `fma`,
    `min`, `max`) as its bits and not as its value widened, so it
    decided a false theorem about `copysign`. The default mode said
    `open` on both (closed, #1262).
  - The interpreter passed an `f32` argument of `copysign` or
    `total_order` into the wider call as it was, so the default mode
    decided which NaN the widening yields, which the specification
    leaves open, and the built program contradicted the verdict. Found
    by the value differential once its operations were taken at every
    combination of argument types (closed, #1270).
  - **`oak prove` decided a theorem that the built program
    contradicted, on the default path.** A span over an array literal,
    `t: [*]u8 = [1, 2, 3]`, is passed to a function that stores through
    it. The interpreter copied the literal at the call and decided that
    `t[1]` is unchanged; the build stores through. The Oak prover left
    the theorem `open`, so nothing cross-checked the verdict. It was
    wider than that one shape: of 134 programs that differ from a twin
    only in naming the array, `oak prove` refuted 42 true theorems on
    the default path. Such a literal is one storage in the interpreter
    now, as it is in a built program (closed, #1277).
  - **A generic function declared inside a body was found by its name
    alone, on every lane.** It replaced a generic function of the
    package with the same name, even when nothing called it: `main`
    returned 2 where the source says 1. Two bodies that each declared
    their own both called the first, at one type. The interpreter, both
    provers and the build agreed with each other, so no comparison of
    lanes could show it. It is older than the review. A function
    declared in a body is kept under a name of its own body (#1269).
    Two shapes found after that were still wrong: a generic function in
    a body that calls a plain function of the same body, one that hides
    a function of the package, called the package's (1 where the source
    says 2); and one that calls a name under which a generic function
    is declared later in the body called that one (2 for 1). A name is
    read where it stands now (closed, #1285).
  - **A type declared twice in a file given alone was checked and
    proved with the second declaration and built with the first.** With
    `P` holding a `u8` and then a `u32`, `oak prove` decided that
    `300 / 256` through a `P` is 1, and the built program returned 0.
    The same file as the only file of a directory was refused
    (`OAK-M0103`): a file given alone did not reach the loader's check.
    Found by a twin that splits a file in two. A file given alone is
    held to that rule on every command now (closed, #1289).
  - **Thirteen more, found by an audit of every table that maps a name
    to a declaration. Eleven are closed, one waits for its other half
    and one is a decision.** An
    identifier carries no resolution: each part of the compiler looks
    the spelling up again, in a table of its own, or a pass writes or
    moves a name and it is looked up again where it lands. Eleven of
    the audit's programs were run again by the fix effort when it was
    made, and eighteen with the compiler of the stack that is in the
    gate: fourteen give what their source says, two are refused by a
    rule the specification states, and two were as they were, the
    deferred statement and the later function below. The later
    function is closed since (#1315).
    *The built program is right and the verdict wrong, on the default
    path*: an arm's binder with the name of a local, where a true
    theorem was refuted and a false one decided and the native lane
    refused the right program (closed by the prover session and the
    native-validation session, #1292 and #1296); the program's own
    `Result` with `Err` declared first (the emitter and the checker
    take `Ok`, `Err` and `Overflow` by name since #1305; the provers'
    half is on a branch of the prover session that waits for the
    owner's word. Until it lands fifteen pairs stay wrong in
    `oak prove`, while `oak run` and the built program are right. This
    note said "in the interpreter's lanes", which was too narrow: for
    an `Overflow` type whose `Overflow` variant is not the first,
    **both engines of the prover take the variant by position and
    agree, so the default mode refutes the true theorem and decides
    the false one**, and nothing cross-checks it; with a third variant
    first in `Result` the default mode refutes the true theorem; with
    `Err` first the Go side is wrong and the default mode says `open`.
    Found by the agent of the battery's fifth round and run by the fix
    effort; by the prover session's run its branch has no wrong row of
    270); a function declared in a body after its use (closed for a
    plain name, #1285, and under the name of a float intrinsic,
    #1315: with a `min` declared in a body after the function that
    calls `min`, `oak prove` decided a false theorem and refuted the
    true one while every built lane was right, because the
    interpreter's intrinsic stepped aside for whatever the body had
    bound by the time the call ran. A function of a body under an
    intrinsic's name takes its internal name before the body is read:
    38 generated programs that had both verdicts wrong on the default
    path are right).
    *The built program is wrong*: a helper that declares a function is
    inlined, and the caller's later call finds the helper's (22 for 21
    on the C and native lanes, where `oak prove` says 21; closed,
    #1299); a file given alone that declares `utf8__valid` replaces the
    runtime's validator (0 for 1; closed, #1302, which reserves `__`
    in a file given alone as it is in a package, and gives the code the
    compiler writes a door of its own, `--generated`); an instance of
    a generic function whose
    symbol is a builtin's spelling (44 for 7 on the C lane; closed,
    #1306, which gives an instance a name no source can spell).
    *Every lane agrees on a value the source does not give*: a function
    of a body named like an instance (101 for 1), an inferred binding
    named like a builtin, and a function named like a refinement, which
    is refused now (closed, #1306); an operator's function hidden by a
    function of the body (100 for 3), a lifted literal and a moved
    literal (closed, #1299: a pass that writes or moves a name keeps
    what it meant, and a check after the last pass fails closed when a
    scope finds another declaration); and a deferred statement copied before a `break` under a
    binder of the name it reads, which is a decision (Q66). And one
    native program did not return, a function named like a generated
    label (closed by the native-validation session, #1297). The audit's
    report and its 123 programs are outside the repository (row A18).
  - **Found on 2026-12-02: a call in an imported package reaches the
    program's own function.** A method-style call in an imported
    package takes the root package's function of that name (50 for 3 on
    every lane), a plain call of a name the package does not declare
    finds the root's, and a root function spelled like a float
    intrinsic is what the intrinsic's call means in every imported
    package, the standard library included: with
    `abs: (x: f64): f64 = 0.0` in a program that imports `math`,
    `math.exp(0.5) > 1.6` is false in the built program and refuted by
    both provers. Every lane agrees, so no comparison shows it. Of 49
    such reaches in a generated table the tip lets 40 pass `oak vet`.
    The method-style call is repaired (#1305), and so is the rest
    (closed, #1307): a package never names a declaration of the
    package that imports it, and what a spliced library file takes from
    the language is not the program's declaration of that name (with a
    generic `is_nan` of the program's, the testing library's own check
    was wrong on every lane, in a file given alone and in a
    directory).
  - **Found on 2026-12-02: the checker let a `u64` into a `u8` field.**
    A record field's value was looked up by its spelling as a type
    before it was read as a binding. With a parameter `u8: u64` and
    `P: type = struct { x: u8 }`, `P { x: u8 }` passed `oak vet`, and
    the C lane, the native lane and `oak run` gave 44 for 300; with the
    parameter under any other name the program is refused
    (`OAK-T1101`). The provers say `open`. Closed (#1305).
  - **Found on 2026-12-02: the prover written in Oak takes a name of
    the program for a builtin.** Its parser skips a top-level
    declaration outside its subset, and its serializer looks a call up
    among the parsed functions and then falls through to the builtin
    tables. With `is_nan[T]: (x: T): Bool = true` and nothing else in
    the file, the built program calls the function;
    `oak prove --cross none` and `--solver self --cross none` refute
    the true `is_nan(0.5)` and decide the false twin, and the default
    mode says `open`. The same holds for a skipped declaration spelled
    like `len`, `view`, `span`, a conversion or `assert`, and for a
    program's own binding named `arm64` with a function named like an
    instruction. Found by the agent that repaired the package reach and
    by a probe the prover session proposed; run by the fix effort.
    Repaired on a branch of the prover session, which waits for the
    owner's word.
  - **Found on 2026-12-02: a verified miscompile, and a privileged
    instruction from ordinary source.** A sum type's method named like
    a member of a compiler-known library, called on a binding named
    like the library: `fn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }`
    and `arm64.rev32(x)` where `arm64` is a local of type `Arm`. The
    checker rewrites a method-style call on a record into a plain call
    and leaves a sum type's method call dotted with its resolution set;
    five readers written in Go, four in the validator and one in the
    native lowering, then match `arm64.<member>` by spelling alone. On
    the tip `oak build --native` realizes the caller as the instruction
    with a `proven` verdict and the program gives 1 for 42; **every
    prover mode, the default included, refutes the true theorem and
    decides a false one**; and a method named like a barrier or a
    system-register write is emitted as that instruction (one case ends
    in an illegal instruction). The C lane is right. Found by the
    prover session from a probe of the fix effort's, run by the fix
    effort and reproduced by the native-validation session. Repaired on
    the same branch of the prover session (a resolved method is never a
    library call), accepted by the owner of the native lane, with the
    library's count of verdicts and the instruction-form census
    unchanged; it waits for the owner's word. What ends the kind is the
    first piece of row A22: the checker records on a call that it is a
    library call, and every reader requires the mark. **The mark
    landed** (#1322): in every tree a lane reads a call carries it
    exactly when a checker typed it as a member of a compiler-known
    library, or when a pass wrote it after the checker as a call of the
    library; where the native lane reads there are 1,551 library calls
    in 4,017 lowered bodies, none without the mark and none marked
    through a binding (run by the fix effort on the stack that holds
    the readers). **The readers that require it landed too**: those
    outside the native lane (#1324) and the native lane's seven
    (#1328, the native-validation session's, gated on the fix effort's
    stack). Run by the fix effort on the tip that holds them: the
    fifteen programs of a generated table that gave 1 under `--native`
    with a `proven` verdict give 42, and so do the probes. **The
    miscompile is closed for the built program. In the prover the
    class is still open**: the Go side is right where it takes the
    theorem, since it lowers through the same readers; the default
    mode says `open` where its two engines disagree, and **still
    refutes the true theorem and decides the false one where the Go
    side declines**, as with a `u32` parameter, which is not
    enumerated ("lowered and decided in Oak; the Go decider does not
    take it"); the prover written in Oak is wrong alone. The prover
    session's branch closes that (its run: no wrong cell of 528 over
    the table, where the tip has 11), changes three files of the Oak
    prover and two tests, and waits on the owner's word.
  - **Found on 2026-12-02: the effect analysis reads a spelling.** A
    function with `forbids { Memory.Allocate }` that calls
    `c.borrow[0](x)`, where `c` is a local record whose field `borrow`
    holds functions and the one called declares
    `effects { Memory.Allocate }`, passes `oak vet`. With the local
    named `t` the same program is refused (`OAK-E0103`: the effects of
    a call through a value are not known). `effects { }` and a field
    named `borrow_mut` the same. The analysis took the spelling for
    the library's form and charged nothing. Found by the agent that
    wrote the checker's mark, in the table of programs it was asked to
    make; run by the fix effort on the tip. The same reading by
    spelling stopped that call with two arguments in the C compiler,
    refused a method named `disown` that moves nothing, and left the
    order of two calls to the C compiler. Closed (#1324): the readers
    outside the native lane ask the mark. Run on the tip: the three
    programs are refused as they are under any other name, the call
    with two arguments builds, and the method is accepted.
  - **Found on 2026-12-03: a method declared in a body beside the
    package's.** With a method `get` of a sum type in the package and
    a method of the same receiver and name declared inside a
    function's body, a call in that body is the package's method in
    the built program and the body's in the interpreter: the C lane
    and `--native` gave 40 for the call, and the default mode and
    `--solver go` decided that it is 2 and refuted that it is 40.
    `oak vet` accepted the program. The specification does not say
    what a method declared in a body is (Q69). Found by the agent of
    #1332 in its table of generated programs; run by the fix effort on
    the tip before the repair and after it. Closed for the built
    program (#1332): a call that names a method of a body is refused
    by `oak vet` and by every build (`OAK-C0304`), so no lane builds
    the program the provers read. The provers and a session still call
    the body's method.
  - **Found on 2026-12-03: the validator proved a hand-written vector
    store at the wrong elements.** The verifier's model of a vector
    store through a derived span logged the write at the root span's
    index. Against an Oak body that takes `part = subslice(s, 1, 5)`
    and stores a vector at element 0 of `part`, a hand-written unit
    that stores at element 0 of `s` was "proven equal to its Oak
    body", and the right store was a mismatch. Hand-written units
    only: no unit of the library has the shape, and the lane could not
    emit it. Found by the native-validation session when the fix
    effort asked for the bodies that its repair of the seam checker
    must refuse; its test holds five bodies (its runs). Closed
    (#1336).
  - **Found on 2026-12-03: a theorem over an indexed sum type is
    judged over variants the type excludes.** With `Int: i64 =>
    Expr[i64]` and `Flag: Bool => Expr[Bool]` no value of `Expr[i64]`
    is a `Flag`: the checker refuses to construct one (`OAK-T0302`)
    and warns that a `.Flag` arm is unreachable. `oak prove` and
    `oak prove --solver go` refute the true theorem
    `(e: Expr[i64]) { value(e) == 1 }` with the counterexample
    `e.tag=1`, the tag of `Flag`, when the match writes that arm or a
    wildcard arm with another value, and the same for the instance as
    a field of a record; for a false theorem the verdict is right and
    the counterexample is the excluded tag. The lanes are not
    involved: no program can make the value. The instance reaches the
    stages behind the checker without saying which variants it has,
    and the validator and the Go decider take the tags from one
    place. Found by the fix effort from two programs of the corpus
    that the native lane refuses for the same cause (below); run on
    the tip. Closed (#1340 and #1353): the declaration of an
    instance says which variants it excludes
    (`ast.ADTVariant.Excluded`, set from the judgment that refuses
    the construction), and the validator and the Go decider leave
    such a variant out of a tag's domain; an instance with no
    variant left has the empty domain. The seven theorems of the
    corpus that were in its ledger are decided, and the thirteen
    cases that stated no native lane build there, with the two
    programs of the corpus that the lane refused.
  - **Found on 2026-12-03: the zero value of an indexed sum type can
    be a variant the type excludes.** Storage declared without an
    initializer holds the first variant with a zero payload
    (`30-adts-patterns.md` §2). With a third variant `Id: T =>
    Expr[T]`, an array `a: [2]Expr[Bool]`, a local or a field of a
    record without a value holds an `Int`, which `Expr[Bool]`
    excludes: a value the type does not have, made without a
    constructor. A match on it with the two arms the checker asks for
    ends the built program in a trap (`oak build`, `oak run`), and
    **`oak prove` and `--solver go` decide a theorem about it**; with
    every arm written, the arm the checker calls unreachable is the
    one that runs. `oak vet` accepts both. Found by the agent of the
    change above in its first programs; run by the fix effort on the
    tip. Closed (#1340): such a declaration is refused on every
    command (`OAK-T0303`), for a local, a field, an element, a
    payload and a binding of the package. What the zero value of such
    an instance is goes to the owner (Q71).
  - **Found on 2026-12-03: a payload laid out at another type than
    the checker gave it.** `Rel[A, B]` with `Both: B => Rel[A, B]`
    and `Swap: A => Rel[B, A]`: for `Swap` at `Rel[u8, i64]` the
    checker types the payload from the equations of the variant's
    result, `i64` (`30-adts-patterns.md` §9), and the instance's
    declaration substitutes by the declaration's positions, `u8`.
    **`oak build` and `--native` give 44 for a payload of 300**; the
    native units are `proven`, since the body the validator is handed
    has the payload a byte wide; `--solver go` decides that it is
    300, and the default mode says that theorem is open and refutes
    that it is 44. The C compiler says "implicit conversion from
    'int' to 'u8' changes value from 300 to 44" and the build goes
    on (Q70). `oak vet` accepts. Found by the same agent; run by the
    fix effort on the tip. Closed for the built program (#1340): an
    instance whose variant has two payload types is refused on the
    compiled lanes (`OAK-T0304`). `oak prove` and a session keep the
    program, **and there the class is open and wider than it was
    written down**: the instance's declaration carries the payload
    by position, and the interpreter's zero value and the deciders'
    domain are read from it. Found by the agent of the layout change
    in its first half hour, and run by the fix effort on the tip and
    with #1340: `oak prove` says `decided every_small` for a claim
    over every `Rel[u8, i64]` that `.Swap(300)` refutes, on the
    default path, and `--solver go` decides the claim and its
    counterexample in one run; both provers refute a true theorem
    with `r.Swap=256`, where the payload is a `u8`; and for storage
    declared without a value both decide that the payload of
    `Rel[[2]u8, [4]u8]` has two elements, where the checker types it
    `[4]u8`. On the tip before #1340 that last shape was a read past
    the payload in the built program: `s[63]` of a `[64]u8` laid out
    as a `[1]u8`, which `oak vet` accepted and the sanitizers stop.
    Laying the instance out at the type the checker gave closes all
    of it (#1348). It is not a change of the layout
    alone: every judgment that pairs the declaration's parameters
    with the instance's arguments by position has to follow, and
    two were found only when the layout did (the value types and
    the borrow storage: with the first version of the change a view
    in a moved payload escaped the borrow checker, and the change
    was taken out of the gate for it). Its second version repairs
    each, puts `derive`, the layouts of the API snapshot and the
    interpreter's zero payload on the same rule, and holds a
    register of the 58 places that read an instance's arguments and
    32 pairs of programs. Closed (#1348). Whether the
    representation follows the typing is the owner's (Q71).
  - **Found on 2026-12-03: a constant initializer that the C compiler
    evaluates.** The emitter folds the initializer of a top-level
    binding to a constant, and one it does not fold it wrote into the
    C as an expression, which C evaluates by its own rules:
    `x: u128 = u128(u8(200) + u8(100))` is 300 in the built program
    at every level, natively and under `oak run`, where the sum wraps
    to 44 in a function of the same program and `oak prove` and
    `--solver go` decide 44. The same for a `Bool`. The C compiler
    prints nothing. By its agent's table of the tip, 234 of 1,960
    emitted initializers are C expressions and 35 rows have the
    wrong value (26 of `u128`, 9 of `Bool`). Found by the agent of
    the change about an initializer the emitter cannot evaluate; run
    by the fix effort on the tip. Closed (#1350): no operator of
    an initializer is left for the C compiler.
  - **Found on 2026-12-03: an operator over literals in a body is
    left for the C compiler, and where its fold has no value the C
    is undefined.** `7 / 0` in a function is emitted as C's `7 / 0`:
    the program returns 206 at `--opt 0` and 42 at the other levels
    and under `oak run`, where the language traps; the native lane
    and the provers are right. **Safe code reaches undefined behavior
    on the default build.** By the same agent's table of 721 rows of
    operators over literals in a body, each on ten commands, 206
    rows are undefined behavior in the emitted C (184 a division or
    a remainder by a literal zero, 22 a minus over the least value),
    35 give a wrong value on the C lane at every level, and on 59 a
    prover decides a theorem that a built program contradicts (58 on
    the C lane, 1 natively); the C compiler printed on 222 rows that
    built. Run by the fix effort on the tip. Closed (#1350): such
    an operator goes through the total helper of its type, as an
    operator over variables does.
  - **Found on 2026-12-03: the native lane folds a narrow sum at the
    width of the operator around it.** With a `u8` sum as the right
    operand of a `u16` operator and literals at the call, the lane
    builds 257 for 1 in a program whose caller is trusted; where the
    verifier can read the caller the build is refused. From the same
    table; run by the fix effort on the tip. Closed (#1354): the
    lane folds an operator over constants at its own type. Of 72
    constant calls over every pair of widths, from a verified
    caller and from a trusted one, 20 had another value before.
  - **Found on 2026-12-03: a literal that no context types is held
    to the range of `int` under an arithmetic operator only.** Such
    a literal is an `int` (`25-type-inference.md` §3a). Under a
    comparison or a minus the C lane reads it as a C `long`, the
    interpreter in 64 bits and the native lane in 32:
    `4294967295 > 0` is true on the C lane and under `oak run` and
    false natively, and `oak prove` and `--solver go` decide that it
    is true. Both answers of Q4 refuse the program. No program of
    the tree has the shape (its agent's sweep of 3,218 targets).
    From the same table; run by the fix effort on the tip. Closed
    (#1350): the existing `OAK-T1501` wherever the checker types a
    literal `int`.
  - **Found on 2026-12-04: the optimizer's identity rewrite removes
    an operand that traps.** A type may be declared under a
    primitive type's name (Q74). With `u8: type = u16 where value >
    5` the call `u8(0)` is the checked construction of the
    refinement, and 0 is outside its predicate: `f: (x: u16): u16 =
    x + u8(0)` traps. The pass that rewrites `x + 0` to `x` knows
    the zero inside a constructor of a machine integer type by the
    callee's spelling and removes the call: **the build at every
    level, the native build and `oak run` give 42 for `f(42)`**,
    where all five trap with the rewrites off; `oak vet` accepts;
    `--solver go` refutes the theorem with "the body traps", and
    the default mode says `open`. The same for `x * u32(1)`. Found
    by the agent of the change that holds the optimizer's rewrites
    to the checker's types, in its first programs; run by the fix
    effort on the tip. Closed (#1361): a rewrite leaves a part in
    the place of the whole only where the checker gave both one
    type, and what it removes is a constant by what the checker
    bound it to; the rewritten program is checked again, and a
    failure of that check is the compiler's own (`OAK-I0001`). A
    table of 105,348 generated rows holds the rule in the tree,
    and 85,625 of them ran on every lane.
  - **Found on 2026-12-04: a callee named like a machine-sized
    integer type is one thing to the checker and the provers and
    another to every build.** `uint: (u32) -> u32 = seven` in a
    body, then `x + uint(5)`: the checker binds the call to the
    builtin conversion, and both provers follow it; the C emitter
    never wrote `int`, `uint` or `uptr` as a conversion (what they
    lower to is Q4) and falls through to the name in scope, so
    every built program calls the local, and `oak run` does. **`oak
    prove` and `--solver go` say `refuted calls` and `decided
    constructs`, and the build at every level, natively and under
    `oak run` exits 42, which is the call: a decided theorem that
    the built program contradicts, on the default path.** The same
    for a parameter of function type, a local whose type is
    inferred and the binder of a match arm; with a binder named
    `u8` or `i64` every lane reads the constructor. With no
    declaration of the name at all, `x + uint(5)` passes `oak vet`
    and stops in the C compiler ("call to undeclared function"),
    and `x + uint(0)` builds only because the rewrite above removes
    the call. Found by the same agent; run by the fix effort on the
    tip. Closed (#1374: the C emitter takes the callee from the
    checker's binding and refuses where it has no C; by its
    agent's table of 1,493 rows on every lane, 130 built another
    value and 452 stopped in the C compiler, and none does).
  - **Found on 2026-12-04: storage that holds a refinement declared
    under a builtin type's name has the builtin's width.** `uint:
    type = u64 where value > 5`; in a body `y := uint(x)` and then
    `u64(y)`. The checker gives `y` the refinement's type; the
    lowering and the emitter spell that type by its name and read
    the spelling back as the builtin: `u32 y =
    oak_refine_oak_uint( x )`. **For 4294967303 the build at every
    level, the native build and `oak run` give 7, and `oak prove`
    and `--solver go` decide that the value is kept and refute that
    it is cut**, on the default path. An inferred local is cut
    under `int`, `uint` and `uptr` and comes back as another value
    under `ptr`. The elements of an inferred list are cut under
    eighteen names, every integer width but `i64`, the floats,
    `byte` and `rune` among them, and come back as another value
    under `i64` and `ptr`: with `u8: type = u16 where value > 5`,
    `a := [u8(seed), u8(seed)]` stores 300 in a byte and every lane
    gives 44. No written position is reached, by its agent's table
    of 1,350 rows: an annotation spelled like a builtin type names
    the builtin, and the refinement's value there is `OAK-T1101`.
    Found by the agent of the change about the callee, in its
    first tables; both programs run by the fix effort on the tip.
    Closed with it (#1374: one rule says how a checked type is
    spelled for storage, and the lowering and the emitter ask it).
    In the body of a function literal it needed the lowering's
    change too (#1365): with either alone such a local was still
    cut.
  - **Found on 2026-12-04: a view escapes the borrow checker through
    a type parameter spelled like a type in scope.** A type
    parameter may take the name of a builtin type, and inside the
    declaration the name is the parameter: `Plain[u8, B]: type =
    | Hold: u8 | Other: B`. A
    function that returns a `Plain[[]u16, u32]` holding
    `.Hold(view(&a))` of its own local array is accepted by
    `oak vet` without a diagnostic, and **the build at every level,
    the native build and `oak run` give 42 for a read through the
    view of a frame that has returned: safe code reaches undefined
    behavior on the default build.** With the parameter named `A`
    the same text is `OAK-B0109` on every command. The judgment
    that asks whether a type holds a borrow gets the payload as the
    primitive type and looks at no argument. Two more judgments
    read the payload that way, by its agent's first table of 92
    pairs, of which 16 differ, all at a sum type. Storage declared
    without a value whose zero payload is outside a refinement is
    accepted where the control is `OAK-T0602`: the built program
    holds a 0 where the type says at least 1, and both provers
    decide a theorem over every value of the type that the stored
    value refutes. And storage of a function without a value is
    accepted where the control is `OAK-T0801`: the program calls it
    and ends on a signal on every lane. The same holds for a
    parameter spelled like a struct or a refinement that the
    program declares (`Taken: type = struct { x: u32 }`, then
    `Plain[Taken, B]`): where a payload's type is resolved for
    these judgments, the builtin spellings and the declared types
    are asked before the declaration's own parameters. The chapters
    say that Oak has no shadowing (`83-modules.md` §3.4 and §7) and
    the checker accepts both names (Q74). The value-type and the
    recursion judgments see the parameter, a generic record and a
    generic function are read right, and a constructed payload, the
    provers' domain and `size_of` are right on every lane. Found by
    the agent of the layout of indexed instances, when asked whether
    its change reads a type by its spelling; the three programs run
    by the fix effort on the tip. Closed (#1358): a payload's type
    is resolved by the
    declaration's own parameters first, by its agent's tables of
    899 pairs over 29 spellings and of 153 pairs over the types
    that take the parameter as an argument; and it refuses one
    form, a record applied to such a parameter in a sum type's
    payload (`Hold: Box[u8]`), since a record's instance is named
    by the spelling of its arguments and the two cannot be told
    apart there (`OAK-T1003`).
  - **Found on 2026-12-04: the native lane types a conditional by
    its first arm.** `c ? n | x` with `n: i32` and `x: i64` is
    lowered at `i32`: the `i64` arm is cut to 32 bits and
    sign-extended. A function whose body is the conditional is
    right; the expansion of a call with literal arguments and a
    local declared with the conditional are wrong. With a verified
    caller the build is refused; **with a trusted caller the
    program is built and gives 7 where the C lane gives 42.** Found
    as a refusal by a row of the optimizer change's table and as a
    value by the native-validation session; run by the fix effort
    on the tip. Closed (#1367): the conditional has the type every
    arm widens into. Thirteen rows of another table that the lane
    refused (an operator over a conditional of a narrower and an
    `i64` arm) are proven on the tip now and give the checker's
    value.
  - **Found on 2026-12-04: the provers' Go half reads a constructor
    by its spelling.** With `u8: type = u32 where value > 5` and
    `f: (x: u32): u32 = u32(u8(x))` the lowering gives the call the
    builtin's width: **`oak prove` says `decided` for the false `x
    <= 5 || f(x) < 256` and `refuted` for the true `x <= 5 || f(x)
    == x`, with both engines agreeing, on the default path**; every
    build gives `f(300) == 300`, and the twin under another name is
    right. Three more sites: a constructor over a constant index is
    read as the constant (a body that always traps is `decided`),
    the same at `u128` in `prove/`, and a parameter annotated with
    the name takes the refinement's predicate as a hypothesis
    (`decided` on the default path from `u32` up). Found by the
    prover session when it was sent two rows of a front-end table;
    run by the fix effort on the tip. Open: the half in `asm/` is
    repaired (#1368; with it alone the default mode says `open`
    where it decided); the
    half in `prove/` is on a branch of the prover session and waits
    on the owner's word.
  - **Found on 2026-12-04: the Metal emitter and the Lean
    extraction read a refinement's constructor by its spelling.**
    A kernel's `u16(u8(x[gid]))` under that refinement is emitted
    as `((ushort)((uchar)x[gid]))`: the host build stores 300 and
    the device 44 (run through the tree's own harness by the
    change's agent; the emitted text read by the fix effort on the
    tip). The Lean extraction writes `(x.toUInt8).toUInt32` for
    `u32(u8(x))`, well typed and without the predicate, and a
    theorem that is false of the program holds of the extracted
    definition (the text read on the tip; not checked in Lean).
    Found by the agent of the callee's change. Closed with it
    (#1374): Lean asks the binding, Metal refuses the construction
    (`OAK-K0101`).
  - **Found on 2026-12-04: `--verified` built a wrong program,
    proven, for a refinement named like a conversion.** With
    `u8_trunc_u32: type = u32 where value > 5` and `f: (x: u32):
    u32 = u32(u8_trunc_u32(x))` the native lane lowers the
    construction as the truncation and the verifier reads the Oak
    body the same way: **`oak build --native` and `oak build
    --verified` say `asm unit main: proven` and the program gives
    7, where the C lane and `oak run` give 42.** The lane's one
    check for a refinement named like a primitive held the scalar
    names only. Found by the native-validation session when it was
    asked whether every path into its lowering passes that check;
    run by the fix effort on the tip. Closed (#1368): the check
    takes every name the lane reads as a builtin;
    by its sweep of 1,399 names declared as a refinement none is
    proven and each gives the C lane's value.
  - **Found on 2026-12-04: a proven unit of the native lane is
    wrong at the boundary to C for a refinement's value.** The
    lane laid a value of a refinement out as a sum type of one
    variant (two words) where the C backend passes its base, and
    the verifier read the same shape: `pub second: (g: S, x: u64):
    u64 = x` with `S: type = u64 where value < 4` is **`proven`,
    and the program gives 1 where the C lane gives 42.**
    `--verified` refuses the program. Found by a row of the
    optimizer change's table; read by the native-validation
    session; run by the fix effort on the tip. Closed (#1369): such
    a function is left to C; 18 other kinds of
    type through the boundary both ways give C's value. The layout
    was wrong over a 64-bit base, where the parameter after the
    refinement was read one register late, and happened to be C's
    over a base of 32 bits or less; the rule leaves both to C until
    a refinement is laid out as its base. It costs the library
    nothing and the corpus four proven and two trusted units in
    six programs.
  - **Found on 2026-12-04: the native lane types an operator by a
    bare literal on its left.** `q := 7 | x` over a `u64` is
    computed at 32 bits; the unit is `trusted` for its inferred
    local, and the program gives 7 where the C lane gives 42. The
    optimizer's repaired rule exposes it for `0 | (c ? x | y)`,
    which the tip removes. Found by the same table; run by the fix
    effort on the tip. Closed (#1370): a literal operand has its
    peer's type.
  - **Found on 2026-12-04: an arm of a match that the checker
    reports unreachable is not checked, and it can be the arm that
    runs.** The checker types no arm that its narrowing rules out
    or that earlier arms cover (`OAK-T0203`, `OAK-T0202`), so
    anything may stand there: with a call of an undeclared function
    in it `oak vet` accepts, every build stops in the C compiler
    and both provers decide the program's theorem. And the
    narrowing of a scrutinee survives an assignment to it: in `o ?
    .Some(k) => { o = .None; o ? .Some(j) => j | .None => k / z }
    | …` the inner `.None` arm is reported unreachable, is not
    checked, and runs. **A division there is written as C's: the
    program exits 0 at `--opt 0` and 1 at `--opt 1` and `2`, traps
    natively, and the sanitizer reports undefined behavior; a view
    of a block's local read there after the block has ended gives
    42 on the C lane and 0 natively, and the sanitizer reports a
    stack-use-after-scope.** The same match with one arm is
    accepted as exhaustive and traps. Found by the agent of the
    callee's change (the unchecked arm, by its sweep of the tree's
    emitted C) and by the agent that was given it (the assignment,
    before its table); run by the fix effort on the tip with the
    controls and under the sanitizers. Closed: every arm is checked
    (#1359; no program of the tree changes its
    verdict), and narrowing ends where the name may change (#1363:
    an arm does not narrow a name its body assigns, stores through
    or takes the address of, nor a binding of the package where
    the body calls a function, and a copy that took the narrowing
    with its value is held to the same rule; it refuses no program
    of the tree, and the finer rule is Q75). One arm is still
    unread: that of a variant an instance of a generic function
    excludes.
  - **Found on 2026-12-04: the C emitter complements a widened
    operand at its own width.** `plain: (c: Bool, n: u32, m: u32):
    u64 = ^(c ? n | m)`: the checker records `u64` for the `^`, and
    the emitted C is `~(c ? n : m)`, a complement of C's `u32`.
    **`oak build` at every level and `oak run` give 5 where the
    native lane and a session give the 64-bit value, and both
    provers decide the wide one.** By its agent's table of 4,876
    accepted rows it is the complement alone (48 rows); minus, the
    shifts and the infix operators go through helpers that convert
    their arguments. Found by a row of the optimizer change's
    table; run by the fix effort on the tip. Closed for the C
    lanes (#1366): no operator is applied at C's type for its
    operand. No program of the tree changes a value; the WASI lane
    had the C emitter's value and follows it; the direct Wasm lane
    refuses a conditional whose arms widen. The Metal realization
    had the same fault (below).
  - **Found on 2026-12-04: at `u128` the provers' Go lowering
    applies a minus or a complement at its operand's width.** For
    `wide: (c: Bool, n: u8, m: u8): u128 = -(c ? n | m)` **`oak
    prove` and `--solver go` say `decided` for the false `wide(c,
    n, m) < 256` and `refuted` for its true counterpart**, where
    every build shows the opposite; a call widened on its return
    is negated the same way. Below 128 bits nothing is wrong.
    Found by the first table of the change above; read by the
    prover session; run by the fix effort on the tip. Open: on a
    branch of the prover session that waits on the owner's word.
  - **Found on 2026-12-04: a session prints a large unsigned value
    as a negative number.** `g: (n: u64): u128 = n` answers `-6`
    for 18446744073709551610, and a session's `assert_eq` says
    `got -6` for such a `u64`; the value is right and what is
    shown is not. Found by the same table; run by the fix effort
    on the tip. Closed (#1364): one spelling of
    an unsigned value for the session and the assertion's message,
    and decimal digits for a `u128` in a built program's message.
  - **Found on 2026-12-04: the lowering does not enter the body of
    a function literal.** An inferred local there gets no
    annotation and is declared `i32` in the emitted C: `g := fn(q:
    i64): i64 { r := q; r + 1 }` **gives 7 for 42 on every build,
    natively and under `oak run`, and both provers decide that the
    value is kept**. An index wider than 64 bits is cut before its
    bounds check, so the index 2^64 + 1 reads element 1 where the
    same body in a function of the package traps. No function
    literal of the tree has such a body. Found by the agent of the
    callee's change behind a row another agent had sent it; run by
    the fix effort on the tip. Closed (#1365): the lowering enters
    a literal's body as it enters any body. 410 rows of 29 bodies
    in 15 places a literal can stand are held to their twins, and
    a test holds that no declaration of the corpus or the library
    is left without its annotation.
  - **Found on 2026-12-04: the native lane expands a helper without
    its result type.** A `pub` helper with a `u128` or `uint`
    result and a literal body counted as "a small helper over
    aggregates" (any type name the lane cannot place was taken for
    a record's), and `H() > 3` became two literals compared signed
    at 32 bits: 7 where the C lane gives 42, in a unit the
    verifier trusts with the words "its width is unknown". Found
    by the same table; read and repaired by the native-validation
    session; run by the fix effort on the tip. Closed (#1371). A
    unit whose type or width the verifier does not know is still
    to be left to C, not built and trusted.
  - **Found on 2026-12-04: the Metal realization of a kernel applies
    an operator at the type Metal gives its operands.** Under a
    store into a `u64` element, `y[gid] = (n > m ? n | m) + (n > m
    ? n | m)` with `n, m: u32`: the checker records the sum at
    `u64` and the C realization calls the helper of that type; the
    emitted Metal is the plain `+` between two `uint`. **The device
    gives 4294967284 where the host gives 8589934580**, and
    likewise for `-`, `*` and the complement; a difference of two
    `u8` conditionals under a conversion to a float is -2 on the
    device and 4294967294 on the host. `oak test` reports it where
    a test launches the kernel on both; a launch on the device
    alone has the narrow value and no word. By its agent's table,
    81 of 2,078 kernels. Found by the agent of the complement's
    change, on a lane its assignment did not list; run by the fix
    effort on the tip. Closed (#1373: a conditional and a block
    are written at the type the checker recorded; of 2,078
    generated kernels the device had another value than the host
    in 81 and has it in none; no kernel of the tree changes its
    text).
  - **Found on 2026-12-04: on the device a 64-bit index and a
    window's bounds are cut to 32 bits before they are checked.**
    `y[gid] = x[i]` with `i: u64` at 2^32 + 1 **reads element 1
    with no fault where the host traps**; a window of 2^32 + 1
    elements is a window of one, and a window at 2^32 a window at
    0. No access leaves the buffer: the cut index is the one that
    is checked. **The tree's own device check cannot see it**: `oak
    test` replays on the device only a launch the host finished
    (Q76). Found by the same agent in the first rows of its table;
    run by the fix effort on the tip's code, on the host and on
    the device. Closed with the one above (#1373: an index, a
    start or a count of 64 bits is fitted to 32 before the check
    and raises the fault of its place where it does not fit; of
    ten launches on which the host traps the device finished six
    with no fault, and finishes none).
  - **Found on 2026-12-04: the native lane compares a signed narrow
    value with a negative constant wrongly, in a unit the witness
    check passed.** A folded negative constant was the immediate
    of a comparison at `i8`, and at `i16` for the sixteen
    constants that fit a shifted immediate, where the register
    holds the value extended by its sign: `a == (3 - 7)` was never
    true. Where the verifier reads the unit it refused the build
    (six rows of the optimizer change's table). In a loop whose
    count is a parameter the unit is only witness-checked, and
    **`oak build --native` gave 1 for 42 with every other lane and
    both provers at 42**; `--verified` refused it. The witness
    passed because it draws a function's inputs from one fixed set
    of nineteen values, 0 to 81, whatever the parameter's type: an
    `i8` is never negative in a witness, and no constant of the
    body is drawn. Found by the fix effort from the
    native-validation session's reading of the refused rows; three
    tables of 557 loops over negative, large and edge values, in
    units the lane does not prove, found nothing else. Closed
    (#1372). The witness draws the type's edges and the constants
    a comparison reads since #1375, with a line that says how many
    were not drawn; it moves no verdict of the library or the
    corpus, and for 21 witness-checked units of the library, whose
    parameters are spans and records, the verdict is still
    agreement on the fixed set.
  - **Found on 2026-12-04: the native lane converts an integer
    literal to a float from its low 32 bits read as signed.**
    `f32_round_u64(18446744073709551614)` is -2.0 natively where
    the interpreter and the C lanes give 2^64; `f64_round_u64` of
    2^63 is 0. The lane typed a conversion's operand by the
    target, and a literal under a float target had no type but its
    spelling's. Where the verifier reads the unit it refuses the
    build. **In a function with an effect the unit is never
    verified, the build succeeds and the program prints the wrong
    float.** Right for a literal under 2^31, a negative one, a
    typed local and a global constant. Found by the agent of the
    Metal change when it lowered its cases the way the census
    does; run by the fix effort on the tip and on the chain's
    merge. Closed (#1377: a named conversion's operand has the
    type its name states).
  - **Found on 2026-12-04: two locals of a kernel are one name on
    the device.** The Metal emitter writes a name that Metal
    reserves with `_` after it and does not ask whether the kernel
    has that name: `class_` and, in a block inside its scope,
    `class` are both written `class_`, the inner declaration hides
    the outer one, and `class_ + class` is 14 on the device where
    the host has 107. The same for `n_len_` and `n_len`, since a
    buffer's length is written with that ending. `oak vet` passes;
    `oak test` reports it where a test launches the kernel on
    both, and a launch on the device alone has the wrong value and
    no word. The C emitter is right for such a pair: it puts its
    prefix on every name that already starts with it. Found by the
    agent of the Metal change in the first program of its next
    one; run by the fix effort on the tip's code. Closed (#1387:
    every name the program chose is written under the emitter's
    prefix, and a test holds that two names are never written
    alike).
  - **Found on 2026-12-04: a buffer of `Bool` has four bytes an
    element on the host and one on the device.** The C
    realization's `Bool` is an enumeration, the host hands its
    memory to the device as it is, and the kernel is declared over
    Metal's `bool`: with `x = [true, true, false, true]`, `len(x)`
    is 16 on the device, a read of the second element is false,
    and four stores into a span of `Bool` land in the four bytes
    of its first element. No access
    leaves the buffer: the length the device checks against is the
    count of bytes. For a `Bool` scalar the two sizes are compared
    and the launch is an error; for a buffer nothing compares
    them. By its agent's table of 94 rows `Bool` is the only type
    that may cross whose two sizes differ. No chapter says what a
    `Bool` element is at that boundary (Q78). Found by the same
    agent in its second program; run by the fix effort on the
    tip's code. Closed (#1387: the device reads the layout the
    host's realization has, from one table that the emitter, the
    runner and the launch harness ask).
  - **Found in the night of 2026-12-04: the provers read a field
    written with a builtin type's name as the declaration under
    it.** Beside `int: type = u32 where value > 5`, a record with
    a field `f: int` and the theorem `r.f > 5`: the checker and
    every build read the field as the builtin, and `oak prove`
    decided the theorem in both modes, by the refinement. Found by
    the prover session from twelve rows of a front-end table that
    the default mode left open; run by the fix effort on the
    tip's code. On the tip since #1386 and #1384 that row is
    refused by `oak vet` and every build (`OAK-R0305`) and left
    open by both modes, and a field written `u8` beside a
    refinement under `u8` is refuted in both modes as the
    checker's reading is (run by the fix effort). **For a
    parameter it is open on the tip**: beside `int: type = u32
    where value > 5`, `h: (x: int): Bool = x > 5` gives false
    for -3 in every build, and `oak prove` decides `h(x)` for
    every `x` in both modes, by word-level normalization, while
    it refutes the same claim closed at -3 in the same run (run
    by the fix effort on the tip's code). By the prover
    session's table of 134 programs on the tip (a refinement
    declared under `int`, `uint`, `uptr` or `u128`, the name
    written in seven positions) the default mode gives 74 wrong
    rows, `--solver go` 65 and `--solver sat` 61, and none with
    its branches. Its second face is open too: the default mode
    refutes a true theorem for a parameter written `u128` beside
    a refinement declared under that name. Both wait on the
    owner's word (branches of the prover session).
  - **Found in the night of 2026-12-04: a proven native unit laid
    such a name out as the declaration.** The same name on the
    native lane: a unit with a `proven` verdict that places a
    value of the builtin at the declaration's size. It was met
    again twice the same night through text the compiler
    generates: the data of a protocol (`held: [2]bf16` beside
    `bf16: type = u8`: 7 for 42 natively in five rows, a trap in
    seven, an end on a signal in one, of eighteen) and a record a
    derive reads (7 for 42 in sixteen rows). Found by the
    native-validation session; the two other roads by the tables
    of two changes; each run by the fix effort with the tip's
    compiler and with the chain's. Closed (#1384: the lane asks
    the builtin first and leaves a body that holds such a value
    to the C backend).
  - **Found in the night of 2026-12-04: on the device a function
    of the program under a float intrinsic's name is the
    intrinsic.** `min: (a: f32, b: f32): f32 = a + b + 100.0`
    called in a kernel: the host stores 105.25 and the device
    2.25, in 34 of 66 rows of its agent's table. The Metal
    emitter decided a call by its spelling. Found by the agent of
    the Metal names; run by the fix effort on the tip's code.
    Closed (#1387: the emitter reads the checker's binding in one
    function, held by a test over the package's sources).
  - **Found in the night of 2026-12-04: the TLA+ module of a
    protocol admits a refinement's set for a payload written as
    the builtin.** `oak protocol --tla` looks a payload's type up
    among the program's declarations first. Found by the agent of
    the layout under a builtin's name; run by the fix effort on
    the tip's code. Open: a repair is pushed for the next chain
    (#1391).
  - **Found in the night of 2026-12-04: a function value named
    like a macro of the C library is replaced by the macro in
    every C build.** A local, a parameter or a binder of function
    type named `putchar_unlocked`, called by its name: the built
    program writes a byte and exits 5 where its twin exits 6, and
    a function that declares `effects { }` performs the effect.
    Two more forms: an object-like macro that is another plain
    identifier makes two variables one (2 for 1), and a record
    declared before a header that the emitted C includes late is
    read after it at another layout (22 for 21). On the host
    18,866 names of the headers in 20 positions: 99 cells build
    with another value and 27,265 stop in the C compiler. Found
    by the agent of the Metal names on a lane its table did not
    look at; run by the fix effort on the tip's code. Open: a
    first change is pushed for the next chain (#1393: a call
    through a value is written so that no macro takes it, and
    every header comes before the program's first line); the
    second form waits for a second change, and whether every
    variable is written under the emitter's prefix is the
    owner's.
  - **Found in the night of 2026-12-04: the interpreter decides
    whether a call is the library's by the scope the call runs
    in.** That scope also holds what the body around a function
    declares below it, so `arm64.rev32(y)` beside a later local
    is the local's method for the interpreter: in 15 rows `oak
    prove` decides, in both modes, a theorem that every build
    contradicts. Found by the audit of the callees that the
    stages behind the emitters read (71 places in ten passes, 31
    of them unsafe); run by the fix effort on the tip's code.
    Open: a repair is pushed for the next chain (#1394).
  - **Found in the night of 2026-12-04: a name bound by a match
    takes the C type of a declaration under a builtin's name.**
    Beside a struct, a sum type or a type that is another type
    declared under `u8`, a binder over a value of the builtin is
    declared at the declaration's C type: 7 for 42 on every lane,
    with both provers deciding 42. Found by the agent of the
    layout under a builtin's name by reading the look-ups, in a
    position its table had no row for; run by the fix effort on
    the tip's code. Closed (#1386).
  - **Found in the night of 2026-12-04: a Launch target with an
    empty span fails for a kernel that is right on both sides.**
    The runner binds sixteen bytes for an empty buffer and handed
    all sixteen back, so `oak test` reported a divergence of its
    own making ("span z has 16 bytes on the device, 0 on the
    host"). Found by the agent of the Metal names; run by the fix
    effort on the tip's code. Closed (#1387: a span comes back at
    the length it was handed).
  - **Found in the night of 2026-12-04 to 2026-12-05: a derive
    reads a builtin type's name as the declaration.** Beside
    `f32: type = struct { }`, `derive.equal` over a record with a
    field `f32` is accepted where it is refused without the
    declaration (`OAK-M0203`), and the function it writes compares
    nothing for that member: records with 1.25 and 1.5 are equal
    on every lane, and `derive.equal` over `u8` beside `u8: type
    = struct { }` says 3 is the same as 4. The provers agree with
    the build, on the wrong function. Of 1,192 rows of its
    agent's table 97 are accepted where the same program with the
    declaration under a name of its own is refused. Found by that
    agent in a reader it had listed as read and not run; run by
    the fix effort with the tip's compiler and with the chain's.
    Open: a repair is pushed for the next chain (#1390).
  - **Found in the night of 2026-12-04 to 2026-12-05: a call the
    compiler generates is captured by the program's
    declaration.** `derive.reserved_zero` writes the zero of a
    field `u8` as `u8(0)`; beside `u8: type = u16 where value >
    5` that call constructs the refinement, whose guard traps on
    0: `oak vet` accepts and the program traps on every lane,
    where its twin gives 42; both provers refute the theorem. A
    protocol beside a refinement under `u32` is refused at the
    protocol's declaration for the same reason. In the table of
    every name that the generated text of 26 programs writes, a
    refinement is the one declaration that captures: the checker
    asks for a refinement's construction before every builtin
    form. Found by the agent of the layout under a builtin's name
    in another change's rows; run by the fix effort with the
    tip's compiler and with the chain's. Open: a repair is made
    (the compiler marks the calls it writes and the checker does
    not ask that question of them); with it the default mode of
    `oak prove` still refutes the theorem, by a reader of the
    native lane's lowering that takes a call for a construction
    by its name, for which a change of that lane is made too.
  - **Found in the night of 2026-12-04 to 2026-12-05: a name the
    compiler declares is one a program can spell.** The host form
    of a kernel makes a local that crosses a barrier private to
    each lane under the name `oak_priv_<name>` and counts lanes in
    `oak_lane`. A kernel with a local array of its own named
    `oak_priv_v` takes the host form's stores: 1 for 42 on the C
    lane, under `oak run` and natively, where the device is
    right; with a local named `oak_lane` the built program does
    not end. `oak vet` accepts both. Before the check such a
    meeting is a refusal in generated text (946 rows of its
    agent's table); after the check nothing refuses. Found by the
    agent of the Metal names in the first table of its next
    change; run by the fix effort on the tip's code and on the
    chain's. Open: in work (every name a pass declares is to be
    one no token of a program can be).
  - **Found in the night of 2026-12-04 to 2026-12-05: the
    interpreter reads `name[i]` as a variant of a type.** Where a
    type of the program has the name of a parameter or a local
    and the index is a name, the interpreter's index place asks
    its table of declared types before the scope. `oak vet`
    accepts and every build is right; `oak prove` refutes a true
    theorem in both modes and a session answers with another
    value: 319 rows of 676 differ from their twins in each prover
    mode and in the session, 58 of them another verdict in the
    default mode. A program need not write the name as a value:
    a derive beside `dst: type = i64` is enough, since its
    generated text has a parameter `dst`. Found by the agent of
    the Metal names in the same table; run by the fix effort on
    the tip's code. Open: a repair is pushed for the next chain
    (#1396: the checker records what an index expression is and
    the interpreter reads the record).
  - **Found in the night of 2026-12-04 to 2026-12-05: one text
    has two verdicts by the package it stands in.** The module
    pass renames an identifier that spells a declaration of its
    package to an internal name before the checker, in every
    position, and asks no builtin. So a field written `u8` beside
    a refinement declared under `u8` is the builtin in the root
    package (`OAK-T1501` for 300) and the refinement in a package
    that is not the root or under a selective import (accepted,
    42 on every lane). `oak mod api` printed such a record at the
    builtin's size where the built program had the
    declaration's. `20-types.md` §11.0c states one rule. Of
    11,545 rows of its agent's table, 3,561 are refused where the
    same module with the declaration under a name of its own is
    accepted, and 1,641 are accepted where that one is refused.
    Found by the agent of the layout under a
    builtin's name under three rows of another table; run by the
    fix effort with the tip's compiler and with the chain's.
    Open: a repair is pushed and being completed (#1395).
  - **Found on 2026-12-05: a `try` over the package's own
    `Result` is refused outside the root.** `Result[T, E]: type =
    | Ok: T | Err: E` and a `try` in a function that returns it:
    accepted as one file (42) and `OAK-M0401` in a package that
    is not the root, in a nested module of one file and under an
    import, since the lowering of `try` looks for `Result` by its
    spelling after the module pass has renamed it. 285 of 750
    placed programs change their verdict, and the package's own
    directory given to a command accepts what the root that
    imports it refuses. The same reading by spelling after the
    module pass was found in a protocol's fallible transition
    and in a derive's `Ordering`. Found by the agent of the
    layout under a builtin's name in a hand module; run by the
    fix effort with the tip's compiler and with the chain's.
    Open: in work.

  On the default path of `oak prove` a false theorem was `decided` in
  the first class, the tenth, the twelfth, the binder's and the later
  function's, and a theorem that the built program contradicted in
  the method of a body. A false one still is decided in four: the
  program's own `Result`, the
  sum type's method named like an instruction, a constructor that
  the provers' Go half reads by its spelling (the forty-fifth
  class, with both engines agreeing), and a minus or a complement
  over a narrower operand at `u128` (the fifty-second); it was
  decided for an instance of an indexed sum type whose payload a
  result moves until #1348. A theorem that the
  built program contradicts was decided for the zero value of an
  indexed sum type until #1340 refused the declaration and for
  operators over literals until #1350, and, where the provers
  followed the checker and a build did not, for a callee and for
  storage named like a builtin type until #1374 (the forty-first
  and forty-second), for the complement of a widened operand
  until #1366, for an inferred local of a function literal
  until #1365, and for a field written with a builtin type's
  name beside a declaration under it until #1386 (the
  sixty-second, where the name is a field's: such a record is
  refused now, or read as the checker reads it; where the name
  is a parameter's a false theorem is still decided, in both
  modes). A
  true one was
  `refuted` in the fifth, the tenth, the binder's, the later
  function's and the class that reaches an imported package, where the
  built program was wrong with the verdict, and still is in those two,
  in the forty-fifth and fifty-second, at `u128` beside a refinement
  declared under that name (the sixty-second's second face) and where
  a type of the program has the name of a parameter or a local (the
  seventy-third: the provers decide by the interpreter); for a
  value that an
  indexed sum type excludes it was until #1353, and for a payload
  that a result moves until #1348;
  and in the ninth a claim that the specification leaves open was
  settled. In the other classes that reach the prover its two
  engines disagreed and it said `open`.
- **What holds them now**, each in the tree: a suite that evaluates
  every builtin scalar operation at boundary inputs on ten lanes
  (#1259), at every combination of argument types the checker accepts
  since #1276 (938 operations, 97,413 rows: it found the second, the
  third and the ninth class first, and shows every one of the first
  nine but the sixth, which is not about one operation); a generated
  differential of the native validator's model against the interpreter
  (#1256, scalar expressions), and one of the prover written in Oak
  against the interpreter over the same generated bodies (#1275, the
  prover session's: 388,780 rows, none settled wrongly); the battery of
  false theorems in every solver mode, 477 cases with true twins that
  may never be refuted (#1216, #1222, #1233, #1268, #1294, #1311,
  #1327), which a release now depends on (#1217; since #1302 it holds
  a case whose right outcome is a refusal, and has seven; the classes
  closed since #1311 are in it since #1327, each pair wrong on a
  compiler from before its repair; the three classes that are open
  cannot be in it, and their nineteen pairs are kept outside the tree
  for the changes that close them); and twins
  (#1274): 593 of the differential's
  programs, each held to copies rewritten in ways the language says
  keep their meaning (2,276 copies, by seven rewritings). The twins are
  the check for a mistake that every lane shares, which no comparison
  of lanes can show: 24 of the 30 twins that differed in the first
  round were the eleventh class and agree since #1269, and a twin that
  splits a file in two found the twelfth. The second round landed
  (#1291): twelve more rewritings and the session as a second lane,
  3,823 twins of 610 programs, and 4,390 of 682 on the tip. Its ledger
  has 35 lines on the tip. Three are on the build lane: a package
  binding with an inferred type read from above it, which is refused
  (Q62), and a span of the package declared below the function that
  hands it on, twice, which the borrow checker refuses. A `return` in
  a bare block was the fourth and is accepted since #1312. Thirty-two
  are on the session lane, which reads a body
  written by indentation and a branch on its own line otherwise than a
  file is read (the decisions are listed in #1291). What no rewriting
  reaches, twins cannot find: the audit's thirteen were found by
  reading, and three classes of 2026-12-02 by tables of generated
  programs around a repair. Since 2026-12-03 two more suites are in
  the tree. The sweep of the catalogs (#1331) holds a generated
  program for each of the 256 members of `simd` and `arm64`, called
  on boundary inputs, to one value on the C lane at three levels and
  under the sanitizers, in a session, in both prover modes and on the
  native lane where it lowers the member (262 programs and 116 laws;
  by its agent's runs no two lanes differ and no verdict is
  contradicted by a built program). And a test reads the C emitter's
  source and holds every place where it fails closed to a record
  (#1332): the 59 names it writes, the 15 errors it returns and the 4
  refusals of the C stage around it, each refused first by a check
  with a code, or reached by no program, or open with its reason.
  Eight were open, five are since #1333, and the number may only
  fall. **On 2026-12-03 the corpus was run as a whole on the native
  lane for the first time**, by the fix effort. The differential runs
  `oak build` at its defaults, the corpus's native lane runs for the
  cases that state a native line, and the gate's Linux pass built
  the C lane, so nothing had executed what the native lane emits for
  Linux. Of the 704 programs the differential holds as built,
  `--native` for linux/arm64 builds 701 and all 701 give the
  recorded result (2,593 bodies proven, 18 witness-checked, 202
  trusted, 224 left to the C backend), and `--native --link oak`
  builds 343 and all give it; on the host the same. Three programs
  are refused with "disagrees with its Oak body" where the C lane
  builds them: a store of a sum-type value through a span parameter,
  which the native-validation session read as its verifier's model
  and repaired (#1347), and two matches on an indexed sum type (the
  classes above), which build since #1353. The pass is a step of
  the gate now. So is what the C compiler prints for the
  differential's programs: none of the 704 draws a line from it,
  and the program of the wrong payload did. On its first run in a
  chain the native step met **a build that does not end**: the
  lane's verified path doubles its work with each conditional of two
  paths in one function (0.3 s at 4, 3 s at 8, 8.5 s at 12, 30 s at
  16, measured by the fix effort), and a case of the corpus that
  #1335 adds, with 90, was stopped at fifteen minutes and 5.7 GB,
  where the C lane builds it in half a second. By the
  native-validation session's measurement the cost is in the trap
  obligation of the unit: each trap's path holds a fact for every
  guarded return it passed, the proof splits on each, and the
  allowance counts what it reads and not what it builds, so nothing
  bounds the sum and the verdict stays `proven` for as long as the
  build runs. Repaired (#1356): the flag of a joined return was held
  twice at each return, so the terms the verifier decided doubled.
  The flag is built once, a trap's end is tried over the whole path
  before the path is split at its conditionals, and the walks of one
  proof share what they normalize. Sixteen returns take 5.7 s where
  they took a minute, and the case with 90 builds with its two units
  proven, in eight to ten minutes at 3.1 GB, and gives its recorded
  result (the fix effort's runs beside a running gate, for
  linux/arm64 and on the host). What is left is polynomial and held
  by no counter, so the gate builds that case once in every chain,
  one process under limits, with its time and its peak beside the
  chain's lines.
- **Two ways for safe code to reach undefined behavior on the default
  build are known, both found on 2026-12-04 and both with a repair
  that is a pull request**: a view of a local array that leaves
  its function in a payload whose type parameter is spelled like a
  type in scope (the forty-third class above, #1358), and an arm
  of a match that the checker reports unreachable and does not
  check, which runs when the scrutinee was assigned in between
  (the fiftieth, #1359: C's own division, and a read through a
  view of storage whose scope has ended). An operator over
  literals whose fold has no value was the third and is closed
  (#1350, the thirty-seventh). A read past the payload of an
  indexed instance was found on 2026-12-03 and is refused since
  #1340 (the thirty-fifth). #1200
  closed the ways known on 2026-12-01. On the native lane `proven`
  needs the machine code to trap exactly where the Oak body traps
  (#1215).
- The fix effort's gate is in the tree (#1213): the result differential,
  1,272 programs each held to a recorded result and none refused by the C
  compiler, and the reviewers' nine programs. Since noon the gate also
  runs the differential's programs on linux/arm64 in a container (640
  programs; one differs from the result recorded on darwin, a double
  free through an extern) and the Wasm lanes of the lane matrix over 733
  programs (six differences, each of the target or of the test host).
  Since the evening it runs every package of the repository whole: the
  root package (420 tests) and 54 packages it had never run (31 have
  tests, and all pass). One test is skipped by name: it needs the
  verified native build of the Oak solver, which does not finish here
  (below). A pass takes two hours and twenty minutes on this machine.
  Eighteen commits of other sessions landed between the start of the
  last one and the landing of what it gated, so the tree that was
  gated is not the tree that lands: each change is merged onto the
  newest tip and rechecked there before it lands. No job runs any of
  it. Since the morning of 2026-12-02 the differential is the first of
  the long steps (it takes three minutes, and it stopped a stack of
  three changes ten minutes into its gate: one of them had added
  fourteen cases without recording their lines), and the census of
  instruction forms (#1298) is a step of its own. **The disk filled at
  14:21** (164 MB free; the cache of another project's build tool grew
  by 30 GiB in the day): the gate was stopped in its whole-package
  step, three sessions freed their scratch, and it was resumed for the
  52 tests that had no result or had met the full disk and for the
  steps that had not started. The whole `compiler`
  package runs second since noon: on one stack it failed five tests
  that no branch's own filtered run had reached, seventy minutes into
  the gate. The gate's bottleneck is the disk of the one machine,
  between 1.4 and 5 GiB free all day: one chain waited 33 minutes for
  it, and a landing check lost an object of the shared build cache to
  the trimming that keeps the disk from filling. It fell to 268 MiB at
  18:06, with three agents waiting since 16:12 to compile, one of them
  with 2,400 lines no compiler had seen. That evening the owner cleared
  caches and the sessions removed the worktrees that were done (174 to
  25): 77 GiB are free, and the disk is not the bottleneck now. The
  chain of that evening held six changes at once: 1,334 programs in
  the differential, 2,435 tests of the `compiler` package and 436 of
  the root, 4,288 twins, 688 programs on linux/arm64. It stopped
  after a minute on its first start: a merge of the tip that an agent
  had made by text, without a build, left one package with a function
  declared twice. A merge that was not built is not a head.
- **The gate passed over 222 tests by their name from its first day,
  and one of them failed on the tip for a day and a half.** Every step
  skipped the tests with `Lean` in their name, because those that
  build Lean cannot run in a worktree. Half of them are pure Go and
  hold what the compiler extracts to committed Lean files.
  `TestLeanStdlibExtract` failed from #1306 (2026-12-02) to #1344:
  six extracted files of the library no longer matched what the
  compiler emits (an instance's new name), and ten hand-written proof
  files named the old definitions, so the proofs of the library's
  sort, search, dedup and slices were about text the compiler no
  longer emitted. Found by the native-validation session, confirmed
  by the fix effort, repaired by renames (#1344; `lake build` clean
  by that session's run). The gate runs the 222 with the Lean
  toolchain out of reach since: 111 pass and 111 skip themselves.
  Its runs still leave out about thirty `OAK_REQUIRE_…` switches that
  only CI's formal job sets, the tests that skip themselves on this
  machine (the formal Sail lane, 132 subtests; one Wasm runtime), and
  two files behind a build tag. Every change that renames what the
  compiler emits owes the extraction tests. **A second gap of the
  same kind was found the same night** by an implementer that ran
  the packages its branch had not: the gate left the package
  `spec/lean` out of its steps by name, and its two tests, the
  custody of the 42 embedded Lean sources, have failed on the tip
  since a direct change of 2026-12-01 added theorems to one of them
  without moving the pin (#1176). The gate runs the package since,
  with the two as known failures; the pin says that the closure was
  built and audited, so its repair is for a session that can build
  Lean: the native-validation session moved the two pins after
  `lake build` of the closure and a reading of the 46 added lines
  (#1345, which passes the gate), and it is held for the owner,
  since the pins stand under "Reviewed source identities". Each of
  the tip's 110 packages is now run by one step.
- **The machine has no limit on a process, and the system cleans
  the gate's scratch.** That night one `oak vet`, run by another
  session with a compiler older than #1335 on a corpus case that
  #1335 added, held 129 GB of memory, and swap took the disk from
  28 GB to 7 GB free in twelve minutes. `ulimit` cannot cap memory
  on this host, and the resident size of that process was 1.3 GB.
  Every command of a table or a sweep now runs under a wrapper
  that reads the footprint and stops the process group. An hour
  earlier the system's cleaner of `/private/tmp`, which removes
  files older than three days in the hour after midnight, had
  taken 4,851 of 9,112 files from one of the gate's trees and two
  scripts that a running chain calls: its sweeps step printed "No
  such file or directory" and went on, and was run again when the
  chain had ended. The chain now gives what it needs a new date
  before it starts, stops at once when a script is missing, and
  counts a sweep without a result as a failure.
- **What the gate met in the night of 2026-12-03 to 2026-12-04.**
  From about 02:30 until before 05:00 the host held every freshly
  built program six to eight seconds before its first run: a wait
  for each program, not a queue. The steps that build and run
  thousands of programs would have passed their limits, so the
  gate runs twelve of them at once and the twins have 150 minutes.
  `oak test`'s liveness limit, two seconds of wall time, fails
  under such a wait; a deadline that fails in a chain is read by
  running the test again by itself on the chain's tree, with the
  wait measured in the same hour. When five sessions then ran
  twelve jobs each, the load on sixteen processors reached 400:
  an agent runs six at most since, and nothing in bulk beside the
  gate's two whole-package steps. **The sweeps of the gate showed
  what a change's own table could not**: the table of #1343 held
  the tree's one-file programs, and the sweep of every file and
  directory found an example it refuses that stands beside two
  other files (below); a step whose differences are counted and
  not read would have passed it. **And a chain that passed every
  step but one test landed nothing**: three changes that meet in
  files the gate cannot merge were stacked by their authors, each
  on the one below, and went through together; the one test that
  failed, where 2,501 of the whole `compiler` package passed, was
  the first change's; and a stack lands whole or not at all.
- **What the gate met on the day of 2026-12-04.** The stack went
  through again and one test failed again, of another layer: a
  change that repaired an example had been run by the names of its
  own tests, and a test of the `compiler` package read that
  example by its path. A change to an example, a case or any file
  that tests read by path now owes a search of the tree for the
  file's readers. The three layers below did not stand on that
  layer and landed; the rule of the night, that a stack lands
  whole or not at all, holds for a failure in a layer the others
  are built on. Landing a stack has a cost of its own: once the
  layer below is squashed onto the tip, the next conflicts with it
  in every file both changed, and each was merged to the tree the
  chain had gated, checked against it, and rechecked on the tip
  before it landed. The gate builds once in every chain the native
  case of ninety conditionals that its Linux step leaves out for
  its time (388 s and 3.1 GB), since a counter holds only the
  doubling that was repaired. The host held fresh programs four
  to six seconds again from about 14:00, and the tables of the
  changes in work were paused for it, since a row run under such
  a wait can show a timeout that is not the program's. The disk
  fell from 24 GB to 8 GB free in eighteen minutes of one chain;
  the shared build cache was trimmed by age, and one session's
  scratch had held 23 GB. **Most of the day's twelve classes were
  found by tables that were made for something else**: the
  optimizer change's table of 85,625 rows on every lane found
  four faults of the native lane and one of the C emitter, and
  each question put to a neighbour ("does your side read a name by
  its spelling", "does every path pass your one check") found a
  class within the hour.
- **What the gate met in the evening of 2026-12-04.** The chain of
  the native lane's four failed two tests of the whole `compiler`
  package and passed every other step it ran. The two held an
  instance that takes a refinement as a unit of the native lane,
  which the third of the four leaves to C, and no name pattern of
  that session's own gate reached them; they were repaired in the
  test file (each program stands twice: with a record, where the
  instance is a unit and the names are held, and with a
  refinement, where what is left to C is listed). **The host checks
  every new executable before its first run one at a time, about a
  quarter of a second each: one queue for the machine.** Twelve
  fresh programs started together came back a quarter of a second
  apart, and what a job waits is the queue ahead of it; a second
  run of the whole `compiler` package beside the gate's takes half
  of the gate's. Since then no change runs the whole package, the
  strict corpus or the full differential on its own branch: the
  chain is that run, for a stack of changes that their authors
  have merged on each other, and a change's own gate is what
  launches no fresh program or a handful (the suites in process,
  its tests and cases by name, and the readers of what it moves,
  found by what they read and not by a name). The chain of the
  evening held thirteen changes, eleven of which had not been run
  through the whole package, and all thirteen landed; the one
  after it holds nineteen. Before each, the fix effort ran what no
  author had run on the new cases: their twins, which found two
  that differed (a transformation's added function was written
  with `u32` and is ill typed in a program that declares a name
  under that spelling: the suite's fault, repaired in the suite),
  and the census of instruction forms with its switch on, which no
  author's run of that package had turned on. One test of the root
  package failed in the chain of thirteen and is no change of
  theirs: `oak prove --timeout` left a scratch directory of its
  build when the limit expired as the build stage began. A
  directory was made and recorded for removal in two steps, in
  nineteen places of the commands; shown without timing by a test
  that holds the command between the two, 42 of 48 rows left their
  path. Repaired (#1376: a path is made and recorded in one step
  under the supervisor's lock, and a command that has begun to end
  makes none; three places that made scratch and recorded nothing
  are recorded; 150 rows over 21 places hold it without timing).
  The two places of `prove/` wait with the prover session's
  branches. A commit's author
  identity is checked before every push.
  **The gate itself had a hole, found that night**: the parts of
  the whole `compiler` package and of the root package ran, in
  every chain, as background lists of a shell, which start with
  the interrupt ignored. Four subtests that end a command's
  programs by an interrupt said so and skipped, and a subtest's
  skip is in no count. It was found by the agent of the change
  about the programs a command starts, whose own rows at that
  signal would have skipped in the next chain. The dispositions
  are set back before a test binary runs, a skip for that reason
  is printed, and the four pass on the tip.
- Programs that passed `oak vet` and failed in the C compiler: function
  values (#1228: 151 of 434 generated programs did, none does),
  identifiers outside ASCII (#1223), and a conditional, a match or a
  block used as a container where it stands (#1234: indexed, sliced,
  measured or stored through) are closed. A store into a value that has
  no name is refused where code is generated (`OAK-T1106`) and runs in
  the interpreter, until Q60 is decided. A function declared in a body
  under the name of a builtin is the function called (#1269): before
  it 464 such names called the builtin, 3 stopped in the C compiler and
  22 names of primitive types called the constructor.
- What v1 is to retire is counted by a command, with a dated record
  (#1210, [retirement-counts.md](retirement-counts.md)).
- The commonest fallback diagnostics have registered codes (#1219), and
  the front end's cost is held by counters with a baseline in the tree
  (#1225).
- The parser has limits (#1220): 1,024 levels of nesting, 100,000
  operators in a row, 32,768 early returns in a row, 20 syntax errors a
  file. Two megabytes of `[` are a diagnostic and no longer the end of
  the process. They are limits of the implementation (Q61).
- **What the gate met in the night of 2026-12-04 to 2026-12-05.**
  Two chains were lost before one passed, each to tests of the
  `compiler` package that the fix effort's quick run on the merge
  did not reach. The first, of four changes, failed one test: a
  rule of the native lane left to the C backend a `main` that the
  test needs as a native unit. The second, of eight, failed two
  tests that walk the whole corpus, forty minutes in: the
  inventory of diagnostics, for a code declared in the checker
  without a case in the directory the inventory reads (a case in
  the regression corpus does not count, and `go test
  ./diagnostic` does not run the inventory); and the audit that
  every call the emitter reads is bound, for a new corpus case of
  another change that binds an operator to a function named like
  a builtin (the program was right on every lane; the audit was
  written to stop there, and the rewrite of an operator now
  records the binding of the call it writes, #1389). That
  change's own gate had not run the audit: its list of the tests
  that read every case was copied from an earlier gate's script,
  made on a tree from before the audit existed. The quick run is
  a script now and runs the forty-three tests of the package that
  walk the corpus or the tree; on the second chain's tree it
  fails exactly those two. The third chain, of nine, was started
  when the quick run had passed on its merge, passed every step
  in two and a half hours, and its nine landed in its order, each
  layer's merge of the tip held to the chain's merge of that
  layer, so that the tip's tree after the ninth is the chain's
  last tree. A merge of one layer by key had put two entries of
  the diagnostics chapter in another order than the chain's; the
  file was taken from the chain's merge. An emulator that a test
  of the tree starts ran for two hours and three quarters at a
  whole core after the test process was ended by a time limit:
  the test holds the emulator's limit itself, and the image
  never halts by design. The load figure of the host never falls
  under 150 while a chain runs, so an agent's runs are paced by
  the chain's steps; the whole `compiler` package took 38 minutes
  alone and 66 beside a census and the agents' tables.
- **The tip was red on the `compiler` package for seven and a half
  hours and is green again.** From `725cd989` (#1280, 21:37 on
  2026-12-01), a change of the performance effort that selects a
  compare-and-branch for an unsigned comparison with zero, three tests
  failed: `TestNativeSATHeapUpProof`, `TestE2EVerifiedLiteralStream`
  and `TestE2ENativeLiteralsVerdicts`. Bodies of the library that were
  `proven` were not. It was found two hours later by a whole-package
  run for an unrelated change and bisected by two sessions. The cause
  was in the validator and not in the lowering, and nothing was
  reverted: the native-validation session spelled the guard as the
  zero test the lowering selects (#1295), and bound a register tested
  against zero only when its value is one bit wide, so that a wide
  value stays one term on the paths after the branch (#1303, 05:04 on
  2026-12-02). The fix effort's gate and rechecks have run the three
  tests since, and they pass. It was the second time that day: the
  package had a failing test for three hours between two changes of
  the native-validation session. No job runs the package on the tip,
  and the performance effort's changes pass no gate before they land.
- The native validator reads the checker's types for the bodies the
  native lane lowers (#1267, reported by its author). Verifying one
  function of the Oak solver did not end in practical time after the
  two-way trap obligation (#1215). The decision's work is bounded since
  #1283 (reported by its author: that function in about a second, and
  a call chain of 2^25 paths in 0.26 s where it took six minutes). The
  verified native build of the whole solver still does not finish
  here: run alone on the tip, it was stopped at five minutes and
  8.4 GiB. That session runs it in shards: of shards 16 to 29 on `0a31c3f7`,
  ten passed, three stopped above 6.5 GB and one ran out of time, none
  on a wrong verdict (its report). Its heap profile put the memory in
  conditional terms built by span reads (2.1 GB of 4.5) and in diagram
  tables, and the time in the trap rule's walk outside loops, which
  had no charge. An allowance on the first and a charge for the second
  landed (#1313; both fail closed: an exhausted run is `trusted`, never
  `proven`), with which those four shards complete (85 to 625 s, 4.0
  to 5.6 GB); all 32 shards are running on the result. The two limits
  are measured, not calibrated.
  The same session landed, in the morning of 2026-12-02: an arm's
  binder kept out of the outer locals in the lowering of an Oak body
  (#1296) and generated labels kept apart from call targets (#1297),
  which are its halves of two findings of the audit; two causes of one
  body having more than one text from one lowering to the next,
  registers declared in map order (#1300, found by the agent that
  wrote the census) and loops of one length listed in map order
  (#1301); and the verifier no longer reads an array's count modulo
  2^32: an array of more than 4,294,967,295 elements is not declared
  to it, and a body that names one is trusted, never proven (#1304;
  a test of its own hands the verifier such a body directly, #1310).
  **On 2026-12-02 it found and repaired a soundness bug in the AArch64
  seam checker** (#1314): a span base and its copy share their length
  registers and each kept its own primary, and after a write a stale
  primary could let a guard over one span's length admit a vector load
  through another span. Its hand-built body was admitted on 184 of 400
  checks before the repair and on none after. No generated body is
  known to reach it (by its reading no lowering puts such a guard
  between an argument move and its call; a count from an instrumented
  build is owed). The same defect made the checker's fixpoint differ
  from pass to pass, which is why the search's set of candidates
  varied between runs, a finding of the agent that wrote the census.
  Counted afterwards with the old code put back: over everything the
  census lowers the stale state arose 78,427 times and never met such
  a guard. It also found that **a loop proof's verdict kind could
  follow the scheduler**: the proof's node budget was charged by
  whichever variable order had run furthest when the first decided, so
  one body could be `proven` in one build and witness-checked in the
  next (sound either way; closed, #1319). The same race is in the
  prover's decisions, where it moves a decision's text and a
  refutation's counterexample; the prover session's repair is written
  on #1319's function and waits on the owner's word with its four
  branches. In the evening it closed **a hole in its own rule for
  labels** (#1321: a hand-written unit `f` with a label `f:` and a
  `bl f` passed the checker as the recursive call while the encoder
  emitted a branch into the body; hand-written units only) and **a
  hole in the RV64 checker** (#1323: a derived span was named by its
  count register, so with two subslices counted through one register
  a guard on the second admitted a read of the first; a hand-written
  body only, the generator was not searched, and RV64 units are
  trusted and not proven, so it was an unsound admission and no false
  verdict; no RV64 program was run for it, the machine has no
  emulator for one). In the night it landed **the native lane's seven
  readers of the checker's mark** (#1328: one function answers
  whether a call is the library's, and only for a marked call; a tree
  no checker typed is unknown, and unknown does not pass), which
  closes the verified miscompile for the built program, and made a
  test that found a directory by the depth of the checkout skip where
  the directory is absent (#1329). In the morning of 2026-12-03 it
  repaired the first refusal that the sweep of the catalogs found
  (#1334: a vector access through a view of an owned array is the
  array at a constant offset, and the validator's model of a vector
  load reads the root span), and then **a second soundness hole in
  the AArch64 seam checker's span lengths, with a false `proven`
  beside it** (#1336). A derived span took every register proven at
  most `len - start` for a length; two counts guarded for one
  subslice may differ, and a slack taken from the smaller wrapped, so
  a 16-byte load passed any index with no finding. And the verifier
  logged a vector store through a derived span at the root's index
  (the thirty-second class above). Hand-written bodies only: the lane
  guards one count, the scalar path was safe, and RV64 is not
  affected. Both were found when the fix effort asked for the bodies
  that a change of the checker must refuse; its tests hold seventeen
  hand-built bodies for the checker and five for the verifier (its
  runs). Both changes passed the fix effort's chain, with the census
  unmoved. It left one sibling: on RV64 with the vector extension a
  load through a view "disagrees with its Oak body" on a witness
  outside `u32`, a fault of the model that fails closed. In the
  afternoon it landed three names the lane read twice (#1341: a
  function of the program under a float intrinsic's name, an array
  lowered as its elements whose binding outlived its block, and a
  table beside a function spelled as its data symbol, each a refusal
  of a program the C lane runs; gated on the fix effort's chain,
  where 37 neighbor programs give the C lane's values) and a gofmt
  of six of its test files (#1339). By its own runs the verified
  native build of the prover written in Oak passes in all 32 shards
  (132 s to 1,587 s each, 3.7 to 5.3 GB at the peak), which no gate
  runs. Two of its branches are not in a chain yet: the store of a
  sum-type value through a span, and sixteen conversions of a float
  to a narrow integer, which the census's fourth part showed trusted
  with every form they emit modeled.
- From the prover session: the prover written in Oak has no token or row
  limit (#1209, #1232), a word-level rung (#1218) and states laws
  (#1224); the default mode's cross-check is set up once, so 2,000
  theorems in a file take 0.3 s where they took 35 (#1230). Since the
  afternoon it takes narrow and checked conversions from a float
  (#1272) and reads a conversion's operand at its own type (#1273). In
  the night it settles a case for every NaN (#1287), reads every
  decimal literal (#1288) and decides the rounding intrinsics (#1290);
  each took lines out of the value differential's coverage and none
  out of its ledger, so on every row it newly settles it agrees with
  every other lane. Both serializers scope an arm's binder to its arm,
  and the default mode holds a refutation of the Go witness pass to
  the interpreter (#1292).
- Landed on 2026-12-02 by the fix effort: generic functions declared
  anywhere (#1285), the twins' second round (#1291), two rounds of the
  battery (#1294, #1311), a file given alone held to the loader's rule
  for a type declared twice (#1289), the census of the instruction
  forms the native lane emits (#1298), which is the first step of
  workstream E (§4 E), the lookups the emitter, the checker and the
  interpreter did for themselves (#1305), bounds on what the native
  lane does for a large array (#1309), the passes that move a name
  (#1299), instance symbols (#1306), what a call in an imported
  package reaches (#1307), a function declared later in a body under
  an intrinsic's name (#1315), `__` reserved in a file given alone,
  with a door for the code the compiler generates (#1302), three
  statement forms (#1312: a `return` in a bare block, an anonymous
  record literal as a statement, and a hole in `unsafe`: a form
  admitted only inside an unsafe block was admitted after one that
  returns early), the selection switches and messages of the native
  lane, which since #1306 could print two units of one build under one
  name (#1318), and a code for the refusals that answer Q31 (#1320).
  Landed in the night of 2026-12-03: the battery's fifth round
  (#1327), the checker's mark for library calls (#1322, row A22), the
  readers outside the native lane that ask it (#1324), and emitted C
  that stays inside the C compiler's limits (#1326: early returns are
  flat, a deep operand goes through a temporary, a long match is
  separate tests; of 615 generated builds of 52 shapes 589 are right
  where 395 were, and the C compiler ends on a signal for 14 where it
  did for 187; the Oak solver's C is 5.3% smaller and differs in three
  ways only). Landed in the morning of 2026-12-03: the sweep of the
  `simd` and `arm64` catalogs on every lane and in the census (#1331,
  below), and five shapes that passed `oak vet` and that no lane
  lowers (#1332: the name of a type where a value stands, the name of
  a value where a type is written, a type declared inside a body that
  the program names, a field accessor that no position types, and a
  method the C backend has no function for; by its agent's table of
  1,371 generated programs 299 passed `oak vet` and did not build,
  273 of them stopped in the C compiler and ten in a panic of the
  code generator, and none does now; each is a restriction of the
  compiled lanes with a code, the same from `oak vet` and from every
  build, and what the language says of each is not settled; eleven
  programs that built are refused, a match that inspects the name of
  a type and a comparison of a type's name with itself). Waiting on
  the owner's word: four branches of the prover
  session, with the provers' half of the well-known types and the
  repair of the two classes that are open in the prover, and its side
  of the order race (below). **Landed in the afternoon of
  2026-12-03**: what `oak vet` accepts and a build refuses, and
  messages that show what the program wrote (#1333: a value local
  named like a float intrinsic and declared after its use, a package
  binding that is no constant, an operator the program binds in a
  top-level initializer, a top-level binding without a written type
  whose type is `int`, a generic function of a body that is never
  instantiated and that the effect analysis charged to the function
  around it, the message of `OAK-M0108`, the inliner's internal names
  and places in messages, a Mach-O segment name that a message
  printed as `.DATA`, a nested module and a record type named like a
  library; it also refuses a local that repeats a name below an early
  return, as the checker does without the return; by the fix effort's
  sweep of the tree's 3,179 targets the emitted C moves in the source
  places of copies only, 16 refusals change their lines, and no
  program moves between building and being refused), and the
  census's fourth part (#1338, below). **Landed in the night of
  2026-12-03**: the front end's cost on long generated code (#1335:
  `oak vet` alone passed 4 GB for 1,200 guard clauses that return in
  the second branch and for 20,000 `try`, and a minute for an `&&`
  chain of 3,200; by its agent's table of 300 cells the ones over
  4 GB go from nine to three and the ones over two minutes from six
  to two, and by the fix effort's sweep its compiler emits the same
  C as the tip's for every target of the tree); the extracted Lean
  files of the library under the names the compiler emits (#1344,
  above); indexed sum types (#1340: the declaration of an instance
  says which variants it excludes, for every stage behind the
  checker and by the checker's own judgment; the two refusals that
  close two classes above; `x := Expr.Int(5)` builds, and so does a
  program with an instance and an identity the optimizer rewrites;
  by its agent's tables of 99 generated programs and 90 written by
  hand the tip stopped 13 in the C compiler, gave 19 a wrong value
  or a trap and had a theorem settled for 11 that no built program
  agrees with, and the change has none of the three; the review had
  one acceptance probe for indexed constructors); and two changes
  of the native verifier by the native-validation session (#1347: the
  payloads of a sum type's variants at one place of a span's element
  share one memory in the model, as they do in the machine, so a
  store of a sum-type value through a span is decided, and the
  first of the three programs that the native lane refused builds;
  #1346: a float converted to `u8`, `i8`, `u16` or `i16` was trusted
  with "the narrow saturation is not modeled", and all sixteen
  bodies are proven for AArch64, the trapping ones with their trap
  domain). **Landed before the morning of 2026-12-04**, three
  changes of one chain, and a fourth that morning after a chain of
  its own (the native verifier's cost on two paths, #1356, above). The
  native-validation session's reader of the mark that #1340 hands it,
  which leaves an excluded variant out of a tag's domain (#1353), and
  its repair of the narrow sum that the lane folded at the outer width
  (#1354). And a file
  given alone and the same file as its directory (#1343: every file
  takes the loader's route through the compiler, so a nested module in a
  file that imports no package builds; by its agent's table of 2,169
  one-file programs the file and its directory differed in an `oak vet`
  verdict for 13 and in an `oak prove` verdict for 65, and differ for 12
  after, the test files of `examples`; no program gave two values; eight
  forms of a package clause that built as a file are refused, as they
  were in a directory; the defect was on this list on 2026-12-01 and
  fell out of it). By the fix effort's run of a compiler built from
  them, before the chain: the true theorem that was refuted with an
  excluded tag is decided, the programs the native lane refused for
  that tag build with the C lane's values, the narrow sum prints 1
  natively, and the file with a nested module gives 42. Beyond the
  eight forms it lists, #1343 refuses two things that built as a
  file, found when the fix effort read the sweeps of its chain: a
  file that names the UTF-8 builtin and makes a fluent builder call
  without `import("strings")` (`OAK-M0118`, as its directory was:
  one program of the tree, `examples/strings/runtime_utf8.oak`),
  and a file that imports nothing below a manifest with a
  requirement the build cannot locate (`OAK-M0112`); and a library
  type declared beside that builtin changes its code (`OAK-T1002`
  to `OAK-M0117`). Of the tree's 3,179 targets two change their
  exit status, the nested module and that example. The pull request
  lists all of it since, and a follow-up repairs the example and
  holds the refusals in a test (#1355, behind the stack below). Its
  seven decisions are Q73.
  **Taken out of the gate** that night, an hour after it went
  in: the layout of an indexed instance at the type the checker gave
  its payload (#1348: one place decides the payload's type for the
  instance's declaration, the layout, the interpreter's zero value
  and the deciders). It makes the provers right over a moved payload
  (by its agent's table of 63 programs, on all 59 that build), and
  it exposed two more judgments that pair a declaration's parameters
  with an instance's arguments by position, both found by its own
  agent when it was asked to look for another such reader, and both
  run by the fix effort. With the layout following the typing, a
  view in a moved payload is no borrow to the borrow checker:
  `oak vet` accepts a function that returns such an instance holding
  a view of its own local array, and the built program reads through
  the view of a frame that has returned. And a zero-sized struct in
  the same place passes `oak vet` and stops in the C compiler. The
  tip refuses both instances on the compiled lanes (`OAK-T0304`), so
  neither program exists there. That is five readers of one shortcut
  (the layout, the interpreter's zero value, the deciders' domain,
  the value types, the borrow storage). Its second version has a
  repair of each judgment and a register of every place that looks
  into an instance's arguments, each with a pair of programs (58
  places, 32 pairs).
  **Landed on the day of 2026-12-04**, between 13:22 and 13:54,
  five changes of one chain. Operators over literals (#1350: the
  four classes above but
  the native lane's: no operator of an initializer or of a body is
  left for the C compiler, `OAK-T1501` wherever the checker types a
  literal `int`, and the optimizer's identity rewrite declines an
  operand built of literals alone; by its agent's sweep of the tree
  no existing program's function body changes; it refuses
  `x := 3000000000`, a literal past `int` that no context types,
  where every lane stored the wrapped value, as
  `25-type-inference.md` §3a says of a literal that does not fit
  its type). The second version of the layout of an indexed
  instance (#1348, above). And a generic function declared in a
  body, which no stage after the checker reads as a function until
  it has an instance (#1351: by its agent's audit of 73 places
  that walk a body, 27 read such a declaration and were wrong,
  beside the effect analysis, which #1333 had closed; the
  discipline analysis
  counted a call in it among the calls of the function it names,
  which cost a tail-recursive function its loop, so that the
  `--opt 0` build of 30,000,000 calls ends on a signal where the
  twin with the template at the package level gives 42; by its
  table of 1,404 generated programs, a program with the template
  in a body and its twin with the template at the package level
  differ on some command for 351 of 570 on the tip and for 6 with
  the change, 19 programs that `oak vet` accepts stop in the C
  compiler on the tip and none with it, and no built program has
  a wrong value before or after). The follow-up of the file and
  its directory (#1355: the example that #1343 refuses names the
  builder by its package, and a test holds the refusals). And the
  native-validation session's repair of its verifier's model of a
  record argument that a callee reads across a field (#1360: four
  verdicts of the library go from trusted to proven and nothing
  else moves, by that session's comparison; the case of #1348
  that the lane refused builds with seven units proven). The
  stack had been through the gate once and had not landed: one
  test of the whole `compiler` package failed, #1350's, whose fold
  of a global's initializer knew a constructor of a machine
  integer type by its spelling, so that with a refinement declared
  under the name `u8` the checked construction `u8(300)` was
  written into a static initializer and a program that builds on
  the tip stopped in the C compiler. Repaired (the fold asks the
  checker's binding), it went through again with #1355 on it, and
  that chain passed every step but one test: #1355 gives an
  example the import it needs as a file, and a test of the
  `compiler` package compiled that example as a bare source, which
  may import no package. The test loads the example as a command
  does now; the three layers below did not stand on it. Each of
  the four was rechecked on the tip before it landed, and the
  fifth's tree on the tip is the one the chain gated.
  **Landed in the evening of 2026-12-04**, between 19:44 and
  20:16, thirteen changes of one chain. Six layers of the native
  lane, each merged on the one below by its author: the
  conditional typed by every arm (#1367), a refinement's call read
  by its binding in `asm/` with the lane's check for every name it
  reads as a builtin (#1368), a refinement's value left to C
  (#1369), a literal operand typed by its peer (#1370), an expanded
  helper with its result type (#1371), and a narrow negative
  constant kept out of a comparison's immediate (#1372). Every arm
  of a match checked (#1359) and narrowing ended where the name
  may change (#1363); a type parameter read by its scope (#1358);
  the optimizer's rewrites held to the checker's types (#1361);
  the lowering in the body of a function literal (#1365); an
  unsigned value spelled unsigned by a session and an assertion
  (#1364); the complement at the checker's type in the C emitter
  (#1366). The chain passed every step but one test of the root
  package (above). Each layer that stood on another was merged
  with the tip from its side after the layer below was squashed,
  with the files that conflicted taken from the chain's merge of
  that layer or, where the tip had gained a line since, merged by
  key; and the tip's tree after the thirteenth is the chain's last
  merge but for two lines of documentation.
  **Landed in the night of 2026-12-04**, between 21:27 and
  22:00, six more changes, gated as a chain of nineteen on the
  tip before the thirteen landed (the thirteen again, and the
  six), which passed every step. Three more layers of the native
  lane, landed by their author: what a loop witness draws (#1375),
  a named conversion's operand at the type its name states (#1377:
  the fifty-ninth class), and the registers a function with a
  float result declares written (#1378: a build that stopped in
  the lane's own check). The Metal realization of a kernel at the
  checker's type and a 64-bit index checked in 64 bits (#1373: the
  fifty-sixth and fifty-seventh). A callee and a storage type by
  the checker's binding in the C emitter, with the Lean extraction
  and the Metal emitter on the same rule (#1374: the forty-first,
  forty-second and forty-sixth; its emitter keeps one answer for a
  call without a binding, since one arm is still unread). A
  scratch path made and recorded in one step (#1376).
  The tip's tree after the sixth is the chain's last merge but
  for the notes of that evening, two lines of documentation from
  the landings before, and what the last change gained after its
  chain (rows for eight more places in its test file and its
  wording in two documents), which ran in its recheck.
  **Landed in the morning of 2026-12-05**, between 05:24 and
  06:42, nine changes, gated as one chain on the tip, which
  passed every step. Two more layers of the native lane, landed
  by their author: a body that nothing types is left to the C
  backend (#1382; of 875 programs on the Linux native lane no
  result moves and 17 units leave the lane), and a builtin
  type's name read as the builtin (#1384: the sixty-third class
  and the native half of the sixty-second). Every program a
  command starts goes through the supervisor that ends children
  on a signal (#1380). A command does not write its output over
  a file it read (#1383: of 260 cells none destroys an input,
  where 121 did). A `try` is judged by the checker and a value
  of type `never` is built (#1385: 253 of 598 generated programs
  that `oak vet` accepted were built by no lane). A signal the
  command was started ignoring stays ignored (#1388). A builtin's
  name is placed as the checker read it by every reader of the
  layout (#1386: the sixty-eighth class). The rewrite of an
  operator records the binding of the call it writes (#1389).
  The Metal realization of a kernel writes a program's names
  under a prefix, reads the host's layout and reads a call as
  the checker bound it (#1387: the sixtieth, sixty-first,
  sixty-fourth and sixty-ninth classes).
  **In work**, each with a table by its agent on the tip.
  The two classes of the night, with what else the launch of a
  kernel does not hold: a `Bool` scalar that `oak test` cannot
  launch, a local named like a word of Metal that the device
  rejects, the length of a window after a failed check. Of the
  types that may cross to the device `Bool` is the only one whose
  two sizes differ, and it fails in all eight places it can cross;
  and since the device's library defines names its specification
  does not list, every name a program chose is to be written under
  the emitter's prefix. Nine calls of the commands start a program
  outside the supervisor that ends children on a signal (the Metal
  runner's five, Java and TLC, Lean in a session, a C driver asked
  for its version): with stand-ins of ten seconds, 37 of 37 rows
  fail, the program lives on after a command that was ended, and
  `oak protocol --conform` itself does not end on a signal until
  its programs do. A repair is written for the next chain (#1380);
  the bitwise checker's two such calls are reached by no command.
  A value of type `never` that flows into an expected type stops
  141 of 323 generated programs that `oak vet` accepts, where the
  C compiler or code generation meets it (`k > 100 ? stop() |
  Pair { … }` for one); `20-types.md` says it flows everywhere.
  With it, the `try` lowering telling a propagating function by a
  return type spelled `Result[…]` or `Option[…]`, so that 82 of
  166 generated programs are refused with a message about text
  the program did not write (`OAK-T1401` for a program's own
  `Option`). A type declared under a primitive type's name is read
  as the builtin where a type is written and as the declaration by
  two readers of the layout: of 2,529 rows, 132 are accepted where
  the same program with the declaration under a name of its own is
  refused, and 100 are emitted otherwise; those that were run stop
  every build on the layout agreement. The repair refuses 52 rows
  that build today, in which a declaration of the stored size let
  `int`, `uint`, `uptr` or `ptr` into a record (Q4, Q74). And a
  command that writes its output over a file it has read: in 121
  of 260 cells on `oak build`, `oak prove`, `oak protocol` and
  `oak mod pack` an input has other bytes after or is gone, one of
  them a whole package directory; met first by the fix effort's
  own mistake (`oak build --metal kernels.oak`), since the help
  shows no value for a flag that takes one. Ahead for the native
  lane, by that session's list and in its order: the rule that a
  body the verifier cannot type is left to C (written that night;
  its count over the corpus is not run yet); a witness for a unit
  the verifier declines for an effect (below), sized together with
  a caller of a function the C backend keeps, which is the
  commonest way a unit of the corpus is trusted; the inputs of the
  two trap witnesses, which still draw from the fixed set; and
  edges for a span's contents and a record's leaves.
  Since the morning of 2026-12-05 what that paragraph names has
  landed but for the native lane's list, and at noon seven more
  with it: the first change for the C library's macros (#1393: a
  call through a value is written with its callee in parentheses,
  and every header is included before the program's first line),
  the stages behind the checker reading a call as the checker
  bound it, with the record of an instance of a body (#1394: the
  sixty-seventh class), the interpreter's index place (#1396: the
  seventy-third), the derive's reading of a builtin's name (#1390:
  the seventieth), the protocol's and its TLA+ module's (#1391:
  the sixty-fifth), the module pass's (#1395: the seventy-fourth)
  and the refusal of a value of type `()` where a compiled lane
  would need storage (#1392; Q79). The sixty-sixth is half closed:
  a name of the program that is an object-like macro of a header
  still stops the C compiler or, where the macro is another plain
  identifier, makes two variables one; its second change is in
  work.
  **Four classes were found that morning**, each run by the fix
  effort on the tip. The instance of a generic package is not
  hygienic (the seventy-sixth): an argument spelled like a
  parameter of the package, like a member of it, like a type
  parameter of a function inside it or like a field of one of its
  records is read as that name, so that `g[T, U]` imported at
  `[U, T]` reads the importer's `T`, and `g[Item]` reads the
  package's own `Item`; no unusual name is needed, and the same
  package written out for its argument gives another value on
  every lane. Two arguments whose spellings join to one text are
  one instance (the seventy-eighth: `g[Box[u8]]` and `g[Box_u8]`).
  Beside them a generic package cannot be instantiated from a
  package that is not the root, at an imported type, or by another
  generic package: of 465 rows of its agent's table, each beside
  the package written out for its argument, 328 are refused where
  the twin is accepted and 13 are accepted with another value. A
  declaration of the root is seen by the text of every other
  package, the library's included (the seventy-seventh): a
  refinement of the root under a builtin type's name takes the
  calls of that name in an imported package, which then traps
  where the same refinement under a name of its own gives the
  package's value, and a type of the root named like a parameter
  or a local of a library function (`dst`, `value`, `key`,
  `item`) refuses the program at a line of the library. And a
  value parameter is given a value its kind cannot hold (the
  seventy-ninth): a type application and the name of a generic
  function as a value do not ask the kind, so `Buf[300]` under
  `[N: u8]` is a type of 300 bytes on every lane, and the check a
  call makes reads a literal of 2^63 and above by its two's
  complement, so that a signed kind takes it and `u64` refuses a
  value it can hold; of 4,026 rows of its agent's table 785 take a
  value outside the kind.
  Since that noon twenty-three more have landed, in four chains.
  In the afternoon: the compiler's own calls kept from the
  program's refinements (#1398: the seventy-first class), with
  the default prover's reader of a call bound to a builtin
  (#1400); the Metal runner held to the language version it
  states (#1401); a trap witness run on the input its
  counterexample names (#1403); a `try` in a package that is not
  the root (#1404: the seventy-fifth). In the night: a derive
  held to the declaration its result names (#1409); a build
  listing of the two checkers what `oak vet` lists (#1410); the
  generic package's instance, resolved once in the importer's
  scope (#1411: the seventy-sixth and the seventy-eighth); a
  value argument held to its kind at every site that gives one
  (#1407: the seventy-ninth); the one refusal that named no
  place (#1408); the rule against shadowing in a generic
  function (#1416); the interpreter's zero value of every type
  the checker accepts without a value (#1415: the eighty-first);
  the variant of a type that is another type, in a package
  (#1402); the source inliner, which copies no declaration of a
  function (#1413); the `core/wasm32` lane's refusals under a
  code and at a place (#1419). In the morning of 2026-12-06: the
  check after a rewrite, handed what the first check took out of
  the tree (#1427); an instance of a generic refinement read the
  same in every order of the declarations (#1430); a protocol's
  and a literals declaration's projections as members of their
  package (#1414); one finder of a protocol's theorems (#1429:
  the eighty-fourth); and four layers of the native lane: a
  witness that varies the contents of its spans (#1406) and
  carries a record's leaves (#1412), an instance named by the
  checker's atom (#1418) and a refinement's construction read in
  a unit's body (#1423).
  **Eight classes were found since that noon**, each run by the
  fix effort on the tip of its hour. An export under a symbol
  that the unit's own text calls as the host's (`write`) takes
  that call (the eightieth): the built program writes nothing
  and ends with 7 where its twin writes and ends with 42. Both
  provers refuted a theorem that the built program satisfies,
  for a sum type declared without a value whose first variant's
  payload the interpreter could not zero (the eighty-first,
  closed). The protocol generator writes the bound of an
  effect's index into the line's guard, where the index's name
  is another binding's (the eighty-second): `legal` says the
  step is legal and `next` traps on the store; and a store
  inside an index of a line is made twice, on every lane. An
  effect runs its statements in order in the program, and `oak
  protocol --tla` writes them as one assignment over the
  unprimed record (the eighty-third), so that what TLC decides
  is decided of another machine. Each tool paired a protocol
  with its theorems by a rule of its own, in the file it was
  given (the eighty-fourth, closed): with an invariant that the
  program breaks stated in another file of the package, `oak
  prove` of the directory refuted it, the language server's
  lens said `decided`, and `oak protocol --tla --cfg` wrote a
  module without it that TLC passed. A parameter or a local
  under a name its file imports by name is accepted and hides
  the import (the eighty-fifth), where one file refuses the same
  binder beside the declaration; by the same test of the
  checker a package's own `data`, `state` or `step` beside its
  protocol is accepted where one file refuses, and a record of
  the root named `data` refuses an imported package's protocol
  at the package's line. A record literal holds the value of a
  field in two nodes of the syntax tree, and a pass that changes
  one leaves the other (the eighty-sixth): a function declared
  in a body under a builtin's name, in a field of a statement
  that an early return copies, is called as the builtin (7 for
  42 on every lane); an arm's local in a copied callee is read
  as the match's target, and both provers decide the theorem
  that the build contradicts; and the borrow checker accepts a
  view of a block's local that outlives the block, a handle made
  outside its transition and a resource used after it was
  consumed, each beside a twin it refuses. And the compiler's
  output differs from run to run (the eighty-seventh): twenty
  runs of `oak vet` over one program print six texts and twenty
  emissions six C files, by a walk that visits a record's
  fields in the order of a map; the value is 42 every time.
  **The seventy-fourth class is open again**, for a binding and
  more than a binding. A package with `i16: u32 = 7` and
  `size_of[i16]()` gives the binding's size where one file gives
  the builtin type's; of 1,158 rows of a package's own text
  beside one file, 94 were not their twin's, 14 of them accepted
  with another value. A field's label in `offset_of`, the
  subject `value` of a refinement, a protocol's state and a
  transition's name are read as a member of the package spelled
  like them. A root that declares `value` refuses every imported
  package with a refinement, and one that declares `data` every
  imported protocol with data. Two faces give another value: a
  package's global record `data` beside its protocol is read by
  the protocol's guard, and a guard that writes a quantifier
  form (`count`, `any`, `all`, `none`) beside a function of that
  name calls the function in a package where one file reads the
  form; in each `oak vet` accepts, the lanes give one value
  where the same text as one file gives 42, and both provers
  refute the true theorem.
  **The sixty-fifth class is open again**, for a call, found
  after the count above was first written (seventy closed, with
  this one). Beside a refinement of the root under a width
  conversion's name (`u8: type = u16 where value < 4`) a guard
  `u8(data.level) > 2` constructs the refinement: `oak vet`
  accepts, the built program traps on every lane, and `oak
  protocol --tla` writes the guard as `level > 2` and exits 0,
  so that the module takes the step where the program stops.
  The lowering's readers of a protocol's line read a width
  conversion by the callee's spelling, where the change that
  closed the class asked the checker for a written type. Its
  change is written up and not started.
  For the next chain: the interpreter's zero value for storage of
  a sealed import's type, without which both provers left such
  theorems open in the words of another case (#1431); the tables
  that hold what an earlier change closed (#1422, tests alone);
  a protocol's effect read in order, with the bound of its index
  behind the line's guard, and refused where the module cannot
  say it (#1428: the eighty-second and the eighty-third; of
  1,705 generated effects that ran, 419 are refused, and no
  protocol of the tree, the library or the examples is); one
  maker of the zero of storage in the C backend (#1426); a
  record literal's field kept one node by every copier, with a
  check after every stage of the compilation (#1432: the first
  step for the eighty-sixth), and a walk that visits a record
  literal's field once and as written (#1434: the second step,
  which closes the eighty-seventh for those walks); and the
  second change for the C library's macros, which refuses a name
  of the program that a header defines (#1417: the open half of
  the sixty-sixth).
  Made and in their gates: the root giving up a name the
  language means (#1433), so that no other package and no line of the
  library reads the root's declaration (the seventy-seventh; its
  table of 13,693 rows holds on its head, and so does a renaming
  of the corpus, 6,479 renamed sources of 1,826 files; of 404
  generated one-file programs that write a protocol's line
  beside a name the root gives up, 92 were told another thing
  than on the tip, and their repair is being made before it
  enters a chain), with the native lane's layer for it (#1424);
  a package's own text read as one file reads it (#1421, the
  seventy-fourth, which stands on the change before it); and
  the names the compiler declares (#1420: a binder the compiler
  writes takes a spelling no program can write), which lands
  only together with a branch of the prover session.
  In work: a binder under a name its scope holds by import (the
  eighty-fifth: by its agent's table a parameter or a local
  under a function or a value imported by name is accepted where
  one file refuses it, 72 rows in each of the seven placements
  that import the name, and a binder under one of 857 names of
  the full prelude is accepted in a root that the loader loads);
  the words a protocol reserves for a payload, which are asked
  by spelling (a package's payload named `state` beside a root
  that declares the word is accepted by `oak vet`, stops in the
  C compiler and gives 42 natively, where one file refuses it);
  the rest of the eighty-seventh class (511 places of the
  compiler's own packages iterate a map, and each is being read
  for whether its order reaches an output; one is known: the two
  lines of a selective import that names two members a package
  lacks are printed in an order that differs from run to run); a
  protocol of a package whose step carries another package's
  type, which is no member of its package yet, and a refused
  protocol of a package, which reaches its importer as "no
  member" without its reason. Listed for the prover session: a
  theorem whose evaluation writes a global is left open by both
  provers (`125-verification.md` §3), and 48 rows of one
  change's table are open for that reason and no other.
  **Waiting on the owner's word**: eighteen branches of the prover
  session (the thirteenth names a theorem of a nested module or of
  an imported package as its source does; the fourteenth and the
  fifteenth spell the binders of a protocol's projections in the
  prover written in Oak as the compiler spells them; the
  sixteenth packs an instance of a generic record in the
  explorer's protocol data; the seventeenth bounds the liveness
  search, which did not end and grew without a bound for a
  protocol with `eventually`, a 16-bit field and a 16-bit
  payload; the eighteenth makes the prover's walk visit a record
  literal's field once; a nineteenth is in work: `oak prove
  --explore` refuses a program with a global named like a local
  of the explorer's driver), with the three older
  classes of the prover, the half of
  the forty-fifth class that is in `prove/`, the fifty-second,
  the second face of the sixty-second,
  a stack overflow of `oak prove` for a refinement named like its
  own base beside a `u128` theorem, the two places of `prove/`
  that make a scratch directory and record it in two steps, and
  two that hold a refutation to the interpreter at its
  counterexample. By that session's own runs on the tip, beside
  a refinement declared under `u8`, `oak prove --solver self
  --cross none` decides two false theorems and refutes two true
  ones, and the default mode refutes a false theorem with a
  counterexample that does not falsify it; with its branches
  every mode is right on its twelve variants. Also with the
  owner: the refresh of the closure custody pins (#1345), without
  which two tests of `spec/lean` fail on the tip; and two changes
  of the fix effort that are made and have no pull request yet
  (`oak test` saying a line for each declaration that reads as a
  test and is not registered; the commands that refuse a whole
  module because it holds a generic package).
  **Not assigned**: the custody state of `Buffer[T, S]` across a
  package's boundary, which is another marker where the package
  has a private member spelled like the state (both forms are
  refused; the words and the place differ); a refinement whose
  predicate holds a record literal, and `len(view(&b))` of a
  `Buffer[i64]` inside an expression, each accepted by `oak vet`
  and built by no lane, since the C backend writes a helper above
  the type it names or inside the expression that first needs it;
  a sum type whose variant carries a sealed import's type,
  accepted and built by no lane (Q93); a function named `count`,
  `all`, `any` or `none`, which cannot be called in a protocol's
  effect or guard; an index of a protocol's line evaluated once
  (Q89); a nested module that imports a module declared below
  it, refused in words that are not true of it (`OAK-M0102`);
  `oak prove --solver self` refusing a file with a nested module;
  twelve bounds checks that the C backend keeps in the library's
  text beside a generic refinement of the root spelled `len`;
  a typed array literal whose element type is written with a
  qualifier (`[2]a.Peer{ … }`), which does not parse
  (`OAK-P1001`); a type of the root under a float intrinsic's or
  a compiler-known library's name (`abs`, `c`, `arm64`, `simd`
  and seventeen more), which a package that binds nothing under
  the name reads where a type stands;
  a test of the tree that starts an emulator in
  no group of its own under a limit the test process holds; `oak
  build --metal` writing its file before the build's check
  refuses the program; the emitted C of a package that imports a
  package of the tree holding the absolute path of its tree; a
  quit signal, which ends a command with a stack dump and leaves
  its scratch; **nothing of the native lane's checks reaches
  a function with an effect**: the verifier declines such a unit
  at its first call made for an effect and the loop witness runs
  only inside a loop proof, so a lowering fault there is silent
  on `--native`, and what holds it is the values of the
  differential and the twins (the fifty-ninth class was found
  there; the library has no such unit and the corpus fourteen in
  eleven programs, so the suites hardly look); a function literal
  nested in a literal of its own type that calls it is refused as
  a recursion through a function value (`OAK-D0101`); refinements
  named `span`, `view`, `subslice` or `atomic_load_relaxed` are
  refused without a code of their own; the direct Wasm lane
  refuses a conditional whose arms widen; the arm of a variant
  that an instance of a generic function excludes, which the lanes
  write at the instance's types and which a C caller can reach
  through an exported function with a value the type forbids (it
  then runs raw operators where an invalid tag traps); threadgroup
  memory in an ordinary function of a program without a kernel,
  which builds as a plain local; the borrow checker refusing a
  value of type `never` where a view or a string is expected
  (`OAK-B0109` for `x: []u32 = k > 200 ? stop() | vw`), which the
  same sentence of `20-types.md` allows; the session's `:lean` stating
  a loop over a refinement named `u8` with the builtin's wrap; the
  native lane's memory for a remainder at narrow signed types (1.7
  GB for one function, past 6 GB for eight in one program); what
  #1340 leaves (a generic function over an
  indexed sum that writes every arm is reported `OAK-T0203` once for
  each instance, which the strict profile refuses, and so are
  `derive.hash` and `derive.equal` of an instance); a case of the
  corpus cannot state a native lane that is known to fail, since
  the census builds every stated native lane and does not read the
  ledger;
  a span of the package declared below its user; what #1326 leaves
  (the C compiler's optimizer ends on a signal for a constant passed
  to a function of about 16,000 guard clauses at `--opt 1` and `2`);
  what #1335 leaves over a limit (two-path conditionals in a
  function whose result is a sum type or a record, and five shapes
  that are as on the tip); what #1331 leaves (inputs that trap are no
  rows of the catalog sweep, and 72 of its programs are built and
  not run);
  `oak prove` refusing a file that imports a package, so that the
  battery cannot hold the package reach, and the battery's pairs for
  the classes closed since #1327; `oak prove` deciding a theorem of a
  program that no lane builds, and saying `identifier not found`
  without a code where the lanes refuse a package binding
  (`OAK-T0501`); `oak mod api` listing a generic function's effects by
  spelling; `oak mod get`; `oak test`'s liveness limit, which is wall
  time (five of the twelve test files of `examples` failed it in the
  hours of the host's wait); `oak prove` printing nothing about a
  recorded assumption beside `decided`; a generic function of a body
  instantiated at a second type, which builds where the same at the
  package level is `OAK-T0000`; the advice of `OAK-M0118`, which
  does not say enough to act on by itself; the `--link oak` lane on
  Linux as a step of the gate (run
  once, above); where the census's fourth part runs in CI, a test
  with the verifier for the value programs, and the census holding
  linux/arm64 to a record made on darwin/arm64 (what #1338 leaves);
  and the direct pushes of 2026-12-02, which nobody
  has run against the suites of the tree beyond their own tests.
  Closed without a change: the reviewers' 168 hostile inputs were
  timed again on the tip and with #1335's compiler, and none passes
  20 s, none ends in a fatal error, the most memory is 136 MB and
  the most output 40 lines, where the review counted fifteen over
  20 s and a stack overflow for three.
- **The census of instruction forms, and the instruction model's guard
  on it, are as wide as what the library and the corpus call.** Eleven
  new corpus cases that called `simd.add_u32x4`, `simd.eq_u32x4`,
  `simd.all_u32x4` and `arm64.isb()` emitted four forms that neither
  the census's lists nor `isa/arm64` have: `add v.4s, v.4s, v.4s`,
  `cmeq v.4s, v.4s, #imm`, `cmeq v.4s, v.4s, v.4s` and `isb`. With the
  lists written again three tests of `isa/arm64` fail: the model has
  no `isb`, which the native lane emits for any program that calls
  `arm64.isb()`, and its guard samples `cmeq ..., #imm` with 7 where
  only 0 encodes. Run by the fix effort. The cases call members whose
  forms the lists hold for now (#1322). **The sweep of the catalogs
  landed (#1331)** as a third part of the census with lists of its
  own: the programs of the 256 members emit 172 forms on each target,
  **69 of them outside the two lists, 44 of those without an entry in
  the instruction model** (the floating-point vector instructions at
  `4s` and `2d`, `cmeq` against `#0` at four arrangements, moves
  between a lane and a scalar, and the barriers, the event controls,
  `eret`, `tlbi`, `msr` and `mrs`) and one, `mrs x, sysreg`, without a
  model in the validator; the lane lowers no kernel of 85 members and
  leaves them to the C backend. That is what row E3 owes beyond the
  two lists; the two lists and the model's guard are as they were.
  **The builtin operations are the next gap.** By the
  native-validation session's measurement on `d23ed388` the scalar
  float intrinsics emit ten mnemonics that no list holds (`fmin`,
  `fmax`, `fminnm`, `fmaxnm`, `fmadd` and the five `frint` rounding
  instructions, at `d` and at `s`): seven intrinsics with a `proven`
  verdict, and the five that round trusted under a label that says
  so. The value differential's programs reach all of them, and the
  census does not lower those programs. **The fourth part landed
  (#1338)**: the 47 programs of the value differential, 938
  operations, a body lowered for 654 and 284 left to the C backend.
  They emit 161 forms, 36 of them in neither the census list nor the
  catalog list: the validator has no model for 10 (the five rounding
  instructions at two widths) and the instruction model no entry for
  20 (those and `fmin`, `fmax`, `fminnm`, `fmaxnm` and `fmadd`).
  **The three parts together hold 365 forms of 113 mnemonics for
  darwin/arm64 and 366 of 114 for linux/arm64**, 64 of them without
  an entry in the instruction model. Of the 39 mnemonics that only
  the emit sites showed, a program now reaches 25 and none reaches
  14: the atomic loads and stores of a byte and of a half word,
  `csinv` and `mneg`. With the verifier over all 938 operations, by
  its agent's run: 586 proven, 41 witness-checked, 27 trusted. The
  gate's census step runs the part.
- **The tip was red on eleven tests from 13:15 on 2026-12-02 into the
  evening, by a direct push, and is green again** (`a3dff203`, under
  the owner's name, through no gate). It refused a fixed array of more
  than 4,294,967,295 elements at check time (`OAK-R0306`), where
  `90-backend.md` §6d says the compiled lanes lay such an array out
  and refuse only its length; it let a fluent builder call build under
  `import(std)` beside a qualified import, where one diagnostic of the
  modules phase was held; and it added four diagnostics without a
  code. This note asked two questions about it (Q67, Q68) at 16:08.
  **At 16:33 the owner's side restored both rules** (`0dd6df20`,
  naming the two questions): the specification stands. The four
  diagnostics were its answer to Q31, the one this note had
  recommended: a `(kernel)` marker, a `dispatch` clause and a `laws`
  clause are refused on a generic function. They have a code since
  #1320 (`OAK-T1008`), and the specification, which still said
  "accepted", says refused. Every one of the eleven tests, the two
  corpus cases, the differential's lines and the Linux programs pass
  in the gate of that evening, on a stack that holds the tip. One line
  of the lane matrix is the base's own and is classified: a double
  free through two externs is a trap on darwin and passes under the
  WASI C library.
- **Five direct pushes on 2026-12-02 moved four workstreams (eight
  landed that day), and none passed a gate**: a compiled explorer of protocol projections
  with `oak prove --explore` (D); an instruction model in Oak,
  `isa/arm64`, taken by its message to all of the census, with a
  bridge suite against the production verifier (E); evidence classes,
  certificate checkers and `oak prove --require certificate`, with a
  ledger of the Lean suites to port (B, C). What the sessions that own
  those parts found by reading, within the hour: **the
  word-normal-form certificate checker certifies theorems the ladder
  refutes** (it verifies a certificate by normalizing the theorem
  again, and three defects let that prove false claims; seven refuted
  laws came back certified true; closed by the owner's side the same
  afternoon, `5c7d40cd`, a rewrite on which the prover session ran
  its seven laws and four true twins: all seven refused, all four
  certified, and its own repair withdrawn); the bridge of `isa/arm64`
  proves the model equal to the
  verifier's own instruction semantics, so it shows that the two
  agree and not that either matches the hardware, and its `udiv` and
  `sdiv` units branch around a zero divisor and around INT_MIN / -1,
  so the verifier's value for those inputs was never compared (closed
  by its account, `cc78f7a9`: compared on hardware, in the verifier's
  units and in a verifier of encoded bytes that became an interface of
  the package). **Three of the day's eleven direct pushes answered what
  this note had named within the hour.** So an open item here says
  what exactly is left of it, and a push's claim is run before this
  note repeats it.
- Decisions that the changes of 2026-12-02 list in their pull requests
  and §6 does not hold yet: whether functions of one body may name
  each other whatever their order (#1285 refuses three shapes that
  every lane ran); what `X: type = X` is (it is exempt from
  `OAK-T0902` on purpose and no lane builds it), a field's value that
  no binding has, and whether a label is a use of an import (#1305);
  whether a refinement's instance gets a name no source can spell, and
  how far the rename of a written function-typed local reaches
  (#1306); whether the name a `try` declares may hide a name in scope
  (#1299); whether a label alone may find an exported sum type of an
  imported package, and whether a package may use the spliced prelude
  that only another package imports (#1307); seven about what a
  session reads (#1291); and five about the census (#1298: its scope,
  the rounding instructions and `mrs`, where it runs, when a form
  without a model fails, the long-array rule); whether an anonymous
  record literal as a statement is a program or is refused on the
  compiled lanes, as `90-backend.md` §5b reads (#1312); whether a
  refinement's instance and a root function spelled like a library
  take an internal name always (#1306, #1307); and the two cost limits
  of the verifier (#1313). From 2026-12-03: what each of the five
  shapes of #1332 means in the language, since it refuses them on the
  compiled lanes only and a session and `oak prove` still run them
  (seven decisions in its pull request; the method declared in a body
  is Q69); and whether the instruction model's column of the catalog
  lists is held strictly, and whether an input that traps is a row of
  the sweep (#1331). Q67 and Q68 entered the register at 16:08
  on 2026-12-02 and were answered by the owner's side at 16:33; Q31
  was answered by the same day's pushes (above).
- The prover session intends to own certificates for diagram verdicts
  (B10), the first step of the longest chain, if the owner agrees (Q45),
  and has proposed a design
  ([diagram-certificates-2026-12.md](diagram-certificates-2026-12.md)).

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
the release commit. The State column was rewritten on 2026-12-01 from the
[inventories](v1-roadmap-2026-12/README.md); what closed before that is in the
landed log of §8.

| Gate | Requirement | State on 2026-12-01 |
| --- | --- | --- |
| G10 One semantics | The interpreter, the C lane at every optimization level, the native lane and the WASI lane agree on values and output over the corpus and over generated programs, checked on every commit. A verdict names the source body it judged. | **Does not hold.** Nothing compares lanes on every commit. What exists: the regression corpus, checked on the front end, the C lane, the sanitizers and `oak prove` when someone runs it; `tools/lanes` with 24 generated programs that have fixed seeds and no effects; and, in the tree and run by hand, the result differential (#1213: 1,256 programs, each held to a recorded result), the reviewers' nine programs, a suite that evaluates every builtin scalar operation at boundary inputs and at every combination of argument types on ten lanes (#1259, #1276: the compiled program at three levels, native, WASI, a global's initializer, the interpreter, three prover modes), and twins of 593 of the differential's programs (#1274). The fix effort's gate also runs the differential's programs on linux/arm64 and the lane matrix's Wasm lanes. No piece compares standard output between lanes, optimization levels are compared on one program, and the corpus's native lanes run in no CI job. Four silent wrong values on 2026-11-30 (#1102, #1112, #1116, #1118) and a use-after-scope read on 2026-12-01 were each found by a re-run, not by a test. Two more wrong values on 2026-12-01 (a folded global, closed by #1221; mixed float widths on the native lane and under `--verified`, closed by #1229) were found by the first pass of that suite. It compares one operation at a time: operations composed, `--verified` and `--link oak` as lanes, and vectors are not in it. A wrong value that every lane shares cannot be shown by comparing lanes; the twins compare a program with copies rewritten in ways the language says keep its meaning, and hold what they have found (the first section has it). They cannot find what no rewriting reaches: thirteen classes of the same kind were found on 2026-12-01 by reading the compiler for it, an audit of the tables that map a name to a declaration. Three of those are wrong values that only the built program has (an inlined helper's function, a reserved name in a file given alone, an instance spelled like a builtin). On 2026-12-03 a wrong value that both compiled lanes share and the interpreter does not (a payload of an indexed sum type laid out a byte wide: 44 for 300, with the native units `proven`) was found by the first programs of a change, not by a suite; and the corpus was run as a whole on the native lane for the first time (701 of 704 programs build for linux/arm64 and give the recorded result), which the fix effort's gate now does. That evening the tables of one change found four more that no suite holds, all of operators over literals: a constant initializer that the C compiler evaluates (300 for 44, on every compiled lane and under `oak run`), an operator in a body (of 721 rows, 35 wrong on the C lane at every level and 206 undefined in C), a literal past `int` under a comparison (true on the C lane, false natively), and a narrow sum that the native lane folds at the outer width (257 for 1). The value differential's constant lane holds one operation a row with typed operands, which is why it met none. The narrow sum is closed (#1354). In the night after, three more of one root (the first section; a stage knows a callee or a type by its spelling): no lane traps for `x + u8(0)` where `u8` is a refinement that excludes 0; a local of function type named `uint` is called by every built program and read as the conversion by the checker and both provers; an inferred local of a refinement named `uint` is stored in 32 bits (7 for 4294967303), and the elements of an inferred list of a refinement named `u8` in a byte (44 for 300). A fourth of that root is G11's. On the day of 2026-12-04 eight more, each run on the tip (the first section): five of the native lane (a conditional typed by its first arm, an operator typed by a literal on its left, a helper expanded without its result type, a refinement's value laid out as a sum type, and a refinement named like a conversion lowered as the conversion, **for which `--verified` built a wrong program with a `proven` unit**; four repairs in the gate and one written); the C emitter's complement of a widened operand at its own width (5 on the default build); an inferred local of a function literal cut to 32 bits on every build; and the Metal emitter's cast for a refinement's constructor (44 for 300 on the device). The three of operators over literals that were open are closed (#1350), and the payload laid out at another type (#1348). In the evening the five of the native lane closed (#1367 to #1371), with the optimizer's rewrite (#1361), the complement on the C lanes (#1366) and the function literal's local (#1365). Four more were found, each run on the tip (the first section): the Metal realization of a kernel applies an operator at Metal's type and cuts a 64-bit index before its check (closed, #1373); the native lane compared a signed narrow value with a negative constant wrongly in a unit its witness check passed (closed, #1372), and it converted an integer literal to a float from its low 32 bits in a function with an effect, which nothing of its checks reaches (closed, #1377). A callee and storage named like a builtin type, and the Metal emitter's cast, are closed (#1374). In the night two more of the Metal realization were found, each run on the tip's code: two locals of a kernel written as one Metal name (14 for 107 on the device), and a buffer of `Bool` that has four bytes an element on the host and one on the device; both are closed (#1387), with a function under a float intrinsic's name that was the intrinsic on the device. In the night after, fourteen more classes were found, each run on the tip's code, and four of them are closed. Of the ten that are open a lane gives a wrong value in four: the host form of a kernel whose local has a name the compiler declares (1 for 42, or a program that does not end), a call the compiler generates that the program's refinement captures (a trap for 42), a derive that reads a builtin type's name as the declaration (3 the same as 4), and a function value named like a macro of the C library; a repair is pushed or made for each but the first. |
| G11 Safe subset | No known way for safe code to reach undefined behavior. Emitted C is clean under AddressSanitizer and UndefinedBehaviorSanitizer over the corpus and the committed probe sets. A removed check is a discharged obligation. | **Does not hold, with no way known on the default build.** The one that was known on the morning of 2026-12-01 is closed: a view of an array that a block declares, yielded by the block and read after the block ended (`borrowing-ownership` F11), is refused since #1200. The 23 critical and high findings of the red team hold on the default build, both sanitizer recipes, `--native` and `--verified`, and 129 of its programs hold on the default build. The standing sanitizer run lacks `-O2` and the probe sets. Open: `borrowing-ownership` F7 (Q6); the machine operations that need no `unsafe`, and externs and trusted assembler units that are not recorded assumptions (Q24), so "safe code" is not yet checkable; in native validation a `proven` verdict needs the machine code to trap exactly where the Oak body traps since #1215, with the completeness of the trap collector audited and not proven; a simulated realization (`entropysim`, `replace io => iosim`) builds into a product since `73e74e6f`; a removed bounds check still rests on pattern matching. **Since 2026-12-03 ways are known on the default build again** (the first section): an operator over literals in a body whose fold has no value is undefined in the emitted C (`7 / 0`; the repair has been through the gate once), and a view of a local array leaves its function in a payload whose type parameter is spelled like a builtin type or a declared struct or refinement, which the borrow checker reads as that type, as two more judgments do: such a payload may be a function that was never stored, and the program calls it (found on 2026-12-04; closed, #1358). The first is closed (#1350). **A third way was found the same day**: an arm of a match that the checker reports unreachable is not checked, and when the scrutinee was assigned in between it is the arm that runs: a division there is C's own (three results on three lanes, and the sanitizer's report), and a view of a block's local is read after the block has ended (closed: #1359 checks every arm, and #1363 ends the narrowing where the name may change). No way for safe code to reach undefined behavior on the default build is known on the tip. Left beside it: the arm of a variant that an instance of a generic function excludes is unread, and a C caller that hands an exported function a value the type forbids reaches it. |
| G12 Fail-closed front end | No program the front end accepts fails in the C compiler; no input makes the compiler panic, hang or drop source text silently. | **Does not hold.** The differential in the tree (#1213) holds 1,256 programs, and a test fails if one of them passes `oak vet` and fails in the C compiler; three did at the inventory. Kinds outside that list still do: `int(5)`, `uint(5)` and `uptr(7)` (Q4); more than 2,048 early returns in a row, which is the C compiler's limit on nested brackets; and one of the six conversions from a float to `u128` (Q55). The parser is bounded since #1220: nesting stops at 1,024 levels, a row of operators at 100,000 and a run of early returns at 32,768, each with a diagnostic where a Go stack overflow was, and a file is told of 20 syntax errors at most; the layout pass finds each bracket group once. Behind the parser nothing is bounded by a rule: the reviewers' 168 hostile inputs, timed again on 2026-12-03, each end within 20 s and 136 MB with no fatal error, and a 2,000-term expression passes `oak vet` and crashes the C compiler, and so do 2,049 early returns in a row. A type declared inside a body passes `oak vet` and stops in the C compiler (not assigned), and so do a call of a generic function with a shape constraint from above its declaration (right with #1285, before its gate), an anonymous record literal as a statement, two tail cycles whose names join to one C name, and a function with a body that is named like a layout builtin (each written up). A block arm that is indexed or stored through where it stands builds since #1234, and a store into a value with no name is refused where code is generated (`OAK-T1106`, Q60). A C failure still reaches the user as the C compiler's text. What closed since the review is in §8, each shape a diagnostic or a build now; every diagnostic has a place (#1145). On 2026-12-03: `oak vet` and a build agree on every refusal of a top-level binding but an initializer the emitter cannot evaluate (#1333; that one is in work); two shapes of indexed sum types pass `oak vet` and do not build, both in work (`x := Expr.Int(5)` stops in the C compiler, and the optimizer refuses a program that has an instance and an identity it rewrites); a file given alone that declares a nested module and imports no package is refused with the fallback code where its directory builds (in work); and the gate reads what the C compiler prints for the differential's programs, which is nothing (Q70). Since #1340 the two shapes of indexed sum types build. By the tables of the change in work, 309 of 1,960 generated initializers pass `oak vet` and do not build, and the optimizer's identity rewrite refuses a program the checker accepted in two more ways (closed since, #1361). Since #1343 a file given alone and its directory are one program to `oak vet`, `oak build` and `oak prove`: of the tree's 2,253 one-file programs 12 differ, the test files of `examples`. On 2026-12-04: with a type declared under a primitive type's name, three stages took its constructor for the builtin's by the spelling (a fold of a global, which stopped a chain; the optimizer's identity rewrite; the inliner, where the build ends in `OAK-I0001`); `x + uint(5)` with no declaration of that name passes `oak vet` and stops in the C compiler (Q4); and by the table of the change about a generic function declared in a body, 19 of 1,404 generated programs pass `oak vet` and stop in the C compiler on the tip, and none with the change. That change landed (#1351), with #1350 and #1348. Found on 2026-12-04: an arm the checker rules out could hold anything, so `oak vet` accepted a program that stopped in the C compiler (closed, #1359); the narrowing of a scrutinee survived an assignment, so a match of one arm was accepted as exhaustive and trapped (closed, #1363); and the loader knows the UTF-8 builtin and the library builder's calls by a spelling that a declaration of the program can take (Q73). The optimizer's two refusals of a program the checker accepted are closed (#1361), and a function literal whose body declares a local of a sum type, an array or a string, or holds a list literal or a slice, builds (#1365). Left: in the one arm that is still unread, of 112,611 generated programs that `oak vet` accepts about 7,900 hold a name the emitter writes for what it cannot emit and the code generator refuses 4,300 more; and a type that is another type under a primitive type's name stops every build on the layout agreement where a field or a payload is annotated with it (closed, #1386). Since #1374 a call the checker types as the constructor of `int`, `uint`, `ptr` or `uptr`, or as `string(s)`, is refused by the compiled lanes (`OAK-T1105`; Q4) where 452 rows of its table stopped in the C compiler. Since #1385 a value of type `never` that flows into an expected type is built (253 of 598 generated programs that `oak vet` accepted were built by no lane) and a `try` that cannot propagate is refused once, at the `try`. One text has two verdicts by the package it stands in (the seventy-fourth and seventy-fifth classes, in work), and a parameter of type `()` passes `oak vet` and stops in the C compiler (a refusal is pushed, #1392; Q79). |
| G13 True verdicts | A false or trapping theorem is never reported settled, in any solver mode or file form. A corpus of false theorems is a release gate. Everything stated is checked: theorems in test files, laws, `static_assert`. | **Its first sentence held on everything that had been run until 2026-12-01, and failed in ten classes that day**, none of them in the review's battery (the first section lists them). On the default path a false theorem was `decided` once (#1221) and a true one `refuted` once (#1256); in the other classes `--solver self --cross none` settled a false theorem and the default mode said `open`. Nine are closed (#1262 closed two under the self mode, #1270 a claim about a NaN that the default mode settled), two more shapes of one of them since (#1281, the prover session's), and the span over a literal (#1277: of 134 programs tried, 42 true theorems were refuted). **Five are open on the default path**, each run by the fix effort: a type declared twice in a file given alone, decided against the built program (#1289, before its gate); an arm's binder with the name of a local, where a true theorem is refuted and a false one decided; the program's own `Result` with `Err` first; a function declared in a body after its use (right with #1285, before its gate); and a function named `utf8__valid` in a file given alone. The default mode takes a refutation of the Oak enumeration without asking the interpreter, and both bit-level deciders share one lowering of an Oak body, so neither cross-check sees the second of these. The battery is in the tree and runs in every solver mode, Wasm included where a runtime exists: 284 cases, none settled, and a true twin is never refuted (#1216, #1222, #1233, #1268). **It is a release gate** since #1217. `oak prove` states and refutes the laws of scalar functions, in the Oak shell too (#1224), and the build still consumes a refuted law (Q37). `--verified` verifies afresh since `98020e38`. **On 2026-12-03 two more classes are open on the default path**, both of indexed sum types (the first section): a true theorem over a parameter of an instance is refuted with the tag of a variant the instance excludes, and a theorem is decided about a zero value that is such a variant, where the built program traps. The second is closed since #1340, which refuses the declaration. A third was found in the night: a false theorem over an instance whose payload a result moves is `decided`, and a true one refuted (the thirty-fifth class, whose built program #1340 refuses; the repair, #1348, is in work again after it let a borrow escape through a moved payload and was taken out of the gate). For operators over literals a prover decides a theorem that a built program contradicts on 59 rows of a table of 721: there the verdict is the language's and the build is wrong (in work). The class of the excluded tag is closed since #1353. **On 2026-12-04 two more are open on the default path** (the forty-first and forty-second classes): `oak prove` decides a theorem that every built program contradicts for a local, a parameter or a binder of function type named `int`, `uint` or `uptr`, and for an inferred local or list of a refinement declared under a builtin type's name. In both the provers follow the checker, and the lowering or the C emitter reads a spelling. **Two classes in which `oak prove` decides a false theorem on the default path were found the same day**: the provers' Go half reads a constructor by its spelling (with a refinement named like a builtin both engines agree on a false theorem; four sites, the two in `asm/` repaired (#1368), the two in `prove/` on a branch that waits on the owner's word), and at `u128` it applies a minus or a complement at its operand's width (on a branch that waits). The instance whose payload a result moves is closed (#1348), and operators over literals (#1350). `oak prove` ends in a stack overflow for a refinement named like its own base beside a `u128` theorem (a branch that waits). The forty-first and forty-second classes are closed (#1374), as are the complement and the function literal's local, where a decided theorem contradicted every build (#1366, #1365). Twelve branches of the prover session wait. In the night of 2026-12-04 to 2026-12-05: both modes refute a true theorem where a type of the program has the name of a parameter or a local, since they decide by the interpreter (the seventy-third class; a repair is pushed, #1396); both decide a theorem that every build contradicts where the interpreter takes a library call for a method of a later local (the sixty-seventh; pushed, #1394); the default mode refutes a true theorem at `u128` beside a refinement declared under that name, and both modes decide a false one for a parameter written `int` beside a refinement declared under `int` (the sixty-second class: by the prover session's table of 134 programs on the tip the default mode is wrong in 74 rows, and in none with its branches, which wait); and by the prover session's own runs `--solver self --cross none` decides two false theorems beside a refinement declared under `u8` (branches that wait). |
| G14 Certified verdicts | Every settled row carries a certificate a kernel written in Oak checked. Caches hold certificates or are bound to the compiler's content hash, live in an owner-checked directory, and are never the only basis of a `--verified` build. | **Holds for one kind of row.** Only clause verdicts carry a certificate (LRAT, checked by a kernel in Go and one in Oak), and only under `--solver sat`, inside `--solver self` and with `--certify`. The default mode certifies 0 of 477 decided rows; `--solver self` 153 of 314. Diagram, enumeration, word-level, exploration and native `proven` verdicts carry none, and nobody is working on certificates for diagrams, which decide most rows. The cache sentence holds for `--verified`; a plain `--native` build still believes a verdict file its owner edited, and a solver planted in the user's own proof cache still runs. |
| G15 Lean replaced | No claim in the v1 evidence statement cites Lean. `oak prove` and its statuses name no external tool. See Q1 for how much of `spec/lean` must be gone. | **Further away than at the review.** `spec/lean` went from 901 files and 11,261 theorems to 1,220 files and 17,030 theorems in two days; three quarters of the new theorems are library proofs over the extraction, and none has a completed CI run. 96 of 108 proved rows in `STATUS.md` cite Lean. The native corpus went from 264 theorems to 467, and decides in a second round trips that take hundreds of lines of Lean. The ledger of stage C0 has not started. |
| G16 Model checkers replaced | Safety, liveness under fairness, deadlock and reachability are checked natively with replayable counterexample traces. TLC, Apalache and Stateright are not run by any workflow. | **Further away than at the review.** Five workflow jobs run TLC, Apalache or Stateright, where three did, and 28 modules that exist only in TLA+ were added for the library. Natively: safety, with a shortest path that is replayed before it is reported; two forms of liveness, with fairness per step name only and no lasso; no form for deadlock or reachability; traces are not yet replay artifacts of `oak test`; no compiled engine. The two unsound verdicts the review found are fixed and held by tests. |
| G17 Sail replaced | The instructions the compiler emits have one description in Oak source from which the validator's semantics are taken. Sail is not run by any workflow. | **Not started, and nobody owns it.** No Oak file describes an instruction. `formal-sail.yml` runs its three jobs on every pull request, unchanged. The validator's hand-written semantics in Go grew from 12,512 lines to 14,006. `stdlib/bits.oak` states what six instructions compute and the native lane selects them by proof (#1060), which is the bridge of row E4 in miniature. |
| G18 Fast proofs | Deterministic budgets in CI: the native law suite cold in 60 s, certificates alone in 10 s, one obligation in 1 s at the 95th percentile, 1 million protocol states per second. `oak prove` accepts a time limit and stops when told to. | **The mechanisms exist; nothing is held.** Every rung has a counted budget, the command has a time limit and stops on a signal. There is no single budget, no reason codes, no baseline of counters and no CI job, and none of the four numbers is measured. The default mode's winner no longer depends on the clock (#1190), so one input gives one output, and its cross-check is set up once for a file (#1230: 2,000 theorems in 0.3 s where they took 35). A word-level rung decides `x * y == x * y` over `u64` in zero nodes; it is Go only and has no certificate. Exploration was last measured at 5,000 to 11,000 states per second. |
| G19 Decided surface | The decision register (§6 and the review) is closed. One grammar is normative and the parser accepts no other. Future words are reserved. A feature gate and an enforced language version exist. `STABILITY.md` has a row for every surface and no row contradicts behavior. | **None of the six conditions holds.** The register is 424 questions in 181 rows, and no row of §6 has an answer recorded. No word is reserved; `oak 99.0.0` in a manifest builds; `experimental` is an unknown directive; `10-syntax.md` has no grammar; `STABILITY.md` has the same seven frozen rows; `CHANGELOG.md` exists with no rule behind it. |

Where the production gates stand:

| Gate | State on 2026-12-01 | Left for v1 |
| --- | --- | --- |
| G1 Target CI | **CI is stalled, not red.** Each workflow's slot is held by a run that waits for a runner, so later pushes are replaced behind it; a verdict arrives 9 to 24 hours late, for about one commit in two hundred. 646 commits have landed since the last green `CI` run (2026-11-28). `ARM64 hosts` has one green run of 634; the native-solver lane has never completed. The branch is unprotected. Hash, crypto and hosted-runtime tests run only on x86-64. | A verdict for every batch within the hour on the three targets, a required check, and a per-commit ledger showing each test passed on some lane. |
| G2 Agreement | Superseded in strength by G10. | Nothing beyond G10. |
| G3 Known failures | The corpus's known-failure list is empty. On the tip no test of the `compiler` package fails (2,310 tests, 2026-12-01), the root test that was red is fixed (#1187), and one root test does not finish (`TestOakShellAgreesNative`). Findings without a corpus case are in no list. | An empty list, held by a run. |
| G4 Releases | No tag, no release, no tag ruleset. The draft-release workflow exists; its three green rehearsals predate the notices step. Eight build outputs are tracked in the repository. Archives are arm64 only. | Tag `v0.1.0` from a qualified commit; archives for the hosts Q12 decides; signing if Q13 says so. |
| G5 Compatibility | 7 surfaces frozen. A changelog and a contributing guide exist (`c11b6402`); no rule in CI, no release notes, no change process. | G19, plus a `## Changes` rule enforced in CI. |
| G6 Hosted runtime | Works for a command-line program through the C lane on the three targets. Paths to 4,096 bytes, a read-only file system reported as `Access` and `stat` at 2^32 bytes work since `0b299995`. Nothing that writes to the host links under `--link oak` or `--verified`: a six-line hello is refused. There is no general file package: no sequential or append access, no `rmdir`. | A general file package on the three targets with its simulated twin; Q9 decides whether hosted programs are in the verified profile at 1.0. |
| G7 Standard library | 100 packages, where the review counted 56; 2,560 public declarations, where it counted 1,166. Ten are stabilizing and 83 have no mark. The flat prelude injects 80 names, and one library import still exposes all of them. Two naming regimes and six failure conventions coexist. | Workstream S: the cut (Q7), then one sweep per package. |
| G8 Diagnostics and tooling | The registry holds 158 specific codes. 401 of 788 emission sites (51%) still use a fallback code, and a test holds each package's count so that it can only fall (#1219); over 9,696 programs, 246 diagnostics carry a fallback code where 2,308 did. Every diagnostic has a line and a column, and a place in generated code (#1145). `oak test` names no source location for a failure. | Workstream T. |
| G9 Performance | Measured again on 2026-12-01, in instructions: start-up 1,827 million to 110 million; a rebuild of an unchanged program 5.2 to 28.6 billion to 118 million; a check of 8,000 functions 134 to 254 billion to about 20 billion, linear on five shapes; an empty `import(std)` binary 397,840 bytes to 16,848. Two costs that entered with fixes on 2026-11-29 were removed on 2026-12-01 (F10, F11: #1203, #1204), and a long line of additions is linear (#1214). Fourteen counters, a growth ratio on six shapes and a baseline for three inputs are held by a test in the tree (#1225); no CI job runs it. | Workstream F: a gate on deterministic counters. |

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

**On 2026-12-01.** Four inventories:
[types, patterns, syntax and arithmetic](v1-roadmap-2026-12/language-types.md),
[borrows, effects, memory and concurrency](v1-roadmap-2026-12/language-memory.md),
[the C backend, the optimizer and the pipeline](v1-roadmap-2026-12/backends-c.md),
[the native lanes, Wasm and cross targets](v1-roadmap-2026-12/backends-native.md).
Of 336 entries, 94 are done, 76 done in part, 117 open and 48 wait on a
decision. The table above cites 30 of the C backend's 57 items; the
inventories hold the rest. The path to the three gates:

1. Now, with no decision. Refuse a block's value that carries a borrow of
   the block's own local (A7; landed, #1200). Make a call work as an
   argument of `c.own` and `c.borrow` (landed, #1206). Close the shapes
   that pass `oak vet` and fail in the C compiler: function values on
   the C lane (landed, #1228), identifiers the C compiler refuses
   (landed, #1223), block arms read in place (landed, #1234). Bound the
   parser (SF-11; landed, #1220) and the emitter on hostile input (CP-12,
   and a run of more than 2,048 early returns, which the C backend
   nests: not assigned).
2. G10 as a job (A18). Commit the reviewers' probe sets and the result
   differential, with a baseline in which no program is refused by the C
   compiler (landed, #1213, with the nine programs; run by hand). Extend
   `tools/lanes` with the interpreter and every optimization level,
   comparing output and traps over generated programs that have effects
   and fresh seeds (a suite that compares the value of every builtin
   operation on ten lanes landed, #1259; operations composed are not in
   it). Run the sanitizers at `-O2` and the
   corpus's native lanes on an arm64 job. Then make it a required check
   (R1), and put the defects of 2026-11-30 back one at a time to see each
   one fail it.
3. After Q6, resource parameters: the one critical finding of the borrow
   area. After Q24, the machine operations and recorded assumptions, which
   make "safe code" checkable. After Q4 and Q5, the integer model and the
   grammar chain, with workstream L.
4. Native validation: the two-way trap obligation (landed, #1215), then
   a step budget for canonicalization, then a census of the library's
   verdicts. The one unbounded case that was seen (a CI shard that sat
   five hours) is fixed on the tip (`692bd89b7`). An input that needs a
   budget is known since 2026-12-01: verifying `le_init` of the Oak
   solver does not end in practical time inside the case split of the
   two-way trap obligation (#1215), which has no bound on its work, so
   the verified native build of the solver could not finish (found by
   that session). #1283 bounds the decision's work; the whole build,
   run here alone on the tip, was still stopped at five minutes and
   8.4 GiB, and that session is running it in shards. Whether the
   native CI lanes finish is not measured.
   The mixed-width float defect of 2026-12-01 showed what is behind row
   B4: the validator's model of a body and the lowering each took an
   operand's width from the syntax, by one shared rule, so a wrong
   program was `proven`. Since #1267 the validator reads the checker's
   types for the bodies the native lane lowers (reported by its author;
   inferred locals are still declined). A generated
   differential of the model against the interpreter (N-03) landed for
   scalar expressions (#1256) and found three more disagreements; spans,
   indexes, records, loops and calls are not in it. By that session's
   profile about two thirds of a run is the bit-level attempt that ends at
   its node budget, on functions that are never proven, which is what Q47
   is about.
5. Last and longest: a removed bounds check as a discharged obligation (A5,
   L; behind B4, C1 and G18), and the native verdict against the body
   before Oak-level rewrites (W11, L).

Two rows are added to the table above by this inventory:

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| A21 | The reviewers' nine real programs in the tree as a suite, built and tested on every lane with the corpus. One of them broke on 2026-11-29 and nothing noticed. | `dogfood-systems` §6; inventory N3 | M |
| A20 | The medium and low probes re-run on a schedule, not only the critical and high rows. A finding that was medium because something else was broken becomes critical when that is fixed: `borrowing-ownership` F11 did. | inventory, 2026-12-01 | S each run |
| A22 | One resolution. Every use of a name carries the declaration the checker resolved it to; the passes that write or move a name carry it along; no later stage looks a spelling up in a table of its own. Until then, a check after the last such pass that fails closed when what a scope finds is not what the pass meant, and a file given alone goes through every check of the loader. Measured on 2026-12-02 by the repair of the passes (#1299): an identity fits in the padding of `ast.Identifier` (176 bytes, 172 used); resolving every body of `./prove/solver` once is 5 to 7 ms of 1.6 s; the cost is about 2,200 lookups by spelling in 135 files outside `asm/` and a dozen routines that copy syntax. Its first piece is agreed (2026-12-02, after a verified miscompile through a binding named like a library): the checker records on a call that it is a library call, the passes that copy or rewrite a call carry the mark, and the readers of the validator and of the native lowering require it; the checker and the passes are the fix effort's, the readers the native-validation session's. | Not in the review: the audit of name tables of 2026-12-01 (thirteen classes of wrong verdict and wrong value, and two more of the same family found on 2026-12-02; tables indexed by a spelling at 635 sites in `typechecker`, 658 in `compiler`, 376 in `codegen`, 928 in `asm`, 460 in `nativegen`) | L |

Nobody is on: the lane differential as a job, the three generators (TS-16,
APR-5, AR-14), host facilities under `--link oak`, the bounds on hostile
input.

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

**On 2026-12-01.** [Inventory](v1-roadmap-2026-12/prover.md). Of 66
entries, 14 are done, 24 done in part and 26 open. The path:

1. G13 held, not only true: ratify Q2; commit the false-theorem corpus and
   run it in every solver mode and both file forms as a check the release
   workflow depends on (B9, M; landed, #1216, #1222 and #1233, with the
   step in the release workflow, #1217). What had to
   come before it has
   landed: the default mode's winner does not read the clock (PE-15,
   #1190; five runs of one file gave five outputs before and one after).
2. G14, first step: settle the status words (Q46), then put an evidence
   class on every row with `--require certificate` (SH-04, M). It turns
   "how much is uncertified" into a count.
3. G14, the core: certificates for diagram verdicts, with a definition rule
   in both kernels (PE-12, L); for the word level and `u128` (L); for
   enumeration (M). Running the certificate rung on the default path when
   the diagram exceeds its budget is the cheap first move: it is built, it
   is certified, and it already decides loop claims that the default ladder
   leaves open. What is undecided is its cost in time. A design for the
   diagram class is proposed by the prover session
   ([diagram-certificates-2026-12.md](diagram-certificates-2026-12.md),
   #1226): extended-resolution proofs from the diagram's own operations,
   one definition step in both kernels, RUP the only inference, about two
   months to the release check. Who owns it is Q45.
4. A store that holds certificates, a re-check-only mode, and a manifest in
   a package archive (PP-15, TP-17).
5. G18: counters in `--json`, a benchmark suite with a baseline and a CI
   job (PP-06); one step budget with reason codes (PP-05).

Parity of the prover written in Oak, in the prover session's order:
recovery at top-level declarations in the Oak parser (landed, #1201),
the token capacity (landed, #1209), a word-level rung (landed, #1218) and
law obligations (landed, #1224). By its census the self shell decides
17,570 of the rows Go decides, where it decided 10,206, and 180 rows have
no self row, where 7,230 had none. Landed on 2026-12-01 after that
census: mixed float widths in the Oak solver (#1231), the cross-check
set up once for a file (#1230), the shell's row table sized for the file
(#1232; it was silent past 4,096 theorems), the conversion of a `u128`
to a float in the interpreter (#1240), float literals read right
(#1252), conditionals typed by their context (#1257). Then the
arguments of float intrinsics typed in Oak (#1262) and the checked forms
and conversions taken in Oak (#1266), narrow and checked conversions
from a float (#1272), a conversion's operand at its own type (#1273), an
operand typed by its context (#1281), and a differential of the Oak
shell against the interpreter over generated bodies (#1275). Next, in
its order: a case for every NaN in the self mode, then generics. Over those 267 files the two never give opposite
verdicts; on generated theorems about mixed float widths they do, which
is how that defect shows in the default mode.

Nobody is on B9, the evidence class, or certificates for diagrams and for
the word level.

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

**On 2026-12-01.** [Inventory](v1-roadmap-2026-12/replace-lean.md). Of 96
entries, 14 are done, 16 done in part, 47 open and 17 wait on a decision.
Stage C0 has not started. C1 has mostly landed as capability: the round
trip of a variable-length integer for every `u64` is decided in a second,
where its Lean proof is 908 lines. C2 has clause certificates and an
evidence format for one theorem. C3 and C4 have nothing. The review's
estimate of nine to fifteen months for the whole replacement is void: the
tree supports no burn-down until the ledger exists, and `spec/lean` doubled
while the plan was being read.

1. Decide Q1 and the rule for new Lean (Q38); land the ledger (RL-4) and
   the rule (RL-5). Until then the end of the path moves every day.
2. A certificate for every kind of verdict (with workstream B).
3. Obligations from the checker for bounds, matches and loops (FE-7,
   SH-07; L). It needs G18 to hold with certificates on.
4. Coverage and borrow certificates; the type lattice and extents from one
   source (RL-17, RL-18).
5. The generated evidence statement, with no Lean row (FE-4, FE-10).

That is three large and three medium items in sequence: seven to eight
months at the sizes' upper bounds, from the day step 1 is done and
diagram certificates have an owner. The loop rule with lemmas (RL-15,
RL-10) is the bulk of stage C3 and should start now whatever Q1 says: the
binary search needs it, and so does every library law over a loop.

What must be Oak source for the evidence statement to cite no external
prover is small, and most of it exists: the kernel (it lacks a definition
rule, a check of rewrite steps and a replay rule); the encoders (the Oak
lowering lacks checked forms, tables, globals and `where` types); and the
shell that says which evidence settles a row, which is Go in the default
mode. Nothing in `spec/lean` is needed for the statement to be true.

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

**On 2026-12-01.** [Inventory](v1-roadmap-2026-12/model-checking.md). Of 38
entries, 2 are done, 8 done in part, 17 open and 10 wait on a decision.

1. Three decisions: the four semantics of D3; what becomes of the in-tree
   TLA+ at v1.0 (Q40); which of the four explorers now in the tree the one
   engine replaces. And a rule, now, against new jobs that run an external
   checker.
2. Property forms, fairness per thread, and lassos as replay artifacts (D5,
   MC-17, D1); then the port of `sync`, which retires its TLA+ job.
   Stateright can retire earlier.
3. The compiled engine (D2, L) with the test-host hooks (D4), then the
   benchmark gate (D6). This is all of G18's clause on protocol states.
4. Scenario exploration in `oak test`, or wider protocol data; then the
   port of `crdt`, whose largest instance is 18.8 million states.
5. The TLA+ export settled, and the Oak explorer taking payload steps;
   then Java leaves CI.

Nobody was on any of it on 2026-12-01. On 2026-12-02 a compiled explorer
landed by direct push (`6f9744aa`, `prove/explore`, 6,500 lines). By its
commit message: states packed in fixed-width words with full-word
equality, a breadth-first search with parent links for shortest traces,
a state budget that fails closed, deadlock, reachability and invariant
checks, a fair-cycle search with weak, strong and per-payload fairness,
a versioned trace format with an independent replay verifier, and
two-phase commit, single-decree Paxos and Raft leader election as
benchmarks. That is rows D1, D2, D5 and D6 in part. It passed no gate,
and the fix effort has not run it: which of the explorers in the tree it
replaces, and how its verdicts are held to the others, are the first
decision of the list above.

### E. Native instruction-set models: replacing Sail (G17)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| E1 | Reserve `u<N>`, `i<N>` and `bits` as type names. | ISA-01 | S |
| E2 | A redistributable source for encodings and system registers, and upstream notices retained in derived source where the terms require them (§7). | ISA-02, RH-02, RH-03 | M |
| E3 | `isa/arm64` in Oak for the instructions the compiler emits: 89 mnemonics in 261 forms by the census of 2026-12-02 (`asm/census`), and 39 more mnemonics that the emit sites can build and no program of the tree reaches, with state, `encode`, `decode`, `step` and a law file. | ISA-05 | L |
| E4 | A bridge suite holding every modeled form to today's verifier; then validation of the encoded bytes, decoded by the model. | ISA-06, ISA-07 | M each |
| E5 | The Go path executor takes each instruction's term from the model; the hand-written semantics are deleted. | ISA-08 | L |
| E6 | Retire the Arm-side Sail material and the generated decoder batches. | ISA-15, ISA-16 | S |

RV64, system-level state, IEEE floats in the model and a native check of the
memory-model litmus tests are 1.x (Q11).

**On 2026-12-01.** [Inventory](v1-roadmap-2026-12/instruction-models.md).
Of 37 entries, 1 is done, 2 done in part, 24 open and 10 wait on a
decision. Nothing had started until 2026-12-01, when the census of row
N1 was taken up by the fix effort (the native-validation session said
it is not its own and gave its shape). It landed on 2026-12-02
(#1298): `asm/census` holds, for darwin/arm64 and linux/arm64, the set
of instruction forms the native lane can put into a body for the
library and the regression corpus, read where the seam checker is
handed them and before anything is encoded, with a test that fails
when the set moves. It is 260 forms of 88 mnemonics for darwin/arm64
and 261 of 89 for linux/arm64, where the review had measured 187
shapes of 67 mnemonics for two programs; 80 forms are new against it.
One form has no model in the validator, `svc #imm` in the Linux start
stub. The emit sites can build 39 more mnemonics that neither the
library nor the corpus reaches natively, and the validator has no case
for six of them (the five float rounding instructions and `mrs`). The
lists are the scope of E3. **On 2026-12-03** the sweep of the `simd`
and `arm64` catalogs became the census's third part (#1331): 172
forms, 69 of them outside the two lists, 44 of those without an entry
in `isa/arm64` and one without a model in the validator. The builtin
operations were not lowered by the census: the scalar float
intrinsics alone emit ten mnemonics that no list held (the
native-validation session's measurement). The fourth part, over the
value differential's programs, landed the same day (#1338): 36 forms
more, 10 without a model in the validator and 20 without an entry in
`isa/arm64`. So the scope of E3 is the two lists, the catalog lists
and the value lists: **365 forms of 113 mnemonics for darwin/arm64
and 366 of 114 for linux/arm64, 64 of them without an entry in the
instruction model**, where this note gave 261 forms. Of the 39
mnemonics that only the emit sites showed, a program reaches 25;
none reaches the atomic loads and stores of a byte and of a half
word, `csinv` or `mneg`. The stream still has no owner, while the
code its last step deletes grows daily.

1. An owner (Q45); Q11 (RV64 and the Sail workflow) and Q18 (the basis of
   the tables generated from Arm's XML). The census test of the forms
   the native lane emits for darwin/arm64 and linux/arm64 is in the tree
   (#1298) and fixes the scope: 89 mnemonics in 261 forms, and the 39
   mnemonics that only the emit sites show.
2. E3: `isa/arm64` in Oak (L), in three parallel slices. It can start
   today, in the subset both lowerings accept.
3. E4: every form proven by today's verifier against its model function
   (M).
4. E5: the path executor takes each term from the model, class by class
   (L). It needs B4.
5. E6: retire the Sail material and reword the claims (S).

Four to five months for one worker, about three with E3 in parallel.
WebAssembly needs nothing from this stream while Q10 stays "no".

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

**On 2026-12-01.** [Inventory](v1-roadmap-2026-12/performance.md) and
[measurement](v1-roadmap-2026-12/performance-measurement.md), in
instructions retired and peak memory, because the machine was too loaded
for time to mean anything. Of 27 entries, 5 are done, 4 done in part, 12
open and 4 wait on a decision. F2 and F3 are done. F1 holds except with
package-level bindings: 8,000 functions with 8,000 constants take 112
billion instructions to check. F5 is fixed for call chains (a chain of 60
costs 23.8 billion where it cost 527.7) and worse for programs that call
the library (a 20-line one costs 327 billion and 3.6 GB, 40 times its C
build).

1. F10 and F11 (S each; landed on 2026-12-01, #1203 and #1204). Both costs entered with fixes on
   2026-11-29, before the fix effort's gate measured anything.
2. F7: the counter gate in CI (M), straight after, so that its baseline
   records the gains. The counters, a growth ratio per shape and a
   baseline in the tree landed (#1225); CI does not run them yet.
3. After Q14: `--opt 2` by default, and `--opt` on `oak test`. Generated
   code at the default level retires 3.9 to 5.5 times the instructions it
   does at level 2, and since unused code is stripped the library no longer
   pays for the difference at compile time.
4. F12, then F13.
5. The nightly wall-clock run and its public page.

Four rows are added to the table above by the measurement:

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| F10 | A function's capture facts computed without copying the set of bound names. Quadratic in a package since #915: 25% of the instructions and 60% of the bytes of building the largest Oak package. Measured removed, with identical emitted C: 52.8 billion instructions to 32.6. | PERF-19 | S |
| F11 | No index of the library's exports on every compile. Since #893 every library package is parsed to build an index that one suggestion reads: four fifths of a hello-world build. Measured removed: 2,786 million instructions to 476. | PERF-20 | S |
| F12 | One type check per build. Once a helper is inlined the tree is cloned and checked again; a build costs 2.2 times a check. | PERF-21 | M |
| F13 | Library code that a program did not change is not checked again. Today any edit, a comment included, costs the whole front end. | PERF-5 | M, then L |

F9 is not first. Tokens are a third to two thirds of what a check
allocates, and a 72-byte token would save 9 to 16% of it; the two trivia
slices that every syntax node carries and that are always empty are 16 to
21% of what a check keeps, and are cheaper to remove. Also measured: the
REPL's long line is quadratic in one function (PERF-23), and a program with
8,000 generic instantiations is refused by a cap of 2,048 that no chapter
states (PERF-24).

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

**On 2026-12-01.** [Inventory, with the decision register](v1-roadmap-2026-12/freeze.md).
Of 40 entries, none is done in full, 15 are done in part, 20 are open and 5
wait on a decision. The stream is short in work, about twelve small items,
ten medium and two large, and long in decisions: nothing in it can start
before one.

1. The owner's decisions, in the five sittings of §6.
2. One migration in v0.2, in this order, because a user should migrate
   once: reserve words (L1); the separator, the removal of spellings with a
   formatter that rewrites, and the written grammar (L2); the integer model
   (L4); results that must be used (L6). §5 used to put L4 and L6 in v0.5.
   They reject programs that compile today, so they belong here.
3. In parallel: the feature gate and the enforced `oak` line (L3).
4. What the library cut needs from the language (L5, L7, L11), before
   v0.5.
5. The record (L10) and the conformance files (LDF-19, L); then one
   release-candidate cycle with Oak OS and the database.

The cheap breaking changes are nearly free today: 5,385 declarations are
in the canonical form against about 70 lines in other spellings, and no
`.oak` file of the corpus uses a machine-sized name. They get dearer with
every release, and one already has: at the review no file used a word of
the proposed reserved list, and six declarations do now, one of them a
public library function.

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

**On 2026-12-01.** Three inventories:
[core and text](v1-roadmap-2026-12/stdlib-core.md),
[crypto, hosted runtime and networking](v1-roadmap-2026-12/stdlib-hosted.md),
[the reviewers' programs and the examples](v1-roadmap-2026-12/dogfood.md).
Of 195 entries, 31 are done, 53 done in part, 74 open and 36 wait on a
decision. The library grew from 56 packages to 100 in two days. A proposed
cut for Q7 puts 26 packages in the promise, folds 2 into others, marks 28
experimental and leaves 44 to the inventories of their own areas. Among
the 26: eleven need a rename, none of their eleven state records is
opaque, seventeen have no test suite that imports them by path, and five
did not exist at the review.

1. Q7, with the placement of the new packages; whether flat `import(std)`
   is in 1.0 and what is in scope with no import; the surface style (names,
   one failure convention, one convention for mutable state).
2. The four core types become language items and the other prelude names
   leave (S1 with L5).
3. Migration off `import(std)`: 55 example files, 117 files under
   `compiler/`, 47 documentation files. The longest piece.
4. One sweep per package over the cut.
5. The hosted runtime (G6): the failure convention and the file API
   decided, then a general file package on the three targets with its
   simulated twin (L); up to three months after the decision.

Needing no decision, and able to start now: the hosted, hash and crypto
tests on the arm64 hosts; the nine real programs as a suite (A21). A rule
for simulated realizations in a product waits on Q39. The networking
library went the opposite way to the review's recommendation: it is
`stdlib/net/*` now and the release workflow ships its archive. Its
critical finding, that one idle client stops every server built on
`http.serve`, was never re-run and is unchanged in the source.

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

**On 2026-12-01.** Two inventories:
[command line, diagnostics and testing](v1-roadmap-2026-12/tools-cli.md),
[modules, editors and documentation](v1-roadmap-2026-12/tools-modules.md).
Of 149 entries, 24 are done, 58 done in part, 56 open and 11 wait on a
decision. Most of what closed in modules, the language server and the
documentation closed by direct pushes on 2026-11-30 and has no CI verdict.

1. Decisions that remove things in use, before v0.2: the legacy
   command-line forms (`oak file.oak`, `--file`, the REPL on bare `oak`,
   the global `-v`); test packages without a `package` clause, and whether
   a failure is named by a number or by a source location; what is stable
   about a diagnostic; the formats of `oak.mod` and `api.json`, the version
   rules of `modules-packages` F7 and F8 among them.
2. Diagnostics: the path form and the policy, then diagnostics as JSON
   (DG-08, M).
3. Testing: failure locations (TI-06), expected-trap and compile-fail
   forms (TI-13), then the conformance suite (TI-08, L), which needs
   `oak test` on WASI.
4. The specification's own examples compiled in CI (81 of its 228 `oak`
   blocks pass `oak vet` as written), and the reference built on them.
5. The suite green on three targets (R1), then the freeze tests at the
   release candidate.

Untouched: the Go API boundary (T7; 79 importable package directories and
no statement) and the `c.*` conversion table (T8). The language server
still analyses on its request loop with no cancellation, and no machine
has ever built or started the editor extension.

### R. Targets, CI and releases (G1–G4, G6)

| # | Item | Sources | Size |
| --- | --- | --- | --- |
| R1 | Green CI on tier-1 hosts for every commit, darwin included, the whole suite on one of them, and a per-commit ledger; nightlies that run and report; a guard against tests that silently do not run. | TI-04, TI-05, TI-09, N-07, crypto C6, hosted H4, CIR-04–CIR-06 | M |
| R2 | A tier policy, `oak targets`, every registered target either covered or pruned, and a named, tested set of C compilers. | targets T4, T9, CB-12 | M |
| R3 | The WASI artifact contract pinned: feature level, stack size, exports. | WASM-02, WASM-05 | M |
| R4 | Releases: a commit is qualified before it is tagged; the pipeline passes end to end; archives for the hosts Q12 names carry the notices third-party code requires, with attestations; a release is tied to a completed formal run on its commit. | targets T5, FE-6, CIR-07–CIR-09, RH-01, RH-08, RH-09 | M |
| R5 | Processor names owned by Oak; the freestanding link contract written. | targets T6, T7, T10 | M |
| R6 | Repository protection and process: rulesets for the default branch and `v*` tags; one required check behind a merge queue; a read-only workflow token, pinned actions and digest-pinned downloads; security features on and a security policy; tracked build outputs removed; rules for agents and a claim mechanism, so two sessions cannot take one branch or worktree. | CIR-01–CIR-03, CIR-10, CIR-15, CIR-16, RH-04–RH-07, RH-10, RH-11 | S each |

**On 2026-12-01.** [Inventory](v1-roadmap-2026-12/release.md). Of 58
entries, 1 is done, 21 done in part, 27 open and 9 wait on a decision.
What remains is 27 small items and 17 medium; nothing is larger unless the
project is renamed.

1. The owner decides the name and module path (Q17), whether direct pushes
   to `specification` end (Q44), and runner capacity.
2. Cancel the stale queued runs, fix what is red, and get one green `CI`,
   `ARM64 hosts` and `Checkpoint` run on a candidate commit.
3. `v0.1.0`: remove the eight tracked build outputs; put notices in the
   Arm-derived source and record the basis of the Arm tables (Q18); a `v*`
   tag ruleset; a rehearsal that includes the notices step; a notes file;
   the tag.
4. `v0.2`: a fast lane plus one full run per batch, one aggregate required
   check, and only then a branch ruleset; nightlies that file an issue when
   red.
5. The per-commit ledger, and the whole suite on a tier-1 host.

At most about two months of work by the sizes, and none of it starts
without the decisions. Until step 4 the only gate is the one run by hand.
A local gate could also run linux/arm64 and WASI programs: one inventory
did, in a container and under a WASI runtime, and none does as a rule.

The adversarial security review of the toolchain was stopped and never
done. It is the owner's to commission.

## 5. The order, and the releases

### What to do first

In the order that removes the most risk for the least work. The first six
need no decision.

1. **Close what is known to be unsound.** The view of a block's local
   (A7), the call as an argument of `c.own` (one of the nine real programs
   does not build without it), then the shapes that pass `oak vet` and fail
   in the C compiler. The first two landed on 2026-12-01 (#1200,
   #1206), and of the shapes function values (#1228) and identifiers
   (#1223); block arms are in work.
2. **Take back the two costs** that entered with fixes (F10, F11), then put
   the counter gate in CI so that they stay gone (F7). Both are taken
   back (#1203, #1204), and the counters and their baseline landed
   (#1225); no CI job runs them.
3. **Make the gate a job.** Commit the reviewers' probe sets, the result
   differential and the nine real programs to the tree (A18, A21), and run
   them with the corpus on every batch on an arm64 host. Until CI gives a
   verdict within the hour this is the same run by hand that it is today,
   but from the tree and for every session, not for one. The suites
   landed (#1213), and a suite that compares values across lanes
   (#1259); no job runs them.
4. **Hold what is true about verdicts.** The false-theorem corpus in every
   solver mode, as a check the release workflow depends on (B9), after a
   default mode whose winner does not read the clock (PE-15). Both
   landed (#1190; #1216, #1222 and #1233), with the step in the release
   workflow (#1217).
5. **Count what is to be retired.** The ledger of stage C0 on every commit:
   Lean files and theorems, workflow jobs that run an external checker,
   lines of instruction semantics outside Oak. Whether the growth stops is
   a decision (Q38, Q40); that it is seen is not. The command and its
   record landed (#1210).
6. **Start the two long chains that nobody owns.** Certificates for diagram
   verdicts (B10) and `isa/arm64` in Oak (E3). Each is about two months,
   each is on a critical path, and neither waits on anything but an owner
   (Q45). The prover session has said it intends to own the first, after
   two parity steps of its own, if the owner agrees.
7. **The owner's first sitting** (§6): the integer model, the separator
   and the spellings, the reserved words. They release the one migration
   of v0.2, and each gets dearer by the week.

### The critical paths

Lengths are at the upper bounds of the sizes (S two days, M two weeks, L
two months) for the items in sequence; the sizes are the review's and the
inventories' estimates.

| To | Path | Length |
| --- | --- | --- |
| G10, G11, G12 | Items 1 and 3 above; resource parameters after Q6; the machine operations after Q24; the two-way trap obligation in native validation, then a bound on canonicalization | Weeks, once the gate is a job; fifteen weeks for the native chain |
| G13 | Item 4 above | Two to three weeks |
| G14, G15 | Certificates for diagram verdicts (L); an evidence class per row and a store that holds certificates (M, M); obligations from the checker (L); coverage and borrow certificates, the lattice and extents (L); the generated evidence statement (M) | Seven to eight months from the day Q1 is answered and the first step has an owner |
| G16 | Three decisions; property forms and replay; the compiled engine (L); the ports of `sync` and `crdt`; the TLA+ export | The longest stream if all the in-tree TLA+ is ported (XL); shorter if part is withdrawn (Q40) |
| G17 | An owner and two decisions; `isa/arm64` in Oak (L); every form proven against its model (M); the validator reads the model (L); Sail retired (S) | Four to five months for one worker, three with the second step in parallel |
| G18 | Counters and a baseline in CI (M); one budget with reason codes (M); the compiled engine of G16 for the clause on states | With G14 and G16 |
| G19 | The five sittings; one migration (L1, L2, L4, L6); the gate and the version line (L3); the record (L10) and the conformance files (L); one release-candidate cycle | About three months of work after the answers |
| G7, G6 | Q7 and the surface style; the prelude leaves; migration off `import(std)`; one sweep per package. The file API; a general file package (L) | Three to four months after the answers |
| G1 to G4 | Three decisions; a green run on a candidate; `v0.1.0`; a required check and a branch ruleset; the ledger | About two months of work after the answers |

G14 with G15 is the longest chain of work, and G19 the longest chain of
decisions. The other streams fit beside them: almost all of the 320 small
items and most of the 230 medium ones depend on nothing but a worker, and
the fix effort has landed 97 changes in four days at that size. So the
date of v1.0 is set by three things and not by the count of items: when
the first decisions are taken, when the two unowned chains get owners, and
whether a gate stands between a push and the branch while the rest is
done.

### The releases

Releases are checkpoints on the workstreams, not phases: the workstreams run
in parallel, and each release names the gates that must hold.

| Release | Meaning | Must hold | Main content |
| --- | --- | --- | --- |
| v0.1.0 | The first tag (in flight). | Host tests pass on both ARM64 hosts; the commit is qualified before it is tagged, because a pushed tag is a permanent Go module version. | R4 and R6 as far as the tag needs them (Q17, Q18, notices, tag protection, the tracked build outputs removed). Release notes list the confirmed findings of this review as known failures. |
| v0.2 | Sound by default. | G10, G11, G12, G13; G1–G3. | Workstream A, with A20 and A21; B1–B9; F7, F10 and F11; the breaking changes of L as one migration (L1, L2, L4, L6) and the gate with the version line (L3), made now because each later release makes them dearer. |
| v0.3 | The native proof core. | G14, G18. | B10; C0–C2; D1–D6; E1–E4; F1–F6, F12, F13. |
| v0.4 | The replacements. | G16, G17; G15 as Q1 scopes it. | C3 and the part of C4 that Q1 puts before v1; D7; E5, E6. |
| v0.5 | The cut. | G19; G5–G9. | L5, L7–L11; S; T; R. |
| v1.0-rc | The freeze. | Every gate. | A release candidate used by Oak OS and the database for one cycle without a change to a frozen surface. Neither consumer is in the repository, and no job builds one today. |
| v1.0 | | | Tag and publish. |

The review estimated stages C0–C2 at about four months and the whole
replacement of Lean at nine to fifteen. The second figure no longer means
anything: the estate to replace doubled in two days. The ledger of C0
replaces both with counts on every commit.

## 6. Decisions

Decisions only the owner can make, with the review's recommendation.
Q19 to Q37 came out of the fixes: each is a place where a fix stopped short
because the answer is a rule of the language. Q38 to Q47 came out of the
inventory of 2026-12-01, and Q48 to Q93 out of the fixes and the
findings of the same day and the five after it. Their recommendations are the fix effort's and the inventories',
not the review's.

The table below is the part of the register that has a number in this
note. The whole register is in the
[freeze inventory](v1-roadmap-2026-12/freeze.md), section 5: the questions
of this section, of the reviews and of this week, 424 in all, merged into
181 rows. 153 rows are open. 16 have an answer that a change implements
and that nobody has stated; 5 are decided by other sections of this note
or by `STABILITY.md`. **No row of this section has an answer recorded.**

### The order to decide in

Ranked by the work each answer releases, by whether it breaks programs,
and by how fast waiting gets dearer. Ids that are not Q numbers are the
register's.

| Order | Decide | It releases | Breaking | What waiting costs |
| --- | --- | --- | --- | --- |
| 1 | **Q4**, the integer model, with index types, constant overflow, lengths (Q29) and widening (Q36) | L4; the largest open leak of G12; the name of the mathematical integer for stage C3 | Yes | The tree moved once without the answer: `f0d3dbc5` made the annotated names build where the recommendation was to reserve them. Every release adds `x := 5` and `int` to users' code. |
| 2 | **Q5**, the statement separator, with the spellings that go (GR1 to GR3, GR9) | All of L2: the separator, the removal, the formatter, the written grammar; the reference (T6) | Yes | Nearly free today: 5,385 declarations in the canonical form against about 70 lines in others. After a release it is a migration of users' code. |
| 3 | **The reserved words** (W1), with the builtin names (Q23) | L1; the proof words of stage C0; the width names of E1; the concurrency words of L8; everything §1 calls additive after 1.0 | Yes | Not in this section until now. A word a program has taken cannot be reserved: at the review no file used one, and six declarations do today. |
| 4 | **What the `oak` line and the feature gate mean** (V1, V2) | L3, and through the gate L7, Q15 and S3; every warning added after 1.0 | No | Not in this section until now. Without the version line the first new warning of the strict profile after 1.0 is a break. |
| 5 | **Q6**, resource parameters | A8; the one critical finding of the borrow area that still reproduces; resource-typed library signatures | Yes | A terminal obligation cannot be added to a frozen library protocol. |
| 6 | **Q1**, with **Q38** | C3, C4, C5; what v0.4 is; whether v1 is four months of proof work or many more | No | By the week: 319 Lean files were added in two days, each one more to retire. |
| 7 | **Q7**, the library's cut, with Q8 | All of workstream S; the API baseline; what an archive carries | Leaving a package out later is | 44 packages were registered since the review, without a tier. |
| 8 | **The core types** (CT1, CT2), with Q20 and Q32 | L5; the freeze of `try`; S1 | Yes | The reports disagree on a name (`Option` or `Optional`); the rename has not started, so keeping is free today. |
| 9 | **Q16**, the reference semantics, with Q2 (ratify) and Q22 | B4; the oracle of the lane differential (A18); C1 | No | Until one semantics is named, a disagreement between lanes is two defects or none. |
| 10 | **The method, ownership and must-use rules** (M1, O1, U1) | L6, L7, L11; every cursor-taking and failure-returning library signature | The signatures are, once cut | Each is cheap before the library's cut and impossible after it. |

Before the first tag, whatever else: Q17 (the name fixes the module path),
Q18, whether the Go packages are an API (V10), and the soundness sentence
(V4), which applies only to tags made after it.

Free to ratify in the first sitting, because the change is on the tip and
the review recommended it: Q2 and the register's GR14, I8, I10, I11, O2,
O7, ED10, ED11, PS27, PS28, PS29, PS34 and the five of N14.

**Five sittings** hold every open row: (1) the surface, orders 1 to 3, with Q55, Q56, Q60, Q62, Q64, Q65, Q66, Q69 and Q70 (Q31, Q67 and Q68 are answered); (2)
the promise, order 4, with Q10, Q12 to Q15, Q17, Q18, Q44, Q51, Q53, Q54, Q57, Q58 and Q61; (3)
resources, effects and run time, order 5, with Q24, Q25, Q42, Q49 and
Q50; (4)
proofs, orders 6 and 9, with Q3, Q37, Q38, Q40, Q45 to Q47, Q52 and Q63; (5) the
library, orders 7, 8 and 10, with Q26 to Q28, Q30, Q33, Q34, Q39, Q41,
Q43, Q48 and Q59.

### The numbered decisions

| # | Decision | Recommendation |
| --- | --- | --- |
| Q1 | How much of the Lean replacement gates v1.0. | C0–C2, plus C4 for pattern coverage, borrow admission, the type lattice and extents. The rest of `spec/lean` stays as a legacy check outside the v1 evidence statement, with a sunset in 1.x. The alternative, deleting `spec/lean` before v1.0, adds C3 and C5. |
| Q2 | Does a trap make a theorem false? | Yes, in every rung; an over-approximated trap is `open`. |
| Q3 | Is a theorem callable code? | Yes for today's fragment, with a specification context where non-executable forms may later be legal. |
| Q4 | The machine-sized integers and the default literal type. Since 2026-12-03 a wrong value hangs on it: a literal that no context types is held to `int`'s range under an arithmetic operator only, so `4294967295 > 0` is true on the C lane and false natively (the thirty-ninth class), and `x := 3000000000` stored the wrapped value on every lane. The change in work refuses both, as `25-type-inference.md` §3a says of a literal that does not fit its type. | Reserve `int`, `uint`, `ptr` and `uptr`; reject a context-free literal or default it to `i32` (either refuses the two programs); indexes are unsigned. |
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
| Q31 | **Answered on 2026-12-02 by the owner's side: the three are refused (`a3dff203`), with the code `OAK-T1008` and the specification's text since #1320.** Markers on a generic function. `(kernel)`, a `dispatch` clause and a `laws` clause are accepted on a generic function and not carried to its specializations: `oak build --metal` says the program declares no kernels, and the C has no dispatch table. #1102 kept that as it was. | Refuse the three on a generic function until each specialization can carry them. A marker that is accepted and ignored is the worst of the three outcomes. |
| Q32 | Type arguments that nothing gives. Since #1107 `x := Option.None` is refused where code is generated (`OAK-T1005`) and still run by `oak prove` and the REPL; a const parameter on a sum type (`Slot[N: u32]`) is refused there too, and `Slot[8]` everywhere (`OAK-T1006`); a sum type whose payload is a view with a region (`Msg[R]`) is left as it was, and its view variant cannot be built on any lane. | Require the annotation for every command: `x: Option[u8] = .None` works on all of them. Refuse a const parameter and a region on a sum type for every command until sums have instances as records do. |
| Q33 | Cross targets, from #1095: who owns processor names (zig's spellings and RISC-V ISA strings today); which driver is tried first when clang lacks the target's backend; whether a hosted RISC-V build states `-march` and `-mabi` on every driver; the float ABI of a freestanding RISC-V processor with D or V (zig's lp64d is followed, and the companion object says lp64). | State the ISA and the ABI for every driver so that no build rests on a toolchain's default, lp64d where the processor has D, with the companion object following. Processor names are R5. |
| Q34 | The build cache and the compiler behind it, from #1100: `OAK_CC_ENV`, a new variable that names more variables for the key when `OAK_CC` is a wrapper; a compiler replaced behind macOS's `/usr/bin/cc` launcher is still served from the cache, because a cache hit starts no compiler; `PATH` and the locale are not in the key. | Keep `OAK_CC_ENV`. Resolve the launcher's target without starting it and key on that file. Leave `PATH` and the locale out: they would defeat the cache. |
| Q35 | A list literal without an expected type. `10-syntax.md` section 2c says it is rejected; the checker has always typed `a := [x, y]` as a read-only view of the literal's own storage, and since #1112 the C lane builds what the interpreter and `oak prove` already ran. Such a binding cannot be passed to a `[]u8` parameter: the two view types print alike and differ. | An owned `[N]T`: it is what the annotated form means, it can be passed and stored, and it needs no unnamed storage. Until then the specification says what the checker does. |
| Q36 | Conversions the specification and the checker read differently, found while the inliner was fixed (#1118). `20-types.md` section 11.1 says an unsigned value also widens into a strictly wider signed type, and the checker refuses `signed: (v: u8): i32 = v`. `byte(21) + byte(21)` is refused where `x + x` with `x: byte` is a `u8` sum. Separately, the inliner's guard stops the build with an internal error when a boundary does not hold its declared type; the alternative keeps the call. | Make the checker do what section 11.1 says, since the widening loses no value, and give `byte(21)` the type a `byte` binding has. Keep the guard as it is: a boundary that fails is a defect of the pass and should be seen. |
| Q37 | A law the prover refutes. Since `e6ab8f66` `oak prove` states the laws of scalar functions and refutes a false one with a counterexample. The build still consumes it: the program that declares `law_minus_associative` builds, also under `--profile strict`, and exits 9, and `oak vet --profile strict` lists each law as "declared, not checked" and counts no assumption. This is what is left of `types-as-proofs` F4. | A law is an assumption until it is decided. `--profile strict` and `--verified` count an undecided law as a recorded assumption and do not rewrite by it; a refuted law is an error in every profile. The default build consumes a law that is declared and not refuted, and says so. The cost is one prover run in a strict build, which the proof cache carries. |
| Q38 | New Lean, and what G15 retires. Every refinement proof the library work landed in the week of the review is Lean over the extraction: about 40 modules, 76% of the 5,502 theorems in new files. v1's second commitment and G15 say no claim cites Lean. The library session puts three options: (a) treat the Lean as the specification and oracle that the native system must re-derive; (b) stop adding Lean for the library until stages C0 to C2 exist; (c) scope Q1 so that library proofs may cite Lean at 1.0. | Not (c). Admit new Lean only where its statement and invariants are Oak source, its class of claim has no native rung yet, and it is about extracted code; count the rest as debt in the ledger of C0 from now. Lean about models, finite facts and the SAT search, which two kernels already check, is debt today. |
| Q39 | A simulated realization in a product. A program seeded from `entropysim` builds and prints the same bytes on every run, and a module with `replace io => iosim` builds into an executable on a simulated disk. Both failed to link at the review, by accident: `73e74e6f` strips unused code, and the undefined test-host symbols went with it. `120-io.md` names `replace` as the selection mechanism and says nothing that refuses the product (`stdlib-hosted` H8, `stdlib-crypto` C17). | One rule for both: a simulated realization is accepted by `oak test` and refused by `oak build`, `oak run` and `oak install` unless the manifest declares the product a simulation, with a diagnostic that names the import or the directive. |
| Q40 | External checkers at v1.0. Five workflow jobs run TLC, Apalache or Stateright, where three did at the review, and 28 modules exist only in TLA+, with library claims resting on them (`sync`, `crdt`, a UUID generator, a filter). G16 says none is run by any workflow. | A rule now: no new job that runs an external checker. For what is in the tree: port `sync`, replace the rest by exploring the Oak code, and withdraw the claims that does not reach. Porting everything makes workstream D the longest of all. |
| Q41 | The order of phases. `oak vet` and `oak build` stop at different errors on one file (`OAK-R0305` against `OAK-B0109`), because a build checks borrows at the inliner's source check, before the layout phases, and `oak vet` after them. No chapter orders the phases. None of the reviewers' 9,267 programs is affected. Found by #1145, which left it. | The pipeline's order for every command: the borrow gate of the source check is replayed where the pipeline checks borrows, and nothing is inlined into a source that failed it. |
| Q42 | What exhausting the stack means, from #1150. Linux targets are built with stack probes since that change. Darwin targets built by zig have none and no flag adds them; freestanding targets have no contract; the host's compiler is not identified, so a guard size only gcc takes cannot be passed to it; a Linux build needs gcc 8 or clang 11 and cannot turn the probes off. | A trap, with probes required on the first-tier targets. Build Darwin targets with the host's `cc` when the host is a Mac. For freestanding targets, a stack limit that the startup declares. |
| Q43 | Generic bodies, from #1137. A function literal in a generic function that captures a binding declared with a type parameter is refused with its own diagnostic, where the function written at the type builds; building it means running the capture pass on each specialization. A function declared inside a generic body is refused; at a concrete type it passes `oak vet` and fails in the C compiler. One code (`OAK-T1007`) covers four limits of specialization. | Leave the capture refused until captures are settled per specialization, and say so in `20-types.md`. Lower a function declared inside a body on the C lane or refuse it where code is generated, for both forms at once. Keep one code. |
| Q44 | Direct pushes, and who may tag. `specification` is unprotected; several sessions and the owner push to it directly; CI gives a verdict for about one commit in two hundred, hours late. Everything of R6, and so G1, waits on this. | Two moves: a ruleset on `v*` tags now, and a ruleset on the branch once a batch gets a verdict within the hour. Until then, every session runs the gate from the tree (A18) before it pushes. |
| Q45 | Owners. Nothing of workstream E has started and nobody is on it; nobody is on certificates for diagram verdicts, on the loop rule of stage C3, on the false-theorem corpus as a release gate, on the compiled exploration engine, or on the lane differential as a job. Two of these are the first steps of the two longest chains (§5). | Name an owner for each before v0.2 is planned. Certificates for diagram verdicts and `isa/arm64` in Oak first: each is about two months and waits on nothing else. |
| Q46 | The contract of `oak prove`: the status words, exit statuses that tell a false theorem from an undecided one (both are 1 today), which flags are promised, and a kind word for an invariant, since a theorem is read as a protocol invariant by the shape of its parameter list (`types-as-proofs` F7). | Settle the words and the exit statuses before the evidence class of G14 is designed, because the class is reported in them. `name: invariant (…) { … }` for the kind. |
| Q47 | Budgets in native validation, from the session that works on it: stop verifying sibling candidates after one fails by exhausting its budget (about a quarter of validation time; it may miss an optimized form that is provable), and split the test that builds the whole verified solver into a cheap half that does not verify and a nightly half that does. | Both, with a counter that records how many candidates were not tried, so the cost of the first can be seen. |
| Q48 | Generic instances at types that have no name, from #1202. (a) An instance at an array, view, span or function type has a C name now (`oak_Opt_arr_u8_4`, `oak_Opt_view_u8`, `oak_Opt_fn_u8_to_u8`), and the names are in headers that C code is written against (`92-ffi.md` §2.6). (b) A generic function called at such an argument is still refused (`OAK-T1007`, the fourth limit of `20-types.md` §11.2), though the spelling now exists. (c) A view's alignment fact is not part of an instance's identity: `Opt[[align 64]f32]` and `Opt[[]f32]` are one C struct, and a generic record's field reads back without the fact. | Settle the naming scheme before the first tag, because a header makes it an interface. Admit (b): it is one call, and the limit's sentence and its test go with it. Keep (c) as it is, a fact that is not representation, and say so in `20-types.md`. |
| Q49 | Views written in place, from #1200 and #1205. Each is refused where a reader might expect it to be accepted. (a) A record field initialized from `view(&s[i].field)`, a slice or a region result: `50-borrowing.md` §8b lists what an initializer may be, and the checker accepts each once it is bound to a name. (b) `view(s)` as an operand while another reader of `s` lives is treated as a direct use of `s`, where §2 says readers may overlap. (c) `view_as` and `span_as` of a source written in place. (d) A path deeper than one field (`view(&o.items[0].data)`), in both forms. (e) A scalar field of a record that leaves a block holding a view of the block's local: no array is read, and it is refused because the record carries the view. (f) A foreign borrow (`c.borrow`) yielded by a block: `92-ffi.md` §2.7 lends the buffer until the block ends, though the memory may outlive it. (g) Two diagnostics for one cause when such a value is a scrutinee. | The written-in-place form means what the bound form means: admit (a) to (d) where the checker can trace the owner, with (b) as a reader. Keep (e): the rule is by what a value carries, not by what is read from it. For (f), say in `92-ffi.md` who lends the buffer. Keep (g). |
| Q50 | The order of what a library member does, from #1206. The pass that orders operands for C treats a conversion as a cast and knows nothing about the members of `arm64` and `simd`: each call is one that is never moved, so what the call does itself (a barrier, the trap of a load) is not ordered against the operands around it. Ordering it needs, for each member, whether it is pure, can trap or writes; the cost is in the emitted C of SIMD kernels, where both loads of `simd.add_u8x16(simd.load_u8x16(a, i), simd.load_u8x16(b, i))` would be held in temporaries unless both bounds are proven. | One table of what each member does, beside the members' declarations, read by this pass and by the effect checker: it is the fact Q24 asks for the machine operations. Order a trap against writes and calls; do not order the traps of two loads against each other. |
| Q51 | `oak mod edit --require` at another version of a pinned requirement, from #1207. The line's digest is of another archive, and the flag has no way to state the new one. Since #1207 the tool refuses, writes nothing and names the line; before it, the pin was dropped without a word. | Keep the refusal. The way to move a pin is a command that downloads, verifies and writes the five fields (`oak mod get`, which does not exist yet). |
| Q52 | Lean outside `spec/lean`, from the count of #1210: 183 files with 1,882 theorems (the Sail bridge, the verification experiment and a few more). G15 and Q1 speak of `spec/lean`. | They are inside G15: "no claim cites Lean" does not depend on where a file lies. Count them with the rest. |
| Q53 | The upkeep of the differential's expected file, from #1213. A corpus case that has no line there fails the differential and not the default tests; and a session that lands a change without running the differential leaves lines behind the tip. | The default test fails for a missing line once every session's gate runs the differential. Until then the fix effort records the drift in a pull request of its own that names the commit. |
| Q54 | Printed diagnostic codes that #1219 moved. A package's file that is not UTF-8 prints `OAK-S0501` where it printed `OAK-M0112`; a declaration under a library's name prints `OAK-T1003` and not a code of its own; the count of fallback sites fails below its numbers as well as above. Whether a printed code may change before 1.0 is the stability policy for diagnostics, which is not written (the inventories' DG-07). | Accept the three. Write the policy before the first tag: a code's meaning is stable from the release that first prints it. |
| Q55 | Six conversions from a float to `u128` (`u128_trunc_fN`, `u128_saturating_fN`, `u128_checked_fN`), found by the value differential. The checker accepts them and no lane computes them: on the C lane `trunc` traps and `checked` is `Err` on every input and `saturating` does not compile; the interpreter and the provers clamp at 2^64 - 1; a folded global sign-extends. `20-types.md` §11.3.4 lists `uM_trunc_fN` for every unsigned type, and §11 says `u128` only "comes back down". | Refuse the six in the checker for 1.0 and say so in §11.3.4. Implementing them is a 128-bit conversion in every lane. |
| Q56 | Widening of an `f32` to an `f64` outside operators, seen by the native-validation session. `r: f64 = a`, a return, a call argument and a match arm with an `f32` are type errors on every lane, where `20-types.md` §11.3.4 says that widening between floating-point types is implicit and exact. | Decide it with Q36, the integer question of the same shape, and make the chapter and the checker say the same thing. |
| Q57 | How a name outside ASCII is spelled in emitted C, from #1223. A non-ASCII code point is `_U` and six hexadecimal digits (`café` is `caf_U0000e9`), in symbols, in the header a C consumer writes against and in what a debugger shows. Programs with Cyrillic, Greek or precomposed names built before and have other C names now. `oak test` wants ASCII test names. Which identifiers the language allows at all is the inventories' LQ4 and is not touched. | Accept the spelling, and say in `92-ffi.md` that an exported name outside ASCII has this C name. Decide LQ4 first if identifiers are to be ASCII in 1.0: then the question does not arise. |
| Q58 | What a counter that moves does, from #1225. A test in the tree holds fourteen counters of the front end to a baseline for three inputs, with margins of 10% (25% for two), and fails when a counter falls beyond its margin as well as when it rises; a change moves the baseline in the same pull request, by a command. The two counters of the Go runtime are compared only on the host they were recorded on. Whether G9 is a gate on counters is the inventory's question. | Yes: counters gate every change and wall time gates none. Keep the fall as a failure: a number that drops unseen is a baseline nobody can trust. |
| Q59 | Function values, from #1228, beside Q43. A generic function with nothing to determine its instance is `OAK-T1005`, an existing code; a binding without a type is not given an instance by its later uses (`f := identity` then two calls at two types is refused, not instantiated twice); `max[u32]` as a value is not a form; `s[weight](x)` is an index and not a method call; a function declared inside a body hides a function of the package with the same name, which `10-syntax.md` §3 says since #1228 and which contradicts "Oak has no shadowing" (`15-diagnostics.md` at `OAK-T1003`, `83-modules.md` §3.4 and §7), a rule the checker applies to variables and parameters; a declared function may read a package-level binding and a literal may not. Three forms run in a session and are refused where code is generated: a declared function that captures, a literal that reads a function-valued binding, a method named in brackets. | Decide with Q43 whether local function declarations stay in the grammar. If they stay: captures are refused for both forms on every lane until closures are designed, and the session stops running what no build can take. |
| Q60 | What a store into a value that has no name means. `(flag ? { a } | { b })[0] = u8(9)` with `a` and `b` owned arrays passes `oak vet`. The interpreter and the Oak prover store through to the arm's binding, so `oak prove` decides that `a[0]` is 9 afterwards; everywhere else an owned array is a value and a binding of it is a copy, on every lane. The program stopped in the C compiler until now. Found on 2026-12-01 in the review of the change that lowers such containers (#1234), which would have built it as a store into a copy, so that a decided theorem was false of the built program; as landed it refuses the store where code is generated (`OAK-T1106`) until this is decided, and the interpreter and the provers still store through. A store through a span is not in question. | Refuse it in the checker, on every lane: only what has a name, or what a span selects, can be stored into. A store into a copy is a statement without effect, which is a mistake to report; a conditional that is a place is a second kind of expression to specify, prove about and lower. |
| Q61 | The parser's limits, from #1220. Four numbers bound what one file asks of the front end: 1,024 levels of nesting, 100,000 operators in a row, 32,768 early returns in a row, 20 syntax errors. `10-syntax.md` §15 says they are limits of this implementation and not rules of the language. A line of 100,001 to about 171,000 additions built before and is refused now (`OAK-P1008`); past that the compiler ended in a Go stack overflow. Whether the language states limits that every implementation must accept is not decided. | State them as minimums in the specification: a program within them is accepted by every conforming implementation and version. Keep the numbers. |
| Q62 | The scope of a package binding whose type is inferred, from the twins (#1274). `83-modules.md` §2 gives a package one scope, and a function may be called from above its declaration. A binding `ZEROS := [...]` read by a function declared above it is `OAK-T1001` (undefined variable) on every lane; with its type written, `ZEROS: [3]u8 = [...]`, the same program builds, and with the binding first both build. Either the checker is to infer package bindings before it checks bodies, or the specification is to say that an inferred binding is in scope only below its declaration. | Infer before the bodies are checked: the order of declarations in a package does not matter for anything else, and the form with a written type already behaves so. |
| Q63 | Inferred locals in the prover written in Oak, parked by the prover session. The owner's commit `badc7b171` keeps a body with a local whose type is inferred fail-closed under `--solver self`, "pending independent Oak parity", with four guard tests. The prover session has a branch that types them and waits for the answer. Since then there is a differential of the Oak shell against the interpreter over generated bodies (#1275). | Lift it when that differential holds bodies with inferred locals and settles none of their rows wrongly: it is the independent parity the commit asks for. Until then keep them fail-closed. |
| Q64 | The sign of the NaN that an implicit widening yields, from the value differential (#1276). `20-types.md` §11.3.3 leaves it open. Every lane keeps the sign of the operand, and a program can observe it (`copysign`, `total_order`). 63 rows of the value differential therefore have no specified result, and every prover mode is held to leaving a claim about that sign `open`. | State what every lane does: the sign is kept. A result that every implementation gives and no rule states is one that programs come to depend on. |
| Q65 | The well-known types, from the audit of name tables. A program may declare its own `Result[T, E]`, `Overflow`, `Option` or `Ordering`, and a checked conversion then yields the program's. The checker finds the type by its spelling; the interpreter took `Result`'s first variant for success, the C emitter the variant whose payload has the result's type, the Wasm and native lanes and the prover written in Oak the variants named `Ok` and `Err`. With `Err` declared first `oak prove` refuted a true theorem and decided a false one. The sessions agreed on the rule that three lanes had: `Ok` and `Err` by name in the `Result` the checker resolved, and a checked form whose `Result` lacks them is refused (in work). Whether a program may declare these names at all is not decided. | Reserve them: a checked form means the library's `Result`, and a program's own type takes another name. Until then keep the rule by name. |
| Q66 | What a deferred statement's names mean when it runs early, from the audit of name tables. `10-syntax.md` §4b rule 4 says a deferred statement is evaluated when it runs, not when it is written: "`defer close(h)` closes whatever `h` names at the block's end". Rule 3 says a `break` runs the pending deferred statements of every block it leaves, and the compiler copies the statement to where the `break` stands. When the `break` stands in an arm whose binder has a name the statement reads, the copy reads the binder: with a local `h` of 1, `defer acc = acc + h`, and a `break` inside an arm `.Some(h)` matched against 50, every lane adds 50. Read by scope, the statement names the block's `h` and the program gives 1. The change that repaired the other passes that move a name (#1299) left this one as it is. | Read by scope: the names of a deferred statement mean what they mean in the block that holds the `defer`, wherever the statement runs, and only their values are read late. A cleanup that an inner binder can capture changes its meaning without a word; the copy is to be made so that it cannot be, as the other passes do now. |
| Q67 | **Answered on 2026-12-02 by the owner's side: the specification stands (`0dd6df20`), and the tests that hold it pass again.** The longest fixed array. `90-backend.md` §6d says the compiled lanes lay out, zero, index and copy an array of more than 4,294,967,295 elements, and refuse only what has no place for its length (`len`, a view, a span: `OAK-R0307`); cases D25 of the corpus hold that, and the native lane and its verifier leave such an array to the C backend (#1304, #1309). A direct push of 2026-12-02 (`a3dff203`) refuses the array itself at check time (`OAK-R0306`) and changed neither the section nor the cases, so eleven tests are red on the tip, two corpus cases among their causes. The owner of the native lane reads the limit as consistent with what the verifier and the lane hold already. | Take the limit: one rule for every lane is simpler than a length the C lane alone can use. Then §6d gets the sentence, the two cases and the tests are recorded as refusals, and the count bounds of the native lane stay as a second line. If not, the refusal comes out. Either way by a change that passes the gate. |
| Q68 | **Answered on 2026-12-02 by the owner's side: it is not; the call names its package's import (`0dd6df20`), and the test that holds it passes again.** Whether `import(std)` is enough for a fluent builder call beside qualified imports. Until 2026-12-02 a program with `import(std)` and `import("host")` that wrote `text_builder().append_text(…)` without `import("strings")` got one diagnostic of the modules phase that named the import to add, and a test held it. The same direct push resolves such a call to the flat standard declaration, so the program builds and the test is red. | Decide with the rule for sugar over the library (Q26 to Q28): if the flat names of `import(std)` are in scope for a fluent call, say so in `83-modules.md` and turn the test; if a fluent call needs its package's import, restore the diagnostic. |
| Q69 | What a method declared inside a body is, from a table of generated programs (#1332). `10-syntax.md` §13 resolves a method call for a value of a declared sum type and says nothing of a method written inside a function's body. The interpreter took it for the body's own: a call in that body means it, as a function declared in a body hides a function of the package (§3). The compiled lanes had no function for it and called the package's method of that receiver and name, so with both declared `oak prove` decided a theorem that the built program contradicted (the thirty-first class). Since #1332 a call that names a method of a body is refused by `oak vet` and by every build (`OAK-C0304`); a session and `oak prove` still run it, and §3 and §13 say "not settled". | A body may not declare a method: a method belongs to its type, and the type's other methods are the package's. That is what the compiled lanes hold now; with the rule stated, a session and `oak prove` refuse it too, and no lane owes a lowering. A type declared in a body hides nothing of the package and is a rule of its own (`OAK-C0303` when the program names it). |
| Q70 | What a line of the C compiler on emitted C means for a build, from the thirty-fifth class. A payload laid out a byte wide drew "implicit conversion from 'int' to 'u8' changes value from 300 to 44", and `oak build` printed it and went on; a second build of the same program is served from the cache and prints nothing. The corpus's `build` lane asks that the C compiler print nothing, and since 2026-12-03 the gate asks it of the differential's 704 programs: none draws a line. G12 speaks of a build that stops in the C compiler, not of one that goes on past a warning. | Stop the build on a named set of the C compiler's warnings, the conversions that change a value among them, with one Oak diagnostic that says the emitter wrote C it did not mean; print every other line on every build, cached or not. Not every warning: another C compiler or version warns of other things, and a correct program must not stop on a user's machine. |
| Q71 | Indexed sum types, from #1340, which made the stages behind the checker agree with it and settled none of these. (1) The zero value of an instance that excludes its first variant: `30-adts-patterns.md` §2 gives storage declared without a value the first variant, and §9 excludes that variant from `Expr[Bool]`; the declaration is refused on every command (`OAK-T0303`). (2) A top-level binding of such an instance has no declaration the compiled lanes accept: without a value it is (1), and with one a variant is no constant initializer (`OAK-T0501`, Q72). (3) A constructor that no position types, `x := Expr.Int(5)`: §2 says it is a value of its declaration with no argument given, and the checker types it `Expr[i64]` from its result; every lane builds it now, and the other choice is a refusal on the compiled lanes. (4) The payload of a variant whose result moves a parameter, `Swap: A => Rel[B, A]` at `Rel[u8, i64]`: §9 types it by the result's equations (an `i64`), §1a has the backend lay the instance out by substituting the parameters in the declared payload (a `u8`), and the Lean model of monomorphization proves that substitution; refused on the compiled lanes where the two differ (`OAK-T0304`), and at such an instance the provers still judge the positional payload (a false theorem decided, a true one refuted). (5) The layout of an instance keeps the payloads of the variants it excludes. (6) An exported function that takes an instance trusts its C caller for a variant the instance has, as every sum type trusts it for a tag. (7) A fixed index also binds the parameter of its place: `Cross: B => Rel[B, i64]` at `Rel[u8, i64]` is `OAK-T0302`, where "the first occurrence binds it" alone would admit it. | (1) Keep the refusal: a type that excludes its zero value has none, as a refinement that excludes zero has none (`OAK-T0602`). (2) follows from (1) and Q72. (3) Keep it built: the result fixes the instance. (4) The typing is the rule: `90-backend.md` §1 puts the typed program before a backend's choice of representation, and with the payload typed by position `Swap(x)` at `Rel[u8, i64]` would not be a `Rel[u8, i64]` by its own result. The positional substitution is its special case, where each parameter is named at its own place. The change in work (#1348) lays the instance out at the checker's type, which gives the provers the right domain too. It has to carry with it every judgment that pairs a parameter with an argument by position: the value types and the borrow storage were found only after the layout followed, and with them unrepaired a view in a moved payload escaped the borrow checker. (5) Keep the layout: dropping a payload changes `size_of` and a C mirror of the union. (6) and (7) Accept, and say both in the chapter. **Three points more from the second version of #1348**: (8) no sentence says by itself that the representation follows the typing; it is read from `90-backend.md` §1 and `30-adts-patterns.md` §10, and §1a describes a declaration whose variants state no result (recommendation: say it, as (4)). (9) A payload that names a parameter its result does not bind (`Twice: B => Rel[A, A]`): §9 lists existential indices among what `OAK-T0301` rejects, and such a parameter is one; the checker accepts the declaration and refuses every construction of the variant, and the compiled lanes are refused the instance, which is what `OAK-T0304` is left for (recommendation: refuse the declaration). (10) A variant an instance excludes keeps the declaration's order in the layout: it has no value, so no order is wrong for it, and this one keeps every size an instance had (recommendation: accept). |
| Q72 | What `oak vet` and a build agree on at a top-level binding and around it, from #1333. (1) Whether a variant of a sum type whose payloads are constants is a constant initializer: `60-effects-allocation.md` §10a lists literals, arithmetic over literals, conversions of constants, a read of an earlier constant, and record and array literals of these; `arm64: Arm = Arm.Big` is refused by `oak vet` and on the compiled lanes (`OAK-T0501`), and `oak prove` decides theorems about it. (2) What a command that generates no code makes of an initializer the compiled lanes refuse: a session and `oak prove` run it when they load the program, so a theorem is decided about a program no lane builds. (3) Whether `oak vet` evaluates constant initializers: one that does not fold was found only by the code generator (in work). (4) `k := 42` at the top level is refused with the code generator's words until Q4 says what `int` lowers to. (5) Whether a recursion or an unbounded loop in a generic function of a body that nothing instantiates is the program's (`OAK-D0101`; in work). (6) A local that repeats a name below an early return is `OAK-T1003`, as without the return; two tests had held the opposite. (7) An error that only an inlined copy has is reported as the compiler's (`OAK-I0001`), not as a type error of the program. | (1) Yes, once the code generator emits it as static data; until then the refusal stands and says so. (2) Refuse it for `oak prove` too: a verdict about a program no lane builds is a verdict about nothing a user can run. (3) Yes: a constant is a value the checker can give. (4) With Q4. (5) No: a template is no function until it has an instance. (6) and (7) Accept. |
| Q73 | What a file given alone is, from #1343, which sends every file through the loader so that a file and the directory that holds only it are one program. The chapters were silent on each; the side that refuses is implemented and a test holds it. (1) **The manifest above a file that imports nothing** judges the file now (its profile, its admissions, its steady entries, its link inputs) and its requirements are resolved for it, as for a file that imports a package and for the directory: a file below a manifest with a requirement the build cannot locate is refused (`OAK-M0112`) where it built. The other answer: a file given alone is outside every module. (2) A program that names `is_valid_utf8` or `str_from_utf8` loads the library's `utf8` and with it the core prelude, as a file now as it did as a directory: it may not declare `Option` or `Result`, and a fluent builder call in it needs `import("strings")` (`OAK-M0118`; one example of the tree). The loader knows both by a spelling: any identifier spelled like the builtin, a function or a local of the program too, loads the package, and any call `x.label(...)` with one of nine labels is the library builder's. Four programs of eleven written for it, in which the program's own declaration holds the name, are refused where their twins under another name give 42; each built as a file before #1343 and was refused as a directory. The other answer: a builtin that brings no names. (3) A file given alone takes none of the assembler units beside it (`OAK-C0401`), where its directory takes them and builds. (4) A package without a package clause under `oak test` and `oak prove <directory>` is one joined source and can hold neither a nested module nor an import of a package (`OAK-M0119`). (5) `oak prove --certify`, `--synthesize` and `--solver self` take one self-contained file and refuse the same two. (6) The single-file mode `oak file.oak` is kept. (7) A nested module whose name holds `__` is `OAK-M0116` from the loader, where a file alone said `OAK-M0108`; the chapter's sentence was corrected to what the loader does. | (1) Keep it: a file in a module's directory is of that module, and a command that reads no manifest for it would build what the module's profile refuses; decide it first, since it is the one that refuses programs which built. (2) Keep the load, have the loader ask what the name is bound to before it loads for it (the root of Q74's failures, in the loader), and make the advice of `OAK-M0118` say which import to add. (3) Take the units that pair with the file's own declarations, so that the file and its directory stay one program. (4) and (5) The loader for these too, with decision D-TI-1 of `tools-cli.md`: they are the last two ways a program reaches the compiler without it. (6) and (7) Accept. |
| Q74 | Whether a declaration other than a function may take a primitive type's name. A function may not (`OAK-T1003`: a primitive type is a name in scope in every package, and its constructor is a call of that name; `10-syntax.md`). A type may: a refinement `u8: type = u16 where value > 5` is the program's type in a call (`u8(300)` is 300) and the builtin in a type position, so that `h: (y: u8): u16 = y` with `h(u8(300))` is `OAK-T1101`, "expected u8 (type 1 of the 2 spelled this way), got u8 (type 2 of the 2 spelled this way)"; a plain alias `u8: type = u16` is accepted and then ignored. A test of the tree declares one on purpose and holds that the spelling in an annotation still denotes the byte (`compiler/e2e_refinement_globals_test.go`). Four failures of the night of 2026-12-04 stand on it, each a stage that knew the constructor or the type by its spelling: a fold of a global in a change in the gate, the optimizer's identity rewrite (the fortieth class), the inliner (`OAK-I0001`), and the storage of an inferred local or list in the lowering and the C emitter (the forty-second: a local under the four names of Q4, the elements of a list under twenty names). A local, a parameter or a binder may take such a name as well; under `u8` every lane reads the constructor and the binding cannot be called, and under `int`, `uint` or `uptr` the built program calls it and the provers do not (the forty-first). So may a type parameter, `Plain[u8, B]`, and a type parameter may repeat the name of a struct or a refinement the program declares: inside the declaration the name is the parameter, and three judgments about a payload read it as the other type, so that a view escaped, a refinement held a value outside its predicate and a function that was never stored was called (the forty-third). `83-modules.md` §3.4 and §7 say that Oak has no shadowing, and §7 cites a sentence of `20-types.md` ("Oak does not allow shadowing") that the chapter does not hold; no chapter says it of a type or of a type parameter. On the day of 2026-12-04 the same spelling was found read by the provers' Go half (a false theorem decided on the default path: the forty-fifth class), by the native lane for a refinement named like a conversion (a wrong program built under `--verified`: the forty-seventh), and by the Metal emitter and the Lean extraction (the forty-sixth). A refinement may also be named like its own base (`u8: type = byte where …`: `oak prove` overflows its stack), and with `Octet: type = u8` beside `u8: type = Octet where …` the written `u8` is read as the program's declaration (`OAK-T0902`), where every annotation reads the builtin. In the evening of 2026-12-04: with `u32: type = u64 where value < 4` the function `f: (): u32 { u32(0) }` is refused for one name read as two types in one function ("expected return type u32 (type 1 of the 2 spelled this way), got u32 (type 2 of the 2 spelled this way)"), which is how the suite of twins came to write an ill-typed function into such a program; a type that is another type under such a name stops every build where a field or a payload is annotated with it; and five readers of a program had known such a name by its spelling (the integer rewrite and the inliner, the folds of constant initializers, the C emitter and the native lane, the provers), four of them repaired; the provers' half is on a branch that waits. | Refuse it for a type, a type parameter and a binding, as for a function, and refuse a type parameter that repeats a declared type: it is what "Oak has no shadowing" says, and one spelling that means two types in one scope is what `OAK-T1101` there reports and cannot explain. The changes that have landed make every stage but the provers' Go half ask the checker either way, so the refusal is not what closes the classes; it removes the programs in which the question arises. If it is kept, say in `20-types.md` which positions read the program's type. |
| Q75 | What the checker does with code it has judged cannot run, from the fiftieth class. (1) An arm of a match that narrowing rules out (`OAK-T0203`) or that earlier arms cover (`OAK-T0202`) is a warning (`35-pattern-analysis.md` §10), and §7 says the compiler "should avoid cascading body diagnostics" from such an arm; the checker took that as checking nothing, so anything could stand there and every backend wrote it. #1359 checks the arm with its binders at the declared payload types and keeps the warning. Whether such an arm is an error is open. (2) Narrowing across an assignment: `30-adts-patterns.md` §8 says the scrutinee is known to be the arm's constructor inside the arm and says nothing of an assignment to it; the checker kept the narrowing, so the arm it had ruled out ran. #1363 ends the narrowing for a name the arm's body may give another value (and for a copy that took the narrowing with its value); it refuses no program of the tree, and it refuses two shapes that run right today: the name assigned the constructor it had, and the name assigned after its last match. A finer rule (narrowing kept up to the assignment, and taken up again after an assignment of the same constructor) is open. (3) In an instance of a generic function the arm of a variant the instance's indices exclude is the arm of another instance; it is left unchecked there, and the lanes write it at the instance's types. | (1) Keep the warning and check the arm: a diagnostic about code that is wrong in itself is no cascade. Make the arm an error only if (2) is decided so that a ruled-out arm can never run. (2) The conservative rule now; the finer one when a program needs it, since it has to know the order of statements and of loops. (3) The lanes leave such an arm out, so that an excluded tag traps as any tag without an arm does. |
| Q76 | Whether a Launch target of `oak test` replays on the device a launch on which the host trapped, and compares the trap with the device's fault word. Today it replays only a launch the host finished, so the tree's own check could not see the fifty-seventh class (the device read an element where the host trapped). | Replay it and compare: a trap on the host and no fault on the device is a divergence like any other. |
| Q77 | What type the operands of an operator are checked at. The checker gives the left operand the type the operator's position expects, and no chapter says so: under a `u64`, `(c ? n | m) + m` with `u32` names is a `u64` sum and `m + (c ? n | m)` a `u32` sum, and `^(c ? n | m)` is a 64-bit complement where `^n` is a 32-bit one. Every lane follows the checker's record since #1366, and the Metal realization since #1373. | Write the rule in `25-type-inference.md` as the checker has it, or make it symmetric; either way one sentence, since three lanes each had their own reading until the checker's record was asked. |
| Q78 | What a `Bool` is in memory, which row F8 leaves open ("one byte or unspecified"; decision 5 of the `dogfood.md` inventory recommends one byte, written in `40-records.md` §6). Today `size_of[Bool]()` answers 4, and the emitted C holds the compiler's layout model to the size of its enumeration. Metal's `bool` is one byte, and a kernel that takes a buffer of `Bool` read the host's memory at that size (the sixty-first class). `71-codecs.md` gives it one byte on the wire, and `92-ffi.md` gives the C interface a type of its own for C's `_Bool` (`c.Bool`) beside it; no chapter gives the size of a `Bool` in an array, a record or a buffer handed to a device. The repair in work has the device read what the layout model says. | Decide F8 before a kernel's buffer of `Bool` is promised: one byte, which moves the C realization's arrays and records of `Bool` and the device with them, or the realization's own, which the kernels chapter then states at the boundary. |
| Q79 | Whether `()` has a placement on the compiled lanes. `20-types.md` §2 says Unit has exactly one value; no chapter says which positions hold one. Today a payload and a result of type `()` are built (a member that is not there), a binding and a field are refused under the compiled-lane check (`OAK-C0302`, `OAK-R0305`) while both provers decide the program, and a parameter passed `oak vet` and stopped in the C compiler. Of 125 generated programs with the refusal that is pushed (#1392): 13 build, 89 are refused by `oak vet` and every build while both provers decide them, 23 are refused by every command. | Decide whether `()` is a value of no bytes that a parameter, a binding, a field and an element can hold, as a payload of it already is, or a type no name stores; the first is a placement on every lane, the second is what #1392 makes every command say. |
| Q80 | Whether a test may stand in a module nested in a test file. `110-testing.md` says that only top-level functions of `*_test.oak` files register tests. `oak test` passed over a `Test…` function in a nested module, in a body or in a file that is no test file without a word, so that a test that asserts false passed the run, and a theorem of such a module was not counted. No test of the tree or the library stands so (484 of 484 at the top level of a test file). The change that is made prints a line with the place for each and keeps the status. | Keep the rule and the line. If the line proves easy to miss, refuse under the strict profile. |
| Q81 | Whether there is to be a benchmark kind. `oak test` has six prefixes and none for a benchmark; a function named `Benchmark…` is passed over, and the chapter says now that the six are the whole list. | Decide with row T5. Until then nothing is registered and the chapter says so. |
| Q82 | What a generic package may be given and may hold, from the change that makes its instance mean one thing. (1) Whether a generic package may hand its own parameter on to another (`import(…)[U]` inside `package h[U]`): `83-modules.md` §6.7 is silent, it is refused in every importer (`OAK-M0302`), and 46 rows of the change's table wait on it. (2) Whether the abstract type of a sealed import may be an argument, and whether the instance then sees through it. (3) Whether a member, a local or a function's type parameter of the package may be spelled like the package's own parameter: it is accepted, and a member so named takes the parameter's uses, so that the program gives the member's size where a reader expects the argument's; a generic function refuses the same forms as a limit of its copy (`OAK-T1007`). (4) Whether `never` and `any` are arguments: today only beside a declaration of the importer under the name, which they then do not name. (5) What a method declared on the parameter is where the argument is a builtin type. | (1) Allow it: an instance is a concrete package, and the argument of its import is then its own. (2) Refuse until the sealing rule says what an instance sees. (3) Refuse, as a generic function does. (4) Name them among the primitive types of §6.7, or stop a declaration from opening the door. (5) Refuse until `10-syntax.md` §13 settles a method on a type that is no sum type. |
| Q83 | Whether a value parameter of a signed kind can be given a value below zero. No form of an argument writes one: a negative literal is a syntax error in a type expression and a constant of the program is no argument, so `[N: i8]` holds 0 to 127 and nothing else. `20-types.md` §11.0 says that this is not settled. | Decide with Q4. A negative literal and a constant of the program as arguments are additive. |
| Q84 | Whether a package may declare a name that the spliced standard library declares. `83-modules.md` §9 says that a user declaration colliding with a bootstrap export is rejected (`OAK-T1003`); §3.4 puts a declaration of the package before a name of the prelude. The root's declaration is refused and every other package's is accepted and hides the library's in its own text: 5,688 of 8,168 generated programs, a type, a function or a variable under one of 948 names in six placements, among them a package that does not import the library and stands in a build whose root does. No program gives another value than under a name of its own. A selective import that binds such a name is accepted too. Refusing it in every package is one function and refuses no target of the tree; it makes every name the library has, and every name it gains, one that no package of such a build may declare. Allowing it in every package makes the root a package like any other, which is one way to close the seventy-seventh class. | Decide with Q7 and Q74. The agent that counted it recommends the refusal, as §9 reads. The cost of the refusal grows with every name the library adds. |
| Q85 | Whether a fact is statically evident in the text as written or in the program the compiler lowers. `oak vet`, `oak prove`, the session and the language server read a program as it is written. A build first copies each small private helper that calls nothing into its callers and removes identities (`90-backend.md` §12); since #1410 it lists of the type checker and the borrow checker what `oak vet` lists, and it still runs the resource, discipline, effect and kernel analyses on the second tree alone. So what the bound of a loop is (`85-discipline.md` §3), where the authority over a resource comes from (`112-protocols.md`) and what a function value performs (`60-effects-allocation.md` §2a) are read off two texts. Thirteen programs in five groups are refused by `oak vet` and built, each beside a twin that every command accepts: a loop whose step is a call of a leaf helper or holds an identity (`OAK-D0103`, exit 1 under the strict profile), a kernel that reaches such a loop (`OAK-K0102` under the default profile), a handle passed through a helper (`OAK-B0112`) and a function value returned by one (`OAK-E0105`). Six more are refused by both commands in different words. | Decide which text the three rules name. The agent that measured it finds each command true to its own tree: `oak vet` to the rule's words, a build to what runs. Whichever is chosen, one command then changes its verdict on the thirteen. |
| Q86 | Whether the direct Wasm lane is held to the compiled lanes' checks, and whether `oak vet` takes a target. `90-backend.md` §5b names the C backend and the native lanes alone. Twelve programs that `oak vet` refuses under those checks are built by the direct Wasm lane, each with the value its source states. | Decide with Q79. If the checks are the lanes' and not the language's, `oak vet` needs a target to say them. |
| Q87 | Whether `oak prove` of a root decides the theorems of the packages it imports. The prover session's question; its branch that names a theorem of a nested module or of an imported package as the source does waits on the owner's word. | The prover session's to recommend. |
| Q88 | What an extern binds when a C header's macro rewrites its symbol. `c.extern("stdin")` binds `__stdinp` on one host, and a call through the binding ends in a bus error. The second change for the C library's macros (not landed) refuses a name of the program that a header defines (`OAK-C0601`) and leaves such an extern as it is. | Bind as written, bind as rewritten, or refuse. The fix effort recommends the refusal until a binding can say which it means. |
| Q89 | What a line of a protocol means where its guard and its effect touch the same state. (1) Whether an effect's statements run in order or at once: the program runs them in order, and `oak protocol --tla` wrote them as one assignment over the unprimed record (the eighty-third class); the change that is made reads the effect in order and refuses what the module cannot say. (2) Whether a guard may store: the checker accepts it, `next` makes the guard's store whether or not the step is taken, and a guard that stores before an index of it lets `legal` say yes where `next` indexes past the array. (3) Where the bound of an index of the guard stands when the index reads a quantifier's binder (`when forall (i: u8) { u32(i) >= 4 \|\| data.cells[u32(i)] == 0 }`) or stands in an arm whose condition protects its arithmetic: the bound is written in front of the guard, where the binder is not in scope (`OAK-T1001`, or another binding of the same spelling is read) and the arm's condition does not hold (`legal` divides by zero). (4) Whether an index of a line is evaluated once: a store inside an index is made twice on every lane, and a call in an index four times. | (1) In order, as the program runs. (2) Refuse a store in a guard. (3) At the head of the quantifier's body and inside the arm. (4) Once, in the effect's order, with the bound taken of that value; the fix effort lists it as one change that ends the family. |
| Q90 | Which names a program may declare, from the changes for a root's and a package's declarations under a name the language means. (1) A type under a builtin type's name can be constructed and cannot be written: beside `u8: type = u16 where value < 300` the call `u8(293)` makes the program's type, and the name where a type stands is the number (`20-types.md` §11.0c), so that no local, parameter or field can be annotated with it. (2) A generic refinement of the root under a builtin type's name: on the tip the bare name where a type stands is read as the program's and `[4]u8` as the application `u8[4]`, in the library's text too; the change in work reads the builtin in both, as the chapter says. (3) Under `size_of`, `align_of` and `offset_of` a call `Q[T](x)` is the query even beside a generic function of that name, while under `view_as` and `span_as` the function is called. (4) A declaration of the program under a name the compiler writes into a protocol's functions (`data`, `state`, `step`) is refused in one file (`OAK-T1003`) and accepted in a package. | Decide with Q7, Q74 and Q84. The changes that are made keep each reading as its chapter has it and make every placement read as one file does; a rule that refuses a declaration under a name the language means, or under one the compiler writes, would remove the readings. |
| Q91 | Whether a command given one file of a package reads the package. `oak prove main.oak`, `oak vet main.oak` and `oak protocol --tla Gate main.oak` read the file as a program of its own and say nothing of a second file beside it in which an invariant that the package's program breaks is stated: three theorems are decided for the file and one is refuted for the directory. Since #1429 `oak protocol` takes a directory and the language server's lens reads the package. | Say on standard error that the file was read alone when its directory holds other files of the package; it changes no verdict. |
| Q92 | Whether the syntax tree holds a record literal's field once. `ast.RecordLiteral` holds the value of a field in a map and in the ordered list; a copier made two nodes of one and a pass that changed one left the other (the eighty-sixth class). The first change keeps them one node by a rule that a test holds after every stage; holding the value once is the repair by construction and reaches `asm`, `nativegen` and `prove`. With it: two diagnostics of one literal are printed in the order of the fields' names and not as written (`Pair{ b: try first(), a: try second() }`), because a walk visits a literal's fields through the map with its keys sorted. | Hold the value once, in one change across the packages after v0.1.0, and visit fields as written. |
| Q93 | Whether an importing package may hold a sealed type in a type of its own (`83-modules.md` §6.3). A sum type whose variant carries a sealed import's type is accepted by `oak vet` and decided by both provers, and no lane builds it (the C compiler stops on an unknown type name, and the native build stops too); through a plain import the program gives 42. A record with a sealed field is refused by the layout (`OAK-R0305`). | Refuse the variant as the field is refused, until the sealing rule says what an importer's layout may know. |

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
- **Velocity against a gate.** About two hundred commits a day land on
  `specification` from several sessions, many of them by direct push, and
  CI gives a verdict for about one in two hundred, hours late. Until A18
  and R1 hold, a change can regress unseen: five silent wrong values and a
  use-after-scope read were found in four days, each by a re-run and none
  by a test.
- **What v1 is to retire grows faster than what retires it.** In the two
  days after the review `spec/lean` went from 11,261 theorems to 17,030,
  the workflow jobs that run an external model checker from three to five,
  and the validator's instruction semantics in Go from 12,512 lines to
  14,006. The native side grew too, from 264 theorems to 467, but the
  three streams that end in a deletion (C, D, E) have a moving end until
  Q38, Q40 and Q45 are answered. `go run ./tools/retirement` counts all of
  these at a commit, and [retirement-counts.md](retirement-counts.md) keeps
  the record, one row per commit.
- **Decisions.** 153 rows of the register are open and no row of §6 has an
  answer. The breaking ones are nearly free today and are not after a
  release; one (the reserved words) already costs six declarations.
- **A finding's severity is not fixed.** `borrowing-ownership` F11 was
  medium at the review because the C backend could not compile its
  programs. A later fix made them compile, and it became undefined
  behavior in safe code. The re-runs cover what was critical or high on the
  day of the review; A20 makes the re-run of the rest a routine.
- **The re-run tables are not the whole review.** The 191 findings of §8
  are those the review gave to its five verifiers. The networking report's
  critical finding and one of its high ones were never among them, and at
  least 41 high findings sit in reports that no table covers (CI,
  documentation, the language server, performance, prover performance,
  instruction models, self-hosting). The inventories cover every item.
- **One machine.** Every check that completes today runs on one machine
  that all the sessions share. On the night of 2026-11-30 it ran out of
  memory twice and eleven agents were cut off in the middle of their work,
  and it did so a third time on the morning of 2026-12-01, when three
  sessions each started several heavy runs at once.

- **The trusted boundary at 1.0.** Type checking and borrow checking stay in
  Go and outside every proof. The lane differential, the sanitizer gate and a
  dynamic exclusivity monitor are the cover until they are Oak source.
- **A home-grown kernel.** Its soundness rests on two implementations, a
  soundness corpus, and at first the Lean proof of the LRAT checker, which
  Q1 keeps until a native proof exists.
- **Obligations on every build.** A5 and C4 put the prover on the build path,
  so G18 has to hold first.
- **Scope.** The plan lists about a hundred rows before v1.0. The
  inventories count about 320 small items, 230 medium and 45 large behind
  them. Cutting scope means moving surfaces out of the promise (S3, L3),
  not weakening G10–G14.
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

The review's five verifiers were given 191 findings, the critical and high
ones of the reports whose findings a program can reproduce. They were re-run
on 2026-11-29 at `2285984a`: 106 fixed, 31 fixed in part, 50 reproduce. The
[re-run note](v1-reverify-2026-11-29.md) lists what was left by what it
waited on. They were run again on 2026-11-30 at `712782a3`: 138 fixed, 24
fixed in part, 27 reproduce and 2 could not be run, and no finding that was
fixed has come back. The [second note](v1-reverify-2026-11-30.md) lists what
is left. A targeted run the same evening at `69d33c94`, after 43 commits
that had not passed this effort's gate, found nothing that had come back and
moved four rows: 142 fixed, 21 fixed in part, 27 reproduce and 1 could not
be run. The [third note](v1-reverify-2026-11-30-evening.md) says what it ran.

The 191 are not every critical and high finding of the review. The
networking report's first finding, rated critical (one idle client stops
every server built on `http.serve`), and its fourth were never given to a
verifier and have not been re-run; by the source the first is unchanged.
The reports on CI, documentation, the language server, performance, prover
performance, instruction models and self-hosting hold at least 41 high
findings that no table covers. On 2026-12-01 every item of every report,
whatever its severity, was inventoried at `98c4b0fb3`
([v1-roadmap-2026-12/](v1-roadmap-2026-12/README.md)); the first section
of this note gives the counts.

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
| A, G11 | MS-16 (`redteam-memory-safety`) and CB-20: nothing asked the C compiler for stack probes, so a frame larger than the guard page could step over it | Every driver passes `-fstack-clash-protection` for a Linux target, and a 4 KiB guard to a GNU linux/arm64 compiler. Nothing was run for Linux: the evidence is the assembly the compilers write, which a test reads. Darwin targets built by zig and freestanding targets have no probes (Q42). | #1150 | the gate without the whole `compiler` package (no checker or emitted-C change); differential 0 of 1,193 |
| T3 | DG-05, and the two items #1108 left: a diagnostic in generated code or from the module loader had no place | Every diagnostic has a line and a column. One in a derived body, a codec, a protocol's machine or a literal set is at the clause that asked for the code and says what was generated; a loader's error is at the directive or the import. Over the reviewers' 9,267 programs, 318 diagnostics without a line became 0. `token.Token` stays 96 bytes, held by a test: a first version that grew it by a pointer cost 3 to 6% of the bytes a check allocates and was sent back. Open: Q41. | #1145 | whole `compiler` package; sweeps; differential 0 of 1,193 |
| A9 | Left by #1102: a generic function that held a function literal or a quantifier had no specialization, and `T.Variant(v)` was no constructor | Both are copied with the function, and the variant is built where `T` is a sum type. Each reason a generic function is not specialized has its own sentence at the construct (`OAK-T1007`). A field of an opaque record read in a generic function that another package instantiates is no longer refused. Open: Q43. | #1137 | whole `compiler` package on a stack with #1170; sweeps; differential |
| A, G12 | From Q29: an array of 2^32 elements or more was the C compiler's error when zeroed, and `len`, `view`, `span` and a whole slice of one took the count modulo 2^32; `oak prove` and the REPL built zero values of any size | A zero value of any length is emitted. The uses that need a `u32` length are refused where code is generated (`OAK-R0307`). The interpreter and the validator share a bound of 2^24 leaves for a zero value, and a global over it holds the error. Whether an array's length is a `u32` stays open (Q29). | #1170 | the same stack; differential: the one program it is about |
| T1 | Outside the review: two tests of #873 relied on the prover being slow, and `211de423` made it fast | Their commands get a solver that never answers, through `OAK_CC`. Nothing outside the test file. | #1185 | 30 runs in a row under load; each fails with the signal forwarding or the limit's kill switched off |
| R1 | Outside the review: tests red on the tip after changes that passed no gate. Nine `compiler` tests that were red when the fix effort began, and two more for one night; an inventory of `STABILITY.md` rows after four were added; a language-server test whose client exited without shutting down | Fixtures refreshed, the native validator's cases fixed by its session, four evidence entries for the new rows, and a client that leaves in order. One root test still does not finish (`TestOakShellAgreesNative`). | #1128, #1134, #1146, #1152, #1166, #1182; #1180, #1187 | each test before and after; the whole `compiler` package at `8b72edf9` has no failure but two that #1182 fixed one commit later |
| B7 | `cli-dx` 2, `native-arm64` F3 and `optimizer` F6, the part under `--verified`: a cached verdict that its owner rewrote was believed | `--verified` verifies afresh: with every cached verdict rewritten to proven, the build takes none from the cache and refuses. A plain `--native` build still believes the file, and a solver planted in the user's own proof cache still runs. | `98020e38` | run by three inventories at `98c4b0fb3` |
| S6 | `stdlib-hosted` F2, more parts | Paths to 4,096 bytes, a read-only file system reported as `Access`, and `stat` at 2^32 bytes. | `0b299995` | run by the inventory at `98c4b0fb3` |
| B4, C1 | `types-as-proofs` F5, one more part: the binary search over four elements | Past the diagram's budget a claim is tried over a control skeleton, in which each comparison of data is one shared bit and only a proof counts. The range claim is decided on every solver path. The two claims that relate the result to the array's values stay open: they need loop invariants. | #1184, #1186 | reported by their author; not re-run |
| F1, F3 | PERF-1, PERF-2, PERF-3, PERF-6: checking and emission superlinear, 1.8 billion instructions before `main`, nothing unused eliminated | A check of 8,000 functions costs about 20 billion instructions where it cost 134 to 254, and is linear on five shapes; `oak version` costs 110 million where it cost 1,827; an empty `import(std)` binary is 16,848 bytes where it was 397,840. With package-level bindings the check is still quadratic (F10). Stripping unused code also removed the link error that kept a simulated realization out of a product (Q39). | #858, `73e74e6f` | measured in instructions at `98c4b0fb3` |
| F5 | `native-arm64` F4 and `compiler-pipeline` F8, the half about call chains | A native build of a call chain of 60 costs 23.8 billion instructions where it cost 527.7, and from 50 to 60 it grows 1.23 times where it grew 7.9. A program that calls the library got dearer: a 20-line one costs 327 billion instructions and 3.6 GB. | `211de423` | measured at `98c4b0fb3` against the second re-run's figures |
| A13, G12 | Left by #1106, #1081 and #1112 (inventory row X2): a generic instance at an array, view, span or function type was `void` in C for a sum and "cannot instantiate" for a record, and an array of function values failed in the C compiler | Such an instance has a name and builds, and a function type has a C spelling as an element. Of 84 cells of element and argument kinds against containers, 60 run where 41 did, and none ends in a C error where 12 did. A type over the C limit as a generic argument is `OAK-R0306`. Open: Q48; a function type as a result and `fs[i](x)` with a variable index (in work). | #1202 | whole `compiler` package (2,258 tests, none failing: the first whole run with no failure); sweeps; differential 0 of 1,193 |
| F10 | PERF-19: capture analysis copied its set of bound names for every block, so a check cost its package-level bindings times its blocks (entered with #915) | The set is never copied: a walk reads the names bound before it where they are and keeps its own on a stack. `oak vet` of the prover's solver package costs 17.2 billion instructions where it cost 24.7; 8,000 functions with 8,000 constants cost 23.4 billion where they cost 115.2, and grow 3.8 and 4.0 times per fourfold where they grew 6.0 and 10.0. Held by a test that counts names entered and bytes allocated. | #1203 | whole `compiler` package on a stack with #1204 (2,253 tests, none failing); sweeps; differential 0 of 1,193; emitted C and `oak vet` output identical over 1,545 paths |
| F11 | PERF-20: every compile of a program that imports a library package parsed every library package to build a table that advice alone reads (entered with #893) | The table asks the library's text first and parses only the packages that spell a name somebody asked about. A hello world costs 477 million instructions where it cost 2,814, and peaks at 43 MB where it took 85. The advice of `OAK-M0117` is word for word the same for 217 of 218 types and 2,031 of 2,033 values across the 100 packages. | #1204 | the same stack |
| A7, G11 | `borrowing-ownership` F11, which the inventory found had become undefined behavior in safe code: a view of an array that a block declares, yielded by the block, was read after the block ended | A block's value that borrows a local the block declares is refused at the block's end, whatever is done with the value (`OAK-B0109`, `50-borrowing.md` §5). Of 696 cells, 315 ran before (8 with two results at two optimization levels) and 15 stopped the C compiler; 601 are refused now and 95 accepted, each with the value unused; the 654 sound twins are unchanged. Open: Q49; a sound block arm that is indexed or stored through where it stands still fails in the C compiler (in work). | #1200 | whole `compiler` package on the tree that holds this change with #1203, #1204, #1205 and #1206 (2,269 tests, none failing); sweeps; differential: `p31`, `p32` and `p34`, each refused by Oak now |
| L11, A7 | Requests note D27, from the library's `bufio`: a view written in place had no owner the checker could find, where the same view bound to a name had one | The derivation behind slices, `subslice` and region arguments finds `&s[i].field` as a binding's does. Of 1,104 pairs of a form written in place and its bound form, 1,023 agree where 745 did; 256 forms are newly accepted, each with its bound form accepted before; 220 escaping twins stay refused in both forms. Open: Q49. | #1205 | the same run; differential: none beyond #1200's three |
| A13, G12, A21 | `effects-discipline-memory` F20 and `concurrency-systems-surfaces` F13, widened since the review (inventory row N1): a call as an argument of `c.own`, `c.borrow`, `c.borrow_mut` or `c.msg_send` failed in the C compiler, and `jsonq`, one of the reviewers' nine programs, no longer built | The pass that orders operands for C leaves a library form its name. Two silent defects of the same forms, there at the review, went with it: a call inside `c.T(…)`, `arm64.*` or `simd.*` between two calls ran last, and `c.borrow_string(f())` called `f` twice. Of 238 programs, 77 went from refused by the C compiler to built and 11 changed order or count. All nine programs build, and the fix effort builds, tests and runs them before every merge. Open: Q50. | #1206 | the same run; differential: `u05_own_wrong_length` and `u05b_own_call_arg_minimal`, from refused by the C compiler to built; the nine programs, one failure before and none after |
| B3, G18 | PE-15: the default mode raced its variable orders, so one file gave different outputs from run to run | The race takes the lowest slot that decides, not the first to finish. Five runs of one file with no cache gave five outputs before and one after. | #1190 | reported by its author; not re-run |
| B, C1 | Parity of the prover written in Oak (`prover.md`, row X1): 78 of 267 files of theorems were refused whole | The Oak parser recovers at top-level declarations: a declaration outside its subset is recorded with its reason and the parse goes on. 66 of the 78 files produce rows (9,794 decided as Go decides them, 112 refuted as Go refutes them, no opposite verdict); 3 are still refused, by the lexer. 9,152 rows that Go decides are not yet decided by the self shell. | #1201 | reported by its author; not re-run |
| B1 | Left by #1170, and a regression the instruction-models inventory named (its item P3) | A theorem's aggregate parameters and a large local array read whole are held to the bound of 2^24 leaves and declined before anything is built. A store at any index into a local that a callee declared after the innermost guard is lowered under the guard, so the six register-file and byte-memory theorems that #845 left `open` are decided again. | #1189, #1198 | reported by their author; not re-run |
| A18, A21, G10 | The standing gates that existed only outside the tree: the result differential and the reviewers' nine programs (inventory N3) | Two suites under `regressions/`: 1,229 programs each held to a recorded result (build status, exit status, a digest of the output), with a test that fails for any program the C compiler refuses, and the nine programs built, tested and run. One freestanding program was changed in one place, said in its header. Open: Q53; no job runs either. | #1213 | the 1,102 copied files searched for paths and names; its expected file against the fix effort's own results, 0 of 1,192 common programs differ; whole `compiler` package on the tree of this change with #1207, #1211, #1212 and #1214 (2,276 tests, none failing); with a compiler from the tip after #1215, 1,229 of 1,229 as recorded |
| B9, G13 | PE-05: no false-theorem corpus as a gate; the battery ran in two in-process modes of the Go prover only | The battery is test data, 188 cases where the tree had 48, read by two tests. Every case runs through the command line in the default mode, `--solver go`, `--solver sat`, `--solver self` and `--solver wasm`, as a file and as a package, against a recorded matrix per mode; a control true theorem must be decided in each mode. None is settled. A mirror rule holds true twins: never refuted. The step for the release workflow is #1217, open for the owner. | #1216, #1222 | the battery on the tip with #1215 in; on the compiler before #1221, 162 of 168 runs of the new cases fail |
| C0 | RL-4, first part, and the first risk of §7: nothing counted what v1 is to retire | `go run ./tools/retirement` counts a commit: Lean files and theorems, Oak theorems, workflow jobs that name an external checker, TLA+ and Sail sources, the instruction semantics in Go. [retirement-counts.md](retirement-counts.md) keeps one row per commit. A count, not a rule. Open: Q52. | #1210 | its row at the tip is the row it committed; its numbers at `98c4b0fb3` are the inventories' |
| T4 | MP-17 (`modules-packages` F5, fourth part): `oak mod edit --require` rewrote a pinned line without its pin and said nothing | At the same version the line is kept as it is; at another version the edit is refused and names the line; `--droprequire` reports the pin it drops. Open: Q51. `oak mod get` still does not exist. | #1207 | the same stack as #1213 |
| T4, T6 | Found by #1204's agent and by the tools-modules inventory: a table of builtin type names that lacked the builtin constructors; a flag in the tour that does not exist | The pass asks the checker for its builtin names, and a test holds the two together both ways (`View`, `Span`, `Buffer`, `Str`, `Utf8`, `Utf16`, `Utf32`, `Ascii` were missing). The tour's line is fixed, and every `oak` command in a shell block of the tour is held to a registered command and its flags. | #1211, #1212 | the same stack |
| F | PERF-23: `IsLiteralOnlyExpression` walked a whole operand for every operator above it | Each pass that asks keeps its own record of long operands, dropped with the check. One line of 100,000 additions in a session costs 9.6 billion instructions where it cost 385; a file of 8,000 additions, 738 million where it cost 3,134. Held by a test that counts nodes at n and 2n. | #1214 | the same stack; differential 1,229 of 1,229 |
| T3, G8 | DG-15 (`diagnostics` finding 8): 450 of 784 emission sites printed a fallback code, and the count was growing | Nine new codes and 24 sites moved to codes that existed, chosen by a census of what `oak vet` prints over 9,696 programs: 2,308 diagnostics carried a fallback code and 246 do. 401 of 788 sites are left, and a test holds each package's count. Three errors that had no code at all have one. Open: Q54. | #1219 | whole `compiler` package (2,280 tests, none failing: also the first whole run with #1215, #1216 and #1218 in); differential 1,229 of 1,229; sweeps: five refused targets name a registered code, nothing else changed |
| A, G11 | NV-1: in native validation "the Oak body traps" did not imply "the machine code traps", so a dropped check could be `proven` | `proven` needs the machine code to trap exactly where the Oak body traps; a path that does not decide both directions is downgraded. Two rotations of the library were respelled total, and a third is no longer realized as a rotate. Open: the completeness of the trap collector is audited, not proven; stores before a trap and the kind of trap are not compared. | #1215 | reported by its author; with a compiler built after it the differential in the tree gives 1,229 of 1,229 as recorded |
| B1, G13, G10 | Not in the review: an integer converted to `f32` was rounded twice in the interpreter and in both provers, so a false theorem was `decided` on the default path; a global's initializer, which the C generator folds with the interpreter, was emitted with the wrong constant | One rounding in all three, and so in the folded global. A test compares compiled, interpreted and folded values against exact rounding. | #1221 | the theorems and the global run here before and after; the battery of #1222 fails on the commit before it |
| B, C1 | Parity of the prover written in Oak (`prover.md`, rows X1 and following) | No token limit (#1209); a word-level rung (#1218); laws stated in the Oak shell, and under `--cross none` a theorem the shell gives no row is `open` with exit status 1 (#1224). By its author's census the self shell decides 17,570 of the rows Go decides, where it decided 10,206. | #1209, #1218, #1224 | reported by their author; the battery's three law cases under the self shell are refuted, refuted and open |
| A18, B4, G10 | The lane differential on values: nothing compared what the interpreter and the provers compute with what the compiled program computes | `regressions/values/`: every builtin scalar operation the checker knows (845) and 75 literals and calls on literals, at boundary inputs by class and seeded random ones, on ten lanes; a trap is a value; a ledger of known disagreements with an owner on each line (473: 470 are Q55). Six classes it shows were repaired before it landed. It compares one operation at a time. | #1259 | the suite on every lane with a compiler built from the tip plus it: passes, the ledger matching; each closed class shown on the compiler from before its repair |
| B4, G10, G11 | Not in the review: an operator with one `f32` and one `f64` operand was not widened on the native lane, and the validator's model took the operand's width from the syntax by the same rule, so `--native` and `--verified` built a wrong program with a `proven` verdict; the prover written in Oak made the same mistake | The lowering widens wherever an operand is narrower than the operation, and the model takes each operand at its own type (#1229). The Oak serializer widens the narrower operand (#1231). | #1229, #1231 | the three hand programs run here before and after on the C lane, `--native` and `--verified`, and the theorems under `--solver self`; the value differential: 6,376 native rows agree, and none of 857 rows is wrong under the self mode |
| B1, G13, N-03 | Not in the review: the validator's model, which the Go decider shares, disagreed with the interpreter on a conditional typed by its context, on saturating and trapping calls, and on an intrinsic of a tiny literal; the default mode refuted the true `is_normal(1.0e-40)` | A generated differential holds the model to the interpreter over scalar expressions (about 500,000 rows in the test), and the three are fixed or fail closed (#1256). The Oak serializer types conditionals, matches and value blocks by their context (#1257). Open: spans, indexes, records, loops, calls; the validator is never handed the checker's types. | #1256, #1257 | the default mode's verdict on `is_normal(1.0e-40)` run here before and after #1256, and the self mode's on the conditional before and after #1257 |
| B1, G10, G13 | Not in the review: the interpreter could not convert a `u128` to a float (a global initialized so passed `oak vet` and was refused by `oak build`); the Oak lexer read an `f32` decimal literal through `f64` | Both fixed; hexadecimal float literals are read by the Oak lexer. | #1240, #1252 | reported by their author; the value differential's 2,645 rows agree since |
| B9, G13 | The battery was a test and not a release gate; it did not hold mixed float widths | The release workflow runs the battery in every solver mode with the archive's compiler and its Wasm solver before an archive is published. 20 false cases and 20 true twins for mixed float widths: 228 cases. | #1217, #1233 | the release step rehearsed here with a compiler and a Wasm solver built from its tree: 169 s, five modes, none settled; on the compiler before #1231 the self mode decides all 20 false cases |
| B, G18 | PP-06 in part, and found by the value differential: the default mode was quadratic in the theorems of a file; the self shell was silent past 4,096 theorems | The Go cross-check is set up once for a run: 2,000 closed theorems take 0.31 s where they took 35.3. The shell's row table is sized for the file. | #1230, #1232 | reported by their author |
| A13, G12 | `type-system` F12, inventory rows X1, X2 and N2: a function declared inside a body, a function type as a result, a function literal and a generic function as a value passed `oak vet` and failed in the C compiler or in code generation | Of 434 generated programs on five lanes, 151 passed `oak vet` and did not build; none does. A function declared inside a body is hoisted. Three forms that only a session runs are refused where code is generated. Open: Q59, Q43. | #1228 | whole `compiler` package on the tip with #1225 (2,310 tests, none failing); differential 1,244 of 1,244; sweeps without a difference |
| A13, G12 | Inventory row X3: an identifier with a zero-width joiner, a combining mark or a fullwidth letter passed `oak vet` and failed in the C compiler | Every name of the program reaches emitted text through one spelling function, injective and the identity on ASCII names. Open: Q57; which identifiers the language allows (LQ4). | #1223 | whole `compiler` package on a stack with #1219 and #1225 (one failure, #1225's first round); differential 1,235 of 1,235 |
| F7 | PERF-8, first half: nothing held the front end's cost, so two costs had entered with fixes unseen | `OAK_STATS=1` prints fourteen counters; a test holds their growth on six shapes, a baseline for three inputs and budgets. It fails with either November cost put back. Open: Q58; no CI job. | #1225 | the same stack as #1228; three runs at loads of 12, 124 and 222 give identical counters |
| S | Held library contract defects (`stdlib-core.md` N2, `freeze.md` LB2) | `sync`: three operations check before a compare-exchange. `intrusive`: the two `try_erase` forms check membership. `crdt`: `seq_merge` takes the destination's index and refuses a union above 2^31 - 1 nodes (a source-breaking signature). Still open by decision: `ormap_counter_inc`'s second own entry; the unchecked preconditions of the fast forms. | #1243, #1244, #1248 | reported by the library session; the differential unchanged on its later changes |
| B1, G13 | Not in the review: the Oak lowering read an intrinsic called on literals at `f32`, and an `f32` argument beside an `f64` in a float intrinsic as its bits; `--solver self --cross none` refuted a true theorem and decided a false one | The Oak lowering takes the width of an argument from the type of its node. The value differential's three ledger lines for the first are gone (470 lines, all Q55). | #1262 | reported by its author; both classes run here before and after, in the default mode and under `--solver self --cross none` |
| A14, G12 | `syntax-frontend` F8 and F9 (SF-11): two megabytes of `[` ended `oak vet` and the language server in a Go stack overflow; 400 KB of `try` printed 100,000 diagnostics; three of four generators were quadratic | The parser counts nesting and stops at 1,024 levels; a row of operators stops at 100,000 and a run of early returns at 32,768 (`OAK-P1008`); a file is told of 20 syntax errors at most; the layout pass finds each bracket group once. A first version counted a run of early returns as nesting and refused 818 in a row, which build today; sent back. Open: Q61; 2,049 or more early returns in a row still stop in the C compiler (CP-12). | #1220 | whole `compiler` package on `a7f89211` plus it (2,315 tests; one failing, which fails without it and passes on the tip); differential 1,247 of 1,247; value differential; both sweeps without a difference; 621 of 621 programs on linux/arm64; the Wasm lanes without a new difference |
| B1, G13 | Not in the review: the interpreter passed an `f32` argument of `copysign` or `total_order` into the wider call as it was, so the default mode and the Go prover decided which NaN the widening yields, which `20-types.md` §11.3.3 leaves open; the built program quiets the NaN and contradicted the verdict | An intrinsic's narrower argument is widened as the written conversion is: quieted, and an operation's NaN, so the claim is `open`. | #1270 | reported by its author; the five theorems run here before and after in the default mode, the Go prover and the self mode; the built program unchanged |
| B4, N-03, NV-3 | Row B4's cause: the validator's model took the type of an operand from the way it is written | `asm.Verify` reads the checker's types for the bodies the native lane lowers; the forms #1256 made it decline are proven again. Found by its author: verifying `le_init` of the Oak solver does not end in practical time inside the case split of #1215, so the verified native build of the solver cannot finish (in work there). | #1267 | reported by its author; `TestE2EStdlibAtomicPackageEveryOperationAndOrder` run here: fails on `a7f89211`, passes on `9ea0d9d6` |
| B | The prover written in Oak: checked forms and conversions | Taken in the Oak lowering. | #1266 | by its title; not reported to the fix effort |
| S, SC-16 | `stdlib/VERIFICATION.md` named packages without rows and rows without files | A test holds the table to the registry: every registered package has a row and every test file and Lean module a row names exists. Filling 34 rows showed that `net/tcp`, `net/quic` and `net/stream` are imported by no test, that `net/tls` is never executed and that `net/udp` has no Go test; `rings` and `slab` have Lean models with no link to the source. Nobody owns `stdlib/net`. Also: stable remove-wins entries are forgotten (#1260); relay suppression, which changes the signatures of `sync_send` and `sync_receive` (#1264). | #1260, #1264, #1265 | reported by the library session |
| B9, G13 | The battery did not hold six of the day's classes | 56 cases with true twins: `f32` literals that a second rounding moves, a `u128` converted to a float, conditionals typed by their context, intrinsics called on tiny and huge literals, intrinsics with an `f32` argument beside an `f64`. 284 cases. Each class's cases fail on the compiler from before its fix, except the `u128` conversions, which were `open` before. | #1268 | the battery in five modes as the release step runs it, on the tip plus it: 2,663 checks pass; against the compiler from before #1262, 78 fail |
| A18, G10 | Not in the review: the value differential had each float intrinsic at one width, so it could not show the eighth class of 2026-12-01 | Every builtin of two or more scalars at every combination of argument types the checker accepts: 108,032 combinations asked of the checker, 107 accepted, 18 new, all float intrinsics with an `f32` beside an `f64`. 938 operations, 97,413 rows. On a compiler from before #1262, 2,281 rows of the new family disagree; from before #1270, 13; on the tip none. Six closed claims that `20-types.md` §11.3.3 leaves open are held `open` in every prover mode. Open, a decision: the sign of a widened NaN, which every lane keeps and the specification leaves open (63 rows). | #1276 | the suite with a compiler built from the tip plus it: 938 operations, 97,413 rows, the ledger's 470 lines; the package by default; the documentation tests |
| A18, G10 | Not in the review: a mistake that every lane shares is shown by no comparison of lanes | `regressions/twins/`: 593 of the differential's programs, each held to copies rewritten in ways the language says keep their meaning (declarations renamed, reordered, an unused one added): 2,276 twins by seven rewritings, each compared with the line the differential records for its original. 30 differed and are in a ledger: 24 of the eleventh class, 5 a generic function with a shape constraint called from above its declaration (it stops in the C compiler), 1 an inferred package binding read from above it (Q62). There is no printer of the syntax tree in the repository, so a twin is the original's bytes rewritten where the tree says. | #1274 | the suite with a compiler built from the tip plus it: 2,276 twins, the 30 as recorded; the package by default at a load of 16 (it failed at a load of 150 to 330: `oak test`'s liveness limit is wall time); the documentation tests |
| A13, G12 | A conditional, a match or a block used as a container where it stands (indexed, sliced, measured or stored through) passed `oak vet` and stopped in the C compiler on `OAK_UNSUPPORTED_INDEX_TARGET` | Such an expression is lowered as the container the checker typed it as. A store into a value that has no name, which would reach no storage, is refused where code is generated (`OAK-T1106`) and runs where none is (Q60). The interpreter derives from an array literal as a view of the literal's own storage. A first version built the store as a store into a copy while `oak prove` decided that it stores through; sent back. Open: Q60; a method on `[]u8`, `[4]u8` or `Box[u8]` passes `oak vet` and stops in the C compiler; 13 emitter refusals that `oak vet` does not run. | #1234 | with #1269 on `19cb4a97`: every package whole (`compiler` 2,336 tests; the root package 408, one failing under load and passing alone; 31 others), differential 1,256 of 1,256, value differential, twins, both sweeps without a difference, 629 programs on linux/arm64, the Wasm lanes without a new difference; merged onto the tip again and rechecked there before it landed |
| A, G10 | Not in the review, and older than it (the eleventh class of 2026-12-01): a generic function declared inside a body was found by its name alone on every lane, so it replaced a generic function of the package with the same name, and two bodies that each declared their own both called the first | A function declared in a body, generic or not, is kept under a name of its own body. A declared name that is a builtin's is the function called. The twins' ledger loses the 24 lines of this class. Open: two shapes (a generic function in a body that calls a plain function of the same body which hides one of the package; one that calls a name under which a generic function is declared later in the body), in work; the hiding itself against "Oak has no shadowing" (Q59). | #1269 | the same stack as #1234; the twins with the 24 lines removed |
| B | The prover written in Oak, from the prover session | Narrow (8- and 16-bit) truncating and saturating conversions and the checked conversion from a float, in the Oak lowering and the Go decider (#1272). A named conversion's operand at its own type (#1273). The self lane of the model differential, a dump of the native validator's generated bodies run through the Oak shell: 15,059 bodies, 388,780 rows, none settled against the interpreter (#1275). An operand typed by its context, which closed false claims that `--solver self` decided about a conditional under a named conversion and a conditional of float literals beside an `f32` (#1281). Parked for the owner: inferred locals in the self mode (Q63). | #1272, #1273, #1275, #1281 | reported by its author; the value differential moved no line on the first three (run here in the gate of #1234); #1281 not run here yet |
| NV-1, NV-3 | The two-way trap obligation (#1215) had no bound on its work: verifying `le_init` of the Oak solver did not end, and a call chain of 2^25 paths took six minutes and, in one run, 18.5 GB | The decision's work is bounded, and whether a callee never traps is composed from its callees. Reported: `le_init` in about a second; the call chain in 0.26 s; the whole `compiler` package passes. Open in its pull request: the work limit is not calibrated; undecided scopes can spend minutes in the diagram allowance; the rule for bodies without loops has the same shape. Not finishing here: the verified native build of the whole Oak solver. | #1283 | reported by its author; run here alone on `328537aa`: `TestNativeCallChainLinearScaling` in 2.25 s and 107 MB; the solver build, not sharded, stopped at five minutes and 8.4 GiB |
| A, S, F | Landed between 21:08 and 21:58 on 2026-12-01 by direct push and by pull requests of a performance effort on the native and Wasm lanes; none passed the fix effort's gate before it landed | `strings`: the first byte offset of a scalar in a borrowed string, with a benchmark against Go. `testing/laws`: the boundaries of a first-true search. Wasm: small object copies as single loads and stores; integer record payloads by value in direct sums. ARM64: register minimum and maximum selected directly (#1278), scaled operands for constant-stride indices (#1279), direct branches on unsigned comparisons with zero (#1280), the native diagram worker's indexed addresses (#1282, #1284). Eleven files were added under `spec/lean` with them. | #1278, #1279, #1280, #1282, #1284 and direct pushes | by their titles; the gate of #1277 runs every suite on a tip that holds them |
| B1, G13 | Not in the review (the tenth class of 2026-12-01): the interpreter evaluated every list literal to an array and copied it wherever a span over it was passed, so `oak prove` decided on the default path a theorem that the built program contradicts, and refuted true ones | A literal that a span or a view is declared over is a window on its own storage in the interpreter, as in a built program; a top-level span over one is package state, which the finite decider leaves open. Of 134 programs that differ from a twin only in naming the array, `oak prove` refuted 42 true theorems before and none after. Open: a span of the package declared below the function that hands it on is refused by the borrow checker (`OAK-B0109`), with this change and without it; in the twins' ledger. | #1277 | on `328537aa`: every package whole (the root package 411 tests, none failing; `compiler` three failing, each failing on the tip alone since #1280; 31 others after a second run, the first having lost objects of the build cache to the fix effort's own watch), differential 1,259 of 1,259, value differential, both sweeps, 632 programs on linux/arm64, the Wasm lanes; the twins with two lines recorded for the refusal above; merged onto the tip again and rechecked there before it landed |
| B | The prover written in Oak, from the prover session | A case for every NaN in the exhaustive rung, the witness pass and the confirmation of a refuting path (#1287). Every decimal literal read in full, and a float literal under a named row at the row's format (#1288). The rounding intrinsics at both widths (#1290). 57, 49 and 11 lines left the value differential's coverage for the self mode; its ledger did not move. Next: an arm's binder scoped to its arm in both serializers, and the default mode's Oak refutations held to the interpreter (the audit's first finding): landed as #1292, with a subtest skipped until the validator's lowering is repaired too. | #1287, #1288, #1290, #1292 | reported by its author; #1292 was on the tip #1277 was rechecked on, and its test passed there |
| A18, G10 | Not in the review: the twins had seven rewritings and one lane | Twelve more rewritings (an operand bound to a local and back, a conditional as a match and back, a block around a tail, a loop body by indentation and in braces, an unused declaration taken away, a program split in two files, and others) and the session as a second lane, with a lane column in the ledger: 3,823 twins of 610 programs. The split found the twelfth class. The ledger has 37 lines on the tip, 4 on the build lane and 33 on the session lane. Seven decisions about what a session reads are listed in the pull request. | #1291 | the suite's gate on the tip plus it, both lanes; the fix effort's chain since |
| B9, G13 | The battery did not hold the tenth and the eleventh class | Twelve pairs, each a false case and its true twin: eight over a span over a list literal that a callee stores through, two over a generic function declared in a body, one over a function declared in a body under a builtin's name, one over a function with an extensible-record parameter declared in two bodies. 308 cases. | #1294 | the battery in every solver mode as the release step runs it, on the tip plus it |
| A, G10 | Not in the review (the eleventh class of 2026-12-01, the two shapes #1269 left; a function declared in a body after its use, from the audit) | A name is read where it stands. A template declared in a body is kept under a name of its own and found by scope wherever a template was found by name; a function declared in a body sees what stands before it; a generic function with a shape constraint may be called from above its declaration; a function with a region parameter may be declared in a body; a function declared in a body under a builtin's name is the function called. Three shapes that every lane ran are refused (a generic function in a body naming a later generic one), which is a decision. Open: under the name of a float intrinsic a later function is still found by the interpreter, so `oak prove` decides a false theorem (in work). | #1285 | the fix effort's chain on the tip plus it (whole root, every package, whole `compiler`, differential, values, twins, sweeps, linux/arm64, Wasm lanes); its three generated tables (291, 75 and 11 programs); rechecked on the tip it landed on |
| A, G10 | Not in the review (the twelfth class of 2026-12-01): a type declared twice in a file given alone was checked and proved with the second declaration and built with the first | A file given alone is held to the loader's rule: a type, an interface or a tag schema declared under a name the package has already declared is `OAK-M0103` on every command, and the emitter refuses two declarations of one type. The twins' ledger loses the line that recorded it. Open in its pull request: a nested module in a file given alone is `OAK-T0000` and builds as a directory; an operator bound twice and a variant named twice have the fallback code. | #1289 | the fix effort's chain on the tip plus it and #1298; rechecked on the tip it landed on |
| E, G17, row N1 | ISA-05's scope: nobody knew the set of instruction forms the native lane emits | `asm/census`: two lists, a test that holds them to the compiler (on request: seven to eleven minutes and up to 1.9 GB), default tests that hold their form and the validator column, and two read-only hooks in `asm` that no build sets. 260 forms of 88 mnemonics for darwin/arm64, 261 of 89 for linux/arm64; one form without a model (`svc #imm`); 39 mnemonics the emit sites can build that no list holds, six of them without a case in the validator. Its agent found a cause of one body having more than one text (#1300) and that the lane's lowering is linear in an array's length (in work). Five decisions are listed in the pull request. | #1298 | the fix effort's chain on the tip plus #1289 and it; the census itself on the tip it landed on |
| NV, G11 | From the native-validation session, by its commits and reports | The guard of an unsigned order against zero spelled as the zero test the lowering selects (#1295). An arm's binder kept out of the outer locals in the lowering of an Oak body (#1296) and generated labels kept apart from call targets (#1297): its halves of the audit's first and seventh findings, run again by the fix effort on `0a31c3f7`. Registers that a promotion takes declared in register order (#1300) and loops of one length listed in header order (#1301), so that one body has one text. A zero-tested register bound only when its value is one bit wide (#1303): the two literals tests pass again. An array of more than 4,294,967,295 elements is not declared to the verifier, and a body that names one is trusted (#1304). | #1295 to #1297, #1300, #1301, #1303, #1304 | by its reports; the fix effort's chain and rechecks ran the whole `compiler` package and the named tests on the tips that hold them |
| A, G10 | Not in the review (the 27th class, and halves of the 26th and of the audit's `Result`): lookups that the emitter, the checker and the interpreter did by spelling | `Ok`, `Err` and `Overflow` by name in the C emitter, and `OAK-T1107` for a checked form whose types lack the names or are not declared; a record field's value read as the binding it names (a `u64` parameter called `u8` entered a `u8` field and every build lane gave 44 for 300: refused now); a package's method-style call finds its own function (50 for 3 before); a trampoline's C name per translation unit; a type declared as its own name refused where code is generated. Fifteen programs stay wrong in the interpreter's lanes until the prover session's half lands. Four decisions in the pull request. | #1305 | the fix effort's chain on the tip plus it and #1309 (differential, whole `compiler`, whole root, every package, census, values, twins, sweeps, linux/arm64, Wasm lanes); rechecked on the tip it landed on |
| N, G11 | Not in the review: the native lane's work for a large array had no bound (a local of 2^32 + 1 bytes was zeroed in a loop written out in time linear in its length; a global of 2^32 bytes was laid out as a table of 4.1 GB), and it counted an array in 32 bits | Three bounds in the lowering: 4,080 bytes filled or copied in place, 64 MiB of zero tables in a program together (the same in every mode, by the decision of the lane's owner: a smaller bound refused, under the verified profile, programs that were proven), 4,294,967,295 elements. A function past one is left to the C backend with the reason and is not proven. 300 generated programs: 188 finished before, all after; no cell that finished before changes lane or verdict. Open: a zero table in no bytes (the lane owner's, later); a constant offset inside a table reaches below 2^24 bytes. | #1309 | the same chain; the three modes at 2 MiB, at the bound and one byte over run by the fix effort on the tip plus it; rechecked on the tip it landed on |
| B9, G13 | The battery did not hold the audit's binder class or a name declared later in a body | Nine pairs for an arm's binder (each fails with the compiler before #1292, and still in some mode before #1296) and fifteen for a name declared before or after its use in a body. 356 cases. A case whose right outcome is a refusal cannot be held; the pull request says what it would take. | #1311 | the battery in every solver mode as the release step runs it, on the tip plus it: 3,311 runs, none failing |
| NV, G11 | From the native-validation session, by its commits and reports | A test that hands the verifier a body over a long array directly (#1310). An allowance on the conditionals that span reads build and a charge for the trap walk outside loops, both failing closed (#1313): four solver shards that stopped above 6.5 GB or ran out of time complete. **A soundness bug in the seam checker repaired (#1314)**: a stale primary length register could let a guard over one span admit a vector load through another; no generated body is known to reach it. | #1310, #1313, #1314 | by its reports (whole `compiler` on each branch, the instruction-form lists unchanged); the fix effort's rechecks ran `./asm` and its named tests on the tips that hold them |
| A, R, T | Landed on 2026-12-02 by direct push; none passed the fix effort's gate before it landed | Release qualification and the editor extension (`138aaf42`). The lane matrix compares standard output, traps and the C lanes at other optimization levels and under sanitizers (`2f7679a5`: a part of row A18). Array, function-list and generic-marker leaks of gate G12 and fluent library imports (`a3dff203`), which changes how the library's fluent calls are lowered, beside a change of the loader that is in the gate (compatible, by the reading of that change's agent). A compiled explorer of protocol projections (`6f9744aa`, `prove/explore`: workstream D's engine, traces and benchmarks, by its message). | direct pushes | by their titles; the chain that stands on them is the first whole run of each |
| A, G10 | Not in the review (four of the audit's classes): a pass of the compiler wrote or moved a name and it meant another declaration where it landed | The inliner, the closure pass, the operator rewrite and the bound-literal move keep what a name meant, by a name no source can spell or by not moving across a binder; a check after the last pass fails closed (`OAK-I0001`) when a scope finds another declaration than the pass meant, shown to stop each of four programs with its repair taken out. Emitted C of the Oak solver and of the nine programs is byte for byte the tip's. Left as a decision: a deferred statement copied before a `break` (Q66). | #1299 | the fix effort's chain on the tip plus it, #1306 and #1307 (differential, whole `compiler`, whole root, every package, census, values, twins, sweeps, linux/arm64, Wasm lanes; red only where the tip is); rechecked on the tip it landed on |
| A, G10 | Not in the review (four more of the audit's classes): an instance of a generic function was named by a spelling a program can write | A function instance is `0spec_` plus its spelling, in every table; the C symbol and the diagnostics keep the spelling. A function declared in a body under a refinement's name is refused. Three programs that passed `oak vet`, were decided and stopped in the C compiler build (two functions with one C symbol; a method-style call of a function spelled like a layout query). Open: two units of one build can print under one name in the native lane's log and three messages, since #1285 for the log (follow-up written); a refinement's instance keeps a spelling a program can write (a decision). | #1306 | the same chain; the whole `compiler` package on the branch in parts before it; rechecked on the tip it landed on with `./prove`, `./isa/arm64`, `./asm`, `./nativegen` whole |
| A, G10 | Not in the review (the 26th class): a call in an imported package reached the program's own function | In every package but the root, an identifier spelled like a member of the root that the package neither declares nor imports names nothing; a root function spelled like a float intrinsic or a compiler-known library gives the name up where another package or a spliced library file writes it. 220 generated programs: reaches that pass `oak vet` 41 to 1, programs that must build right 54 to 66, the spliced library's names right 0 to 60. Open in its pull request: a label alone no longer finds an exported sum type of an imported package (a decision); a protocol's generated names stand in the flat program whichever package declares it. | #1307 | the same chain; rechecked on the tip it landed on |
| B, C, D, E | Landed on 2026-12-02 between 13:17 and 15:37 by direct push; none passed the fix effort's gate before it landed | `prove/explore` and `oak prove --explore` (`6f9744aa`, `8c193b8a`). `isa/arm64` (`79274668`, `24c9ee9f`). Evidence classes, certificate checkers, `--require certificate` and a porting ledger of the Lean suites (`2ec78e8a`). Found by the owning sessions by reading: the word-normal-form certificate checker certifies false claims (repair on a branch of the prover session); the instruction model's bridge never compares division at a zero divisor or at INT_MIN / -1. | direct pushes | by their titles and those readings; the fix effort's landing checks ran `./prove`, `./prove/explore`, `./isa/arm64` and their root tests on the tips that hold them, and they pass |
| A, G12 | Q31, and the tip's red `diagnostic` package: the refusals of a `(kernel)` marker, a `dispatch` clause and a `laws` clause on a generic function, and of a generic realization, had no code, and the specification said the three were accepted | The four take `OAK-T1008`; `20-types.md` §11.2 and the sections that define each say refused; four cases in the diagnostics corpus. The type checker prints its fallback at 280 sites again. | #1320 | `./diagnostic`, `./typechecker`, the corpus and code tests of `./compiler` and six documentation tests on the tip; the same in the chain below |
| A, G10 | Not in the review (the audit's later function, the shape #1285 left): a function declared later in a body under a float intrinsic's name was what an earlier call meant in the interpreter, so `oak prove` decided a false theorem on the default path | A function of a body under an intrinsic's name takes its internal name before the body is read. 91 programs in its test; 38 generated programs that had both verdicts wrong are right. The stale cell of #1307's table for an instance's symbol is held. | #1315 | the fix effort's chain on the tip plus it, #1318, #1302, #1312, #1320 and the native lane's #1321 (differential, whole `compiler`, whole root, every package, census, values, twins with the session lane, sweeps, linux/arm64, Wasm lanes); rechecked on the tip it landed on |
| A, E | A follow-up of #1306: the native lane's selection switches and three messages named a unit by one of its two names, and two units of one spelling printed under one name | A switch takes the internal name or the spelling; the log, the call graph and the verified profile's refusal say the internal name beside the spelling where two units share it. The shards of the library are the same lists. | #1318 | the same chain; rechecked on the tip it landed on. The chain's first start stopped at the build: the tip had been merged into the branch by text, and the package then declared one function twice |
| A, G10, G12 | Not in the review (the audit's `utf8__valid`): a file given alone could declare a name that holds `__` and replace a name of the compiler's | A name that holds `__` is reserved in a file given alone as in a package (`OAK-M0108`); a file the compiler writes and builds passes `--generated`. The battery holds a refusal. Two subtests of a direct push's certificate test that declared such names are turned, to the prover session's conditions. | #1302 | the same chain; `./codegen`, `./prove`, `./nativegen`, `./typechecker`, 37 tests of `./compiler` and 17 of the root on the tip it landed on |
| A, G12 | Three statement forms (found after the review): a `return` with a value in a bare block was refused on every lane; an anonymous record literal as a statement passed `oak vet` and stopped in the C compiler; a form admitted only in `unsafe` was admitted after an unsafe block that returns early | A `return` in a block statement leaves the function; a record literal as a statement is evaluated for its fields on every lane; a return does not widen an unsafe block. One twin agrees with its original and left the ledger with its finding. | #1312 | the same chain, with the twins step run again after its ledger lines were taken out by the suite's update command; its tree on the tip differs from the tree the chain ran in six files, each landed and rechecked before it |
| B, C, E | Landed on 2026-12-02 between 16:33 and 16:54 by direct push, each answering what this note had named | The two rules of Q67 and Q68 restored, and `oak doc` (`0dd6df20`). The word-normal-form certificate checker rewritten, with a test of 63 adversarial cases and a sweep of the battery, and 67 library theorems under `spec/oak/` (`5c7d40cd`). The division's special inputs in `isa/arm64`, a verifier of encoded bytes and a guard that every form of the census has a decoding, an encoding and a meaning (`cc78f7a9`). | direct pushes | the chain above ran every test that had been red on the tip, and `./prove`, `./prove/explore` and `./isa/arm64` whole: they pass. The prover session ran its seven false laws and four true twins on the rewritten checker |
| E | Landed by the native-validation session on 2026-12-02 (reported by it; the fix effort's chain carried the second) | A loop proof's verdict no longer follows the scheduler (#1319). A `bl` whose target is a label of the body is refused; a label may carry its own function's name as written; `OAK_VERIFY_ONLY` takes either name (#1321). The RV64 checker retires a derived span's name on reuse (#1323). | #1319, #1321, #1323 | by its own runs; #1321 also by the chain above, with the census unchanged on both targets |
| B9, G13 | The battery did not hold the classes closed since #1311, and could not hold a refusal before #1302 | 58 pairs and five refused programs: 356 cases become 477, seven of them refusals. Each pair is wrong on a compiler from before its repair (58 of 58). The certificate sweep counts apart a refused case that has no model, never one refused for a reserved name (the prover session's condition, which it ran with the door broken). Not held: the three open classes (nineteen pairs kept outside the tree) and the package reach, since `oak prove` refuses a file that imports a package. | #1327 | whole `./prove` and `./internal/provetest`, the root's battery tests with every mode required and the Wasm solver (4,400 pass) by its agent; `./prove`, `./internal/provetest` and the root's battery tests on the tip it landed on |
| A22, G10 | Not in the review (the 29th class, a verified miscompile): every stage decided again, from the spelling of the receiver, whether a call is a compiler-known library's | The checker marks a call it types as the library's (`ast.CallLibrary`); every pass that copies a call copies its binding; a pass that writes a library call after the checker marks it (the realization search, five vector rewrites of the native lane). No reader changes: no cell of 177 generated programs moves. Where the native lane reads: 1,551 library calls, none without the mark, none marked through a binding. Three of its corpus cases first moved the census by four forms the instruction model lacks and call other members now. | #1322 | the fix effort's chain on the tip plus it, #1324 and the native lane's readers (differential, whole `compiler`, whole root, every package, values, twins, sweeps, linux/arm64, Wasm lanes), then the census, `isa/arm64`, the differential, the corpus, its twins, linux/arm64 and the Wasm lanes again on the changed cases; the lane test on request; rechecked on the tip it landed on |
| A22, G10 | Not in the review (the 30th class): the effect analysis, the C emitter and the borrow checker took a program's call through a field or a method named like a form of `c` for the library's | Each asks the mark. A `forbids` clause no longer holds over a call through `c.borrow[0](x)` that allocates (`OAK-E0103`, as under any other name); the same call with two arguments builds; a method `disown` moves nothing; the element of `c.own[i()](a())` is evaluated first. 42 cells of 9 probe programs change and no other program's reading moves. | #1324 | the same chain and reruns; rechecked on the tip it landed on, after the tip was merged into it (a branch stacked on #1322 conflicts with #1322's squash where it edits what #1322 added) |
| A13, G12 | `backends-c.md` A13 item 8, CP-12: three shapes passed `oak vet` and stopped in the C compiler because the emitted C nested deeper than a C compiler reads | A conditional in return position puts one branch after its `if`; past 64 arms the last arm of a sum-type match stands after its guards; a match of more than 256 arms is separate tests; an operand 128 levels deep goes into a sequencing temporary; `90-backend.md` §15a. Of 615 generated builds 589 are right where 395 were. Left: the C compiler's optimizer on a constant passed to a very long function; the front end's own cost on long generated code. | #1326 | the fix effort's chain on the tip plus it (every step, the census unmoved with 141,000 more instructions lowered); whole `./compiler` in twelve parts by its agent; rechecked on the tip it landed on |
| E, A22 | Landed by the native-validation session in the night of 2026-12-03 (the first gated on the fix effort's stack, where the census is unmoved) | The native lane's seven readers require the checker's mark (#1328): the fifteen programs of a generated table that gave 1 under `--native` with a `proven` verdict give 42 (run by the fix effort on the tip). A test of `asm` that found `external/lean-sail` by the depth of the checkout skips where it is absent (#1329). | #1328, #1329 | the fix effort's chain and reruns for the first; its own runs for both |
| E, G17 | Not in the review (the gap that cases of #1322 met): the census and the instruction model's guard were as wide as what the library and the corpus call, and no suite compared the lanes on the `simd` and `arm64` catalogs | `regressions/catalog`: a generated program for each of the 256 members on boundary inputs, 262 programs and 116 laws, held to one value on the C lane at three levels and under the sanitizers, in a session, in both prover modes and on the native lane where it lowers the member; no two lanes differ. The census's third part lowers the programs: 172 forms, 69 outside the two lists, 44 of those without an entry in `isa/arm64`, one without a model in the validator; 85 members are left to the C backend. It found two refusals of the native build (next row). | #1331 | by its agent: `./asm/census` with and without its switch, `./isa/arm64`, the corpus, the suite's lanes whole; rechecked on the tip it landed on |
| E, NV | Landed by the native-validation session in the morning of 2026-12-03, each gated on the fix effort's chain | A vector access through a view of an owned array is the array at a constant offset, and the validator's model of a vector load reads the root span (#1334): the six programs of the sweep that the native build refused give their value. A derived span has one length in the AArch64 seam checker, and the verifier logs a vector store through a derived span where the body writes (#1336): a 16-byte load that passed any index is refused, a hand-written store at the wrong elements is a mismatch where it was `proven` (the thirty-second class), and a load or a store through a part of a view builds. | #1334, #1336 | the fix effort's chain on the tip plus each (every step, the census unmoved); its own runs of `./asm` and of the sweep's lanes |
| A13, G12 | `backends-c.md` A13 and what #1234 left: shapes that pass `oak vet` and have no meaning for a build (a type where a value stands, a type or a method declared in a body, a field accessor that nothing types, a method for a receiver that is no declared type) | Five restrictions of the compiled lanes behind `Compilation.codegenChecks`, the same from `oak vet` and from every build: `OAK-T1001`, `OAK-T1002`, `OAK-T1005`, `OAK-C0303`, `OAK-C0304`. By its agent's table of 1,371 generated programs 299 passed `oak vet` and did not build, and none does. The thirty-first class (a method of a body beside the package's) is closed for the built program. A test holds every place the C emitter fails closed to a record: 59 names, 15 errors, 4 refusals of the C stage; 8 are open where 11 were. What the language says of each shape is not settled (Q69, and six more in the pull request). | #1332 | the fix effort's chain on the tip plus it and #1336 (differential, whole `compiler`, whole root, every package, the census, values, twins, sweeps, linux/arm64, Wasm lanes); rechecked on the tip it landed on; the class's probe run on the tip |
| A13, G12 | Not in the review (what the changes of 2026-12-01 to 2026-12-03 left): programs that `oak vet` accepts and a build refuses, and messages that do not show what the program wrote | The checker's last gate refuses a top-level binding whose initializer is no constant (a later binding, a call, a variant of a sum type, an operator the program binds) and one without a written type whose type is `int`, with the build's lines (`OAK-T0501`): `oak vet` and a build agree on all but an initializer the emitter cannot evaluate, and 5 places of the emitter's record are open where 8 were. A copy of an inlined helper keeps the names the helper does not bind and is placed where the helper is written; the interpreter asks the checker before it takes a name for an intrinsic. A local that repeats a name below an early return is `OAK-T1003`, as without the return. The effect analysis reads no template of a body. A nested module named like a library is `OAK-M0116`, and a uniform call that finds no function is `OAK-T1001` where it had the fallback code. A diagnostic prints the identifier and the file as the program wrote them. Eight decisions for the owner are in the pull request. | #1333 | the fix effort's chain on the tip plus it, #1341 and #1338 (differential, whole `compiler`, whole root, every package, the census, values, twins, sweeps, linux/arm64, Wasm lanes); the squash's tree is the chain's but for six files #1339 formatted; by the fix effort on the chain's compiler: its 34 programs of a global's refusals give its table, and of the tree's 3,179 targets the emitted C of 84 moves in the source places of copies only, 16 refusals change their lines and no program moves between building and being refused |
| E, G17 | Not in the review (the census did not lower the builtin operations) | The census's fourth part: the value differential's 47 programs lowered as a case of the corpus is, two lists of the forms that neither the census list nor the catalog list holds (36 for each target, with the validator's column and the instruction model's) and three tests. 161 forms emitted; of the 36, 10 without a model in the validator and 20 without an entry in the instruction model; the three parts together 365 forms of 113 mnemonics for darwin/arm64 and 366 of 114 for linux/arm64. No product code. | #1338 | the same chain, whose census step runs the part; rechecked on the tip it landed on; its program of the float intrinsics run by the fix effort on the tip (17 proven, 11 trusted, six intrinsics left to the C backend) |
| E, NV | Landed by the native-validation session in the afternoon of 2026-12-03 | Three names the native lane read twice, each a refusal of a program the C lane runs: a function of the program under a float intrinsic's name, which the test for "does this body call" took for the instruction; an array lowered as its elements whose binding outlived its block; and a table beside a function spelled as its data symbol, which is then no table of the lane (`94-assembler.md` §9). And a gofmt of six of its test files. | #1341, #1339 | #1341 on the same chain; by the fix effort on the chain's compiler, 37 neighbor programs give the C lane's values, and the corpus on the native lane for linux/arm64 moves in no result and in no count of verdicts; #1339 by its own runs (white space only, checked by the fix effort) |
| F1, A14 | `performance.md` F1 and what #1326 left: the front end's own cost on a source that is long without being deep (`oak vet` alone passed 4 GB for 1,200 guard clauses that return in the second branch and for 20,000 `try`, and two minutes for 5,000 operands of `&&`) | The lowering of early returns moves what follows a return into the one arm that goes on, and past the size of the body it joins a conditional of two paths through the function's cell, in a function without a value or with a scalar result; a `try` is lowered in the list it stands in; the checker derives the facts of a line of `&&` once, checks a receiver once and changes a match's coverage in place; a long walk for a name keeps what it found. Four counters. By its agent's table of 300 cells the ones over 4 GB go from nine to three and the ones over two minutes from six to two; 32,768 guard clauses take 3.3 s where they took 25. No program's meaning moves. Left: a function whose result is a sum type or a record is not joined (sixteen conditionals of two paths take 15 s, eighteen pass 4 GB), and nine shapes that are as before. Three decisions for the owner are in the pull request. | #1335 | the fix effort's chain on the tip plus it (differential, whole `compiler`, whole root, every package, the census, values, twins, sweeps, linux/arm64 on both lanes, the C compiler's lines, Wasm lanes; one native build for linux/arm64 does not end, the first section); by the fix effort, three times, its compiler emits the tip's C for each of the tree's 3,179 targets; rechecked on the tip it landed on, whose tree is the tree tested |
| C, R1 | Not in the review (found by the native-validation session; the gate had passed over the test by its name): six extracted Lean files of the library no longer matched what the compiler emits since #1306, and ten proof files named the old definitions | The six files as the compiler extracts them and the ten renamed to the new definitions; renames only. `TestLeanStdlibExtract` passes. | #1344 | by its author: `lake build` clean; by the fix effort: the tests with `Lean` in their name with the toolchain out of reach, 111 pass and 111 skip themselves where one failed; the gate runs them since |
| A15, B4, G12, G13 | `language-types.md`: indexed constructors, "one acceptance probe only, not assessed" | The declaration of an instance marks the variants it excludes (`ast.ADTVariant.Excluded`), set in the three places that build it from the judgment behind `OAK-T0302` and exhaustiveness; the layout does not change. Storage declared without a value whose zero value the instance excludes is `OAK-T0303` on every command (the thirty-fourth class); an instance whose variant has two payload types is `OAK-T0304` on the compiled lanes (the thirty-fifth for the built program: 44 for 300, and a read past the payload; the provers still decide by the positional payload); the checker records the instance of a constructor that no position types, so `x := Expr.Int(5)` builds; the checker that validates a rewrite of the optimizer is handed the marks and no results. 46 cases, seven `prove` lanes in the ledger until the validator and the Go decider read the mark (the thirty-third class), thirteen cases without a native lane until then. Seven decisions for the owner (Q71). | #1340 | the fix effort's chain on the tip plus it and the two rows below (every step, the tests with `Lean` in their name among them); by its agent, 99 generated programs and 90 written by hand on five commands and three prover modes, on the tip and on the branch; by the fix effort on its compiler: its findings' programs, the emitted C of the tree's 3,179 targets as the tip's, and each of its 35 accepted cases on the native lane (22 their value, 13 the refusal the reader closes); rechecked on the tip it landed on |
| E, NV | Landed by the native-validation session in the night of 2026-12-03, each gated on the fix effort's chain with #1340 | The payloads of a sum type's variants at one place of a span's element share one memory in the verifier's model (#1347): a function that stores a variant into a span element is decided where it was refused, the first of the three programs the corpus on the native lane refused builds and gives its value for linux/arm64 and on the host, and five reductions of it give theirs on the chain's compiler. A float converted to `u8`, `i8`, `u16` or `i16` is lowered on the Oak side (#1346): the sixteen bodies were trusted ("the narrow saturation is not modeled") and are proven for AArch64, the trapping rows with their trap domain; for RV64 the trapping rows are proven and the saturating ones are evidence checked on witnesses. A body with a wrong bound, signedness or width is a mismatch. | #1347, #1346 | the fix effort's chain on the tip plus #1340 and both (every step; the census unmoved); its own runs of `./asm` |
| E, NV, G13 | Landed by the native-validation session before the morning of 2026-12-04, each gated on the fix effort's chain with #1343 | The verifier and the theorem lowering leave a variant that an indexed instance excludes out of a tag's domain (#1353; the mark is #1340's), and an instance with no variant left has the empty domain: the true theorem that was refuted with an excluded tag is decided (the thirty-third class), the thirteen cases of #1340 that stated no native lane and two programs of the corpus build natively, and the seven `prove` lines of the corpus's ledger are gone. The native lane folds an operator over constants at its own type (#1354; the thirty-eighth class, 257 for 1): an unsigned narrower side is folded at its width and masked, and a signed side of another type is not folded; of 72 constant calls over every pair of widths, from a verified caller and from a trusted one, 20 had another value. | #1353, #1354 | the fix effort's chain on the tip plus both and #1343 (every step; one deadline of `oak test` in the corpus step failed in the hours when the host held a fresh program for seconds, and passed five times when run again by itself); by the fix effort on a compiler built from them before the chain: the theorem decided, the refused programs built with the C lane's values, the narrow sum 1 natively; by its author, the library's 648 unit verdicts as before #1354 |
| T2, G12 | `tools-cli.md` T2 ("a file and the directory that holds only that file are one program to every command"); on the list of 2026-12-01 and fallen out of it | Every file takes the loader's route through the compiler, on `oak vet`, `oak build`, `oak run`, `oak prove`, `oak mod api` and the single-file mode, which had three routes chosen by what the file imports. A nested module in a file that imports no package builds. By its agent's table of 2,169 one-file programs the file and its directory differed in an `oak vet` verdict for 13 and in an `oak prove` verdict for 65, and differ for 12 after, the test files of `examples`, which a directory does not take outside a test build; no program gives two values, before or after. Refused as a file now, as in a directory: eight forms of a package clause, a fluent builder call beside the UTF-8 builtin without `import("strings")` (`OAK-M0118`), and a file below a manifest whose requirement the build cannot locate (`OAK-M0112`). Seven decisions for the owner (Q73). | #1343 | the fix effort's chain on the tip plus it and the row above (every step); by the fix effort: nine programs by hand on the chain's tree, and the sweep of the tree's 3,179 targets with the tip's compiler and with the chain's, where two change their exit status (the nested module, and an example with a fluent builder call that the pull request had not listed and lists since) |
| E, NV | Landed by the native-validation session in the morning of 2026-12-04, gated alone on the fix effort's chain: the native build that did not end (the first section) | The verifier builds the flag of a joined return once (`c ? (g ? a : d) : d` as `(c and g) ? a : d`), where it held the earlier flag twice at each return and the terms it decided doubled; a trap's end is tried over the whole path before the path is split at its conditionals; the walks of one proof share their normalization tables. Sixteen returns build in 5.7 s and 247 MB (61 s and 377 MB before), 64 in 116 s and 2.9 GB, and the case of the corpus with 90, which was stopped at fifteen minutes and 5.7 GB, builds with its 2 units proven. No verdict of the library moves and its object is the same bytes. Left: the cost between 16 and 90 returns is polynomial and held by no counter. | #1356 | the fix effort's chain on the tip plus it alone (every step; the census lists unmoved; the corpus on the native lane for linux/arm64 756 built, 0 differ); by the fix effort with the chain's compiler, the case with 90 builds natively in 466 s for linux/arm64 and in 508 to 611 s on the host at 3.1 GB and gives the recorded result; the gate builds it once in every chain since |
| A14, G10, G11, G12 | Not in the review (found by the tables of the change that followed #1333): operators over literals, and an initializer the emitter cannot evaluate | A constant expression has the value the language gives it at the type its context gives it, on every lane, or is refused where it is written, with the same lines from `oak vet` and every build: no operator of a top-level initializer or of a body is left for the C compiler (the thirty-sixth and thirty-seventh classes: 300 for 44; `7 / 0` undefined in the emitted C), `OAK-T1501` wherever the checker types a literal `int` (the thirty-ninth), and the optimizer's identity rewrite declines an operand that does not own its type. By its agent's tables: of 2,281 generated initializers 300 passed `oak vet` and were refused by the build and 35 had another value than the same expression in a function, and none after; of 721 operator rows in a body 206 were undefined in C and on 59 a decided theorem was contradicted by a build, and none after. Six decisions for the owner in the pull request. | #1350 | the fix effort's chain twice: the first found one failure, its fold of a global knew a constructor by its spelling under a refinement named `u8` (repaired: the fold asks the checker's binding); the second, on the tip plus it and the four rows below, passed every step but one test of #1355's; its author's whole `compiler` package on the repaired head; rechecked on the tip before it landed |
| A15, B4, G13 | `language-types.md`: indexed constructors; what #1340 left (the provers' half of the thirty-fifth class) | The payload of a variant takes an instance's arguments in the order the variant's result names the parameters, by one rule that the declaration every stage is handed, the layout, `derive`, the layouts of the API snapshot, the interpreter's zero value and the deciders all ask; the value-type and the borrow-storage judgments follow it (with the first version a view in a moved payload escaped the borrow checker, found by its own agent before it landed). `OAK-T0304` is left for a payload that names a parameter its result does not bind. A register of the 58 places that read an instance's arguments, and 32 pairs of programs. Three decisions for the owner (Q71). | #1348 | the same chains (its second version in both); its agent's tables of 63 programs and of 32 pairs; the fix effort's runs of its findings on the tip; rechecked on the tip before it landed |
| A13, G12 | Not in the review (what #1333 left: a generic function declared in a body and never instantiated was read by the passes behind the checker) | No stage after the checker reads a generic function of a body as a function until it has an instance: one question (`typechecker.DeclaresTemplate`), asked by 27 places of an audit of 73 that had read the declaration and were wrong. A tail-recursive function keeps its loop beside such a declaration (the `--opt 0` build of 30,000,000 calls ended on a signal). By its agent's table of 1,404 generated programs a program with the template in a body and its twin at package level differ on some command for 351 of 570 on the tip and for 6 after; 19 that `oak vet` accepted stopped in the C compiler, and none does. | #1351 | the same chains; its agent's table before and after; the twins of #1350's new cases by the suite's update command, which found two that the layer below had not recorded; rechecked on the tip before it landed |
| T2 | What #1343 left: an example it refuses, and its refusals without a test | `examples/strings/runtime_utf8.oak` names the builder by its package; a test of `internal/pkgargs` holds the refusals #1343 added; a corpus case for the fluent call beside the UTF-8 builtin; the chapter's sentence. A test of the `compiler` package that compiled the example as a bare source loads it as a command does. Five decisions for the owner in the pull request (the fifth: the loader knows the builtin and the builder's calls by a spelling that a declaration of the program can take). | #1355 | the fix effort's second chain of the stack, where the one failure was this layer's (the test above; repaired in the test, and the readers of the example run on the merged tree before it landed); rechecked on the tip |
| E, NV | Landed by the native-validation session on the day of 2026-12-04, gated on the fix effort's chain with the stack | The verifier's model of a callee's record argument selects the leaf at an offset that two payloads share by the tag (#1360): `derive.equal` over a sum type with an `i64` payload beside a record was refused ("disagrees with its Oak body") and is proven; four `varint` units of the library go from trusted to proven and its object is 144 bytes smaller, with no other line moved (that session's comparison). | #1360 | the same chain (every step; the case of #1348 that the Linux native step had refused builds with 7 units proven); its tree on the tip is the chain's last merge but for the notes and #1355's test |
| E, NV, G10 | Landed by the native-validation session in the evening of 2026-12-04, gated on the fix effort's chain of thirteen: five classes of the native lane found that day and one found that evening (the first section) | A conditional has the type every arm widens into (#1367). A refinement's call is read by its binding in `asm/`, and the lane's check for a refinement named like a builtin takes every name it reads as one (#1368). A function with a value of a refinement in its signature or a local is left to C (#1369: the layout was wrong over a 64-bit base; the library loses nothing, the corpus four proven and two trusted units in six programs). A literal operand has its peer's type (#1370). An expanded helper keeps its result type (#1371). A negative constant at a signed type narrower than 32 bits is no comparison's immediate (#1372). | #1367, #1368, #1369, #1370, #1371, #1372 | the chain of thirteen (every step but one test of the root package, which is no change of theirs: the first section); an earlier chain of the first four had failed two tests that held an instance over a refinement as a native unit, repaired in the test file; each squash is the chain's merge of its layer but for the files of a change that landed between |
| A9, G11, G12 | Not in the review (the fiftieth class) | Every arm of a match is checked: an arm that narrowing rules out or that earlier arms cover is read with its binders at the declared payload types and held to the type of the match, and the warnings stay (#1359). An arm does not narrow a name its body assigns, stores through or takes the address of, nor a binding of the package where the body calls a function; a binding that took the narrowing with its value is held to the same rule; a refused match says where the narrowing ended (#1363). By its agent's table of 100 programs, 32 that `oak vet` accepted with a body it refuses elsewhere and 36 that no lane built are none. | #1359, #1363 | the same chain; #1359's own whole `compiler` package; for #1363 every string of the tree's tests that parses as a program, checked with the rule and without (638, none changes), and the fix effort's probes of the rule; each rechecked on the tip, #1363 after the tip was merged into its branch |
| A7, G11 | Not in the review (the forty-third class) | A type parameter is the parameter whatever it is spelled like: where a payload's type is resolved for a judgment, the declaration's own parameters are asked before the builtin spellings and the declared types. A view no longer leaves its function through such a payload, and a refinement's zero payload and a function without a value are refused as their controls are. One form is refused (`OAK-T1003`): a record applied to such a parameter in a sum type's payload. By its agent's table 16 of 91 pairs differed on nine commands and none does. | #1358 | the same chain; its own whole `compiler` package; its three findings in an arm that #1359 checks and #1363 no longer narrows, 22 pairs, each as its control; rechecked on the tip after the tip was merged into its branch |
| A13, A18, G10, G12 | Not in the review (the fortieth class, and two refusals of the optimizer) | A source rewrite leaves a part in the place of the whole only where the checker gave both one type, and what it removes is a constant by what the checker bound it to; the rewritten program is checked again, and a failure of that check is the compiler's own (`OAK-I0001`, exit status 70). A table of 105,348 generated rows runs in the tree; 85,625 of them ran on every lane, where they found five classes of other lanes. The suite of twins no longer writes its added function with a type name the program declares. | #1361 | the same chain, on top of the checker's changes and five native layers; its 158 rows that were not as stated natively run again on the chain's final tree, every built lane as stated; one commit of documentation over the chain's head |
| A13, G10 | Not in the review (the fifty-fourth class) | The lowering enters the body of a function literal as it enters any body: an inferred local gets its annotation, a list literal its shape, an index wider than 64 bits its saturation. 410 rows of 29 bodies in 15 places a literal can stand are held to their twins, and a test holds that no declaration of the corpus or the library is left without an annotation. No target of the tree changes its emitted C. | #1365 | the same chain; 278 tests of the `compiler` package found by what they read; the twins of its cases; rechecked on the tip after the tip was merged into its branch |
| T, G8 | Not in the review (the fifty-third class) | A session and an assertion's message spell an unsigned value unsigned, by the type the checker recorded; a built program's `u128` assertion prints decimal digits (28 golden files). | #1364 | the same chain; rechecked on the tip after the tip was merged into its branch |
| A13, G10 | Not in the review (the fifty-first class) | The C emitter applies a complement at the type the checker recorded for it, as every other operator already was through its helper; a complement with no record is refused. Of 5,937 accepted rows of its agent's table 48 moved on the C lanes, all the complement; 208 targets of the tree gain the conversions in their C and none changes a value. | #1366 | the same chain; 232 tests found by what they read; the C compiler silent on the 208 programs; the tip's tree after it is the chain's last merge but for two lines of documentation |
| E, NV, G10 | Landed by the native-validation session in the night of 2026-12-04, gated on the fix effort's chain of nineteen: the fifty-ninth class, and what the fifty-eighth showed of the witness | After its grid of nineteen small values a loop witness runs edge inputs: for each integer parameter the edges of its type and the constants of the body and of the callees it reaches, the ones a comparison reads first; the unit's line says how many agreeing inputs stand there and how many constants were not drawn (#1375: with the fault of #1372 put back the unit is refused; no verdict of the library or the corpus moves; 21 of the library's 47 witness-checked units have no integer parameter and keep the grid). A named conversion's operand is lowered at the type its name states: an integer literal of 2^31 or more under a float target was converted from its low 32 bits read as signed, and in a function with an effect the wrong value was built (#1377). A function with a float or a vector result declares the first integer register written where a call in it writes it (#1378: a build that stopped in the lane's own check on programs every other lane builds; no wrong value). | #1375, #1377, #1378 | the chain of nineteen (every step); by that session: `./asm` and `./nativegen` whole, the census with the lists unmoved, the library identical to the layer below in verdict lines and object bytes; each squash is the chain's merge of its layer but for the files of the changes that landed between |
| A13, G10 | Not in the review (the fifty-sixth and fifty-seventh classes) | The Metal realization of a kernel writes a conditional and a block at the type the checker recorded for them, as every other expression already was, and refuses one without a record; an index, a window's start or its count of 64 bits is fitted to 32 before the check and raises the fault of its place where it does not fit. Of 2,078 generated kernels launched on the host and on the device, the device had another value in 81 and has it in none; of ten launches on which the host traps the device finished six with no fault and finishes none. No kernel of the tree changes its Metal. | #1373 | the same chain; its rows on the device through the runner the launch tests use, since a Launch target replays only what the host finished (Q76); the census without a new form; rechecked on the tip after the tip was merged into its branch by the union of the two shared files |
| A13, A22, G10, G12, G13 | Not in the review (the forty-first, forty-second and forty-sixth classes) | The stages behind the checker read a call as the checker bound it and spell a checked type by one rule: the C emitter asks the binding at 46 sites of 14 files and never writes a name for the C compiler to look up; an inferred local or list of a refinement declared under a builtin type's name is stored at the refinement's base; the Lean extraction asks the binding and the Metal emitter refuses the construction (`OAK-K0101`). The compiled lanes refuse a call the checker types as the constructor of `int`, `uint`, `ptr` or `uptr`, or as `string(s)` (`OAK-T1105`; Q4). By its agent's table of 1,493 rows on every lane, 130 built another value and 452 stopped in the C compiler, and none does. One answer by spelling is kept: a call without a binding in the arm of a variant an instance excludes, which is still unread. | #1374 | the same chain; before the chain, by its agent on the merged head: the suites in process, `./codegen/...`, its thirteen cases with their differential lines and 61 twins, the census, 215 readers found by what they read, and `oak vet` of the 419 cases the corpus expects accepted, none refused by its new refusals but its own six; rechecked on the tip after its agent merged the tip into its branch, the head differing from the chain's merge in the notes alone |
| T1, G8 | Not in the review (found by the chain of thirteen: one test of the root package) | A command makes a scratch path and records it for removal in one step under the supervisor's lock, and a command that has begun to end makes none; three places that made scratch and recorded nothing are recorded (a Metal check, a Metal run, the file a native verdict is written through). Tests hold a command at a point of its own code and wait for no moment: 150 rows over 21 places, by two signals and by `--timeout`; before the change 42 of 48 rows left their path. Left: the two places of `prove/` (a branch of the prover session), a command killed outright, and the programs a command starts outside the supervisor (in work). | #1376 | the same chain, which held its head two commits earlier (a test file's eight more places and wording); its test file and the documentation tests on the merged tree before it landed; the finding's test a hundred times on the tip (one failure) and a hundred on its head (none) |
| E, NV, G10 | Landed by the native-validation session in the morning of 2026-12-05, gated on the fix effort's chain of nine | A body that nothing types is left to the C backend: the native lane no longer lowers a function whose locals the verifier cannot type. Of 875 programs on the Linux native lane with and without the rule no result moves; 17 units leave the lane, each trusted before for an inferred local of its own body. | #1382 | the chain of nine (every step); the squash's tree is the merge of its parent with the branch's head |
| E, NV, A22, G10, G13 | Not in the review (the sixty-third class and the native half of the sixty-second) | The native lane reads a builtin type's name as the builtin where a type is written, and leaves a body that holds such a value beside a declaration under the name to the C backend. Eighteen rows through a protocol's data and sixteen through a derive's record, found after its push, give 42 natively with it (7, a trap or a signal before). | #1384 | the same chain; the tip's tree after it is the chain's merge of that layer |
| T1, G8 | Not in the review (found by the agent of the scratch path's change) | Every program a command starts goes through the supervisor that ends children on a signal: the Metal runner's five calls, Java and TLC, Lean in a session, a C driver asked for its version. With stand-ins of ten seconds 37 of 37 rows failed before. | #1380 | the same chain; the landing recheck ran five packages and 21 tests of the root package |
| T1, G8 | Not in the review (met by the fix effort's own mistake) | A command refuses a path to write that is one of the files it read, by the file's identity (`OAK-C0501`), and a flag that takes a value shows a placeholder in every command's help. Of 260 cells of its agent's table 121 destroyed an input before; none does. | #1383 | the same chain; stacked on #1380 and landed after it |
| A13, A22, G12 | Not in the review (two refusals and builds that stop) | The checker records the type a `never` expression was checked against and the emitter writes the trap and the zero of that type: 253 of 598 generated programs that `oak vet` accepted were built by no lane, and none is left. A `try` that cannot propagate is refused once, at the `try`, in the program's types (`OAK-M0402`), where 82 rows were refused in the words of an arm the lowering wrote. | #1385 | the same chain; its sweep of `oak vet` and the emitted C over 3,454 targets moves its own cases alone |
| T1, G8 | Not in the review (found beside #1380) | A signal the command was started ignoring stays ignored: the dispositions are read once before the command-line library runs. Of 248 cells of its agent's table the 31 started ignoring the interrupt were not as the chapter says. | #1388 | the same chain; stacked on #1380 |
| A13, A22, G10, G12 | Not in the review (the sixty-eighth class; D70 of the library's requests) | A builtin's name is read as the builtin by every reader of the layout: the layout model, the size limit, a size query, a match's binder, the launch arguments, a zeroed global, the order of emitted definitions and the checker's own cycle search. Of 3,887 rows of its agent's table 1,274 were not as the checker reads them. 69 programs that were accepted are refused and 129 that were refused are accepted; a refinement of a builtin under its own name stays refused, since the default prover overflows its stack on it. | #1386 | the same chain; the landing recheck ran four packages whole and eleven tests of the `compiler` package |
| A22, G10 | Not in the review (found by the chain of eight: an audit of the tree) | The rewrite of an operator that the program binds to a function records on the call it writes what the checker resolved, so that no call but one in an arm the checker does not check reaches a stage without a binding. No emitted C of the tree moves. | #1389 | the same chain; the audit that failed the chain before passes with the case that tripped it |
| A13, A22, G10 | Not in the review (the sixtieth, sixty-first, sixty-fourth and sixty-ninth classes) | The Metal realization of a kernel writes every name the program chose under the emitter's prefix (the device rejected 1,625 of 6,848 rows that `oak vet` accepts and rejects none), reads the host's layout for what crosses, reads a call as the checker bound it, and hands a span back at the length it was handed. The 227 kernels of the tree are the same text token for token once the prefix is taken off. | #1387 | the same chain; the tip's tree after it is the chain's last tree |
| A22, G12 | Not in the review (the first half of the sixty-sixth class; D73 of the library's requests) | A call through a value is written with its callee in parentheses, so that a function-like macro of a C header under the same spelling does not take it, and every header of a unit is included before the first line that comes from the program. Of 358,453 cells of its agent's table on one host 99 built with another value, each through a call; none does. A name that is an object-like macro of a header still stops the C compiler or makes two variables one, which is the second change. | #1393 | chain of seven on `523e42326`: its whole run of the compiler's tests failed three tests and nothing else (two that held the older text of such a call, and the counters' baseline for #1394), each repaired on its branch; every landing ran the three on its own merged tree |
| A22, G10 | Not in the review (the sixty-seventh class; D76) | The stages between the checker and the emitters, and the interpreter, read what a call is from the checker's record (71 places, 31 of them unsafe), and the record of a call of a constrained instance of a body is made from the instance. 368 of 41,790 rows of its agent's table differed from the twin that the binding names; none does. | #1394 | the same chain; the counters' baseline moves with it (a sixth of the scope steps of one input is saved) |
| A22, G13 | Not in the review (the seventy-third class; D84) | The interpreter reads an index expression as the checker read it (an element, a field or a variant), so that a value under a type's name is the value. `oak prove` refuted a theorem that the built program satisfies, in both modes, on 319 of 676 rows of its agent's table. | #1396 | the same chain; re-run by the fix effort: refuted before, decided after |
| A22, G10 | Not in the review (the seventieth class; D80) | A derive asks the checker's reading for a name written alone, so that a declaration under a builtin type's name is no way past a derive's rules. 97 of 1,192 rows were accepted where the same program under another name is refused, and built a function that compares nothing. | #1390 | the same chain; re-run by the fix effort: 7 before, refused as its twin after |
| A22, G10 | Not in the review (the sixty-fifth class; D75) | A protocol's shape check, its TLA+ module and configuration and the typed-command derive read a written type as the checker does. The module of 131 of 528 rows was another machine's, and 50 rows were accepted where their reading is refused. | #1391 | the same chain |
| A22, G10 | Not in the review (the seventy-fourth class; D85) | The module pass leaves a builtin type's name the builtin where a type stands, in a package as in one file, and the checker finds a declaration that reaches its own builtin name in a package. Of 11,545 rows of its agent's table 6,838 are emitted as their twin and 4,705 refused as it; in each placement but the root 1,187 were refused beside an accepted twin and 547 accepted beside a refused one. | #1395 | the same chain |
| A13, G12 | Not in the review (found beside the sixty-eighth class; D78; Q79) | A value of type `()` is refused where a compiled lane would need storage for it: a parameter, the value a match inspects, an argument that only statements can make. 40 of 125 rows passed `oak vet` and were built by no lane. Nothing that was built is refused. | #1392 | the same chain; the tip's tree after it is the chain's last tree but for two test files and the counters' baseline |
| A22, G10 | Not in the review (the seventy-first class; D77 of the library's requests) | A call of a builtin in text the compiler generates is the builtin's whatever the program declares under the name: a generator says what each call it writes is a call of, generated text that is parsed is marked where it is parsed, and the checker does not ask of a marked call whether it constructs a refinement and stops the compilation as its own mistake if it binds the call to anything but the builtin. Beside `u8: type = u16 where value > 5` the `u8(0)` that `derive.reserved_zero` writes for a `u8` field was the refinement's construction: `oak vet` accepted the program, it trapped on the C lane, natively and under `oak run`, and both provers refuted its theorem. By its agent's table of 8,679 rows, each a program beside its twin, a refinement is the one of six ways to declare a name at the top of a package that captures such a call, and it did so in every generator that calls a builtin: the derives, the typed-command derive, the codecs, the projections of a protocol and a literal set. A call the program writes means what it meant, and so does the text of a package the program imports (Q74). Left by it: the default mode of `oak prove` still took such a call for the construction, which the row below closes. | #1398 | chain of six on `085ffe38f` (the five that landed and one branch that has no pull request yet): its whole run of the compiler's tests failed two tests of #1403 and nothing else, and its run of the root package two tests on their wall-clock limits, which pass on the same binary and tree with the machine quiet |
| E, NV, A22, G13 | Landed by the native-validation session in the afternoon of 2026-12-05, gated on the fix effort's chain: what #1398 left of the seventy-first class | The theorem decider of the default `oak prove` asks the checker's binding before it takes a call for a refinement's construction (`guardOf`): a call bound to the builtin is no construction, and a function of the program under the name is no guard. It took a call for the construction wherever the callee's name was a refinement's, so that beside `u8: type = u16 where value > 5` the `u8(0)` of a derived function was the construction and a theorem that holds was refuted or left open, where `oak prove --solver go` decided it. The `prove` lanes of the two cases of D77 come off `regressions/ledger.txt`. | #1400 | the same chain |
| A22, G10 | Not in the review (what #1387 left, found by a reading of it) | A Metal runner whose probe states no language version is refused, in the words of the refusal of a version too old, where it was taken as it is; the one program of the tree that stated none was the stand-in of the tests that hold a command to ending its programs, and it states one. The runner's own test fails, and does not skip, where the runner is refused for stating none, and the launch test of an empty span asks that the launch is replayed where there is a device. The Metal emitter refuses by name a call that nothing binds, which it read as the call of the program's function under that name: of 6,903 calls asked about over the kernels of the tree each is bound, where ten were not before #1389, each the call the rewrite of an operator wrote. The requests note gives the names table of #1387 as one, 856 words and 6,848 rows: the 128 words found on the device after the table's rows were made were run in the same eight places, where the device rejected the text of 385 of their 1,024 rows with the emitter as it was and of none with it as it is. No wrong value or verdict is known from any of it. | #1401 | the same chain |
| E, NV, G10 | Landed by the native-validation session in the afternoon of 2026-12-05, gated on the fix effort's chain: the inputs of a trap witness (that session's finding, not counted as a class) | A trap witness runs first on the input that the counterexample of the equality decision names, then on the grid, then on edge inputs (the edges of the types and the constants of the body), and a report of a trap on one side alone names the concrete input the sides disagree on. A witness ran on the grid alone, so a unit and its Oak body that trap on different inputs off the grid were left trusted. A hand-written unit shown on a concrete input to trap where its Oak body yields a value, or the reverse, is refused as a mismatch in the ordinary profile as in the strict one, where it was built as trusted. Not covered: an undecided obligation names no input, the named input carries no span elements, and a vector result has no witness run. | #1403 | the same chain; its two tests are repaired by a commit of tests on its branch, and every landing from it on ran its four tests on its own merged tree |
| A22, G10 | Not in the review (the seventy-fifth class; D86) | The lowering of a `try` and the reading of a protocol's fallible transition take the name at the head of a function's result from its declaration (`declaredName`), where they compared the text of the identifier, which is the name in the root and nowhere else; the checker's judgment of a `try` is not changed. Of 1,041 modules, the 166 programs of the `try` table placed seven ways, 474 were told another verdict than their root, and ten of the 22 modules of a fallible transition were refused; no built value was apart from its root's. Every module is told its root's verdict: the code, the phase, the place and the words, but for the package a type is printed under. Over the 3,487 targets of the tree `oak vet` says the same lines and the emitted C is the same bytes, but for the seven new cases. One row is accepted in a package where the same text as one file is refused as a declaration that repeats a library export (`OAK-T1003`): that check reads the root's names alone and is not changed here (Q84). | #1404 | the same chain; re-run by the fix effort on the tip after it: the seventy-first and the seventy-fifth classes are closed |
| A22, G10 | Not in the review (found by the list of readers of #1404; D87) | `derive.compare`, `derive.test_decode` and `derive.format` take the type that the result of their request names from its declaration, where each read the name by its text: a comparison took, of every `Ordering` that any package of the program declares, the one whose internal name sorts first, a decoder compared the head of its result with the text `Option`, and a formatter took any declaration under the name `TextError` for the strings library's. Of the 164 modules of its table, 36 of the 72 of an `Ordering` and 48 of the 68 of an `Option` were refused (`OAK-M0202`), and the six over a `TextError` of the program's own were refused in words about a body the program did not write (`OAK-T1101`); no accepted module returned another value than its row's. The 140 modules of an `Ordering` and of an `Option` return 42, and the six are `OAK-M0202`, once, at the request's name. Over the 36 targets of the tree that hold a derive `oak vet` says the same lines and the emitted C is the same bytes. | #1409 | chain of ten on `9b177be04`: every step passed but one test named Lean (the library's extraction test joins a module and what it imports into one namespace, which #1416 refuses for two modules), repaired by a commit of tests on #1416's branch |
| A3, A13, G12 | Not in the review (found beside D81; D97) | Once the program as written has been checked, a build reads the check of the tree with its small helpers expanded for its errors alone: what a build lists of the type checker and the borrow checker, and what the strict profile judges, is what `oak vet` lists. `oak build --profile strict` refused a program whose helper matches its parameter and is called in an arm of a match of the argument (`OAK-T0203`, at an arm the helper needs), an assumption about a borrow written as an argument stood twice in a build's model, and a session's `:lean` printed the checker's own name of the borrow, which ends in an address, so that two sessions over one text printed two statements. The strict build builds the three programs it refused, and the payload names the borrow as the diagnostic's texts do, `(argument 2)`. The emitted C is the same, by size and digest, for the 72 programs written for the question and for 2,657 targets of the tree, and no target of the tree is told anything else. Left for the owner: 13 programs that `oak vet` refuses under the default or the strict profile and a build builds, because the analyses after the two checkers read the expanded tree alone (Q85). | #1410 | the same chain |
| A12, A22, G10 | Not in the review (the seventy-sixth and seventy-eighth classes; D91) | An argument of a generic package is resolved once, in the importer's scope, into names of the flat program that carry a mark, and the instance is made by one substitution that the loader's later walks do not read again; an application of a generic type and an array type have atoms of their own in an instance's name, and a value parameter's argument is held to its kind by the checker. The copy was made of spellings, so that `package g[T, U]` imported at `[U, T]` read the root's `T` where `U` was given, a type of the root under the name of a member of the package was that member, and `[Box[u8]]` and `[Box_u8]` were one instance; no generic package could be imported from a package that is not the root at one of its own types, nor at an imported type (`OAK-M0108`). Of the 513 modules of its table, each beside the same program with the package written out for the argument, 153 were told what the twin is told, 276 were refused where the twin is accepted, 33 were refused with another code than the chapter's, 15 were accepted with another value, 26 were accepted where the chapter refuses and 10 are not settled (Q82); 503 hold and the 10 are counted. Programs that `oak vet` accepted are refused: a value outside its kind or a kind no value parameter has, the package's own text spelling its argument, a method declared on the parameter at a declared type, and the parameter written as a callee inside the scope of a value the function binds under its spelling. No module of the tree, the library or the examples imports a generic package, so no emitted C, no `oak vet` verdict and no API snapshot of the tree moves. | #1411 | the same chain; re-run by the fix effort on the tip after it |
| A12, G10, G12 | Not in the review (the seventy-ninth class; D95) | Every site that gives a value parameter its argument asks one judgment of the checker (`OAK-T1501`): a call, the name of a generic function as a value, a call of a constrained generic function and a type application, where a call alone asked; a constant of 2^63 and above is the number the program wrote in the judgment, in a diagnostic and in the instance's name. `Buf[N: u8]` applied as `Buf[300]` was a type of 300 bytes in every position a type is written in, and 18446744073709551615 was read as -1, so that `u64` refused it and a signed kind took it, after which every build through C stopped in the C compiler; no two lanes gave two values. Of the 4,026 programs of its table (39 places where an argument is given, the fourteen kinds) 785 took a value its kind cannot hold, 64 refused a value within the kind and 330 were refused in words about another number; 2,934 hold, and 1,092 are rows that no program writes. `oak vet` of the tree's sources that import something or declare a value parameter, of its directories and of the library's packages says what it said, but for the new cases. Left: a value of a signed kind below zero cannot be given (Q83), and the native lane spells an instance's value argument itself, so that it leaves a body with a type at a literal of 2^63 and above to the C backend. | #1407 | the same chain; re-run by the fix effort on the tip after it |
| T3, G8 | Not in the review (a refusal without a place, found by the table of the seventy-first class; D93) | `OAK-M0304`, for a name that the kernel of a literals declaration declares and the program declares too, stands at the first literals declaration of the program, with a note that says where the program declares the name; it named no file, line or column. The Metal emitter refuses a kernel's parameter of type `()` with the parameter and the type named, where `oak prove` in both modes and a session reach it. By a run on the tip of the two corpora and of eight tables of generated programs, every one of 433 errors in the corpora and 2,551 in the tables names a file, a line and a column and carries a code on `oak vet` and the C lane, and the kernel's `OAK-M0304` was the one error of the two commands without a place. A test holds the cases of the regression corpus that the front end is to reject, 208 cases and 290 errors, to a file, a line, a column and a code that is no fallback of a family, with five cases listed under `OAK-T0000`. | #1408 | the same chain |
| A22, G10 | Not in the review (found beside the sixty-seventh class; D82) | A generic function without a constraint and a function with an extensible-record parameter are held, where they are declared, to the rule that a parameter or a local repeats no name in scope (`OAK-T1003`): each parameter, each local of the body, and the receiver and the parameters of a function the body declares. Such a function is checked as its instances, each in a scope of its own, so nothing held it to the scope it is written in, in a body or at package level. The change only refuses: of the 420 programs of its table, 72 that were accepted are `OAK-T1003`, each where the function of the same text that is not generic is refused, and 24 that were refused are refused with one line more; no lane disagreed about the programs that were accepted. Over 2,657 targets of the tree no line of the check `oak vet` makes differs. Left to the owner of the rule: the binder of an arm, the parameter of a function literal, a function declared in a body and a type parameter may be spelled like a name in scope. | #1416 | the same chain; from it on every landing ran the tests named Lean of the `compiler` package on its own merged tree |
| B1, G10, G13 | Not in the review (the eighty-first class; D99) | The interpreter, which a session runs and both provers evaluate a theorem with, makes the zero value of every type the checker accepts in a declaration without a value; it had none for six kinds of type (the application of a generic refinement that an instance hands its parameter to, a view and a span, a vector of the simd library, a type of the c library, a record type written in place and one declared as a composition), bound the name to the unit value and went on. Where there is no zero value the declaration is an error and never a value, and a global declared above its type has its zero value, made at the first read of its name where a package is loaded in the file's order. Of the 201 programs of its table that declare storage without a value, each beside its twin, both provers refuted 12 that the build satisfies and left 48 open where the twin is decided. Both provers move the 12 and the 48 to decided and nothing else, a session stops on 52 fewer and prints another number on 8 fewer, and `oak vet`, the C lane, the native lane and `oak run` say what they said. The emitted C of 2,367 targets is the same bytes, and a sweep of both provers over the 1,264 targets of the tree that state a theorem moves no verdict. | #1415 | the same chain; re-run by the fix effort on the tip after it: refuted before, decided after |
| A22, G10 | Not in the review (found by the list of readers of #1404; D88) | The module pass gives the one variant of a type that is another type (`Ow: type = u16`) a node of its own for its name, so that the declaration is renamed and the variant keeps the written name, as the variants of every sum type do; every comparison of the two names asks one function. The parser gave the variant the declaration's own identifier node, which carried the internal name of a package's declaration into the variant: in every package but the root `Ow.Ow(v)` was an undefined variable (`OAK-T1001`) and `.Ow(v)` a variant that is not found (`OAK-T1401`). Of the 290 rows of its table, each held to the same text in the root as one file, no row of the 200 outside the two root placements was as one file: 191 were refused where one file is accepted and 9 were refused with another code than one file's; all 290 are as one file. `oak vet` and the emitted C of the 135 directories of the tree's modules that hold Oak source and of the 16 files of the tree that declare such a type are the same bytes. The emitted C of a package that declares such a type differs in the spelling of the variant alone. | #1402 | the same chain |
| A3, A13, G12 | Not in the review (found beside the sixty-seventh class; D81) | The source inliner copies statements, expressions and scalar locals: a small helper whose body declares a function, a generic function or an extern binding keeps its call, as one that declares a method or a type did. It copied the helper with the functions its body declared, and a declaration means what it means by the body it stands in, so what the checker and the discipline analysis said of the expanded program was not what `oak vet` says of the program. Of the 150 programs of its table with the declaration in the helper's body, a build said other than `oak vet` for 22 (4 that `oak vet` accepts were refused by every build with `OAK-D0101`, and 9 that it accepts and 9 that it refuses stopped every build on `OAK-I0001`), and both refused in other words for 26 more; no program gave a value other than its source states, and the two checks give one answer for all 300 programs of the table. The emitted C moves for a program in which a small helper declares a function and for no other: of 2,657 targets of the tree the C of 87 is smaller, by 113,415 of 147,889,434 bytes in all, and none changes whether it emits. The native lane lowers the caller of such a helper, which it left to the C backend with the copied declaration. | #1413 | the same chain |
| T3, G8 | Not in the review (found by the run of #1408; D98) | What the `core/wasm32` lane says of a program it does not lower is a diagnostic under `OAK-C0305`, in the lane's words, at the most exact place the refusal holds: the token of the form the lowering stopped at, the clause that asked for generated code, the declaration the lane was lowering, or the file alone. Of the 684 programs of the regression corpus the build for the target failed for 531, for 396 of them in the lane's own words, with no code, no file and no line. Of the cases of the corpus that the front end accepts for the target, 340 are refused under the code, 322 at a line and a column and 18 at the file alone. No program is built that was refused and none refused that was built: the lowering and the emitter are not changed. Left for the lane's owner: 14 checks of the lowering that fire on programs of the corpus, 13 sites that print a type of the compiler, and that the lane builds 12 of the 207 programs `oak vet` refuses, each to the value its source states (Q86). | #1419 | the same chain |
| A13, G12 | Not in the review (found beside the eighty-first class; D104) | The check a build makes after it rewrites the program is handed, by one function, what the first check took out of the tree: the generic refinements with the instances made of them and the target types of the reinterpreted views, beside the layout queries and the symbols of instances. Four forms stopped every build of a program `oak vet` accepts, as an internal error of the optimization phase, as soon as one identity stood anywhere in the program, and importing the standard library was enough: an instance of a generic record whose field hands its value parameter to a generic refinement, a list literal where a span is expected, a constructor of an indexed sum written without its type, and a view or a span of records as their scalars. It failed closed, and no value came of it. Of the 741 programs of its table, each beside its twin with the form written out, a build's front end refused 231, none of them without a rewrite, and it accepts and emits every one as it does the twin; of the 991 programs of the corpus and of the result differential that build, the second check refused three and accepts each. For the 3,534 targets of the tree what `oak vet` says and the emitted C are the same bytes. | #1427 | chain of four on `90cf49456`; re-run by the fix effort on its head: exit status 70 before, 42 after |
| A9, G10 | Not in the review (found beside D104; D107) | An instance of a generic refinement is declared where an application first names it, when the check has not reached the statement that declares it, so that a program is read the same in every order of its declarations. A record that holds an instance of a generic record whose field hands its value parameter to a generic refinement was refused at every use of that field (`OAK-T1101`) where it stood above the generic refinement, and accepted with the refinement declared first; the same held of a sum's payload, of an element of an array field, of the declarations of a module of a file and of the files of a package, whose order is that of their names. It failed closed: no order gave another value. Of the 1,180 programs of its table, 141 groups of one program in every order of its top-level declarations, 111 were refused, each in exactly the orders in which the holder stands above the generic refinement; every program is accepted in every order. For the 3,534 targets of the tree what `oak vet` says and the emitted C are the same bytes. | #1430 | the same chain |
| A22, G10 | Not in the review (found by the list of readers of #1404; D89) | What a protocol and a `literals` declaration project are members of the package that declares them: the module pass enters each projected name as a member with the declaration's `pub` and renames, exports and binds it as it does any member, and a concurrent test's functions take its package's name. The projections of every package stood in the one flat program, so that an importer could not reach a `pub` protocol's projection through the package (`OAK-M0105`) and could name it with no qualifier, with `pub` on the protocol and without, and two packages could not each declare a protocol, a literals declaration or a concurrent test of one name. Of the 223 modules of its table, the 99 of a function, a binding and a type were as the rule, and of the 124 of a projection 36 were refused where the rule accepts and 32 accepted where it refuses, with no accepted module at another value than its twin; all 223 are as the rule. Nothing moves for a root's: over the 63 targets of the tree that declare a protocol, a literals or a concurrent declaration `oak vet` says the same lines and the emitted C is the same bytes, and `oak protocol --tla` writes the same module for each of the 59 protocols. `oak protocol --tla m.Name` projects a protocol of a module nested in the file, and refused a file in which a theorem states an invariant of that protocol from outside the module until the row below. | #1414 | the same chain |
| B6, T9, G13 | Not in the review (the eighty-fourth class; the first repair of D105) | One function says which theorems are a protocol's, and it is asked of the elaborated program by `oak protocol --tla --cfg`, by `--conform` and by the language server's lens; the command loads the program `oak prove` reads for the same argument, a directory as the package with its test files among them. The command read the parsed file it was given: an invariant stated in another file of the package, in a test file, in the package that encloses or imports the protocol's or in another package was in neither the module nor the configuration, with exit status 0 and no word, so that TLC found no error in a protocol whose invariant the prover refutes; the lens said `decided` over a protocol after the call that refuted an invariant of it in another file. In every row of its table, which places the theorem in every place a program can state it, the module states the invariant, the configuration lists it, TLC refutes it exactly where the prover does, and the lens says what the call's row says. Of the 70 protocols the tree declares, 69 are written as from the parsed file, byte for byte, and one gains the invariant its root states; the emitted C and the rows of `oak prove` do not move. Left: the prover's reader of a protocol's theorems and the explorer's are two more copies of the rule, which agree with the function in every row and do not yet ask it. | #1429 | the same chain; re-run by the fix effort with TLC: the invariant in another file is in the module and refuted; the tip's tree after it is the chain's last tree |
| E, NV, G10 | Landed by the native-validation session in the morning of 2026-12-06, gated on the fix effort's chain of four: the contents of a witness's spans | A witness input may name another memory than the fixed one: every span the same mix, every element zero, every element all ones, and the spans equal in their first three elements and their own from there. A loop witness runs these after the grid and the edges and, for a unit with two spans or more, the shared ones again with every span at the longest's length. Every witness input read one fixed memory, in which element `k` of a span is a mix of the span's name and `k`, so that two spans were equal nowhere but by chance and no element was zero or all ones but by chance: a body that compares two spans, or looks for a zero, took one side of that comparison on every input, and a machine loop that answers "not the same" for every pair of non-empty spans was witness-checked against a body that compares them. No unit becomes proven by these inputs; one label can rise from no completed witness (trusted) to witness-checked, and did for one unit of the library (`base32_decode`, on 1 concrete input). The memory of all ones is a NaN in every element of a float span, and it found a fault of the verifier's own: the summary of a call gave a callee's span parameters a contract without the element's floatness, so that a caller of the library's `matching_prefix_len` at `f32` was a mismatch though its unit is right. The contract says that the elements are floats, and callers that were witness-checked for that difference alone are proven. Not covered: the memories are four and chosen by hand, a record span's leaves are not varied apart, and a vector parameter's lanes are the grid's. | #1406 | chain of four on `0cd68a971`: every step passed |
| E, NV, G10 | Landed by the native-validation session in the morning of 2026-12-06, gated on the fix effort's chain of four: the leaves of a record on a witness | The edge inputs of a witness stand in each integer leaf of a record parameter, and a trap witness of a body without a loop also runs the inputs that name another memory. The edge inputs stood in scalar parameters alone, so a unit that differs from its Oak body on a field of a record parameter was not run on the inputs that show it. | #1412 | the same chain |
| E, NV, A22, G10 | Landed by the native-validation session in the morning of 2026-12-06, gated on the fix effort's chain of four: the name of an instance at a wide value, which #1407 left to the native lane (D95) | The native lane asks the checker for the spelling of a value argument (`typechecker.ValueArgumentAtom`), so that a function that names a type at a value from 2^63 to 2^64-1 is a unit of the lane. The lane printed the argument's signed field: `Tag[18446744073709551615]` was named `Tag_-1`, and the function that names it was left to the C backend. The census takes a bracketed number for a length only where it opens a type, and the six cases it left out for this are lowered. | #1418 | the same chain |
| E, NV, G10 | Landed by the native-validation session in the morning of 2026-12-06, gated on the fix effort's chain of four: a refinement's construction in a unit, and what #1403 left of a trap witness, the upper bits of a narrow argument | The unit verifier reads a construction of a refinement without parameters in a unit's Oak body (`unitGuard`): its argument at the base's width, and a trap where the predicate fails; a refinement with parameters gets no guard and stays as it was. It did not read the construction, so a hand-written unit over one was built as trusted whatever it computed; such a unit that differs from its Oak body is refused. A trap witness gives the register bits above a narrow argument (AArch64, a scalar under 32 bits that is not a Bool) a value, where its machine run was not concrete, and carries a named input whose only named part is those bits: a unit over a narrow argument that traps where its Oak body yields is a mismatch where it was witness-checked. A unit that takes a refinement-typed parameter is refused by the unit checker, as before. Not covered: a caller of a function that constructs a refinement stays not verified, and the grid and the edges do not vary the upper bits. | #1423 | the same chain; the tip's tree after it is the chain's last tree |
