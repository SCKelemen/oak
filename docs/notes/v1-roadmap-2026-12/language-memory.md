# Language and memory safety: what remains

Stream `language-memory`: the part of the road map's workstream A ("One
semantics, sound by default") that comes from four review reports,
`borrowing-ownership` (BO-1 to BO-21), `effects-discipline-memory` (W1 to
W22), `redteam-memory-safety` (MS-W1 to MS-W18) and
`concurrency-systems-surfaces` (CS-01 to CS-19). State at `specification` @
`98c4b0fb3`, read from the snapshot and run with the compiler built from it.

Evidence marks used below. **V**: a verifier's row
(`reverify-2026-11-30/verify-language.md`, `verify-redteam.md`, and the
evening run). **R**: my own run tonight with the tip compiler; logs are in
`S/roadmap/language-memory-work/out/`
and my own variants in
`S/roadmap/language-memory-work/mine/`. **C**: code, test
or specification text read in the snapshot. **L**: a row of the road map's
landed log (§8).

What I ran: the 94 files of the borrow probe set through `oak vet` and
through `oak build --emit-c`; the effects reviewer's `recheck.sh` (63
builds and runs); the red team's 129 probe programs on the default C build
and again with `--sanitize=elision` (its three `oak prove` files were not
run); 42 programs of the concurrency report; and about 50 single runs for
the medium and low findings and for my variants. `--native` or
`--verified` was used on fourteen small programs. **Nothing was run under
AddressSanitizer or UndefinedBehaviorSanitizer, nothing built for a Linux
target was executed, and no Go test was run.**

## 1. Finish line

What must hold at v1.0 for this stream, in the road map's words (§3), made
checkable.

**G11 Safe subset.** "No known way for safe code to reach undefined
behavior. Emitted C is clean under AddressSanitizer and
UndefinedBehaviorSanitizer over the corpus and the committed probe sets. A
removed check is a discharged obligation." Checkable as five conditions:

1. *Safe code is defined.* A program is safe code when it has no `unsafe`
   block and `oak vet --profile strict` records no assumption for it. That
   definition holds only when everything that rests on trust is recorded:
   extern bindings and their effect clauses, trusted assembler units, the
   `system` capability, machine operations that can redirect control or
   remap memory (Q24). Today the audit says "no recorded assumptions" for
   programs that contain each of these.
2. *No accepted safe program has a memory error.* Every probe of the four
   reports that is a memory error, an aliasing violation or a custody
   violation is a case of `regressions/` with a `sanitize` lane, and the
   ledger is empty. A generator over the borrow forms and over the fact
   shapes runs for a fixed budget with the sanitizers as oracle (BO-8,
   MS-W12).
3. *A removed check is a discharged obligation.* Each elided bounds check
   and each discharged refinement construction is an obligation the native
   decider decided, listed by `oak vet --obligations`; the extent analysis
   is a source of hints (A5, second step). Until then: the elision audit
   (`--sanitize=elision`) over the corpus, the probe sets and the library's
   end-to-end programs fires nowhere, on every commit.
4. *Custody means what `112-protocols.md` §5a says.* No accepted program
   consumes a resource twice or uses a typestate handle after its
   transition (Q6).
5. *The edges are stated.* Stack exhaustion is a trap on every tier-1
   target; the execution model (single-threaded; what a foreign thread or
   an interrupt handler may share) is in the specification; the memory
   model has a coherence rule and an irreflexive happens-before (A16).

**G10 One semantics**, the part this stream owns: `oak vet` and `oak build`
judge one program (the borrow checker and the discipline analyses give the
same diagnostics before and after source inlining); a body the native lane
refuses falls back to C instead of failing the build; the acquire mapping
is one mapping on every lane and in every chapter.

**G12 Fail-closed front end**, the part this stream owns: no program these
four surfaces accept fails in the C compiler (`c.own` with a call argument,
MMIO on a target that is not AArch64, a store through a conditional
temporary, `Atomic[byte]`), and an assembler unit beside a package that is
not the root is refused or used, never ignored.

**Effects and discipline** (rows A10, A11, no gate of their own): a
`forbids` clause cannot be bypassed; the vocabulary is closed and has its
implication order; the strict profile certifies no loop that does not
terminate and no unbounded recursion; the standard library is clean under
strict with a ratchet.

**After 1.0**, explicitly: liveness-based borrow ends, field-sensitive
record borrows, sibling-relative regions (BO-20); regions in function
types; declared loop variants (W21); parameterized effects (W22); threads,
tasks and a spawn primitive; atomic cells beyond the present carriers;
x86-64 lowering of `simd.*` (CS-18); callbacks from C, system libraries and
`errno` (CS-17); the borrow checker rewritten in Oak with a soundness
theorem (BO-19, the road map's §4 C: "the first front-end checker to be
rewritten in Oak, in 1.x"); a native check of the machine litmus tests
(CS-10, Q11).

## 2. Where it stands at `98c4b0fb3`

Every critical and high finding of the three reports the verifiers ran is
fixed but one: all 13 of the red team's (MS-1 to MS-13), 9 of the borrow
checker's 11, 12 of the effects report's 13. `borrowing-ownership` F7 (an
unmarked resource parameter consumed by the callee while the caller keeps
it) reproduces and waits on Q6; F9 (terminal states) and effects F6 (no
implication order between effect names) reproduce and wait on decisions.
(The verifiers' table still reads "reproduces" for `borrowing-ownership`
F15, no read-only view of a span, because its probes are written with
spellings that were not chosen; with the spelling that landed, `view(s)`,
it is fixed, and I count it so.)
The medium and low findings had never been re-run, nor had any finding of
the concurrency report. Running them tonight found one thing that changes
the gate's sentence: **`borrowing-ownership` F11, which the review rated
medium because the C backend could not compile the programs, is now a
use-after-scope read on the default build.** The backend has since learned
to lower a conditional with block arms in operand position, and the borrow
checker still does not look at a view produced there. `p31.oak` and
`p34.oak` pass `oak vet` with no diagnostic, build, and the emitted C keeps
a pointer to an array whose block has ended; my variant `mine/p31w.oak`
returns 1 at `--opt 0` and the default level and 0 at `--opt 2`, and its
control returns 1 at both. What is reachable is one read made directly on
the temporary; binding the view to a name or passing a slice of it is
refused. No assignment, ledger line or corpus case names it. Everything
else that the red team's 129 probe programs exercise holds on the default
lane at the tip, and the elision audit changes the result of none of them.
Of the 19 concurrency items one is done (the acquire mapping, #962) and
nine are done in part, mostly by another session's work on atomics, a
schedule explorer and the sanitizer workflow; the rest
reproduce as the report wrote them.

Counts. 89 items listed: the 80 work items of the four reports and 9 that
are not among them and that the stream's finish line needs: the second
step of row A5, two of the road map's questions that are work once
answered (Q24, Q25), three items of other notes (R11 and D9 of the requests
note, SH-18 of the self-hosting report), one in flight (D27), one found
tonight (A13) and one raised by the library session (LIB-PRE). §3 gives
each its source.

| | Listed | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `borrowing-ownership` (BO) | 21 | 5 | 4 | 9 | 3 | 0 | 0 |
| `effects-discipline-memory` (W) | 22 | 11 | 3 | 5 | 3 | 0 | 0 |
| `redteam-memory-safety` (MS-W) | 18 | 9 | 5 | 3 | 1 | 0 | 0 |
| `concurrency-systems-surfaces` (CS) | 19 | 1 | 9 | 7 | 2 | 0 | 0 |
| Not in the reports' lists | 9 | 0 | 0 | 5 | 4 | 0 | 0 |
| **Total** | **89** | **26** | **21** | **29** | **13** | **0** | **0** |

No whole item is undetermined; §8 lists the parts of items that are.
"Decision" counts an item only where nothing can be built before the
owner answers; eleven more items are partly done or open and name a
decision in their "Depends on" column (§3, §5).

The gates.

- **G11.** Does not hold. Known ways for safe code to go wrong at the tip:
  the F11 read above (memory, default lane); F7 (custody, Q6); system
  register writes, `eret` and TLB invalidation outside `unsafe` (Q24);
  extern bindings and trusted assembler units that the strict audit does
  not record. The sanitizer half was not run tonight; the evening verifier
  ran 105 memory-safety programs under both recipes at `69d33c94` with no
  report. The third sentence does not hold: a removed check is the result
  of the extent analysis, which is 2,913 lines of pattern matching; what
  exists beside it is the elision audit, run nightly over the library's
  end-to-end programs and not over the corpus.
- **G10**, this stream's part. `vet` and `build` give the same borrow
  diagnostics on 93 of 94 probe files and the same strict verdict on the
  two loop probes, but they still check two trees. One of three native
  refusals of valid programs is left (`b18`), and one of the concurrency
  report's (`s5`).
- **G12**, this stream's part. Four accepted programs fail in the C
  compiler (rows A13, A19, W17, CS-14 below), and the ignored assembler
  unit (CS-06) is as it was.

## 3. Remaining work

One row per item that is not done, in the order of the road map's section
4, then the items no row of section 4 cites, in the reports' order. The
row to read first is A7 (BO-9). Probe
names are the reviewers' (`probes/<report>/`); `mine/` is my scratch.
"Decision" in the State column means the work waits on the owner (§5).

### Rows of section 4 A

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A1 (MS-W1) | Emit every operand once | `redteam-memory-safety` MS-1, MS-2 | PARTLY. The probes hold on four lanes (V) and on the default C build at the tip (R: `f01` 78, `f02` 77, `f03` 14, `f08`, `f09` trap, `y01` to `y03` 20, 21, 21) | The guard the criterion names: a codegen unit test that fails when one syntax node is emitted twice in a statement (C: none found). The reviewer did not read the FFI and atomic emitters (`emitLibraryCall`, `emitForeignBorrow`, `emitArgvArgument`, `emitAtomicInvocation`) | S | none | The test exists and fails on a seeded double emission | no |
| A3 (BO-17) | Check borrows once, in every mode | `borrowing-ownership` F12 | PARTLY. Over 94 probe files `vet` and `build --emit-c` give the same status, error count and first code on 93; no `inline:` position in any log (R). `r15b` is `OAK-B0112` from `vet` and `OAK-B0111` from `build`. The pipeline still checks the source and then the inlined tree and reports the difference (C: `compiler/compilation.go` 788 to 947). `p18b` is a warning from `vet` and an error from `build` (`OAK-T0501`) | One tree for the borrow checker and the discipline analysis, or a test that holds the two reports equal over the probe set | M | none | `vet` and `build` report the same borrow diagnostics on the probe corpus | no |
| A5 | A removed check is a discharged obligation; the extent analysis becomes a source of hints | road map A5, second step; TP-02, FE-7, SH-07 (other streams' items) | OPEN. The first step ("restrict C-lane elision to static extents …") was not taken: the seven holes were closed one at a time (#835, #838, #846, #884, `7f605829`) and `typechecker/extents.go` is 2,913 lines. No hole is known: 22 corpus cases pass (L) and plain and `--sanitize=elision` builds agree on 129 red-team probes (R) | State `index < extent` at machine types for each elided access and have the native decider decide it at build time; undecided keeps the check. Decide whether the first step is still wanted (§5, D8) | L | B4, C1, G18; shared with the prover stream | TP-02's: the reviewers' probes trap with `extents.go` unchanged; `oak vet --obligations --json` lists each elided check | no |
| A5 (MS-W17) | Move the fact catalogue out of the normative chapter | `redteam-memory-safety` freeze risk 1 | DECISION (§5, D8). `50-borrowing.md` lines 1377 to 1690 are still the catalogue, "implemented subset"; `STABILITY.md` has no row for it (C) | The chapter states the trap guarantee; the rules move to a note with their laws; a `STABILITY.md` row says which checks are elided is not part of the contract | S | D8 | as the item | no |
| A7 (BO-9) | Fail closed on borrow-carrying operands | `borrowing-ownership` F11 | **PARTLY, and now a memory error.** `p33` (a match scrutinee) is refused, `OAK-B0109`. `p31` (an index) and `p34` (a field of a temporary record) pass `oak vet` with no diagnostic, build and run; the emitted C assigns `oak__seq_0 = (oak_view_u8){ a.v, 4 }` inside the arm's block and indexes it after the block ends. `--native` leaves `main` to C, so it is the same binary. `mine/p31w.oak` exits 1 at `--opt 0` and by default, 0 at `--opt 2`; its control exits 1 at both. `p32` (a store target) passes `vet` and stops the C compiler. The reach is one read made directly on the temporary: the same value bound to a name or sliced into an argument is refused (`mine/p34b.oak`, `mine/p31c.oak`: `OAK-B0109`) (R) | The borrow checker refuses, or tracks, a view, a span, or a record or sum that carries one, when a conditional with a block arm produces it and an index, a field access or a store target consumes it. The default case of `checkExpression` should fail closed for any expression whose type carries a borrow. Four corpus cases with `sanitize` lanes | S | none | `p31` to `p34` rejected by the borrow checker, not by the C compiler; the sound variant (`mine/p31w_ok.oak`) accepted and equal at every `--opt` | no; not assigned anywhere |
| A8 (BO-5) | The default mode of an unmarked resource parameter | `borrowing-ownership` F7 (critical) | DECISION, Q6. `r15`, `r32`, `r29` pass `vet`, build and exit 2: closed twice, closed through a `borrowed` parameter, published twice (V; R). `TestCalleeAuthorityLeavesUnmarkedParametersAlone` still pins the callee half. The retention half (F8) is done (§7) | After Q6: the mode in `typechecker/resource_flow.go`, the test replaced, three corpus cases, `50-borrowing.md` §9 (two sentences that defer the rule) and `112-protocols.md` §5a | M | Q6 | `r15`, `r29`, `r32` rejected | no |
| A8 (BO-6) | A `terminal` spelling and a stated drop rule | `borrowing-ownership` F9 | DECISION (§5, D2). No spelling in the parser; `112-protocols.md` line 911 says "source spelling pending"; `r26` (opened, never closed) builds and exits 0 (V; R) | The protocol line, `OAK-B0120` reachable from source, the rule in `50-borrowing.md` | M | D2; BO-5 for the same analysis | A line `terminal Closed` makes `r26` fail with `OAK-B0120` | no |
| A10 (W5) | A closed effect vocabulary with implications; the library relabelled | `effects-discipline-memory` F5, F6 | PARTLY. A name nothing declares is `OAK-E0106` in a `forbids` clause and in a row (#914, #1039; L; R for the clause: `p46`, `p46b`). `p59`, `p60`, `p61` still build: `host_write`, `getentropy` and `mmap` pass `forbids { Os.Syscall }` (V; R). `60-effects-allocation.md` §2c: the implication order "is not specified yet", and a misspelling inside an `effects` clause declares a new class | The implication order (`Host.Write`, `Host.Read`, `Host.Entropy` imply `Os.Syscall`; which imply `Thread.Block`); a vocabulary apart from the clauses; every `c.extern` of `stdlib/` held to a table | M | D4 | `p59`, `p60`, `p61` give `OAK-E0101` | no |
| A10 (W6) | One meaning of `Memory.Allocate` | `effects-discipline-memory` F21 | DECISION (§5, D4). `60` §6 still gives an arena operation an allocation effect; `75` §9 and the pages test say the opposite (C) | Three chapters state one rule | S | D4 | as the item | no |
| A10 (CS-07) | Record machine trust like foreign trust | `concurrency-systems-surfaces` F5, F6 | PARTLY. An MMIO register made from an address needs `unsafe` and is recorded (#1067), and `forbids { Machine.SysRegWrite }` rejects `arm64.write_hcr_el2` (R: `mine/h3b.oak`). `oak vet --profile strict` says "no recorded assumptions" for `asmp/p6` (a trusted unit with `system` and `svc`) and the strict build links it; `priv/h1.oak` (a system-register write) builds for darwin/arm64 (R) | A coded assumption for a trusted unit and for `system`; strict rejects without `admit`; privileged functions refused for a hosted target | M | Q24 | `oak vet asmp/p6` lists the assumption; `priv/h1.oak` refused for a hosted target | no |
| A10 (Q24) | Machine operations that need `unsafe` | road map Q24; effects F8, FR5 | DECISION, Q24. System register writes, `eret` and TLB invalidation need none (R: `priv/h1.oak`) | After Q24: the rule, 19 uses in `examples/hypervisor/` and 54 in tests wrapped | M | Q24 | A write to a translation or vector-base register outside `unsafe` is refused | no |
| A10 (R11) | What a foreign function may touch | requests note R11; road map A10 | DECISION (§5, D5). A caller of a function declared with `c.extern` is charged with every global, so a package-level `[1]sync.Mutex` cannot be lent to a blocking primitive (C: requests note; not re-run) | The rule stated, then `borrowchecker/global_effects.go` reads it | S | D5 | The R11 program builds | no |
| A11 (Q25) | Tail cycles the backend does not lower | road map Q25; effects F13 | DECISION, Q25. Self recursion and same-shape cycles are loops (V; R: `r06` exits 0 at `--opt 0`). A cycle whose functions differ in parameters is recorded and printed by a build (R: `r07` prints `OAK-D0102`) and still overflows the stack at `--opt 0` (R: `r07` exits 139) | Lower them, or make the record an error | M | Q25 | no accepted program overflows the stack by tail calls at any `--opt` | no |
| A13 (found here) | A store through a conditional temporary reaches the C compiler | R: `p32` | OPEN. `oak vet` passes; the C compiler stops on `OAK_UNSUPPORTED_STORE_TARGET` | Closed by A7 (BO-9) if that refuses the form | S | A7 | `p32` is an Oak diagnostic | no |
| A14 (CS-06) | An assembler unit beside a package that is not the root | `concurrency-systems-surfaces` F7 | OPEN. `asmmod` builds with no `asm:` line and exits 42: the wrong unit in `kern/` is ignored (R) | A coded diagnostic that names the file, or the unit is used and refuted | S | none | as the item | no |
| A15 (MS-W14) | `--native` falls back per body | `redteam-memory-safety` MS-14 | PARTLY. `f04` and `y01` build with `--native` and match the C lane, 17 and 20 (R). `b18` is `error[OAK-C0000]: … the checker refuses the lowering of main: main:9: ldrb indexed by w10 without a dominating constant index guard` (R) | A refused lowering leaves the body to C, with a note; `--verified` stays strict | M | none | `b18` builds with `--native` and traps as on the C lane | another session works in `asm/verify.go`; not this item by name |
| A15 (CS-16) | Native fallback for the refused vector store | `concurrency-systems-surfaces` F9 | OPEN. `edge/s5.oak --native`: `str: indexed access must move by whole elements` (R) | as MS-W14 | S | MS-W14 | `s5` builds with `--native` and exits 18 | no |
| A15 (MS-W15) | Native build time against the size of a local array | `redteam-memory-safety` MS-15 | OPEN. `i07` with `big: [N]u8`: 0.4 s at 65,536, 4.0 s at 262,144, 99.5 s at 1,048,576 (68 s of CPU, 111 MB); the C build of the last takes 0.2 s (R, load average near 90) | Cost linear in the frame, or the frame declined before the cost | S | none | the 64 MiB local builds with `--native` within twice the C time (not run) | no |
| A15 (CS-09) | Native atomics for cells a program owns | `concurrency-systems-surfaces` F3 | PARTLY. A span of package-scope cells is lent without `OAK-B0102` and the default build exits 42 (#859; R: `nat2`). `--verified` refuses both forms: "a local without an initializer" for local cells, "`[4]Atomic[u32]` is not an array type of scalars or records" for package-scope ones (R) | The native lane lowers a function that declares or names cells | M | none | `oak build --verified nat/main.oak` succeeds and exits 42 | another session's `asm/verify.go` work orders atomics (#1181, after the tip) |
| A16 (CS-01) | Complete the language memory model | `concurrency-systems-surfaces` F1 | PARTLY. `modelcheck` (#980, #1007) generates executions with per-thread views that enforce coherence, and its litmus tests pin store buffering, message passing, coherence, IRIW and that load buffering is never generated (C). `semir.MemoryExecution.Validate` has no coherence rule and no irreflexivity check (C: none among the rejections it lists), chapters 66 to 68 state neither, `Oak.HappensBefore` has neither | The two rules in the chapters, in `Validate` and in the model the native checker replaces Lean with; the two named tests. Two readings the explorer had to choose (seq-cst fences, release fences through a release sequence) settled in chapters 67 and 68 | M | none | `Validate` rejects rows 1 to 4 of `gomm/main.go` (not run: it needs a Go build) | no |
| A18 (MS-W11) | Sanitizer differential gate | `redteam-memory-safety`, all | PARTLY. `regressions/` holds 185 cases, each with the lanes its header states (`frontend`, `build`, `sanitize`, `native`, `prove`), and an empty ledger (C); `ci.yml` runs it in one shard on every push and `sanitizers.yml` runs the lane on both arm64 hosts, on a path filter and nightly; a nightly job builds the library's end-to-end programs under ASan, UBSan and the elision audit, "216 passes" on darwin/arm64 at `4759677c` (C). 22 of the red team's 132 probes, 7 of the borrow checker's 91, 5 of the effects report's about 165 and none of the concurrency report's are cases | The other probes committed, or a reason for each left out; the corpus lane also under `--sanitize=elision`; one green run on a tier-1 host recorded (R1) | M | R1 | a sanitizer report or an audit check that fires fails a required job | no |
| A18 (MS-W12) | Checked-elision build mode | `redteam-memory-safety`, all | PARTLY. `--sanitize=elision` keeps every check the compiler elided (#948; R: builds and runs). A check that fails there is the ordinary trap | A message of its own ("an elided check failed at file:line"); the native backend's own rewrites; a generator over the fact shapes run for a fixed budget | M | none | as the item, with the flag's present spelling | no |
| A18 (BO-7) | Regression cases for what #831 fixed, and for what still fails | `borrowing-ownership` F4, F10 | PARTLY. All nine shapes are refused at the tip (R: `p02`, `p08`, `p10`, `p20` `OAK-B0109`; `p17` `OAK-B0000`; `p03b`, `p06` `OAK-B0105`; `p12`, `p42b` `OAK-B0103`). Three are corpus cases (`f04`, two `f10`) | Six more cases; cases with ledger lines for F7 and F11, which reproduce and have none; cases for F1 and F2, which are fixed and have none | S | none | each probe a case that states its code | no |
| A18 (BO-8) | A sanitizer-backed differential harness for the borrow checker | `borrowing-ownership`, four classes found by hand | OPEN. The fuzz targets are for the scanner, the parser and the checker and have no memory oracle (C) | A generator over the borrow forms of §1 to §8c; every accepted program built under ASan and UBSan and run; the 91 probes as seeds | M | MS-W11 for the recipe | runs in CI for a fixed budget | no |
| A18 (BO-10) | Make the borrow checker's unit harness honest | `borrowing-ownership` F13 | OPEN. `setupBorrowCheckerForTest` still discards type errors and runs no lowering; `TestExplicitRegionViewFromSpan` is unchanged; the two fixture files are parsed and nothing reads their expectations ("the cases wait to be ported"); `borrowchecker.ResourceFlow` has no caller (C) | as the item | S | none | the helper fails on a type error | no |
| A18 (SH-18) | A dynamic exclusivity monitor | road map §7 ("the cover until they are Oak source"); `selfhost-strategy` SH-18 | OPEN. Nothing in the tree (C). Listed here because the road map names it as the cover for the borrow checker staying in Go | A monitored run of the corpus and of generated programs reports an accepted program that violates exclusivity | M to L | BO-8 shares the generator | SH-18's | no |
| A19 (D9) | `Atomic[byte]` and `Atomic[rune]` reach C as `void` | requests note D9 | OPEN. `cell: Atomic[byte]` passes the checker; the C compiler stops on `static void cell` (R: `mine/d9.oak`). The refined carrier is refused (#876) | Resolve the alias to its carrier, or refuse it | S | Q4 for the names | builds and runs, or an Oak diagnostic | no |

### Rows of other workstreams that cite this stream's items

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1, L8 (CS-03) | State the 1.0 execution model and reserve the words | `concurrency-systems-surfaces` R3, R4, F11 | DECISION (§5, D6). `spawn`, `async`, `await`, `yield` are ordinary names (R: `edge/r1.oak` builds, exits 8). No chapter says the execution model is single-threaded or what a foreign thread may share (C: no match in 55, 65, 66) | A section in `66`; the four words refused as names; `65` §1 says a view of cells is reserved | S | D6 | as the item | no |
| L8 (CS-04) | Namespace or reserve the atomic names | `concurrency-systems-surfaces` R1 | PARTLY. `import("atomic")` names every builtin (`atomic.load_acquire`, #922; R: `mine/atq.oak` exits 42) and adds `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`. The flat names remain (on 60 lines of `rings.oak` and 75 of `sync.oak`) and a program may declare `atomic_fetch_or_relaxed` itself, which then is what the name means there (R: `edge/r2.oak` exits 7) | Remove the flat names from the corpus or reserve them | S | Q23 | as the item | no |
| L10 (BO-11) | `STABILITY.md` and specification corrections | `borrowing-ownership` freeze risk 1, F17 | OPEN. `STABILITY.md` line 30 still marks `50-borrowing.md` §1 to §7 frozen, with no clause for a soundness fix; line 31 says "first increment landed 2026-09-10"; `50-borrowing.md` line 436 still counts a record carrying a region as an elision candidate, line 750 still calls indirect region-polymorphic callables "outside that coverage" though they are refused since `7f605829`, line 1335 still says no callee returns a view; `borrow_checker.md` is in the root (C) | as the item | S | D9 for the soundness clause | as the item | no |
| S3 (CS-05) | Marks and gates for the surfaces of the concurrency report | `concurrency-systems-surfaces` §4 | PARTLY. `STABILITY.md` has a row for the qualified `atomic` package (stabilizing). None for `Atomic[T]` and the builtins, the memory model, volatile access and MMIO, or `rings`; kernels and `tensor` are one row marked stabilizing where the review recommends experimental; no mechanism refuses `import("rings")` without an opt-in (C) | The rows; the experimental mechanism is S3 and L3 | S | Q7; S3 | as the item | no |

### Items that no row of section 4 cites

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| BO-13 | Borrow results from inside a loop | `p07` | OPEN. `OAK-B0101` at a `return` (R) | as the item | M | none | `p07` compiles and runs | no |
| BO-14 | Elision for `string` | `p22` | OPEN. `ident: (s: string): string = s` is `OAK-B0109`, with help text that calls region signatures "a planned extension" (R) | as the item | S | BO-1 (done) | as the item | no |
| BO-15 | Borrow diagnostics | `borrowing-ownership` F16 | PARTLY. No `inline:` position and no pointer value in 188 logs; an argument is "(argument 2)" (R). Left: `resource "o.$Some"` (`r19`); 18 `addError` calls report `OAK-B0000` with no position, as at the review, and seven more sites give that code with a position (C); the help of `OAK-B0102` and `OAK-B0103` does not say a borrow lasts to the end of its block; no golden test | as the item | M | none | no `$` name in any borrow diagnostic; every site has a code and a position | no |
| BO-16 | Function literals that capture nothing | `e22` | OPEN. `OAK-B0109` (R) | as the item | S | none | `e22` accepted | no |
| BO-18 | Relax the false positives of #831 | `borrowing-ownership` F14 | OPEN. `p40`, `p46` are `OAK-B0109` (R). `p47` (a conditional between two tracked views as an argument) is accepted now | Track instead of refuse | M | BO-1, BO-3 (both done) | `p40`, `p46` accepted with the binding tracked | the neighbour below |
| D27 | The owner of a sliced view written in a call's argument | found by the library session, 2026-11-30 | OPEN, assigned. `find(view(&rs[0].data)[u32(0):u32(4)], u8(3))` is `OAK-B0109` where the view bound to a local first is accepted (R: `reduction.oak`, `bound-first.oak`) | The inline form is accepted wherever the bound form is; the escaping twins stay refused | S | none | the fifteen probes of `probes/batch7/view-of-indexed-field/` | **yes**: `sam/view-slice-owner` |
| BO-19 | A core loan form and a stated soundness theorem | verification direction | OPEN. State is still keyed by identifier strings, in 5,807 lines of Go outside the tests | The checker runs on a core form with places, scopes and loans; "accepted implies not stuck" stated with a proof plan. The road map puts the rewrite in 1.x and a certificate for borrow admission in C4 | XL | C3, C4 | as the item | no |
| BO-20 | Liveness-based borrow end and the other relaxations | `borrowing-ownership` §5 | OPEN. `e01`, `e03` to `e06`, `p29`, `e20`, `p24`, `p44` are refused as at the review (R). Compatible after 1.0 | as the item | L | BO-19 | the nine probes accepted | no |
| BO-21 | Reserve the borrow builtins' names | `borrowing-ownership` F18 | DECISION, Q23. Since #1064 a function a package declares as `subslice` is what the name means there, and `p57`, `p58` are judged as calls of it (R: `OAK-B0113`) | After Q23: a diagnostic at the declaration | S | Q23 | as the item | no |
| W12 | Print discipline warnings on default builds | `effects-discipline-memory` F14 | PARTLY. A build prints an unlowered tail cycle (`OAK-D0102`, #1074; R: `r07`). `oak build disc/l00_fresh.oak` prints only "Built" for a loop without a bound (R) | The `OAK-D0103` line; with Q30 for how the library's are counted | S | Q30 | as the item | no |
| W13 | Standard library clean under strict, with a ratchet | `effects-discipline-memory` F15 | OPEN. `oak vet` on a program that says `import(std)` prints 238 `OAK-D0103` warnings, 199 at the review; with `sort_span`, 257 against 218 (R). No test counts them (C) | A test that counts by package and fails on an increase; the recognizer's three extensions with the no-wrap condition; rewrites or declared variants for the rest | L | W21 for the loops no shape fits | zero for the v1 cut | no |
| W14 | Located traps on both lanes | `effects-discipline-memory` F16 to F18 | PARTLY. An assertion in an inlined helper names its file in a package (`main.oak:4`, R). In a single file it is still `oak: assertion failed at inline:check:1:2` (R: `trap3/t01`). `--native` prints nothing for an assertion (R: `trap3/t01`, `trap/t01`); a bounds trap and a division trap print nothing on the C lane (R: `trap3/t03`, `t06`); the shift trap and the native lane for these were not re-run | as the item | M | D10 for what is promised | `trap3/t01` prints `file:line` under `--native`; no message contains `inline:` | no |
| W16 | Record extern bindings and effect assertions as assumptions | `effects-discipline-memory` F19 | DECISION (§5, D3). `unsafe/u02` (two frees through `effects { }` externs) builds under `--profile strict`, and `oak vet --profile strict` says "no recorded assumptions" (R) | After D3: one recorded assumption for each binding; strict needs `admit` | S | D3 | `oak vet` on `u02` lists both externs | no |
| W17 | `c.own` and `c.borrow` with a call as the pointer | `effects-discipline-memory` F20; `concurrency-systems-surfaces` F13 | OPEN. `unsafe/u05b` passes the checker and the C compiler stops on "use of undeclared identifier" (R). The `c.borrow` twin was not re-run | Hoist the argument, or refuse it | S | none | `u05b` builds and exits 0 | no |
| W19 | State and enforce the global mutability rule | `effects-discipline-memory` F23 | DECISION (§5, D7). `83-modules.md` says nothing of assignment across packages (C) | The rule and a test of the diagnostic | S | D7 | as the item | no |
| W20 | Loop and recursion obligations on the `oak prove` ladder | `effects-discipline-memory` §8 | OPEN (C: nothing in `prove/` states one) | Each strict loop yields a bit-level condition the decider decides; `admit` names an obligation | L | SH-07, G18 | `l03` refuted with a counterexample | the prover session's loop-exit work is for theorems, not for this |
| W21 | Declared loop variants and recursion depth bounds | `effects-discipline-memory` §6 | OPEN. No `decreases` in the parser (C) | as the item; after 1.0 unless W13 needs it | L | W20 | as the item | no |
| W22 | Parameterized effects | `STABILITY.md` (direction) | OPEN. A parameter list after an effect name is a syntax error by design (C: `60` §2c). After 1.0; its overlap rule is D4 | as the item | L | W5, W6 | as the item | no |
| MS-W13 | An independent check on the C lane | `redteam-memory-safety` §5 | OPEN (C: nothing gates the C emitter's elision on the native seam checker) | The interim for A5: the C emitter elides only what the native seam checker's rule accepts | M | none | the seven unsound-fact probes trap with their fixes reverted | no |
| MS-W16 | Stack probes | `redteam-memory-safety` MS-16 | PARTLY. Every driver for a Linux target is passed `-fstack-clash-protection`, and a GNU linux/arm64 compiler the 4 KiB guard (#1150, `31ac91228`; C: `90-backend.md` §2c, `toolchain/stackprobe.go`). The native lanes lower no frame over 4,080 bytes (2,032 on RV64). Nothing was run for Linux: the evidence is the assembly. A Darwin target built by `zig cc` or a cross clang has no probe and no flag adds one; freestanding targets have none; what exhausting the stack means is "not settled" (§2c) | A Linux run of the two-array frame (needs an emulator or a runner); the Darwin cross case; D11 | S | D11; R1 for the run | a frame with two 256 MiB arrays faults at the guard on linux/arm64 | landed tonight (#1150) |
| MS-W18 | State and prove the extent analysis natively | `redteam-memory-safety` §5 | OPEN | Superseded in part by A5 if every elision is an obligation: then the analysis needs no proof of its own | L | A5; BO-19 | as the item | no |
| CS-08 | An assembler unit's effects derived from its instructions | `concurrency-systems-surfaces` F6 | OPEN. `asmp/p8`: a unit declared `effects { }` runs `svc` under a caller's `forbids { Os.Syscall }`; it builds and exits 9 (R) | as the item | S | CS-07 | `asmp/p8` fails | no |
| CS-10 | A native litmus checker | `concurrency-systems-surfaces` §2b | PARTLY. The language half exists: `oak test` runs `concurrent { thread { … } }` tests through `modelcheck` under bounds on preemptions and stale reads (#980, #1007; C: `110-testing.md`). Not done: events from instructions, the eleven machine cases with herd's verdicts, certificates for `Never`, thread bodies taken from the compiler's lowering, herd as a nightly oracle | as the item; the machine half waits on the instruction model (E3) and is 1.x by Q11 | L | CS-01; E3 | as the item | no |
| CS-11 | Litmus coverage for what the library uses | `concurrency-systems-surfaces` §2b | PARTLY. Language-level tests cover a release sequence through a read-modify-write and the standard SPSC and MPSC rings (C: `modelcheck/litmus_test.go`, `rings_test.go`). The explorer does not generate a failed compare-exchange that read an older store, nor modification orders that disagree with execution order (C: the sanitizers note). `spec/litmus/aarch64` has the same thirteen programs, none with a read-modify-write | The machine cases; the two missing kinds of outcome | S | CS-01 | as the item | no |
| CS-12 | Threaded ring test on the native lane, on arm64 hosts | `concurrency-systems-surfaces` F11 | PARTLY. `sanitizers.yml` runs `TestE2ERingsThreaded` and `TestE2ERingsThreadSanitizer` on linux/arm64 and darwin/arm64 runners (#948; C). They build with the C lane: a sanitized build refuses natively lowered bodies, and `compiler/e2e_rings_test.go` names no `--native`. Both tests are load-sensitive on this machine (ledger, 2026-11-30 20:05) | The same test with `--native`, without the sanitizer | S | none | as the item | no |
| CS-13 | A baseline architecture for freestanding/arm64; CI over `examples/` | `concurrency-systems-surfaces` F4 | PARTLY. The snapshot's `examples/hypervisor` builds for `freestanding/arm64` with zig 0.16.0 and no `--cpu` (R). No job or test builds every directory under `examples/` (C) | The sweep | S | CS-15 | as the item | no |
| CS-14 | Target-neutral typed MMIO | `concurrency-systems-surfaces` F8, R6 | DECISION (§5, D12). The same program builds for `freestanding/arm64` and for `freestanding/riscv64` stops the C compiler on `#error "arm64 MMIO register construction requires an AArch64 target"` (R: `mine/h4u.oak`) | Before the design: turn the `#error` into an Oak diagnostic at the call (S, no decision needed). Then the typed handle | M | D12 | the `h4` program builds for `freestanding/riscv64` | no |
| CS-15 | Fix or delete the stale examples | `concurrency-systems-surfaces` F14 | OPEN. `examples/intrusive_scheduler.oak` and `examples/record_composition.oak` do not parse; `examples/main_scheduler.oak` is `OAK-M0102`; `atomic_counter.oak` and the four hypervisor files use `fn name(…)` (R) | as the item | S | none | `oak vet` passes on every file under `examples/` | no |
| CS-17 | FFI additions: callbacks, system libraries, `errno` | `concurrency-systems-surfaces` F10, F13 | OPEN. `ffi3/cb1` and `cb2` are refused as at the review (R). After 1.0 | as the item | M | Q26 for variadics | as the item | no |
| CS-18 | x86-64 lowering of `simd.*` | #111 | OPEN. `simd1` built for `linux/amd64` holds no `pcmpeqb` or `pmovmskb` (R). After 1.0, or with Q12 | as the item | M | Q12 | as the item | no |
| CS-19 | Small repairs | `concurrency-systems-surfaces` F15 | OPEN. `rings.yml` still triggers on `borrow/**`, which does not exist; `97` §1 does not list the five registers `semir/sysreg.go` implements; the kernel descriptor line has no version (C) | as the item | S | none | as the item | no |
| LIB-PRE | Library preconditions that hang or corrupt in normal mode | library session's input, §3 item 8 and §4 | DECISION (§5, D13). `stdlib/intrusive.oak` says of its normal mode: "violating one cannot touch memory outside the hook array, but the container's shape is then undefined" (C). Not undefined behavior, so G11 as worded does not cover it | After D13: nothing, or checked preconditions, or the functions behind a marker | S to M | D13; S2 | each named case traps or returns an `Error` | no |

## 4. Order

Steps are numbered in the order they should start. Within a step the items
are independent of one another and can run in parallel, one agent or person
each; the borrow checker (`borrowchecker/`), the effect checker
(`compiler/effects*.go`), the discipline analyses (`discipline/`) and the
native lane (`nativegen/`, `asm/`) are four separate places to work.

**Step 1. Close the hole found tonight (v0.2; days; no decision).**
A7 (BO-9), with A13 (`p32`) and corpus cases for it. In the same change or
beside it: corpus cases with ledger lines for F7, and cases for F1, F2 and
the six shapes of #831 that have none (BO-7). This is first because it is
the only known memory error in safe code on the default build, and because
it shows the pattern to guard against: a backend that learns to lower a
form turns a gap the front end left open into a memory error.

**Step 2. The decisions (owner; §5).** Q6 with D2 first: it is what the one
critical finding waits on. Then Q24 with D3, which define safe code; D8;
D4; D6; D11; Q23; Q25; D5; D7; D10; D12; D13; D14 to D16. Nothing in step 3
waits on them.

**Step 3. Small items that need no decision (v0.2; in parallel with
step 2).** Each is S unless marked.
- Borrow checker: BO-10 (the harness); BO-11 without its soundness clause;
  D27 (in flight).
- C lane and front end: W17 (`c.own` with a call); A19 (D9,
  `Atomic[byte]`); the `#error` of CS-14 turned into an Oak diagnostic;
  A14 (CS-06); A1 (the emit-once guard).
- Native lane: A15 (MS-W14, M) with CS-16 behind it; MS-W15.
- Discipline: W12.
- Housekeeping: CS-15 (stale examples), then CS-13 (the sweep); CS-19.

**Step 4. After the decisions (v0.2).**
- Q6 → BO-5 (M); D2 → BO-6 (M), in the same analysis.
- Q24 → the machine operations (M); CS-07 (M), then CS-08 (S); D3 → W16
  (S). When these four land, `oak vet --profile strict` records every kind
  of trust and "safe code" is checkable (G11, condition 1).
- D4 → W5 (M), W6 (S).
- D8 → MS-W17 (S). D6 → CS-03 (S). Q23 → BO-21, CS-04 (S each). Q25 → the
  tail cycles (M). D5 → R11 (S). D7 → W19 (S). D11 → what is left of
  MS-W16.

**Step 5. The standing gates (v0.2; needs R1, a green required run).**
A18: MS-W11 (the remaining probes committed, the corpus also under the
elision audit, M); MS-W12 (the audit's own message and a generator, M);
BO-8 (a generator over the borrow forms, M; it shares the recipe with
MS-W11 and the generator with SH-18). Beside them: A3 (BO-17, one tree for
`vet` and `build`, M); A16 (CS-01, M); W14 (M); MS-W13 (M), the interim for
A5.

**Step 6. With the prover (v0.3 and v0.4).** A5, second step (L): needs one
lowering to terms (B4), the finite closure (C1) and the speed gate (G18),
because it puts the decider on the build path. W20 (L), the same for strict
loops. SH-18 (M to L). A15 (CS-09, M): the verified profile takes a program
that owns atomic cells. CS-11, CS-12 (S each).

**Step 7. Before the library cut (v0.5).** W13 (L): the library clean under
strict, with the ratchet first so the count stops growing (238 now, 199 at
the review). The borrow checker's ergonomics, because library signatures
are chosen around them: BO-13 (M), BO-14 (S), BO-16 (S), BO-18 (M), BO-15
(M). S3 (CS-05), L10 (what is left of BO-11). D13 → LIB-PRE.

**After 1.0.** BO-19 (XL), BO-20 (L), MS-W18 (L), W21 (L), W22 (L), the
machine half of CS-10 (L), CS-14's typed handle (M), CS-17 (M), CS-18 (M).

**Critical path to G11.**
1. A7 (BO-9): S, now.
2. Q6 → BO-5: a decision, then M.
3. Q24 and D3 → the machine operations, CS-07, W16: a decision, then two M
   and an S.
4. A18 (MS-W11, MS-W12, BO-8) on a required, green run: three M, behind R1.
5. A5, second step: L, behind B4, C1 and G18.

The fifth is the long one, and it does not fit the release the road map
gives G11: v0.2 lists G11, and "a removed check is a discharged obligation"
needs the decider on the build path, which the road map's own risk section
puts after G18 (v0.3). Either G11's third sentence is met at v0.2 by the
interim (the elision audit over the corpus on every commit, with MS-W13),
and by obligations from v0.3, or G11 moves to v0.3 (§5, D8).

**Totals by size**, 63 rows not done. Before 1.0: 31 S, 19 M, 3 L (A5,
W13, W20), and two not yet sized to one letter (SH-18, M to L; LIB-PRE, S
to M). After 1.0: 2 M, 5 L, 1 XL. Of the 31 S, 14 wait on a decision or on
another item; 17 can start now.

## 5. Decisions needed

The road map's numbers where they exist; D1 to D16 are this file's, for
questions the reports ask and the road map does not number. The four
reports ask 33 questions; the last paragraph of this section says where
each one is. Each: the
question, the options, what it blocks, a recommendation.

**Q6 (D1). The default mode of an unmarked resource parameter.** Today the
callee has full authority and the caller keeps the resource live
(`typechecker/resource_flow.go` 284 to 296; at a call an unspecified
position is passed over by the checks that a consuming or exclusive
position gets, line 2222). Facts that bear on the cost: no `.oak` file in
the tree declares a `resource` protocol, and the standard library declares
no protocol at all; the eight example files that declare a protocol and
the two of `spec/oak` pass no handle to a function of their own (a search
of their declarations finds no function with a handle-typed parameter);
`resource` appears in 12 Go test files; a `Buffer` cannot be a parameter
(`OAK-T0000`), so the question does not reach FFI custody. An aggregate
parameter that holds resources already fails closed without a mode; only
the direct parameter is permissive.

| Answer | What changes | Cost | What it leaves |
| --- | --- | --- | --- |
| (a) `borrowed` | The callee may read and forward to shared positions, not consume or retain. `r15`, `r29`, `r32` would be rejected by the rule a `borrowed` parameter has today (`OAK-B0114`, as `r31` is) | A few lines where the entry mode is set; one pinned test replaced; three corpus cases; two sentences of `50-borrowing.md` §9. No Oak source in the tree changes. M with the tests | A helper that consumes must be on a `via` line. Verbose for wrappers of `close` |
| (b) `consumed` | The caller's handle is dead after the call | The caller's handling of an unspecified position; every helper that only inspects must be marked `borrowed`, the common case; the callee then owes a terminal state, so it needs D2 first. M, more migration | Moves by default, as in languages with affine values; closest to §5a rule 3 |
| (c) A mode is required | An unmarked resource parameter is an error | The smallest rule; every function that takes a resource is on a `via` line; either default can be introduced in 1.x without breaking a program | Most annotation |
| (d) Keep it, and say so | Nothing | None now. `112-protocols.md` §5a rule 3 and `Oak.Typestate.run_legal` must then be restated as holding only among `via` callables; G11 excludes custody; cannot be tightened after the freeze | The critical finding stays |
| (e) Infer the mode from the body | A summary per function over the call graph, as the borrow checker has for globals | L: recursion, generic instances, function values, and the summary in the API snapshot, because a body change becomes a contract change | No annotation inside a package; `pub` functions would still need marks to keep an API stable |

Blocks: BO-5, the truth of §5a, the STATUS rows for callee-entry authority,
any library package that adopts a protocol. Recommendation: (a), the road
map's; (c) is the fallback if the owner does not want to choose a default
before the library has a protocol of its own, since it is the one answer
that keeps both defaults open.

**D2. Terminal states and drop** (`borrowing-ownership` question 4; the
second half of Q6). Options: add a `terminal` line now and state that 1.0
has no implicit drop; or leave leaks undetectable. Blocks BO-6; adding the
obligation to a library protocol after 1.0 rejects programs that leak.
Recommendation: the line now; no implicit drop; `defer` is the cleanup form.

**Q24. Which machine operations need `unsafe`.** As the road map: require
it for what can redirect control or remap memory. Blocks the A10 row, CS-07
and, with D3, G11's first condition. Recommendation: the road map's, and
refuse the privileged functions for a hosted target with a coded error
(`concurrency-systems-surfaces` question 7): there they can only fault.

**D3. Are extern bindings and trusted assembler units recorded
assumptions?** (`effects` question 3, `concurrency` F6.) Today neither is.
Options: record each binding and its effect clause, and each trusted unit,
as an assumption that strict rejects without `admit`; or require `unsafe`
at each call; or leave them. Blocks W16, CS-07, CS-08 and the definition of
safe code. Recommendation: record, do not require `unsafe`; the cost is an
`admit` line in each strict module that binds C.

**D4. The effect vocabulary** (`effects` questions 1 and 2). (i) Does
`Memory.Allocate` mean taking memory from the host only? (ii) Is there a
vocabulary apart from the clauses, with an implication order, so that
`Host.Write` implies `Os.Syscall`? Blocks W5, W6, W22 and the labels of
every extern in the v1 library, which are API: adding an effect to a
library function after 1.0 breaks the callers that forbid it.
Recommendation: yes to both.

**D5. What a foreign function may touch** (R11). Options: an extern reaches
no Oak global but may keep a pointer it was given; or its `effects` clause
says. Blocks lending a global to a blocking primitive. Recommendation: the
first.

**D6. The execution model at 1.0** (`concurrency` question 2).
Recommendation: single-threaded; code entered from a foreign thread or an
interrupt handler may share only `Atomic[T]` cells; reserve `spawn`,
`async`, `await`, `yield`. Blocks CS-03, the marks of CS-05, and what
"safe" means for a library whose `sync` package parks real threads.

**D7. Global mutability** (`effects` question 6). Recommendation: keep
mutable by default, forbid assignment across packages by rule. Blocks W19.

**D8. Is bounds-check elision part of the language, and when is G11's
third sentence due?** (`redteam` questions 1 and 3; §4 above.) Options:
elision is an optimization and the contract is "out of range traps" (the
catalogue leaves the chapter); and either the audit is the v0.2 evidence
with obligations from v0.3, or G11 waits for v0.3. Blocks MS-W17, MS-W13,
A5 and the library's request R8. Recommendation: an optimization; the audit
at v0.2.

**D9. What "frozen" promises when a soundness fix rejects a program**
(`borrowing-ownership` question 7). Recommendation: write the exception
into `STABILITY.md` before the first tag. Blocks the first clause of BO-11.
Step 1 is such a fix.

**D10. What a trap promises** (`effects` question 9, `redteam` question 7).
The status is specified (128 plus the signal, `115-tooling.md` §1). Open: a
located line for bounds, division and shift traps, and on the native lane.
Blocks W14.

**D11. What exhausting the stack means** (`redteam` question 6;
`90-backend.md` §2c, "Not settled"). Recommendation: a trap, with probes
required on tier-1 targets. Blocks the rest of MS-W16.

**D12. Is MMIO a language feature?** (`concurrency` question 6.)
Recommendation: yes, with a typed handle; do not freeze `arm64.mmio_*`.
Blocks CS-14.

**D13. Does "safe code" in G11 cover the library's unchecked
preconditions?** The library session reports documented preconditions
whose violation hangs or corrupts in normal mode (`heap_erase` of an absent
element, `list_merge` with `dst == src`, `hash_insert` of a member, and
others). As G11 is worded, no: links are checked indexes, a violation
cannot leave the hook array, and a wrong shape, a trap or a loop that does
not end is defined behavior. Three things would bring them under it. (i)
The day a check on a stored link is elided on the strength of a container's
invariant (request R8, row A5), every such precondition becomes a safety
obligation of the caller; R8 should therefore be granted only with
contracts the prover discharges (C3). (ii) The strict profile claims
bounded execution, and a hang under a violated precondition contradicts it;
the loops concerned are `OAK-D0103` loops of the kind W13 counts. (iii) The
owner may want the stronger reading. Options then: check the preconditions
in normal mode (for most, one comparison against the hook's unlinked
state, by the package's header; I read only `heap_erase` and
`heap_update`); or put the unchecked forms behind a marker so that safe
code cannot call them; or state them as contracts once C3 exists.
Recommendation: keep G11 as worded, record the reading in the gate's
sentence, and decide the failure convention with S2.

The same input's two structural gaps are not G11's either, and each has a
row here. *Trap freedom*: a trap is defined behavior, so G11 is silent; but
the extraction reads a default where the compiled program traps, so a
theorem over the extraction is about another program until a bounds
obligation is stated. That is G13 and row B1 (a trap refutes), and A5's
obligations are the same objects seen from the other side: an obligation
that is discharged removes the check, and one that is not is exactly the
missing trap-freedom theorem. *Atomics*: safe Oak cannot start a thread,
so it cannot race; `sync` runs on threads a host starts and parks them
through a C shim, which is trust at an extern (D3) under an execution model
that is not written (D6). What it would take to bring those packages
inside the evidence: the model completed (A16, CS-01); the schedule
explorer, which already runs three `examples/sync` tests in `stdlib.yml`,
extended to the outcomes it does not generate (CS-11); and native atomics
for cells a program owns (CS-09), without which the verified profile takes
none of them.

**D14. Is aliasing, not only lifetime, part of the safety contract?**
(`borrowing-ownership` question 3.) A read-only view that observes a write
is not a memory error on a stack owner, but a theorem extracted or decided
about such a program can be false of it (the review's F5). Recommendation: yes, stated in
`50-borrowing.md` §13; G11 then reads "undefined behavior or a violated
borrow rule". Blocks nothing that is not already fixed; it decides how the
next such finding is rated.

**D15. Does the strict profile cover dependencies?** (`effects` question
7.) Today a profile is per module, and the library is judged by its own
tests. Recommendation: a whole-program report in `oak vet`, and the
library clean (W13). Blocks what "clean under strict" means for W13.

**D16. Is "no recursion that is not a tail call" the 1.0 rule?**
(`effects` question 8.) `OAK-D0101` is an error in every profile.
Recommendation: yes, said plainly; declared depth bounds (W21) relax it
compatibly.

Questions the code has answered since the review, for the owner to confirm
or reverse: a region-polymorphic function cannot be a function value
(`7f605829`; `borrowing-ownership` question 2); the span-to-view spelling
is `view(s)` (`f0d3dbc5`; question 5); `unsafe` does not excuse the
`Buffer` rules (#835; question 6); a rowed binding may be reassigned under
its initializer's check (#914; `effects` question 4); a strict loop may not
wrap its counter (`ff9a2309`; question 5); a signed refinement is index
evidence only with a lower bound (#838; `redteam` question 2); the
global-cursor rule was kept and repaired (#846; question 4); **acquire is
the stronger form, `LDAR`, on every AArch64 processor (#962), where the
review recommended the C11 form** (`concurrency` question 1); the
narrowing of #831 ships and its relaxation is BO-18 (`borrowing-ownership`
question 8).

Where the 33 questions are. `borrowing-ownership` 1 to 8: Q6, answered,
D14, D2, answered, answered, D9, answered. `effects-discipline-memory` 1
to 9: D4, D4, D3, answered, answered, D7, D15, D16, D10.
`redteam-memory-safety` 1 to 7: D8, answered, D8, answered, row A15 with
Q15 (a native body the checker refuses falls back to C), D11, D10.
`concurrency-systems-surfaces` 1 to 9: answered, D6, Q23 with row L8, Q7,
Q7, D12, Q24, the machine half of CS-10 (herd as a nightly oracle, 1.x by
Q11), and housekeeping (issue #108). Q23 (builtin names) also covers
BO-21; Q25 the tail cycles.

## 6. Risks and unknowns

- **A new lowering can open an old gap.** F11 became a memory error because
  the C backend learned to compile a conditional with block arms in operand
  position (the red team's `m01` to `m06` build now, and so do `p31` and
  `p34`), while the borrow checker still passes over forms it does not
  list. The review said so of both ("the day the backend lowers these forms
  they are F4 again"; "a backend fix for that failure widens this hole").
  The same can happen wherever a front-end analysis ends in a default case:
  the appendix of `borrowing-ownership` lists the give-ups that bear on
  soundness. A lowering added to the backend should come with a run of the
  borrow and red-team probe sets, which is A18.
- **Medium and low findings have no owner and no gate.** The verifiers
  re-run the 191 critical and high rows. Of about 460 probe programs of
  these four reports, 34 are corpus cases (22, 7, 5 and 0). As far as the
  notes and the ledger record, tonight's run was the first of the others
  since the review, and of any concurrency probe.
- **A gate that runs is not yet a gate that holds.** The corpus runs in a
  shard of `ci.yml` and the sanitizer lanes run nightly on both arm64
  hosts, but the road map's G1 has no green run on those hosts and most
  runs are cancelled. I did not query the state of any workflow.
- **Nothing in this stream has been executed on Linux.** The stack probes
  rest on assembly; a trap is SIGILL there; the library session reports
  `sync` untested there. linux/arm64 is tier 1.
- **The sanitizer half of G11 was last run at `69d33c94`**, 44 commits
  before the tip, on 105 red-team programs, with no report. The F11
  programs were not among them. I expect AddressSanitizer to report a
  stack-use-after-scope for `p31` and `p34`; I did not run it.
- **G11 and the release plan disagree** (§4, D8): the third sentence needs
  the decider on the build path, which the road map schedules a release
  later than G11.
- **The borrow checker stays in Go, keyed by names, through 1.x.** 5,807
  lines outside its tests; 18 commits have touched it since the review.
  Its cover until it is rewritten (BO-19) is a generator with a memory
  oracle (BO-8) and an exclusivity monitor (SH-18). Neither exists.
- **Four decisions reject programs that compile today** (Q6, Q24, D3,
  Q23). Each is cheapest now: no library package declares a protocol yet,
  and the uses to wrap are counted.
- **Requests decided in another stream are built here.** Row L11 holds the
  library's requests that shape signatures. One is done (`view(s)`, BO-12).
  A function value that reads the caller's storage (R4) and a mutable
  borrow of one record (R10) are the freeze stream's to decide and this
  stream's code to change (the borrow checker's region rule for function
  values, the effect rows). Neither was re-run here.
- **Where Q6's cost could be real is outside the tree.** Whether Oak OS or
  the database pass protocol resources to unmarked helpers is not known
  here.
- **The concurrency surface moves under other sessions**, outside this
  effort's merge gate: the atomic library (#922), the acquire mapping
  (#962), the native atomics model (#939, #964), the schedule explorer
  (#980, #1007), ordered effects in the native validator (#1181, after the
  tip). The rules the review found solid still hold (R: the twelve atomic
  probes, the seven kernel probes, the packed-cell and `order bounded`
  probes are refused or accepted as the review reports), but each of my
  checks is one program.
- **The count of loops without an evident bound grows with the library**:
  199 to 238 for a program that imports the prelude, with no ratchet (W13).
- **The verified profile excludes programs that own atomic cells** (CS-09)
  and native build cost rises faster than the frame (MS-W15), while
  `--verified` is in the promise (Q15).
- **Timings were taken under a load average of 20 to 120.** The growth in
  MS-W15 is the finding, not the seconds.

## 7. Done since the review

Each row was checked at the tip: R is my run with `oak-perf2`, V the
verifiers' rows at `712782a3` (and at `69d33c94` for the red team's).

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| BO-1 | Provenance by binding identity (F1, F2) | `b1bf37ab` (#834), #835 | V. R: `p04b`, `p36`, `p37` are `OAK-B0113`. No corpus case (BO-7) |
| BO-2 | Region contracts and function values (F3) | `7f605829` | V. R: `p05b` is `OAK-B0113`. Corpus `f03`. C: a region-polymorphic function "cannot be used as a function value" (`borrowchecker/regions.go` 178) |
| BO-3 | Borrows carried by a match scrutinee and by `try` (F5) | #879 | V. R: `p41b` `OAK-B0103`, `p35` `OAK-B0105`. Corpus, two `f05` |
| BO-4 | `Buffer` custody across control flow (F6) | #835 | V. R: `p15`, `p51` `OAK-B0111`; `p16` accepted. Corpus `f06`. The criterion's "`consumedOwners` deleted" was not done: custody is a flow-aware walk in `borrowchecker/custody_control.go`, not `resourceflow` |
| BO-5, the F8 half | A `borrowed` parameter kept in a global | `64cd141b` | V. R: `r33`, `r30` `OAK-B0114` |
| BO-12 | A read-only reborrow of a span (F15) | `f0d3dbc5` | R: `mine/e21v.oak` (`v: []u8 = view(s)`) exits 14; a write to `s` while `v` lives is `OAK-B0107`; `sum(view(s))` exits 10. C: `50-borrowing.md` lines 30 to 35. The reviewer's `e02`, `e21`, `e21b` use an implicit conversion and are still `OAK-T1101`, which is why the verifiers' row reads "reproduces" |
| W1 | Global-index facts die in every block form (F1) | #846, #838 | V. R: `c01`, `c02`, `c03`, `c05`, `g07` exit 133 on the C lane; `c01` also with `--profile strict` and `--native`. Corpus `f01` |
| W2 | Effect-checker callees by checked type (F2) | `15f8e3ea`, #914 | V. R: `p04`, `p09`, `p13`, `p57`, `p84`, `mod1/app_b` are `OAK-E0103` |
| W3 | Clauses kept through specialization and on methods (F3) | `15f8e3ea`, `19eb524e`, #914 | V. R: `p21`, `p20b`, `p92`, `p16b` `OAK-E0101`; `p93` `OAK-E0102`. Corpus `f03` |
| W4 | Assignments to rowed places (F4) | #914, `15f8e3ea` | V. R: `p41`, `p42`, `p55` `OAK-E0105` |
| W7 | MMIO constructors need `unsafe`; machine effects visible to `forbids` (F7, F8) | #1067, #1039 | V. R: `u01` `OAK-B0124`; `mine/h3b.oak` `OAK-E0101` for `Machine.SysRegWrite`. Corpus `f07`, `f08`. What is left is Q24 |
| W8 | A sound loop recognizer (F10) | `ff9a2309`; #1089 for the chapter | V. R: `l02`, `l03`, `l12`, `l13`, `l06`, `l05b`, `l04b` are `OAK-D0103` under strict |
| W9 | Loops and recursion in every expression position (F11, F12) | `ff9a2309` | V. R: `l10`, `l15`, `l16` `OAK-D0103`; `r02` to `r05` `OAK-D0101` |
| W10 | Tail calls lowered for any scrutinee (F13) | `0a89f9a0`, `02bfada7`; #1074 | V. R: `r06` exits 0 at `--opt 0` and by default; `vet` prints no `OAK-D0102`. What is left is Q25 |
| W11 | One strict verdict from `vet` and `build` (F14) | `ff9a2309`: the recognizer refuses a global bound that a callee writes, so the verdict no longer rests on inlining | R: `l04` and `l04b` are refused by `vet --profile strict` and by the strict build. The two still give different reasons for `l04`, because the build analyses the inlined tree (A3) |
| W15 | The status of a program a signal ended (F18, FR9) | #873 | C: `115-tooling.md` §1, "128 plus the signal's number … 133 … SIGTRAP (arm64), 132 … SIGILL (x86-64)"; `child_signals_cli_test.go`. The criterion named `90-backend.md` |
| W18 | An `effects` clause checked against its body (F9) | `ff9a2309` | V. R: `p90` `OAK-E0107` |
| MS-W2 | Proofs survive cloned statements (MS-3) | #884 | V. R: `d01`, `d02`, `r17` trap. Corpus, two `ms03`. C: positions are still the key, and one stands proven only while every node checked there was proven |
| MS-W3 | Global cursors (MS-4) | #846, #838, #835 | V. R: `h01` to `h08`, `r16` trap; `h09` exits 77. Corpus, five `ms04`. C: no `cap` in `isProgramCall` |
| MS-W4 | Type-aware facts (MS-5, MS-6) | #838, #884 | V. R: `g01`, `g02`, `g04`, `v01`, `k01`, `k03` to `k05` trap. Corpus `ms05`, `ms06` |
| MS-W5 | One assignment walker, failing closed (MS-7) | #835, `7f605829` | V. R: `m07` traps; `m01` to `m06` return 101, 101, 102, 109, 100, 101. Corpus `ms07` |
| MS-W6 | `Bool` facts scoped (MS-8) | #835 | V. R: `n02`, `n04` trap. Corpus, two `ms08` |
| MS-W7 | Purity in declaration rules (MS-9) | #884 | V. R: `n01` traps. Corpus `ms09` |
| MS-W8 | Refinement integrity (MS-10, MS-11) | #876 | V. R: `r08` `OAK-T0604`, `r15` `OAK-T0602`. Corpus `ms10`, `ms11` |
| MS-W9 | `view_as` size condition (MS-12) | #876 | V. R: `c02` refused: "Row is 16 bytes under its declared layout, 15 more than its u8 scalars" |
| MS-W10 | Instantiation identity (MS-13) | #835, #845, #882 | V. R: `x08` exits 149, `x02` 5, `r20` and `r22` 233, `r23` 1; `r18` and `r21` are refused for the right reason (a base value where the refinement is required). Corpus, two `ms13` |
| CS-02 | One acquire mapping (F2) | #962 (`7f50ad290`) | R: `p_acq` built by default on darwin/arm64 holds `stlr`, `ldar`, `ldar` and no `ldapr`. C: `69-aarch64-memory-refinement.md` §2 and §3a; `TestAArch64AcquireLoadIsLDAROnRCPCProcessors`, `TestBuildAArch64AcquireLoadsAreLDAR`. The criterion's litmus pair that tells `LDAR` from `LDAPR` was not looked for |

That is 26 items and one half. Also landed in this stream's code, from the
requests note, by the landed log: D18, a global conflated with a callee's
binding of the same spelling (#985, #996; corpus `d18`); D16 and D17, tail
calls that borrow their frame (#1009); D2, an atomic operation charged with
every global (#859; R: `nat2` exits 42); D1, D8, D10, the interpreter's
cells (#863); D7, a signed atomic load on the native lane (#870).

## 8. Not determined

No whole item. Parts of items, with what I tried or why not:

- **Anything under the sanitizers**: the `sanitize` acceptance of A7
  (BO-9), A18 and the red team's rows at the tip. Not run tonight, by
  instruction. The evidence for F11 is the emitted C and a result that
  changes with `--opt`.
- **Anything on Linux**: MS-W16's two-array frame; the trap's signal there.
  No emulator.
- **CS-01**: rows 1 to 4 of `gomm/main.go` were not run (the program
  imports the repository's `semir`, which needs a Go build). I read
  `Validate` instead: it has no rule that would reject them.
- **CS-02**: the litmus pair distinguishing `STLR;LDAR` from `STLR;LDAPR`.
  Not looked for; `spec/litmus/aarch64` holds the same thirteen files.
- **CS-17 and W17**: the `c.borrow` twin of the `c.own` failure
  (`ffi1/main_callarg`) needs an object file the probe set does not hold;
  `library z` and `c.errno` were not tried.
- **CS-19**: the kernel descriptor was read in `codegen/metal/metal.go`,
  not produced with `--metal`.
- **BO-11**: whether issue #107 is closed. GitHub was not queried.
- **A18, CS-12**: whether `sanitizers.yml` or the corpus shard has a green
  run. Not queried.
- **MS-W15**: the 64 MiB local. Not run: the 1 MiB local took 99 s.
- **A10 (R11) and A11 (Q25)**: R11's program was not re-run; Q25 was (the
  `r07` cycle overflows at `--opt 0`).
- **The reports' control probes**: of the effects report's about 165
  programs I ran the 63 lines of `recheck.sh` and seven more; of the
  concurrency report's about 70, 42.
- **Which change made `p31` and `p34` build**: not bisected. Twelve changes
  have touched `codegen/sequence.go` since the review.
- **Noticed and not chased**: `oak vet` passes `p18b` (a view and a span as
  global initializers) with two `OAK-T0501` warnings where `oak build`
  refuses it with the same code as an error; `derive.hash` on a record
  with `i32` fields is still `OAK-T0000` (the effects report's O1).
