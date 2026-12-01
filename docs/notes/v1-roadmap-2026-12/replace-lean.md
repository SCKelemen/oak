# Native proof beyond the bit level, replacing Lean (workstream C): what remains

Stream `replace-lean`. Tree: `specification` @ `98c4b0fb3` (2026-11-30 23:09 +01:00), compiler
`bin/oak-perf2`. Sources: the reports `replace-lean`, `formal-estate` and `selfhost-strategy`;
the road map's rows C0 to C5, gate G15, the kernel half of G14, decision Q1 and "What must be Oak";
the inputs the library session's input (library session) and the prover session's input (prover
session). Every count below is my own run or read at the tip unless a source is named. Scratch:
`roadmap/replace-lean-work/` (census scripts, probe programs and their outputs).

No Lean was built. Lean counts are static (the census scripts of the review, re-run on the tip).

## 1. Finish line

The road map's words:

- **G15 Lean replaced.** "No claim in the v1 evidence statement cites Lean. `oak prove` and its
  statuses name no external tool. See Q1 for how much of `spec/lean` must be gone."
- **G14 Certified verdicts, kernel half.** "Every settled row carries a certificate a kernel
  written in Oak checked." (The cache half is stream B, row B7.)
- **The evidence statement** (road map section 1): every settled theorem has a certificate "that
  a kernel written in Oak checked and that an independent checker can re-check"; every removed
  bounds check, accepted match and certified strict loop "is a discharged obligation"; "no claim
  rests on an external prover"; the trusted boundary is named.
- **What must be Oak**: the kernel and the encoders are Oak source before 1.0; the checkers whose
  "yes" the compiler relies on emit an obligation or become small Oak checkers.

Made checkable. v1.0 holds for this stream when a release script can show all of:

| # | Check | State at the tip |
| --- | --- | --- |
| K1 | `oak help prove`, every row `oak prove` prints over `spec/oak` and the library law files, and `--json` contain no "Lean" outside a flag group marked unstable | fails: the command's one-line description and four row texts name Lean |
| K2 | `oak prove --require certificate` exits 0 over the native law suite and every library law file: each settled row has evidence a kernel written in Oak accepted, and the Go twin agrees | no such flag; 0 of 477 decided rows are certified in the default mode, 153 of 314 in `--solver self` |
| K3 | The kernel is one Oak package of about 2,000 lines with one Go twin, and CI re-checks exported certificates with a checker the project did not write | LRAT kernel in Oak (393 lines with model admission) and Go (634); evidence replay is Go only; nothing is exported for an outside checker |
| K4 | The generated evidence statement for the release commit has no row checked by Lean, and `STATUS.md` marks every row that rests on a hand-written model | no generator; 96 of 108 `P ✓` rows cite Lean; no row is marked |
| K5 | Each removed bounds check, accepted match and certified strict loop has an obligation with a certificate (shared with A5) | none is an obligation |
| K6 | No workflow that gates a release installs Lean (a legacy lane may, outside the gate, if Q1 keeps `spec/lean`) | 10 of 31 workflow files use Lean; `formal.yml` has no completed push run on `specification` among its last 60 |
| K7 | G18 holds with certificates switched on (prover stream) | not measured with certificates; self mode spends 29 s and 56 s on two files |

Explicitly after 1.0, under the road map's recommended answer to Q1: C5 (the kernel's own native
proof, machine models), a borrow checker in Oak (SH-17), the kernel under `--verified` (SH-09),
deletion of `spec/lean`, removal of the Lean emitters (RL-23), and C3 beyond what Q1 puts before
1.0.

## 2. Where it stands at `98c4b0fb3`

**The Lean estate is growing faster than anything on the native side, and the plan has to say so
first.** In the 47.6 hours between the review snapshot (`6152059b`) and the tip, `spec/lean` went
from 901 files, 139,497 lines and 11,261 theorems to 1,220 files, 284,652 lines and 17,030
theorems. 319 files were added and none deleted; 221 of the 645 commits in the window touch
`spec/lean`. Hand-written theorems went from 5,086 to 10,855. In the same window the native
corpus went from 264 to 467 theorems, and the share of hand-written Lean theorem names that have
a native namesake fell from 2.8% to 1.6%. None of the new Lean has a completed `formal.yml` run on
`specification` behind it: 59 of the last 60 push runs were cancelled and one is pending, the
nightly of 11-29 failed after 267 minutes and the nightly of 11-30 has been queued since 03:33
UTC. It has not stopped: 11 of the 22 commits that landed after the tip touch `spec/lean`. On
capability the picture is the opposite: most of C1's decider work landed, and the tip
decides in a second laws the review counted as needing Lean. C0 has not started; the long
item of C2 (certificates for diagram verdicts) and all of C3 have no owner.

What was added to `spec/lean` since the review (new files only; 267 more theorems went into
existing files):

| Subject | Files | Lines | Theorems | Kind |
| --- | ---: | ---: | ---: | --- |
| Library: `crdt` | 44 | 41,872 | 1,478 | refinement over the extraction (1,354 of the theorems) |
| Library: `intrusive` | 24 | 27,783 | 958 | refinement over the extraction |
| Library: probabilistic filters | 15 | 17,804 | 778 | refinement over the extraction |
| Library: `strconv`, `utf8`, `slices`, `strings`, `sort`, `bits`, `uuid`, others | 74 | 21,079 | 974 | laws over the extraction |
| Oak solver: SAT search internals | 108 | 19,912 | 873 | over the extraction of `sat.oak` (795 of the theorems) |
| Oak solver: BDD internals | 12 | 1,792 | 82 | over the extraction of `bdd.oak` |
| Oak solver: CNF, LRAT, witnesses, other | 16 | 1,904 | 91 | mixed |
| Language and other models | 26 | 5,228 | 268 | hand-written models |
| **Total** | **319** | **137,374** | **5,502** | |

The two measurements, 47.6 hours apart:

| | `6152059b` | `98c4b0fb3` |
| --- | ---: | ---: |
| `spec/lean` files / lines / theorems | 901 / 139,497 / 11,261 | 1,220 / 284,652 / 17,030 |
| Hand-written theorems | 5,086 | 10,855 |
| of them over the extraction of Oak code (upper bound) | 2,026 | 7,172 |
| of them about a hand-written model or a transliteration of Go | 3,060 | 3,683 |
| Class F, finite (retired by C1) | 1,204 | 2,063 |
| Class A, linear arithmetic (C2) | 732 | 1,976 |
| Classes R and I, rewriting and induction (C3) | 2,604 | 5,685 |
| Class H, polymorphic, higher-order or dependent | 546 | 1,131 |
| Extracted modules / their lines | 33 / 15,736 | 63 / 38,327 |
| `bv_decide` files / `native_decide` files | 59 / 12 | 91 / 16 |
| Go test files that read `spec/lean` | 130 | 161 |
| `STATUS.md` rows with `P ✓` / of them citing Lean | 104 / 96 | 108 / 96 |
| Native theorems (`spec/oak`) / packages | 264 / 21 | 467 / 29 |
| Native theorems about library code | 9 | 165 |
| Lean theorem names with a native namesake | 133 (2.8%) | 158 (1.6%) |
| `lean.oak` lines (the second Lean emitter) | 4,317 | 4,484 |

What exists of "one kernel, certificates for every settled row", measured on the native law
suite at the tip (29 packages, 467 theorems, 480 rows, 477 decided, 3 open; 97 s wall at load
average 28 to 44):

| Verdict kind | Rows, default mode | Rows, `--solver self --cross none` (22 single files, 315 rows) | Certificate | Checked by |
| --- | ---: | ---: | --- | --- |
| Clauses refuted by SAT | 0 | 153 | LRAT | `lrat.oak`; also `internal/lrat` under `--solver sat` |
| Obligation folds to a constant in the clause engine | 0 | 74 | none needed beyond the encoder | `cnf.oak` (trusted encoder) |
| Diagram (BDD) | 277 | 11 (8 quantified rows the clause engine does not take, 2 with no SAT verdict, 1 "refused by the checker") | none | the Go replay, a second implementation |
| Word-level normal form | 68 | 0 (not in Oak) | none | nothing; `asm/wordlevel.go`, 2,118 lines of Go, plus 4,935 lines for `u128` |
| Enumeration | 132 (with exploration rows) | 69 | none | the Go interpreter cross-check |
| Reachable-state exploration and guard rows | in the 132 | 7 | a discovery tree or a trace, only through `--certify` | Go only (`prove/evidence.go`) |

Besides these, `oak prove --certify NAME [--replay file]` writes and replays a JSON evidence
record for one named theorem in a self-contained file (kinds `scalar`, `induction`, `trace`,
`closure`; LRAT checked in Go and in Oak; the producer supplies no status). It is the format B10
needs, for one theorem at a time, with the replay in Go.

Counts. 96 items listed: 11 road-map rows (C0 to C5, the kernel half of B10, four lines of "What
must be Oak"), 54 work items, 24 open questions, 7 that are in neither.

| | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Road-map rows (11) | 1 | 4 | 6 | 0 | 0 | 0 |
| Work items (54) | 3 | 10 | 37 | 2 | 0 | 2 |
| Open questions (24) | 10 | 1 | 0 | 13 | 0 | 0 |
| In neither (7) | 0 | 1 | 4 | 2 | 0 | 0 |
| **Total (96)** | **14** | **16** | **47** | **17** | **0** | **2** |

Gates:

- **G15** does not hold and is further away by its own count: 96 `P ✓` rows cite Lean, as at the
  review, and the corpus Q1 has to scope doubled.
- **G14, kernel half**, holds for SAT obligations only. The default mode certifies no row.

Stages:

- **C0** has not started. None of its parts exists in the tree: statuses still name Lean, no
  proof word is reserved, there is no ledger, no rule against new Lean, no deletion rule, no
  speed gate, and `STATUS.md` is unreworded.
- **C1** is most of the way on capability and nowhere on the books. The Go lowering takes
  `Result` and `Option` locals, checked forms, constant tables and fixed arrays; both lowerings
  unroll loops to 64 iterations with a proved exit; normal forms settle multiplication, and
  `u128` through a separate Go path. Left: the Oak lowering's parity (none of the normal-form
  work, the checked forms or the tables is in Oak), and stating the 2,063 finite theorems
  natively.
- **C2** has its format and one of its certificate kinds. LRAT is checked by two kernels; an
  evidence record can be written and replayed for one theorem. Diagram, normal-form, enumeration
  and exploration verdicts have no certificate a kernel written in Oak checks; linear arithmetic
  stops at division by a constant that is not a power of two; a proved theorem cannot be used as
  a hypothesis.
- **C3** has nothing and no owner. **C4** has nothing. **C5** is after 1.0 under the recommended
  Q1, and the Lean it would retire doubled.

## 3. Remaining work

One row per item that is not done, in the order of section 4. "As the item" means the acceptance
criterion in `ALL-WORK-ITEMS.md` stands unchanged. N1 to N7 are needed by the finish line and are
in neither the road map nor the three reports; the Source column says where each comes from. The
thirteen open questions that wait on the owner are the last rows and are argued in section 5.

### Phase A. C0: the surface, the books, and stopping the growth

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C0 | Surface | road map | OPEN | None of its seven parts has landed (the rows below) | M | D1, D2 | the parts' criteria | — |
| RL-4 | Porting ledger with a CI check | replace-lean | OPEN | No ledger file and no test. `stdlib/VERIFICATION.md` is a hand-kept table for the library only. The census scripts in `replace-lean-work/` give class, basis and pairing for all 17,030 theorems in about a minute and are the starting point | M | — | `spec/PORTING.json` lists every Lean theorem with class, basis, Oak statement, agreement level and status; `TestLeanPortingLedger` fails on an unlisted theorem. It starts at 17,030 rows, 158 paired | — |
| RL-5 | No new Lean without a native statement | replace-lean, amended in D2 | OPEN; practice runs the other way | 5,769 theorems added in 47.6 hours. The amended rule admits a new Lean theorem only if it proves the projection of an Oak `theorem` (statement and invariants are Oak source), its class has no native rung yet, and it is about extracted code | S | RL-4, D2 | CI fails a pull request that adds a theorem under `spec/lean` whose ledger row has no Oak statement and no reviewed exemption | library session: refinement proofs still landing (#1177 the latest; a timer-wheel agent is running); prover session: Lean about solver internals |
| N4 | Library law statements and invariants as Oak source | not in the reports. C3 re-derives statements; a statement that exists only in Lean has to be ported before it can be proved | OPEN | No `stdlib/*.oak` file states a theorem. 5,346 library theorems in 202 Lean law files have Lean-only statements. 165 native library theorems live under `spec/oak/stdlib_*` (7 packages) | L | RL-6, RL-4 | each v1 package has a `laws.oak`; each of its Lean law files proves projections of theorems in it; the ledger shows agreement level L2 | — |
| RL-19 | Deletion rule enforced by CI | replace-lean | OPEN | Nothing exists. No Lean file has been deleted since the review | S | RL-4, D8 | as the item | — |
| RL-1 | Statuses that name no tool; the Lean export unstable | replace-lean; B5, PE-07, FE-Q7 | OPEN | `prove_cmd.go:48` says "proved by Lean"; `--lean`, `--check`, `--lean-binary` sit in the one flag list; every undecided row ends "stated for Lean" (four sites in `prove/prove.go`); `125-verification.md:367-368` define `proved` and `open` by Lean; `STABILITY.md` has no row for theorems, statuses or the export; `OAK_LEAN_DIR` is in `oak help environment` | S | D9 | K1 | — |
| SH-05 | Prove flags frozen without implementation names | selfhost | OPEN | `--solver oak, go, sat, self, wasm` and `--cross` are in the stable list | S | SH-04, D5 | as the item | — |
| RL-2 | Reserve the proof words; scope of OAK-D0101 | replace-lean; L1 | OPEN | A program that names functions `requires`, `ensures`, `invariant`, `decreases`, `lemma`, `ghost` and `spec` is `decided` (`probes/rw.oak`) | S | D3 | as the item | — |
| FE-4 | `STATUS.md` says what "proved" rests on; the snapshot test reads the notes | formal-estate | OPEN | No evidence key and no `known-unsound` in the file; the extent-facts row still says "Refused conservatively: globals as participants"; `status_inventory_test.go` is unchanged; 96 of 108 `P ✓` rows cite Lean | M | — | as the item; K4 | — |
| N7 | Rule identifiers owned by Oak in proof records | formal-estate, freeze risk 5 | OPEN | `typechecker/extents.go:1651, 2835` record `Oak.ExtentsRefinement.indexUnder_sound` as the witness of an elided check | S | — | no proof record, cache key or diagnostic carries a Lean theorem name | — |
| FE-2 | Axiom report for `--check` | formal-estate | PARTLY | Done: `prove/lean.go:79-99, 146` asks Lean for each statement's axioms and promotes only on the standard three (#835; re-run at `69d33c94`). Left: `125-verification.md:1274-1276` still says "as for every theorem in `spec/lean`", where 91 files use `bv_decide` and 16 `native_decide` | S | — | the sentence matches FE-3's inventory | — |
| FE-3 | Corpus-wide axiom gate with an inventory | formal-estate | OPEN | `CheckSessionObligations.lean:28-40` checks five named proofs for nonstandard axioms and every `Oak.*` constant for `sorryAx` only. No inventory. The one lake target reaches 701 of 1,220 modules (the 442 decoder batches, 50 top-level files and 26 others are outside it) | M | — | as the item, over 1,220 modules | — |
| FE-5 | Lean citations in Go resolve | formal-estate | OPEN | All six names are still cited from Go and defined nowhere under `spec/lean` | S | — | as the item | — |
| FE-8 | A formal lane that completes | formal-estate; R1 | OPEN | Last 60 push runs of `formal.yml` on `specification`: 59 cancelled, 1 pending; the tip's run was cancelled. Nightly of 11-29 failed after 267 minutes; nightly of 11-30 queued since 03:33 UTC. The five latest green runs are pull requests that took about 24.5 hours each | S | stream R | a gating workflow of at most 30 runner minutes with a completed run on every `specification` commit | — |
| FE-6 | A tag is tied to a completed formal run | formal-estate; R4 | OPEN | `release.yml` names no formal job | S | FE-8 | as the item | — |
| RL-6 | Qualified imports in `oak prove <file>`; a `laws.oak` beside each v1 package | replace-lean; B8, S9 | OPEN | `oak prove probes/qimp/main.oak` still prints `import: unsupported module "varint"`; the directory form decides. The only `laws.oak` under `stdlib/` is the `testing/laws` library | S | — | as the item | — |
| RL-20 | Speed gate | replace-lean; F6 | OPEN | No budget test. The suite took 97 s at load 28 to 44, with a warm solver | S | prover stream: G18 counters | as the item | owner: `--timeout` and budgets landed (`ce7731568`) |
| SH-16 | Self-host ledger and branches current | selfhost | OPEN | `docs/proofs/selfhost-solver-v1-requirements.json` is still at `reviewed_commit` `23709cd8` with four gates `integrated_locally` | S | — | as the item | — |
| SH-06 | One front end on the proof path | selfhost | DECISION (D6) | `125-verification.md:1693` and `certify.oak:5` still say "no Go anywhere on the path"; both parsers ship | M; S for the wording | D6 | as the item | — |
| SH-13 | One Lean projection | selfhost | DECISION (D7) | Both grew: `lean.oak` 4,317 to 4,484 lines (#1163 projects constants in it); `codegen/lean` is 4,528 | S | D7 | `lean.oak` deleted or frozen | prover session extends it |

### Phase B. C1: finite closure

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C1 | Finite closure | road map | PARTLY | Landed in the Go lowering: `Result` and `Option` locals and checked forms (#1121), constant tables (#1129), aggregate equality (#1083). In both lowerings: loops unrolled to 4, 16 and 64 iterations with a proved exit (#1110). Word-level normal forms (#888), Go only. My runs: the `varint` round trip over every `u64` is decided in 1 s (2,430 nodes; `probes/varint64`), the `endian` round trips in under 1 s, `x*y == y*x` at 64 bits by normal form; `u128` theorems are decided by a separate word-level path in Go (`54119b81f`; `probes/u128.oak`). Left: the Oak lowering's parity, `u128` at the bit level and in Oak, stating the laws (RL-11), the generated checks (RL-13) | L | prover stream: Oak parity (its queue, item 4) | the parts' criteria | prover session: the control skeleton, then its Oak twin, then parity |
| RL-11 | State class F natively | replace-lean | PARTLY | 467 native theorems (264 at the review); 158 share a name with a Lean theorem. Class F grew to 2,063. No ledger measures agreement | L | RL-4, RL-6 | ledger class F at least 90% paired at agreement L1 or better | — |
| RL-13 | The 6,175 generated closed checks run natively | replace-lean | OPEN | 442 decoder files and both fixture files are unchanged | M | E6, Q11 | as the item | — |
| SH-01 | The solver ships prebuilt | selfhost | PARTLY | Done: `solver.wasm` is built into both archives, compared byte for byte across hosts, and release qualification runs `oak prove` with `--solver wasm --cross go` and `--solver oak` (`qualify-release.sh:84-93`; `92d24b791`); the caches are under `$OAKCACHE/proof` (#849). Left: the default solver still compiles 25,260 lines of Oak with the host C compiler on first use | M | — | as the item | — |
| SH-02 | Without a C compiler, fall back or say how | selfhost | OPEN | With no compiler on `PATH`: "no C compiler ... use --emit-c", exit 2. `--solver go` decides the same file | S | — | as the item | — |
| SH-15 | The driver on disk; honest prototypes | selfhost | PARTLY | Done: `prove/solver/driver.oak` (872 lines) is a file. Left: `c_read` still returns `c.UInt64`; `tools/solver-wasi/build.sh:24` still passes `-Dread=` | S | #48 | as the item | — |

### Phase C. C2: certificates, arithmetic, lemmas

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B10 | Certificates for every settled row; one kernel with a Go twin (kernel half) | road map | PARTLY | SAT obligations only (section 2) | L | N1, N2, N3, SH-04 | K2, K3 | — |
| C2 | Certificates, arithmetic, lemmas | road map | PARTLY | B10, RL-8, RL-10 | L | — | the parts' criteria | — |
| N1 | Certificates for diagram verdicts | prover input, 2(a) | OPEN, no owner | 277 of 477 default-mode rows rest on a diagram. Both kernels are RUP-only (`lrat.oak` refuses RAT hints), so proof-producing diagram operations need a definition rule in `lrat.oak`, in `internal/lrat` and in the soundness statement. Re-deciding every diagram row by SAT is impractical where there is multiplication | L | D4 | every row that reads "at the bit level" carries a certificate both kernels accept, the eight quantified rows of `quantifiers.oak` included | nobody (prover input, section 4) |
| N2 | Certificates for word-level verdicts | prover input, 2(b); RL-9's criterion | OPEN | 68 default-mode rows. The normalizer is 2,118 lines of Go with no twin; `--solver self` gives no verdict on `mul_comm64` in 120 s | M | — | each row "by word-level normalization" carries a rewrite certificate that a small Oak checker accepts; the Go normalizer becomes an untrusted producer | prover session: word-level forms in Oak head its parity queue |
| RL-9 | Word-polynomial normalizer | replace-lean | PARTLY | Done: `mul_comm32`, `mul_comm64`, `distrib16` are decided in under 1 s (#888). Left: the certificate and the Oak side, both N2 | M | N2 | as the item | — |
| N3 | Enumeration and exploration verdicts checked by the Oak kernel | prover input, 2(c) | PARTLY | Go replays a trace or a discovery tree for one named theorem (`ReplayEvidence`, #1092). The Oak enumerator exists. The Oak kernel has no rule for either | M | — | a row decided by enumeration or by reachable states has evidence class `certificate`, or a named class the owner accepts as replayed | — |
| SH-04 | Evidence class per row; `--require certificate` | selfhost; B10 | PARTLY | Done: `oak prove --json`, schema version 1, with status, position, nodes, counterexample and trace (`ce7731568`). Left: no evidence or engine field; no `--require`; `prove_cmd.go:265-269` still branches on three substrings of the row text; `--json` is refused with `--solver self` | M | — | as the item | — |
| RL-7 | Certificates stored and re-checked; a proof cache | replace-lean; B7 | PARTLY | Done: LRAT under `--solver sat` and `self`; `--certify` and `--replay` for one theorem. Left: nothing is stored (`$OAKCACHE/proof` holds the solver only), there is no check-only run and no mutation test over the suite | M once N1 to N3 exist | N1, N2, N3 | `oak prove --check-only spec/oak` runs no search and finishes in 10 s; flipping any byte of any stored certificate is rejected | — |
| SH-03 | A full record is named as such | selfhost | OPEN | `swar_popcount64_is_cnt` still reads "the certificate was refused by the checker" in self mode | S | — | as the item | — |
| SH-11 | A time-boxed, parallel certificate rung | selfhost | OPEN | Self mode: `extents.oak` 29 s, `witnesses.oak` 56 s wall | M | SH-03 | as the item | — |
| SH-10 | Certificate export and an independent re-check | selfhost | PARTLY | `--cnf dir` writes DIMACS; the evidence record holds LRAT text for one theorem. Left: export for every certified row and a CI job with an outside checker | M | SH-03 | as the item; K3 | — |
| SH-08 | Lane gate for the solver | selfhost | OPEN | Pieces only: `wasm.yml` builds the WASI solver; release qualification compares one file | M | — | as the item | — |
| RL-8 | Bit-precise linear arithmetic | replace-lean | PARTLY | With `--solver sat` or `self`, three of the four laws of `extents_lean.oak` are decided with LRAT certificates in 2 s. With the default solver three are `open`. `midpoint_under_bound_3` (division by 3) is open in every mode because the quotient is uninterpreted | M | D5 | four decided in the default mode with no `--lean`; the file renamed | — |
| RL-10 | A proved theorem usable as a hypothesis | replace-lean | OPEN | `probes/p6_lemma_reuse.oak`: both rows are still decided separately | M | RL-1, N1 | as the item | — |
| RL-21 | Soundness regression corpus | replace-lean; B9 | PARTLY | Done: `TestSoundnessFalseTheoremBattery` and `TestProverFiftyRunDeterminism` on two Go paths (`54119b81f`); 49 false theorems (#903); altered evidence is rejected (`TestReplayRejectsAlteredPathAndMissingSuccessor`). Left: the `self`, `sat` and `wasm` modes and both file forms through the command; corrupted certificates against both kernels | M | SH-04 | as the item | nobody (prover input, section 4) |

### Phase D. C3: specification and induction

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C3 | Specification and induction | road map | OPEN, no owner | Nothing exists. At the tip a view parameter is `open`, a loop of more than 64 iterations is `open`, non-tail recursion is OAK-D0101, a generic theorem is OAK-V0001 (probes p3, p4a, p9r, p5) | XL | D3, D4 | the parts' criteria | nobody (prover input, section 4) |
| RL-15 | Loop `invariant` and `decreases` clauses | replace-lean | OPEN | `gauss` is `open`: "a loop may run more than 64 iterations (at n=127)" | L | RL-2, RL-10 | as the item; and `hit_is_key`, `miss_is_absent` of the binary search the prover session cannot close | — |
| RL-14 | Erased specification code | replace-lean | OPEN | A recursive value type is now refused with a diagnostic; nothing erased exists | L | RL-2, D3 | as the item | — |
| RL-16 | Generic lemmas | replace-lean | OPEN | OAK-V0001 | M | RL-10 | as the item | — |

### Phase E. C4: proofs about the implementation

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C4 | Proofs about the implementation | road map | OPEN | The rows below | XL | C2, G18 | the parts' criteria | — |
| FE-7, SH-07 | Index, exhaustiveness and loop obligations from the checker's typed terms | formal-estate, selfhost; A5; "What must be Oak", second line | OPEN | No obligation is emitted. `--sanitize=elision` keeps and asserts elided checks at run time, which is stream A's interim cover | L | N1, SH-11; stream A (A5) | each elided check, each `match` and each strict loop is an obligation decided with a certificate; an undischarged one keeps the check or fails the build; library build time rises by at most 10% | — |
| RL-17 | Pattern coverage and borrow admission checked by certificate | replace-lean | OPEN | Nothing | L each | APR items, BO-19; RL-14 for the native theorem | as the item | — |
| RL-18 | Deciders single-sourced in Oak | replace-lean | OPEN | 23 transliteration modules, 456 theorems (429 at the review); 161 Go test files read Lean text (130) | XL; L for the type lattice and extents | RL-14 | as the item | — |
| SH-18 | Dynamic exclusivity monitor | selfhost | OPEN | Nothing | M to L | — | as the item | — |
| FE-10 | Evidence statement generator | formal-estate | OPEN | No script | M | FE-4, SH-04 | the statement for a release commit is generated from that commit's run and has no row checked by Lean (K4) | — |
| WMO-1 | The kernel and the encoders are Oak source before 1.0 | road map, "What must be Oak" | PARTLY | Oak: the LRAT kernel, `lower.oak`, `cnf.oak`, the blaster. Go only: the word-level rung, checked forms, constant tables, non-literal globals, `where` types, the evidence replay | L | prover stream; N2, N3 | no settled row rests on an encoder or a checker that exists only in Go | prover session |

### Phase F. After 1.0 under the recommended answer to Q1, or owned by another stream

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C5 | Kernel and machine models | road map | OPEN | — | XL | C3, workstream E | — | — |
| RL-22 | Native soundness proof of the kernel | replace-lean | OPEN | The Lean it would retire grew: solver, CNF and LRAT went from 739 to 1,550 theorems | XL | RL-14, RL-15 | as the item | prover session adds Lean about SAT and BDD internals |
| RL-23 | Remove the Lean emitters and callers | replace-lean | OPEN | Both emitters grew | M | all above | as the item | — |
| SH-17 | Borrow checker in Oak ("What must be Oak", third line) | selfhost | OPEN | Nothing | L to XL | SH-12 | as the item | — |
| SH-14 | The unrestricted native solver completes | selfhost | OPEN | `native-solver.yml`: 7 runs, 5 queued, 1 pending, 1 failed after 1,552 minutes | L | — | as the item | — |
| SH-09 | The kernel under `--verified` | selfhost | NOT DETERMINED | No test in the tree; not run tonight | M to L | native backend | as the item | — |
| SH-12 | Linear compile time in the Go seed | selfhost; F1 | NOT DETERMINED | Stream F measures it | M | — | as the item | — |
| FE-9 | Third-party notices | formal-estate; E2, R4 | OPEN | No notice file at the root; the decoder batches carry no header | S | stream R | as the item | — |
| FE-11 | Lean toolchain upgrade rehearsal | formal-estate | OPEN | The pin is unchanged and the corpus doubled | M | D1 | as the item | — |
| FE-12 | Research estates out of the gating path | formal-estate | OPEN | One lake target; `Oak.lean` lists 555 imports | M | FE-8 | as the item | — |
| FE-13 | Clean-ups | formal-estate | OPEN | `source-byte-integration.json` still says "five existing sorry"; both dead audit files exist; `verification-poc.yml` is still opt-in; `elan` is fetched with no checksum | S | — | as the item | — |

### Open questions that wait on the owner

| ID | Question | Source | State | Decision in section 5 |
| --- | --- | --- | --- | --- |
| RL-Q1, FE-Q4 | How much of the Lean replacement gates v1.0; which estates gate a release | replace-lean, formal-estate | DECISION | D1 (Q1) |
| RL-Q2, FE-Q5, SH-Q8 | What vouches for the kernel; may its proof stay in Lean, offline | all three | DECISION | D1 (Q1) |
| RL-Q3 | Erased specification code with recursion and unbounded data | replace-lean | DECISION | D3 |
| RL-Q5, RL-Q6 | May a bounded native law replace an idealized Lean law; which model-only areas are retired | replace-lean | DECISION | D8 |
| FE-Q1 | Does a theorem assert that its body does not trap | formal-estate | DECISION | Q2; every rung does it since #1043, it needs ratifying |
| FE-Q7 | Do the `--lean` flags belong in the frozen command line | formal-estate | DECISION | D9 |
| SH-Q3 | The default mode at 1.0 | selfhost | DECISION | D5 |
| SH-Q4 | Does the Lean projection stay in Oak | selfhost | DECISION | D7 |
| SH-Q6 | Do tier-1 archives carry a prebuilt solver | selfhost | PARTLY | answered in practice by `92d24b791` for the WASI solver; SH-01 has the rest |
| SH-Q7 | Which artifact is the executable definition of Oak | selfhost | DECISION | Q16 |
| N5 | Lean about the internals of the solver | tonight's count | DECISION | D2 |
| N6 | Owners for N1 and for C3 | prover input | DECISION | D4 |

## 4. Order

### The stages, and what each needs from the prover stream

| Step | Content | Needs from the prover stream (named, not planned here) | Release |
| --- | --- | --- | --- |
| 1 | Decide D1 and D2; land RL-4 and RL-5. Until this is done every other count in this file moves | nothing | now |
| 2 | Rest of phase A: RL-1, SH-05, RL-2, RL-6, RL-19, RL-20, FE-2 to FE-6, FE-8, N7, SH-16, the wording of SH-06. All S except FE-3 and FE-4 (M); independent of one another | B5 (statuses), the G18 counters for RL-20 | RL-1, RL-2 with v0.2 (they are breaking changes, and v0.2 holds B5 and L1); the rest v0.3 |
| 3 | Phase B: state the finite laws natively (RL-11) and the library's fixed-size laws beside their packages (N4, first part); ship the solver (SH-01, SH-02) | Oak parity of the lowering (word-level forms, checked forms and `Result`, constant tables, `where` types, non-literal globals, `u128`); the control skeleton and its twin | v0.3 |
| 4 | Phase C: a certificate for every kind of verdict (N1, N2, N3), then the class per row and `--require certificate` (SH-04), then storage and the check-only run (RL-7); beside them RL-8, RL-10, SH-03, SH-08, SH-10, SH-11, RL-21 | N1 itself (the prover input lists it as unowned); B7 (caches); B9 (the corpus in every mode); G18 with the certificate rung on | v0.3 (G14) |
| 5 | Phase E: obligations from the checker (FE-7, SH-07); coverage and borrow certificates (RL-17); the type lattice and extents single-sourced (RL-18, first part); then FE-4 and FE-10 produce the statement | G18 on the build path; stream A: A5, A2, A7 | v0.4 (G15 as Q1 scopes it); the statement at v1.0-rc |
| 6 | Phase D: loop invariants and lemmas over views (RL-15, RL-10), then RL-16, then erased data (RL-14) | a SAT fallback for loops whose truth depends on data, or nothing | v0.4 if D1 takes option 2 or 3; otherwise 1.x, but started now (D4) |
| 7 | Phase F | workstream E for the machine models | 1.x, or before 1.0 under D1 option 3 |

In parallel: step 2 with everything; step 3 with step 4; N1, N2 and N3 with each other; the Go
side of FE-7 (emitting obligations) with N1; phase D with phases C and E once it has an owner.
Not parallel: SH-04 after N1 to N3 (a class with nothing behind it is only a label); FE-7's
discharge after N1 and SH-11 (the obligations are bit-level and go on every build); FE-10 after
FE-4 and SH-04; RL-19 after RL-4 and D8.

**Critical path to G14 (kernel half) and G15 under the recommended Q1:**
N1 (L, no owner) → SH-04 and RL-7 (M, M) → FE-7/SH-07 (L) → RL-17 and RL-18 for lattice and
extents (L, in parallel) → FE-10 (M). Three L and three M in sequence. Step 1 is not on the path
by size, but while it is open the path's end keeps moving.

**Totals by size**, leaf items that are not done (55; RL-17 counted twice, RL-9 inside N2):
19 S, 22 M, 2 M to L, 9 L, 1 L to XL, 2 XL. Before 1.0 under D1 option 1 (phases A, B, C and E,
with RL-18 limited to the type lattice and extents): 17 S, 17 M, 7 L and one M to L.

### What must be Oak: the smallest set for a statement that cites no external prover

| Must be Oak source | Exists at the tip | Missing |
| --- | --- | --- |
| The kernel: the check whose "yes" is the proof | RUP and LRAT check, formula binding, model admission (`lrat.oak`, `lrat_entry.oak`, `model.oak`; 393 lines) | a definition rule for diagram proofs (N1); a rewrite-step check for word-level forms (N2); a replay rule for enumeration, reachable-state closures and traces (N3; today Go, `prove/evidence.go`) |
| The encoders: what defines the formula | `lower.oak` (4,196 lines), `cnf.oak`, the blaster in `bdd.oak`, the enumerator and `explore.oak` | the Oak lowering does not take checked forms, constant tables, non-literal globals or `where` types (prover input); `u128` and the normal forms exist only in Go |
| The shell: which evidence settles a row | `shell.oak` in `--solver self` | the default mode's shell is Go and settles rows on a diagram or a normal form (D5) |
| Checkers of facts the compiler relies on | none | none need to be written if the Go checker only emits an obligation that the engine above decides (FE-7, SH-07); coverage and borrow certificates need one small checker each (RL-17) |

Need not be Oak for the statement to be true: SAT search, diagram search, the word-level
normalizer once it emits certificates, invariant synthesis (producers); the parser, the type
checker and the borrow checker (the declared boundary); the C emitter and the native generator;
the Lean emitters. Nothing in `spec/lean` is needed either: the statement says a kernel checked
each certificate and an independent checker can re-check it, and it does not say the kernel is
proved. The Lean proof of the LRAT checker stays as an anchor outside the statement (D1).

### The burn-down

The tree does not support one. There is no ledger (RL-4), and the two measurements that exist
have the wrong slope: 2,900 Lean theorems a day in, about 100 native theorems a day in, no Lean
out. The nine-to-fifteen-month estimate of the review assumed a fixed corpus of 5,086
hand-written theorems; that corpus is 10,855 two days later, so the estimate is void and I do not
replace it with another number. What can be said from the tip:

- **Capability moved faster than the review sized it.** C1's decider work, sized L, landed in two
  days in the Go lowering. Laws the review counted as needing Lean are decided in a second
  (`varint` round trip for every `u64`: 908 lines of Lean, 2,430 diagram nodes natively).
- **The limit is ownership and order, not effort.** The sessions add 320 commits a day. N1 and
  all of C3 have nobody on them. C0, which costs days, has not started.
- **Three counters replace the estimate once RL-4 lands**, printed per commit:

| Counter | `6152059b` | `98c4b0fb3` | Target |
| --- | ---: | ---: | --- |
| Hand-written Lean theorems with no native namesake (the proxy until the ledger records Oak statements) | 4,953 | 10,697 | not rising after RL-5; 0 for the v1 library packages at D1 option 2 |
| Settled rows of the native suite without a certificate, default mode | 274 of 274 | 477 of 477 | 0 (G14) |
| `P ✓` rows of `STATUS.md` that cite Lean | 96 | 96 | 0 inside the evidence statement (G15) |

## 5. Decisions needed

**D1 (Q1). How much of the Lean replacement gates v1.0.** Blocks: G15's meaning, the scope of
C3 and C4, FE-11, FE-12, what RL-5 exempts.

| Option | v1.0 requires | Cost beyond what is landed | What v1.0 can say | What is left |
| --- | --- | --- | --- | --- |
| 1. Core (the road map's recommendation) | C0 to C2, and C4 for pattern coverage, borrow admission, the type lattice and extents | 17 S, 17 M, 7 L, one M to L; critical path three L and three M | Every settled row is certified by a kernel written in Oak; removed checks and accepted matches are discharged obligations; library laws hold for every input of a fixed size where the decider settles them; nothing cites Lean | `spec/lean` stays, outside the statement and outside the release gate, with a sunset in 1.x. 10,855 hand-written theorems today |
| 2. Core and the library's laws | option 1, and a loop rule with lemmas over views (RL-15, RL-10, RL-16, the part of RL-14 that views need), and the laws of the v1 library packages proved natively | option 1 plus one L, two M and the port of at most 2,132 library theorems (5,346 less `crdt`, `intrusive` and the filters, if Q7 leaves those experimental) | as option 1, and library laws for inputs of any length | the Lean for experimental packages, the solver internals, the language models and the machine models |
| 3. Delete `spec/lean` before 1.0 | options 1 and 2, all of C3, C5, RL-18 for all 23 modules, RL-23, workstream E done first | option 2 plus RL-14 (L), RL-18 whole and RL-22 (XL each), RL-23 (M), and the retirement of every theorem; not schedulable while the corpus grows and C3 has no owner | as option 2, and the kernel's own proof is native | nothing |
| (c) of the library session. Library refinement proofs may cite Lean at 1.0 | option 1 without K4 for the library | no engineering; Lean, the extractor, two toolchain pins and a formal lane that completes stay in the release gate (FE-6, FE-8; today no push run completes) | library laws "proved in Lean over an extraction that is total where Oak traps" | G15 is not met as written, and commitment 2 changes |

Recommendation: option 1 as the gate; give RL-15 and RL-10 an owner now so that option 2's part
lands before 1.0 if it can and early in 1.x if it cannot; refuse (c).

**D2 (not in the road map; raised by the library session's section 2 and by tonight's count).
New Lean while the native stages are missing.** Blocks: RL-5, N4, the meaning of every count in
section 2.

| Option | Cost |
| --- | --- |
| (a) Keep adding Lean as the specification the native system will re-derive | As practiced: 2,900 theorems a day whose statements exist only in Lean; each must be restated in Oak (N4) before C3 can retire it; the extraction cannot say trap freedom, atomics or termination without fuel (library input, section 4; 2,448 of the 5,346 library theorems carry a fuel binder) |
| (a) with conditions: the statement and its invariants are Oak source and the Lean file proves their projection; the class has no native rung; the subject is extracted code | One Oak statement per law for the library session. In return the proof is an oracle for the native rule when it arrives, agreement is mechanical, and the ledger counts "derivation still in Lean" instead of "theorem to port" |
| (b) Stop adding Lean for the library until C0 to C2 exist | Loses the instrument that found eight contract defects this week (library input, section 3), for as long as C3 has no owner |
| (c) Let library proofs cite Lean at 1.0 | D1, last row |

Recommendation: (a) with the conditions, enforced by RL-4 and RL-5; and a stop, class by class,
at the stage where each kind of new Lean becomes debt:

| Kind of new Lean | Added since the review | Becomes debt | Why |
| --- | ---: | --- | --- |
| Hand-written model, or transliteration of Go | 623 theorems | now | It is not about the implementation; C4 replaces it with obligations and certificates, not with a port |
| Finite or bit-level fact | 859 | now | The native decider settles it; stating it in Lean is a second copy |
| Internals of the SAT search | 873 | now | SAT output is checked by two kernels; the proof guards nothing the certificate does not |
| Internals of the diagram engine | 82 | when N1 lands | Until then diagram verdicts are uncertified and these proofs carry weight |
| Linear-arithmetic glue over machine words | 1,244 | when RL-8 lands; already for what the word-level rung decides | Most of it bridges machine words to `Nat`, which a bit-precise procedure never needs |
| Library law over unbounded data (rewriting or induction), statement in Lean only | 2,463 | now | The statement has to be ported before anything can retire the proof |
| The same with the statement in Oak | 0 today | when RL-15 checks the first library law | Until then it is the way forward |
| Soundness of the kernel (LRAT, CNF) | part of 91 | not before C5; frozen, not grown | The one outside anchor (D1) |

(The kinds overlap; the counts are by class and by subject, not a partition.)

In one sentence: Lean about a model, a finite fact or the SAT search is debt today; Lean about
the library is a way forward only while its statement is Oak source and no native rule can check
it, and it stops being one the day the loop rule (RL-15) checks its first library law. For the
202 library law files already in the tree, N4 restates the v1 packages first.

**D3 (replace-lean Q3). Erased specification code.** Blocks: all of C3, the word list of RL-2.
Options: none (theorems stay executable `Bool`; no law over a loop of unknown length is ever
native); invariants, variants and lemmas over views and fixed data, with no recursive data;
erased recursive data and functions as well. Recommendation: reserve the words for the third now,
build the second first; the library's laws need loops over views, not recursive data.

**D4 (N6). Owners for N1 and for C3.** Blocks: G14, D1 options 2 and 3. The prover input lists
both as "nobody on it". Recommendation: N1 goes to the prover session ahead of further Lean about
solver internals; RL-15 with RL-10 goes to one session now.

**D5 (selfhost Q3). The default mode of `oak prove` at 1.0.** Blocks: K2, RL-8's criterion,
SH-05. Options: today's default (Go ladder, Oak diagrams, Go replay; certifies nothing); the
certificate rung by default, with the Go cross-check in CI only. Recommendation: the second, once
N1 lands; until then CI runs the suite in `--solver self` and prints the rows that have no
certificate (11 of 314 today, besides enumeration).

**D6 (SH-06). One front end on the proof path.** Blocks: the wording of three places, SH-08.
Options: the Go front end hands the engine a versioned syntax table and the Oak parser leaves the
shipped path; or both parsers stay behind a nightly differential fuzz gate. Recommendation: the
first; a second parser removes nothing from the trusted base while the compiler is Go.

**D7 (selfhost Q4, SH-13). One Lean projection.** Blocks: RL-23. `lean.oak` grew by 167 lines in
the window. Recommendation: freeze `lean.oak` now and delete it with RL-23.

**D8 (replace-lean Q5, Q6). Agreement rules.** Blocks: RL-19, the agreement levels of RL-4.
May a bounded native law replace an idealized Lean law; which model-only areas are retired, not
ported. Recommendation: yes with a recorded cutoff or use site; retire `HappensBefore`,
`MemoryOrder`, `SequentialConsistency` and `AArch64Stage2Maintenance` to workstream D or to
documentation.

**D9 (formal-estate Q7, with Q2).** The `--lean` flags and `OAK_LEAN_DIR` are not in the frozen
command line; `proved` is kept for a kernel-checked native proof; a trap refutes (Q2, which every
rung has done since #1043). Blocks: RL-1, K1. Recommendation: all three, with v0.2.

## 6. Risks and unknowns

- **The target moves faster than any stage can land.** 2,900 Lean theorems a day against a plan
  whose first step (a ledger and a rule) has not started. Every day of delay adds more than
  half of the review's whole hand-written corpus to what C3 or a sunset must absorb.
- **The new Lean is unchecked on the branch it landed on.** No push run of `formal.yml` completed
  among the last 60 on `specification`; green pull-request runs take about a day; the library
  session says its pull requests merged without a completed CI run. Whether the 17,030 theorems
  elaborate together at the tip is not known from CI and was not checked here.
- **Two items on the critical path have no owner**: diagram certificates (N1) and all of C3. The
  prover session's queue has neither.
- **The uncertified surface is growing in Go.** The word-level rung (7,053 lines of Go with
  `u128`) settles 68 of the suite's rows with no certificate and no Oak twin, and each Go-only
  capability (checked forms, constant tables) widens the gap between the two lowerings. G14 and
  "the encoders are Oak source" both get further away with each such change unless it lands with
  its certificate.
- **`decided` may freeze meaning "some engine said so".** The default mode certifies nothing, the
  JSON has no evidence field, and exit status 0 covers all of it. T1 freezes the command line
  at v0.5; B5 (v0.2) and SH-04 (v0.3) have to hold their places ahead of it.
- **The extraction's blind spots carry into any claim built on the library's Lean proofs**: it is
  total where Oak traps, it fails closed on atomics, and termination is a fuel hypothesis. A
  native loop rule has to state all three; a port of the Lean statements would not.
- **Obligations on every build** (step 5) need G18 with certificates on. In self mode two law
  files cost 29 s and 56 s today, and one row still reports a full record as a refusal.
- **A home-grown kernel with new rules.** N1 adds a definition rule and N2 a rewrite rule to a
  kernel whose only proof is the Lean proof of the RUP checker. Each new rule needs the twin, the
  corrupted-certificate corpus (RL-21) and an outside re-check (SH-10) before it settles rows.
- **Lean's own costs rise with the corpus**: `bv_decide` in 91 files and `native_decide` in 16
  (59 and 12 at the review), four `opaque` constants now in extracted modules, one toolchain pin
  untested against an upgrade, 161 Go test files that read Lean text.
- **Unknown: how much of the library's Lean the tip already decides.** Two universal laws I tried
  are decided in a second. If that holds for the fixed-size laws at large, a good part of the
  5,346 library theorems needs stating, not proving.

## 7. Done since the review

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| RL-3 | A recursive sum type no longer overflows the prover's stack | `0fb7e7e3` (the checker rejects recursive value types) | my run at the tip: `oak prove probes/p1_recursive_adt.oak` prints one diagnostic ("recursive value type Nat has infinite size"), exit 2, no Go trace |
| RL-12 | Bounded unrolling with a proved exit; `Result` and `Option` locals at the bit level | #1110, #1121, #1129 | my runs at the tip: `probes/varint64` (round trip for every `u64` over a `[10]u8` buffer, decided, 2,430 nodes, 1 s); `probes/endian64` (`u64` and `u32` round trips, 65 and 33 nodes). The suite itself states only the `u16` instance |
| FE-1 | One trap semantics across the rungs; no `proved` for a body that traps | #835, #837, #1043 | the road map's landed row for `prove-engine` F3 (re-run at `69d33c94` with a Lean 4.33.1 binary); `prove/soundness_test.go:65` and `prove/lean_evidence_test.go:30, 67` in the tree; my run at the tip: the report's two theorems (`probes/law5.oak`) are `refuted` at the trapping input with `--solver oak`, `go`, `sat` and `self`. The Lean check itself I did not run |
| "What must be Oak", fourth line | Parsing, type checking and code generation stay in Go and are the declared boundary | road map sections 1 and 4 C | the text at the tip |
| replace-lean Q4 | Obligations are quantifier-free | road map section 4 C | the design paragraph |
| replace-lean Q7 | The Sail bridges and decoder batches end with Sail | road map row E6 | the row |
| replace-lean Q8 | Speed targets | road map G18 | the gate |
| formal-estate Q2 | `proved` may not rest on native evaluation | #835 | `prove/lean.go:91-95` leaves a row open on any axiom outside the standard three |
| formal-estate Q3 | A tick on a hand-written model must say so | road map C0 | adopted as work; FE-4 itself is open |
| formal-estate Q6 | The C lane is outside the verification claim | road map section 1 | the trusted boundary names the host C compiler |
| selfhost Q1 | What 1.0 says about self-hosting | road map section 1, "What must be Oak" | the text |
| selfhost Q2 | The Go kernel stays as the twin | road map B10 | "one kernel with a Go twin" |
| selfhost Q5 | The host C compiler is in the prover's trusted base at 1.0 | road map section 1 | the trusted boundary |
| selfhost Q9 | Bounds, exhaustiveness and loop obligations gate the build | road map section 1 | the second line of the evidence statement |

Landed toward items that are still partly open (the State column of section 3 has the detail):
#888 (polynomial normal forms), #1092 (`--certify`, `--replay`, the scalar translation check),
`ce7731568` (`--json`, budgets), `54119b81f` (the soundness battery, 50-run determinism, `u128`
in Go), #849 (proof caches under `OAKCACHE`), `92d24b791` (the WASI solver in both archives),
#1083, #1121, #1129 (aggregate equality, checked forms, constant tables in the Go lowering).

## 8. Not determined

- **SH-09, the kernel under `--verified`.** No test in the tree. I did not run the build: native
  validation is excluded tonight. The program in `selfhost-strategy` finding 6 settles it.
- **SH-12, compile time of the Go seed.** Stream F measures it.
- **Whether the Lean at the tip builds.** No Lean build here, and no completed `formal.yml` run on
  `98c4b0fb3`. The count of 17,030 theorems is of declarations, not of checked proofs.
- **`lake build` time at 284,652 lines.** It was 6.6 minutes at 139,497.
- **The axioms of the 5,769 new theorems.** Static count only.
- **The share of the 5,346 library theorems the tip decides if they are stated natively.** A
  sample of fifty statements through `oak prove` would give it; I ran two.
- **Whether `crdt`, `intrusive` and the probabilistic filters are in the v1 cut (Q7).** The
  library stream's. It decides whether their 3,214 theorems are v1 claims at all.
- **Self mode on the seven library law packages.** The self path takes one file.
- **Classes of the new theorems.** The census carries the review's error of about five points a
  class; I did not re-validate it on the new files, which are mostly one style (extraction, fuel
  induction).
