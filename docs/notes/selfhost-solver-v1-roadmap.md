# Self-hosted solver v1.0: release contract and roadmap

Reviewed against `23709cd87381bb2fe03d979a67964ef83c0649c2` on 2026-10-27; second-wave changes are described below.
The commit above anchors the original inventory. The first-wave update below
records subsequent local implementation; it does not attest a final integration
SHA or green hosted CI.

This is an implementation roadmap and proposed release contract, not a claim
that the current solver is release-qualified. The machine-readable companion
is [the requirements ledger](../proofs/selfhost-solver-v1-requirements.json).
Existing normative behavior remains in [verification](../spec/125-verification.md);
[the verification chain](../spec/126-verification-chain.md) describes proof boundaries.

## Delivery order after evidence v10 (2026-12-01)

At `8ed9c788`, Oak can replay scalar proofs against checked source, rerun a
scalar counterexample in the interpreter, check a protocol induction proof,
and replay an action trace or a finite closure. Evidence v10 adds exact
unsigned byte division for runtime divisors. The 288-state two-phase-commit
fixture exercises finite closure for three participants. Its bad property
has a replayable trace. [Merged arithmetic work](https://github.com/SCKelemen/oak/pull/1176) · [Evidence contract](../spec/125-verification.md#replayable-safety-evidence) · [Protocol replay tests](../../prove/evidence_test.go)

The checked-in replay corpus covers evidence v1–v10. The next dependency
is a proof connecting the typed source reader to the clauses actually
consumed by the checker. The order below applies the existing S01–S15
gates to this baseline.

For the first release, keep exact runtime division at `u8` and use finite
closure for fixed-size array protocols such as two-phase commit. Treat
general signed or wider runtime division, array induction and proofs for
arbitrary participant counts as separate profile extensions. Each extension
needs its own source semantics, evidence and refusal cases.

| Order | Work to land | How to tell it is done |
| --- | --- | --- |
| 1. Freeze the supported profile and replay corpus (S01, S02, S10) | List the supported operations by width, signedness and trap behavior. Record the evidence kinds and versions each CLI mode can check. For v1, qualify the Oak proof engine with a versioned checked-input boundary and name the Go frontend as the source-admission dependency. | A clean checkout replays saved producer output for v1–v10 with SAT search disabled. Changed widths, guards, source hashes and missing obligations fail. Cases outside the profile have a documented outcome. The standalone Oak mode has its own results in the matrix. |
| 2. Connect source semantics to the actual CNF (S04–S06) | Start with unsigned widening, wrapping addition and comparison. Relate the checked AST and types to source values and traps. Carry that relation through term traversal, variable allocation, memo reuse, emitted clauses and the final root. Then extend it over the frozen profile. | A kernel-checked theorem for the implemented path ties an accepted proof to the original claim. The valid widening law passes, `no_wrap` replays at `4294967295`, and changing the addition width invalidates its evidence. Include a short-circuited trap to check definedness. [Widening fixture](../../prove/testdata/scalar-widening.oak) · [Existing outcome theorem](../../spec/lean/Oak/ScalarTranslation.lean) |
| 3. Qualify every verdict and protocol proof (S07, S08) | Account for folds, enumeration, BDDs and SAT separately. Replay each settled row through its declared evidence path. For induction, bind initialization, all enabled transitions and implication to the requested invariant. | The unreachable 1→3 step leaves its parent open at one case. A reachable violation replays from initialization. The three-participant fixture checks all 288 states. Removing a successor from a closure certificate or a preservation step from an induction certificate causes rejection. Run these cases in each CLI mode that advertises the capability. [Cycle fixture](../../prove/testdata/unreachable-cycle.oak) · [Two-phase commit](../../golden/quint/two_phase_commit.oak) |
| 4. Qualify failures and shipped executables (S02, S03, S09–S13) | Start malformed-input, allocation, cancellation and reproducible-build work alongside the semantics proof. Once verdict checking is complete, connect the checker entry point to each produced binary and run the whole solver on ARM64, RV64 and Wasm. | A truncated proof, exhausted budget, interrupted worker or stale cache entry cannot produce an accepted verdict. Clean builds reproduce the recorded artifact hashes. Each target executes the same positive, negative and refusal corpus with its target, backend and toolchain recorded. |
| 5. Qualify cost and publish one candidate (S14, S15) | Set per-target time and memory budgets on compiler obligations, protocol checks and synthetic SAT cases. Record solve plus replay time, proof bytes, peak memory and verdict coverage. Attach the proofs, artifacts, CI runs and remaining trust assumptions to one candidate revision. | Each required gate has reviewed completion evidence for that revision in the [requirements ledger](../proofs/selfhost-solver-v1-requirements.json). A missing target run or unexplained skip keeps the release open. |

**Replay baseline.** The CLI tests replay thirteen saved records covering all
ten evidence versions and all four evidence kinds. The v9 and v10 byte-division
records share a source file. CI checks the extra v10 preservation obligation
and rejects changed widths, guards and source hashes. The release gates still
require candidate-specific evidence. [CLI tests](../../prove_evidence_test.go) · [Mode and operation profile](../spec/125-verification.md#replayable-safety-evidence)

**Next PR.** Connect unsigned parameter, literal and widening terms from the
source reader to the existing checked word-to-bit projection. Show that each
low bit reads the declared parameter and that widening fills every added bit
with zero. Exercise the connection on actual reader output with two distinct
parameters and a nonzero high input bit. Then extend it to carries in wrapping
addition and to comparison results. [Named inputs](../../spec/lean/Oak/CNFWordInput.lean) · [Word projection](../../spec/lean/Oak/CNFWordProjection.lean)

**Experiments.** Keep vivification opt-in. The existing trial grew proofs on
all three compiler obligations and found no end-to-end speedup. Reconsider
the default after a repeatable solve-plus-replay improvement on the release
corpus within its memory budget. The mixed-width pilot already covers 2,080
width pairs. Its next experiment is one real optimizer rewrite with checked
width substitutions, a replayable offline rule proof, and a negative case
for an invalid side condition. Both experiments can proceed alongside the
release work. [Vivification measurements](../../benchmarks/solver/README.md#bounded-clause-vivification) · [Mixed-width pilot](../spec/125-verification.md#offline-mixed-width-rewrite-pilot)

## What complete means

A release is complete when an operator can reproduce and run the advertised
artifact on every supported target, submit an input in the frozen supported
profile, and trust every settled outcome within explicitly declared assumptions.
Every mandatory gate below must have reviewed evidence attached to the same
release candidate and artifact hashes. Implemented code, differential agreement,
a local theorem, and a whole executable refinement are distinct evidence.
Counting merged PRs or theorem declarations does not measure completeness.

* A positive result entails the original source claim, including hypotheses and
  trap obligations. Constants, exhaustive evaluation and BDD decisions need the
  same semantic justification as certificate-backed decisions.
* A refutation supplies source parameters that actually falsify the claim or
  trigger its specified trap. A model of an abstraction alone is insufficient.
* Unsupported input and resource failure produce an explicit refusal/open/error,
  never a settled theorem. `open` is an acceptable result: this release does not
  promise to decide arbitrary Oak programs.
* Search may remain an untrusted certificate producer. Runtime proof decisions
  must not require Go, an external SAT solver or Lean. Lean remains an offline
  proof/build dependency where declared.
* ARM64, RV64 and Wasm are the target qualification goals. Until whole-solver
  runs and artifact connections are complete, individual compiler fixtures do
  not qualify those targets for this release.

## Name the self-hosting boundary

`--solver self --cross none` currently runs the proof ladder in Oak, but the Go
frontend still validates syntax, types, borrowing and discipline before the
solver sees a private source snapshot. This is an implemented self-hosted
**proof engine**, not yet an independently self-hosted source admission pipeline.
S10 must either close that dependency or freeze an explicitly named checked-input
engine product and its producer contract. The release name and support statement
must identify which boundary is delivered. This decision cannot be silently
resolved by disabling source validation.

## Proposed source profile to freeze in S01

The implementation already covers Bool and fixed-width integers; IEEE bit
patterns and documented abstract operations; scalar leaves of records, fixed
arrays and sums; conditionals and matches; bounded/countable loops; inlined
calls; and supported local-array views. This is a starting inventory, not a
claim that every combination is admitted. S01 must enumerate exact constructs,
widths, builtin operations, limits and negative conformance cases against the
actual parser, serializer and lowering.

Unbounded recursion/loops, general heap mutation, arbitrary aliasing and stores
through views are outside this proposed v1 profile. Floating-point arithmetic
and nontrivial integer division use abstractions in some paths; positive claims
need a sound abstraction relation and negative claims need concrete replay.
Protocol exploration is finite reachable-state checking, not general temporal
logic completeness. Automatic invariant synthesis is not a release requirement.
Unknown constructs must be refused explicitly rather than approximated silently.

## Gates and current position

`in_progress` means a focused slice has an owner in this implementation wave;
it does not mean the whole gate is nearly complete. `open` may have substantial
existing implementation. No gate is marked complete, and this snapshot makes
no claim about fresh CI execution.

| Gate | Required outcome | Status | Depends on |
| --- | --- | --- | --- |
| S01 | Supported semantics and release contract | in_progress | — |
| S02 | Checked serialized input | in_progress | S01 |
| S03 | Allocation and ownership failures | in_progress | — |
| S04 | Source-to-term refinement | open | S01 |
| S05 | Global CNF state invariants | in_progress | S02 |
| S06 | Whole term-to-CNF composition | open | S04, S05 |
| S07 | Authority of every verdict path | in_progress | S04, S06 |
| S08 | Source counterexample reconstruction | open | S04, S06, S07 |
| S09 | Runtime failures and resource limits | open | S02, S03, S07 |
| S10 | Self-hosted admission boundary | open | S01, S02, S04 |
| S11 | Checker executable refinement | open | S07 |
| S12 | Whole solver target qualification | open | S09, S10, S11 |
| S13 | Reproducible bootstrap and artifacts | in_progress | S01 |
| S14 | Performance and search quality | open | S09, S12, S13 |
| S15 | Acceptance composition and release ledger | open | S01, S02, S03, S04, S05, S06, S07, S08, S09, S10, S11, S12, S13, S14 |

## Acceptance evidence and remaining work

### S01: Supported semantics and release contract

**Exit:** Freeze input/source profile, trap and hypothesis semantics, outcome vocabulary, resource policy, runtime dependencies and target list; link positive and negative conformance cases.

**Current:** Planning contract added; source fragment is implemented but no versioned conformance profile is qualified.

**Starting evidence:** [`docs/spec/125-verification.md`](../../docs/spec/125-verification.md), [`docs/spec/126-verification-chain.md`](../../docs/spec/126-verification-chain.md).

### S02: Checked serialized input

**Exit:** Validate framing, dimensions, indices, operand references, graph order, widths and spans before consumers; malformed/truncated/adversarial inputs must fail closed.

**Current:** BDD/CNF shape and independent variable-map admission now reject duplicate active leaf/select IDs and CNF tag-bit IDs. The normal solver stream validates headers, exact EOF and file/theorem/variant/name framing before dispatch. Standalone SAT checks exact byte and clause framing, literal ranges and the arena footprint before search. Repeated literals are normalized against the declared variables. The standalone CNF reader checks the exact problem length, layout footprint, clause-region header and end of input before lowering. Live storage/layout and source correspondence remain open.

**Starting evidence:** [`prove/solver/driver.oak`](../../prove/solver/driver.oak), [`prove/solver/lower.oak`](../../prove/solver/lower.oak), [`solver_input_admission_test.go`](../../solver_input_admission_test.go).

### S03: Allocation and ownership failures

**Exit:** Every allocation failure schedule must return a non-authoritative failure, avoid null ownership/dereference, release each successful allocation once, and clear stale verdicts.

**Current:** Shell/certificate and normal stream allocations are guarded with cleanup; stream coverage includes 1024 failure masks. Cancellation polling skips null ownership and retries unavailable advisory polls. The standalone SAT reader covers all eight allocation failure masks. The standalone CNF reader covers all sixteen masks through SAT model reporting and returns UNKNOWN if it cannot persist a requested proof record. Parser/serializer internal allocations and formal lifecycle composition remain open.

**Starting evidence:** [`prove/solver/shell.oak`](../../prove/solver/shell.oak), [`prove/solver/certify.oak`](../../prove/solver/certify.oak), [`lrat_lifecycle_test.go`](../../lrat_lifecycle_test.go), [`solver_allocation_test.go`](../../solver_allocation_test.go), [`cnf_allocation_test.go`](../../cnf_allocation_test.go), [`solver_allocation_failure_test.go`](../../solver_allocation_failure_test.go).

### S04: Source-to-term refinement

**Exit:** Compose checked source semantics with generated terms, including path hypotheses, traps, widths, signedness, aggregates, calls and loop limits for the frozen profile.

**Current:** Lean proves value and reachable-trap agreement for unsigned
widening, wrapping addition, comparisons and guarded assertions. Formal CI
checks the terms from the Go reader against an independent projection of
the checked AST on the widening laws, all sixteen operand-width pairs and
a short-circuited assertion. The full frozen profile remains open.
[Semantic proof](../../spec/lean/Oak/ScalarSourceTerms.lean) · [Correspondence tests](../../asm/scalar_source_lean_test.go)

**Starting evidence:** [`prove/solver/tree.oak`](../../prove/solver/tree.oak), [`prove/solver/syntax.oak`](../../prove/solver/syntax.oak), [`prove/solver/lower.oak`](../../prove/solver/lower.oak).

### S05: Global CNF state invariants

**Exit:** Establish initialization, freshness, memo/unique reuse, bounded probing and refusal invariants for the actual mutable state and all node constructors.

**Current:** Bounded probing has 16 audited closures. CNFTable adds six audited closures preserving the table/live-node bijection and count frontier across actual fresh allocation and reuse. Semantic key uniqueness, extracted initialization, concrete layout separation and whole traversal remain open.

**Starting evidence:** [`prove/solver/cnf.oak`](../../prove/solver/cnf.oak), [`spec/lean/Oak/CNFNodes.lean`](../../spec/lean/Oak/CNFNodes.lean), [`cnf_nodes_test.go`](../../cnf_nodes_test.go).

### S06: Whole term-to-CNF composition

**Exit:** Prove actual term traversal and root obligations preserve satisfiability and justified constant outcomes, including hypotheses, traps and resource refusal.

**Current:** Local gates, folds, obligations, layouts and buffer readback are proved; whole traversal composition remains open.

**Starting evidence:** [`prove/solver/cnf.oak`](../../prove/solver/cnf.oak), [`spec/lean/Oak/CNFObligation.lean`](../../spec/lean/Oak/CNFObligation.lean).

### S07: Authority of every verdict path

**Exit:** Account for constants, exhaustive evaluation, witnesses, BDDs and CNF certificates; only checked sound evidence may settle a row, and contradictory evidence must leave it open.

**Current:** Go cross-check response admission now requires complete, unique rows before evidence is accepted. This covers --cross go; --cross none and whole verdict-path semantic composition remain open.

**Starting evidence:** [`prove/solver/shell.oak`](../../prove/solver/shell.oak), [`prove/solver/certify.oak`](../../prove/solver/certify.oak), [`clause_agreement_test.go`](../../clause_agreement_test.go), [`spec/lean/Oak/LRATRecordSoundness.lean`](../../spec/lean/Oak/LRATRecordSoundness.lean), [`spec/lean/Oak/SATModelSoundness.lean`](../../spec/lean/Oak/SATModelSoundness.lean), [`prove_rows_test.go`](../../prove_rows_test.go).

### S08: Source counterexample reconstruction

**Exit:** Every reported refutation reconstructs typed source parameters and replays the original claim or a trap under its hypotheses; abstract-operation assignments alone cannot refute it.

**Current:** CNF models are checked; end-to-end source reconstruction and abstract-operation replay require qualification.

**Starting evidence:** [`prove/solver/model.oak`](../../prove/solver/model.oak), [`prove/solver/lower.oak`](../../prove/solver/lower.oak), [`docs/spec/125-verification.md`](../../docs/spec/125-verification.md).

### S09: Runtime failures and resource limits

**Exit:** Exercise budget exhaustion, timeout, cancellation, worker death, short or failed I/O and stale output; all outcomes are bounded, correctly classified and preserve evidence rules.

**Current:** Budgets and cancellation exist; systematic failure matrix remains open.

**Starting evidence:** [`prove/solver/shell.oak`](../../prove/solver/shell.oak), [`oaksolver.go`](../../oaksolver.go).

### S10: Self-hosted admission boundary

**Exit:** Either qualify a Go-independent checked-source admission path or explicitly ship a checked-input engine with a versioned producer contract; never label Go frontend validation as fully self-hosted source admission.

**Current:** Self mode has no Go proof decisions with cross none, but Go syntax/type/borrow/discipline validation is mandatory.

**Starting evidence:** [`prove_cmd.go`](../../prove_cmd.go), [`docs/spec/125-verification.md`](../../docs/spec/125-verification.md).

### S11: Checker executable refinement

**Exit:** Connect complete checker entry, control flow, loops, memory accesses, allocations and FFI assumptions to the actual artifact for each claimed target.

**Current:** Selected native bodies, guards, calls and loads are covered; the complete executable chain is open.

**Starting evidence:** [`docs/spec/126-verification-chain.md`](../../docs/spec/126-verification-chain.md), [`lrat_native_test.go`](../../lrat_native_test.go).

### S12: Whole solver target qualification

**Exit:** Run required whole-solver acceptance on ARM64, RV64 and Wasm artifacts; fail on missing runners, skipped required cases or unintended C fallback; record target/toolchain identity.

**Current:** The standalone SAT solver and LRAT checker run as a WASI Preview 1 command built through the C backend. The WASI test checks a model, replays a proof in Go and Oak, and rejects invalid input. Full source-prover target qualification remains open. [Build and run the WASI command](../../tools/solver-wasi/README.md).

**Starting evidence:** [`spec_solver_test.go`](../../spec_solver_test.go), [`.github/workflows/ci.yml`](../../.github/workflows/ci.yml), [`.github/workflows/formal.yml`](../../.github/workflows/formal.yml).

### S13: Reproducible bootstrap and artifacts

**Exit:** Pin source, compiler, proof dependencies, flags, target and artifact hashes; reproduce from a clean checkout and reject corrupt/stale cache entries.

**Current:** Solver and generic build caches now use compiler content identity, digest-verified artifacts and atomic publication. Stable storage between lookup and use remains assumed; nonhermetic headers/libraries/subtools, authenticated artifacts and reproducible release bootstrap remain open.

**Starting evidence:** [`oaksolver.go`](../../oaksolver.go), [`spec/lean/lean-toolchain`](../../spec/lean/lean-toolchain), [`go.mod`](../../go.mod), [`oaksolver_cache_test.go`](../../oaksolver_cache_test.go).

### S14: Performance and search quality

**Exit:** Define representative deterministic workloads, per-target memory/time budgets and regression thresholds; publish decided/open coverage and distributions at the release SHA.

**Current:** Five deterministic formulas exercise the standalone SAT solver on hosted ARM64, native ARM64 and WASI. Each run checks its model or certificate. The ARM64 measurements include a CaDiCaL comparison and four peak-RSS cases. Whole-solver target budgets and release thresholds remain open. [Samples and reproduction](../../benchmarks/solver/README.md).

**Starting evidence:** [`solver_bench_test.go`](../../solver_bench_test.go), [`docs/notes/selfhost-performance-2026-10.md`](../../docs/notes/selfhost-performance-2026-10.md).

### S15: Acceptance composition and release ledger

**Exit:** Attach reviewed evidence and successful required runs to one release commit and artifact set; all mandatory gates close with declared assumptions and no unexplained skips.

**Current:** This ledger records requirements and gaps; it is not evidence of a release passing them.

**Starting evidence:** [`docs/spec/126-verification-chain.md`](../../docs/spec/126-verification-chain.md), [`.github/workflows/formal.yml`](../../.github/workflows/formal.yml).

## First parallel implementation wave

| Owner lane | Gate slice | Change boundary | Integration evidence |
| --- | --- | --- | --- |
| Allocation failures | S03 | Shell and certificate allocations/cleanup | Inject each failure schedule; no stale verdict or null owner |
| Input validation | S02 | Serialized-input admission | Malformed framing/count/reference corpus and valid-input parity |
| CNF probing | S05 | Unique/memo table lookup | Saturated table termination and fail-closed outcomes |
| Verdict checks | S07 | Go driver evidence admission | Forged/conflicting response tests; preserve valid outcomes |
| Cache integrity | S13 | Solver build cache | Content identity, tamper rejection and clean rebuild tests |
| Release contract | S01, S15 planning | This document and requirement ledger | Exact gate IDs, dependency graph and source links |
| Integrator | Cross-lane | Extraction, combined regression runs and PRs | Review, reconcile shared changes, normal merge, record exact SHA |


### Implementation waves

Wave one merged as [PR #798](https://github.com/SCKelemen/oak/pull/798),
commit `f48c27623857e5355ce864149af199fb35ec80d8`. On 2026-10-27, its 13
non-opt-in workflows had succeeded, including [CI](https://github.com/SCKelemen/oak/actions/runs/39620406293)
and [Formal Verification](https://github.com/SCKelemen/oak/actions/runs/39620406206).
The opt-in verification experiment was skipped.

Wave two adds the following locally integrated slices. These are not completed
release gates or a claim of hosted-CI success for the new candidate.

| Gate | Second-wave implementation and evidence | Remaining boundary |
| --- | --- | --- |
| S02 | Normal stream header/body/EOF framing; exact variable-map duplicate and tag-bit rejection; `solver_stream_admission_test.go`, `solver_input_admission_test.go` | Live storage/layout, source correspondence, dedicated SAT/CNF modes |
| S03 | Ten normal-stream allocations checked across 1024 failure masks; null cancellation poll safely skipped and retried | Parser/serializer internals and formal lifecycle composition |
| S05 | Six audited CNFTable closures preserve table/live-node bijection and count frontier across extracted fresh/reuse branches | Semantic key uniqueness, extracted initialization, concrete layout separation, traversal |
| S13 | Generic buildcache compiler content identity, digest manifests and atomic publication; corruption/concurrency and actual CLI tests | Nonhermetic headers/libraries/subtools, lookup/use storage assumption, release bootstrap and authenticated artifacts |

Variable-map validation uses constant scratch space and bounded radix partitions.
It can rescan the input quadratically in large cases and repeats while a scheduled
first term remains paused. Cancellation polling bounds responsiveness; the observed
65,536-ID test is regression evidence, not a general performance qualification.
No formal semantic theorem is claimed for the new input validators.

The parent gate statuses remain `in_progress`, and `completion_evidence` stays
empty. Final PR metadata records the candidate tree and exact validation results.

These are bounded increments, not six promises to finish the entire corresponding
gates. Each lane owns separate files and a worktree. Shared workflow, extraction,
Lean import and proof-ledger changes pass through the integrator. The existing
A01 architecture, A02 kernel boundary, A03 target interfaces, A04 typechecking
and A05 CI/benchmark/ledger efforts are dependencies to consume, not inventories
to recreate. If A05 lands a canonical ledger, import these stable S01–S15 IDs
there rather than maintain competing release truth.

After this wave, prioritize source/term semantics and global CNF state (S04/S05)
so whole-CNF composition (S06), verdict authority (S07) and counterexample replay
(S08) can close. Runtime failures and reproducibility can proceed alongside
those proofs. Native checker refinement (S11) and required whole-solver target
runs (S12) then supply artifact evidence; performance qualification (S14) uses
those actual artifacts. S15 composes the evidence only after its prerequisites.

## Tracking and completion rules

For each merged increment, record its PR/commit, exact validated commands and
outcomes, affected gate, assumptions and remaining exit criteria. A passing
slice does not automatically mark its parent gate complete. Completion evidence
must identify the release commit, target/artifact where relevant, proof/test
results and reviewer assessment; evidence from an earlier SHA requires an
explicit compatibility review or rerun. Required jobs may not silently skip.

The JSON file is a requirements snapshot, deliberately separate from executable
proof certificates. Its `evidence_paths` locate existing implementation and
proof work; they are not test-run attestations. `completion_evidence` is empty
until a gate's full exit criteria are met. Do not infer readiness from the
number of rows, PRs, or tests. A release review must reconcile this contract
with the actual required CI matrix and published artifacts before setting
`release_ready` to true.
