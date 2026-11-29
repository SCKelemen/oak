# Type system: v1 correctness and performance gates

Audit started 2026-10-08. Source baseline: `specification` at
`8735623eb6902b41d3516113bba9053e076031d0`. Initial implementation PR: #684.
This is an audit and proposed acceptance plan, not a claim that the complete
language, checker, self-hosted toolchain, or machine-code path has been proved.

## Release contract

For the admitted v1 language, acceptance by the production checker must imply
well-typed elaboration under the declarative typing, ownership, effect, and
representation rules. Well-typed execution must preserve those invariants and
not get stuck on a type/authority error, under explicit runtime, unsafe/FFI,
and platform assumptions. Divergence and specified traps are not silently
reclassified as type errors or proved absent. Both ARM64 and RV64 require the
representation and compilation refinements below; a frontend proof alone is
not a proof of either executable.

Performance is objective-relative: check time, proof time, peak memory,
incremental latency, and generated-code cost must be measured separately.
A synthetic speedup does not establish that the type system is optimal.

## First patch: constructor-complete inference traversal

At the baseline, `typechecker/hm.go` traverses records, functions, arrays,
and generic applications but omits unions, intersections, narrowed ADT type
arguments, buffer/atomic element types, and foreign-function signatures in
several variable walkers and in substitution. At the type-engine API boundary,
these omissions can hide occurs-check cycles, leave variables unsubstituted,
and lose monomorphic dependencies. Each constructor still needs a source-level
reachability assessment: a representable Go type object is not automatically
an admitted Oak source type.

The patch covers those constructors in substitution and shares a local,
iterative, identity-based graph walk across occurs checking, variable
collection, instantiation, and monomorphic lookup/marking. It preserves
constructor metadata and avoids persistent caches over mutable solutions.
Nominal declaration metadata, such as interface method scopes, is not treated
as a child of an inference type use.

A small-signature fast path uses local stack storage and a bounded identity
set, spilling to a map for larger graphs. Graph nodes are not revisited.
Anonymous record traversal is sorted; declared field order is retained.
This is not a general cycle-safe substitution implementation: the traversal's
visited set must not be mistaken for a proof that arbitrary cyclic substitution
maps are valid or that `Substitution.Apply` terminates on malformed inputs.

Committed regressions cover eleven constructor cases, 121 mixed-nesting
combinations, substitution composition and metadata preservation, fresh
instantiation, monomorphic dependency propagation, shared graph traversal,
record order, early stopping, small-set/stack spill, and nil walk inputs.
These are tests, not machine-checked soundness proofs.

## Validation and measurement boundary

An isolated Go 1.23.2 linux/amd64 harness ran the exact new
`type_variables.go` traversal with simplified surrounding type adapters.
The original traversal file was checked against its Git blob hash before the
small-signature revision. Traversal-only tests (including 121 nested pairs),
spill tests, and race runs passed locally. The harness deliberately does not
implement or validate production substitution, generalization, elaboration,
or backends. It is not a full-repository test and is not checked in as one.

Local traversal microbenchmarks used two 100 ms samples per case on an AMD
EPYC 9V74 host. The comparator reproduces the baseline collection algorithm
with the same adapters. Approximate ranges from that run:

| Shape | Baseline collection | Revised collection | Interpretation |
| --- | ---: | ---: | --- |
| One binder | 49-50 ns | 33-36 ns | Fast path helps. |
| Small function signature | 53-55 ns | 61-64 ns | Small remaining overhead. |
| Unshared depth-8 binary tree | 23-25 us | 68-69 us | About 3x slower; visited-set cost. |
| Shared depth-12 function DAG | 48-49 us | 0.48-0.52 us | Repeated graph expansion removed. |
| Shared depth-16 function DAG | 736-741 us | 1.53-1.66 us | Adversarial sharing improves substantially. |

Do not extrapolate these numbers to compiler throughput, proof throughput,
self-hosted execution, ARM64, or RV64. Non-shared tree regressions are explicitly
retained in the benchmark suite. Production profiles must decide whether the
representation, memoization, or walk implementation needs another revision.

Required integration commands, not claimed completed by the local harness:

```sh
go test -race ./typechecker
go test ./compiler -run '^TestE2EStdlibRing$' -count=1
go test ./typechecker -run '^$' -bench 'TypeVariable' -benchmem -count=5
```

The exact PR head must also pass applicable normal compiler, library, resource,
and formal checks before merge. Consult live CI, not this document, for status.

## Remaining work, in dependency order

### T1. Separate identity, unification, and value-flow compatibility

Audit `typechecker/typechecker.go`, `hm.go`, `lattice.go`, and
`lattice_identity.go` with minimal API and source regressions. Specific inspected
sites: `FunctionType.Equals` and `unifyFunction` do not compare `Variadic`;
`RecordType.Equals` handles empty records before its nominal-struct check;
`Unify` uses the broader `Equals` compatibility relation as an early success.
Do not label every site a source-level exploit without demonstrating reachability.

Define and test distinct relations for strict type identity, inference
unification, semantic inclusion, value assignability, record-shape satisfaction,
and representational equivalence. Representation equality never grants nominal
identity, write authority, stronger alignment, or an unproved refinement.
Cover open/closed records, narrowed variant/parent direction, module-qualified
names, phantom states, spans/views, and variadic signatures. Preserve explicitly
intended compatibility rules while removing inappropriate inference shortcuts.

### T2. Binder-scoped generalization and instantiation

Audit `findFreeTypeVars`, `extractBoundTypeVars`, and
`quantifiedSubstitution`. The baseline still stores quantified names in schemes
and finds environment exclusions by names even though substitutions use binder
pointers. Establish the intended free-variable-of-environment rule by binder
identity; do not accidentally re-generalize an environment variable or conflate
distinct same-spelling binders. Preserve quantified versus free variable scopes.

Retain effect/authority value restrictions through aliases, closures, matches,
and higher-order calls. Failed checking attempts must roll back all tentative
specializations. Successful equations must compose consistently and keep
escaped monomorphic dependencies closed. Constraints must be discharged at
every supported instantiation boundary, not merely transported as metadata.

### T3. Complete source-level typing and authority matrix

Add acceptance/rejection cases spanning ADT constructors, GADT branch-local
refinements, exhaustiveness, records, generic constraints, integer widths and
literals, refinement construction/erasure, array lengths, ownership modes,
mutable storage, aliasing, effects, unsafe/FFI, and host capabilities.

Prohibit authority creation through subtyping or container conversions.
Invalidate extent/alignment facts after relevant writes and calls. Type safety
must include storage lifetime and initialization, not just expression tags.
Semantic inclusion in `any` or a union is not permission to silently box,
allocate, invent a tag, or change the calling convention.

### T4. Prove the core and refine the actual checker

Define the admitted core, elaboration, environments, substitutions, heap/store
invariants, and allowed effects. Prove substitution and scope preservation,
algorithmic acceptance soundness, preservation, and progress modulo specified
outcomes. Scope any completeness claim to a stated decidable fragment.

Connect the production checker implementation to those judgments, including
parsing of annotations, constraint discharge, error propagation, and caches.
Existing lattice-subsystem proofs must not be presented as a full language
soundness proof. Tests, model proofs, and implementation refinements need
separate evidence entries and explicit assumptions.

### T5. Optimize the measured bottlenecks for self-hosting

Profile bootstrap and eventual Oak checkers on the compiler, prover, and stable
stdlib corpus. Compare cold/warm checking, allocations, memory, and pathological
inputs; retain negative cases so a faster checker cannot merely skip checks.

Candidate architecture: immutable interned type constructors with compact
TypeIds; separately mutable inference variables with level/occurs invariants
and rollback; shared DAG substitution with identity-aware memoization; compact
work queues and visitation storage. Interning must include nominal identity,
parameters, phantom/state markers, authority, and representation-relevant facts.
Never intern distinct unsolved variables merely because their labels match.

The existing lattice normalizer distributes intersections over unions into DNF.
Measure clause growth; use checked fast paths and bounded symbolic algorithms
before eager expansion becomes an adversarial compile-time problem. A budget
exhaustion is a diagnostic/unknown result, never a successful subtype judgment.

Cache keys must include every semantic dependency: source/import revisions,
resolved binders, solver/substitution epoch or immutability boundary, live facts,
feature profile, and target layout where relevant. Check invalidation and
rollback against an uncached reference. Do not introduce memoization across
mutable inference states without that argument.

### T6. Self-hosted agreement and ARM64/RV64 refinement

Implement the same checking contract in Oak, with independent declarative
reference checks and differential tests against the bootstrap implementation.
Agreement alone does not establish correctness if both share the same bug.
Measure and prove the memory/arena algorithms used by the Oak checker itself.

Carry typed/authority evidence into SemIR and through specialization,
optimization, representation lowering, and runtime interfaces. For each target,
prove preservation of integer semantics, layouts, tags, alignment, calling
conventions, ownership-relevant memory behavior, and emitted operations.
Connect this to assembler encoding, linker relocations, startup, and final bytes.
ARM64 and RV64 are both release gates, not interchangeable evidence.

## Completion record

For each v1 feature retain: normative rule; accepting and rejecting examples;
Go implementation; Oak implementation; proof theorem and assumptions; SemIR
obligation; ARM64 obligation; RV64 obligation; regression suite; benchmark;
and exact-commit CI evidence. No feature is labelled fully proved while one of
its required links is only a test, a TODO, or an unchecked assumption.

## Specification branch review, 2026-11-28

Reviewed the Go frontend at `619b62a3d68cd4a906b87934539fea65926dd280`.
The findings below concern parsing, value assignability, and the authority to
read, write, pass, or return borrowed storage. The T1–T6 release contract
above still has open obligations.

Several October findings already had repairs on this branch. Function equality
and unification compare variadicness. Record unification checks nominal and
row boundaries before its general compatibility shortcut. Inferred schemes
carry quantified binder identities and exclude the environment's free binders
by identity. Explicit legacy schemes can still instantiate by name. The
existing binder, record, pattern-analysis and generalization suites run with
the new regressions.

### Findings and repairs

| Area | Behavior observed at the baseline | Regression coverage |
| --- | --- | --- |
| Test discovery | Go compiled 17 parser tests and 47 type-checker tests into the packages as ordinary functions. None ran under `go test`. | Renamed their files to end in `_test.go`, updated obsolete syntax and expected judgments, and made parser success a prerequisite for type-checker rejection fixtures. The suites exercise ADTs, constructors, unsigned literal limits, interfaces, assignment and lattice laws, among other rules. |
| Grammar | A positional match with a long first arm could cross the 512-token search limit and be parsed as the wrong form. Each probe had also rescanned the same prefix. The documented match arrow disagreed with the compatibility corpus. | A single cursor scan finds the separator and respects nesting, trivia and statement boundaries. A 300-argument first arm exercises the former limit. Canonical arms use `=>`. The parser also accepts the existing `->` spelling. |
| Declaration and record grammar | Fixed lookahead in function types, records, generic heads, parameter lists, callable definitions and selective imports made the parse depend on width or intervening comments. A same-line parenthesized ADT payload could be parsed as a second statement. | These decisions now stop at grammar delimiters or EOF. The real parser handles a record member with 2,100 parameter types and declarations with 4,100 comments. Constructor declarations accept `Some: T`. Writing `Some(T)` in a declaration gets a payload diagnostic. A parenthesized expression on the following line remains a separate statement. |
| Type and module boundaries | Bracket access on a record or ADT and dot access on an array could enter the wrong typing rule. A final field store bypassed the opaque-module check used on reads. | The checked projection suite covers both punctuators. The module suite attempts both a read and a write through an imported opaque record. Record diagnostics print declaration order, or sorted field names for unordered shapes. |
| Writes through projections | A store to a field of a view element could bypass read-only authority. A nested store to a borrowed owner could be checked as a read. A field label could also be mistaken for a use of an unrelated owner with the same name. | Source tests cover fields, array elements, index reads, writes through a span, a suspended field span, and restoration of access on leaving the block. |
| Calls and lifetimes | A conditional binding could lose its backing owner. Passing a named span twice could duplicate writable access inside a callee. Global summaries missed reads under a span and some record writes under a view. | A local conditional holds loans on all possible sources. A writable result suspends every candidate span until the binding leaves scope. The checker enforces simultaneous argument exclusivity and transitive global access summaries while call loans are live. Source tests cover direct, nested and retained arguments, overlapping and disjoint spans, and local escape. |
| Region arithmetic | A zero-length interval could mask overflow in the other interval. | Both endpoints must validate before using the empty-interval rule. The Go cases run in both operand orders and include the signed 64-bit boundary. |
| Assignment cost | The normal value-assignment path could distribute intersections over unions merely to recheck an exact-identity or bottom guard. | Removed that redundant call. Identity, bottom, widening and rejection retain separate regression coverage. The standalone inclusion algorithm remains available. |

`compiler/frontend_projection_test.go` uses actual Oak source and
`Compilation.Check`. The parser, type and borrow unit suites also test their
individual phases. The distinction matters because source desugaring and
recorded expression types determine which checking rule runs.

### What Lean establishes

| Theorem | Scope and assumptions |
| --- | --- |
| `Oak.MatchLookahead.route_arm`, `skip_interior` and `skip_leading` | For token streams with balanced groups, an outer pipe after the first atom selects positional arms. An outer arrow or semicolon ends that search. Inner separators, arbitrarily many ordinary tokens, leading pipes and trivia preserve the decision. The model takes token classes after layout as input. The Go suite checks those classes with the real scanner and cursor. |
| `Oak.BorrowStateRefinement.projectedWrite_iff_writable` | For every finite path of fields and owned, view, or span elements, the Boolean store-permission decision agrees with the inductive authority judgment. The Go elaborator must classify the path correctly and the independent live-loan check must admit the access. The theorem uses no axioms. |
| `Oak.Reborrow.choice_suspends_and_restores` | For a finite list of distinct candidate spans, successful reservation denies direct parent use to every candidate. Releasing all the children recovers the exact vector of prior states. The Go checker must identify every possible source and attach the child loans to the correct scope. The theorem uses `propext` and `Quot.sound`. |
| `Oak.ReborrowRefinement.regionsOverlap_invalid_left` and `regionsOverlap_invalid_right` | An invalid interval conservatively conflicts on either side, including against an empty interval. For valid known bounds, `regionsOverlap_eq_false_iff_disjoint` gives the exact half-open disjointness rule. The proofs use standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. |
| `Oak.GlobalBorrowEffects.merge_covers`, `reachable_covered` and `call_respects_live_loan` | Merging two summaries covers precisely the union of their accesses. If the checker records each direct access and reaches closure over the actual call edges, every access reachable along a finite call chain respects an admitted caller loan, including through cycles. The call theorem uses `propext`. Resolution of the production call graph and direct effects are premises. |
| `Oak.TypeLatticeRefinement.representation_guard_elides_dnf` | Skipping DNF preserves the result when every successful representation guard denotes bottom or semantic equality. This reuses the existing completeness proof for the lattice. Connecting each production type constructor's identity test to that premise is a separate obligation. The theorem uses `propext` and `Quot.sound`. |

The pinned Lean 4.33.1 build checked 29 jobs across these modules and related
results for binder identity, generalization barriers, record unification,
pattern coverage, resource flow, escape, extents, literals and alignment.
The nine new or directly relied-on judgments inspected with `#print axioms`
have no `sorryAx` dependency. A full build of the pinned Lean library also
completed all 431 jobs. That build exposed a repeatable SAT timeout in the
existing 32-bit remainder lemma in `Oak.StrengthReduction`. Its proof now
uses the natural-number modulus/mask identity for an in-range shift and the
bit-vector zero-divisor semantics for an out-of-range shift. The original theorem statement is proved for both cases.

### Verification

The formerly dormant advanced negative fixture now checks eight type errors individually. Its two grammar errors run in the parser suite.

The two source-level projection and call suites run 37 cases. On a clean
checkout of the baseline, 26 of those cases fail their expected verdict or
diagnostic. All 37 pass after the changes. The opaque-module suite separately
checks field assignment from outside the defining module.

The intrusive-list transfer trace previously passed one writable cursor
twice. The source is now rejected by the exclusivity rule. The library still
returns `SameList` for distinct cursors with equal IDs. The trace exercises
that runtime result and checks both cursor states after rejection. A separate
compiler regression exercises the compile-time diagnostic for self-splice.

Generated text-literal arrays carry a compiler marker. Source code can only
obtain a read-only view of this hidden storage. Its presence therefore does
not turn every unknown callee into a potential writer of literal data.
User-declared globals still receive the conservative unknown-call treatment.

For global effects, an independent reachability oracle checks the Go
propagator on all 512 directed three-function graphs with two global owners
and both read and write accesses. Separate Oak source tests reach a global
writer through mutual recursion.

A 227-test compiler selection ran across borrowing, projections, regions,
syntax, patterns, interfaces, resources and standard-library programs. Of
these, 220 passed on the first sweep. The intrusive transfer trace passed
after the fixture repair above. Six host or opt-in cases skipped. Four RV64
execution tests require QEMU, one assembly comparison requires Linux/amd64
and one Wasm timing test requires explicit opt-in. Both the Node-based Wasm
region loop correctness test and a separate opt-in timing run passed.
After optimizing summary propagation, the focused compiler and extraction
suites passed again, including the compiled
Oak/Lean comparison. All 83 Go packages compiled with their tests. Go vet
passed for the frontend and compiler, and the Lean proof-bundle custody tests
passed.

A separate compiler-wide `go test -short` reached its 50-minute package
timeout. It exposed two alignment tests that join writable spans and an
inline-slice fixture that kept a view live across an overlapping write.
The checker now suspends both alternatives of the writable join, and the
fixtures express the borrow scopes their operations require. All three
tests passed on rerun, as did the RV64 loop-verdict test executing when
the timeout fired. The full compiler test suite remains unverified.

A second selection covered 168 additional compiler tests, including generic
specialization, type inference, closures, ADTs, effect rows, resource
reassignment and syntax. All 168 passed. The two long literal tests ran with
short mode disabled. The protocol record-payload test compiled the Oak
program and ran the generated model through TLC 2.19.

The race detector passed across scanner, AST, layout, parser, type checker,
borrow checker, resource flow, SemIR and discipline. The parser and type
checker also passed ten consecutive runs. Downstream checks passed for the
interpreter, lowering, module loader and language server. The full Lean
standard-library extraction comparison ran the compiled Oak implementation
and its Lean counterpart on the same deterministic corpus and compared their
output line by line.

```sh
go test -race ./scanner ./ast ./layout ./parser ./typechecker ./borrowchecker ./resourceflow ./semir ./discipline
go test ./compiler -run 'TestCheckedProjectionAuthority|TestCheckedGlobalBorrowAcrossCalls|TestE2EModulesOpaqueProjectionRejected'
go test ./compiler -run 'TestLeanStdlibExtract|TestLeanStdlibFaithful'
(cd spec/lean && lake build)
```

### Measurements

Go 1.27.3 on darwin/arm64, Apple M5 Max. Each assignment figure is the median
of five 150 ms benchmark samples. The product contains ten two-alternative
unions under an intersection. Each timed iteration checks the expected answer.

| Assignment decision | Baseline | Reviewed change | Allocations per decision, before → after |
| --- | ---: | ---: | ---: |
| Widen `u8` to `u32` | 142 ns | 14.1 ns | 4 → 0 |
| Reject product as `u32` | 119 µs | 10.0 ns | 2,119 → 0 |
| Accept bottom as product | 158 µs | 10.1 ns | 2,117 → 0 |

For the positional match scanner, `BenchmarkPositionalMatchLookahead`
measures repeated decisions over a warmed token cursor. Five 120 ms samples
gave medians of 1.40 µs → 0.248 µs for 8 arguments, 81.2 µs → 2.29 µs for
64, and 690 µs → 4.95 µs for 192. Both versions allocated zero bytes in this
scan. Parsing and building the token buffer are outside this measurement.

For borrow checking, `BenchmarkBorrowCheckCallChain` starts with a parsed
and typed chain. Each run checks the complete borrow phase and verifies the
expected result. The callee writes a global. A caller's local view either
borrows independent storage or conflicts with that write. Propagating
changed summaries only to their callers trades auxiliary memory for time.

| Call depth and expected result | Baseline → revised time | Baseline → revised allocated bytes |
| --- | ---: | ---: |
| 8, accepted | 45.6 µs → 38.5 µs | 14,022 → 14,697 |
| 8, rejected | 52.5 µs → 37.2 µs | 14,981 → 15,640 |
| 128, accepted | 2.32 ms → 0.508 ms | 188,916 → 226,581 |
| 128, rejected | 1.62 ms → 0.610 ms | 190,073 → 227,733 |

The existing `BenchmarkCompileWithSyntaxWalk` measures a warm compile from
package loading through C source emission. Five paired samples alternated
baseline and revised binaries, with three compilations per sample and
`-test.cpu=4`. The table gives medians from the run after removing the
declaration and record lookahead limits.

| Package | Baseline → revised time | Baseline → revised allocated bytes | Baseline → revised allocations |
| --- | ---: | ---: | ---: |
| JSON | 777 ms → 783 ms | 268,402,234 → 268,442,509 | 979,189 → 979,053 |
| Strings | 504 ms → 526 ms | 186,670,085 → 186,698,968 | 486,134 → 486,207 |

Compilation allocated about 40 KB more for JSON and 29 KB more for strings.
An earlier five-pair run on the same shared host measured 1.81 s → 1.73 s
for JSON and 1.04 s → 0.954 s for strings. The direction changed between
runs. In the later run the baseline JSON samples ranged from 767 to 840 ms,
and revised strings samples ranged from 496 to 919 ms. These measurements
quantify the allocation cost while leaving the whole-compiler timing effect
unresolved. The unchanged baseline also emitted JSON C sources of both
510,430 and 510,748 bytes across runs. Reproducible C emission remains a
separate verification obligation.

To reproduce the measurements, run the following on each checkout. Copy the
three new benchmark functions into the baseline checkout to compare revisions.

```sh
go test ./borrowchecker -run '^$' -bench '^BenchmarkBorrowCheckCallChain$' -benchmem -benchtime=150ms -count=5
go test ./parser -run '^$' -bench '^BenchmarkPositionalMatchLookahead$' -benchmem -benchtime=120ms -count=5
go test ./typechecker -run '^$' -bench '^BenchmarkValueAssignability$' -benchmem -benchtime=150ms -count=5
go test ./compiler -run '^$' -bench '^BenchmarkCompileWithSyntaxWalk$' -benchmem -benchtime=3x -cpu=4 -count=5
```

### Remaining correctness and performance obligations

1. **Prove the source-to-core boundary.** Connect token layout, parsing,
   desugaring and type/region side tables to a declarative core. The
   positional match proof assumes balanced token groups. Prove that the
   production scanner and layout phase supply the promised token classes
   and that parsing preserves the source grammar on every admitted program.
2. **Connect inference to evaluation.** Prove substitution, scope preservation,
   constraint discharge and sound generalization against the checked language.
   Complete preservation and progress for expressions and a heap with live
   owners. State the allowed traps and foreign contracts explicitly.
3. **Prove loan tracking across composition.** Connect named places, calls,
   aggregate fields, joins, lexical release and global summaries to a store
   invariant. Current regressions exercise real programs. The projected-write
   and interval proofs assume their input paths and owners have already been
   identified correctly. Local choices conservatively retain every candidate
   owner. Some safe block results and choices that require tracing
   pattern-bound sources are rejected.
4. **Bound worst-case work.** The standalone DNF inclusion API can still
   expand exponentially. Each finite call-summary entry can grow twice, from
   absent to read to write. Measure nested parser lookahead, dense recursive
   graphs, memory peaks and incremental
   latency on a representative corpus before setting a frontend budget.

### Follow-up on returned match payloads

At `40d236d3`, a function could match a variant carrying a view of a local
array in one arm and a variant carrying a parameter view in another. When
both arms called their payload `v`, the checker attributed both returns
to the last scrutinee it visited. Renaming one binding changed the verdict.
A later, unused local payload could also cause a valid return to fail.
Separately, slicing an owned array copied into a payload binding could
return a view of the callee's stack.

The return checker now resolves each payload use in its lexical scope and
follows the selected variant and record fields. It distinguishes a copied
array from an array field reached through a caller's descriptor. Eight of
the 15 return-origin regressions had the wrong verdict on the baseline,
including a return from the wrong one of two caller regions at the same depth.

Shadowing could also erase a live outer loan. Once the arm ended, the
checker admitted a write to an array that an outer view still observed.
The checker now keeps shadowed descriptors and their reborrow edges live
under private names until the arm ends. When a payload binds the scrutinee's
own name, the type checker preserves the payload's type and the C emitter
captures the scrutinee before declaring the payload. All 23 source cases
pass. The C executable and interpreter each select bytes 17 and 25 from
the two arms of a match over `Boxed[Packet[R]]` and recover the original
view after an inner binding of the same name ends.

In `spec/lean/Oak/ReturnedMatchBorrow.lean`, `eval_origin` proves the
computed set includes every owner that evaluation can select in the modeled
fragment. `admitted_owner` proves each selected owner belongs to the
signature's allowed set. Given that these owners outlive the callee,
`accepted_return_wf` proves returning the descriptor preserves the existing
escape model's live-loan invariant. `rename_owners`, `rename_child` and
`restore_renamed_loans` establish that renaming live descriptors preserves
their owners, preserves suspension under injective renaming and restores
the original loan graph on applying the inverse. The compiler and the executable
Lean rule agree on 32 generated return-origin programs. A proof that arbitrary Oak syntax,
types and match projections lower to this model remains open.

The following medians cover five alternating baseline and revised samples
on an Apple M5 Max, with four logical CPUs and 200 ms per benchmark.
Both revisions checked the same pretyped trees. Times vary on this shared
host. The 128-arm case allocated 15,257 additional bytes per check and
made 111 fewer allocations. Functions without region returns skip the
return-origin traversal.

| Borrow-check workload | Time per check, baseline → revised | Bytes per check, baseline → revised | Allocations, baseline → revised |
| --- | ---: | ---: | ---: |
| 2 sibling match arms | 9.9 → 9.2 µs | 9,640 → 9,400 | 100 → 102 |
| 32 sibling match arms | 54.1 → 58.0 µs | 37,960 → 41,376 | 430 → 411 |
| 128 sibling match arms | 214.9 → 237.0 µs | 128,584 → 143,841 | 1,486 → 1,375 |
| 128-function scalar chain, local | 239.3 → 219.2 µs | 226,561 → 213,889 | 2,006 → 1,747 |
| 128-function scalar chain, store | 222.0 → 209.2 µs | 227,556 → 214,880 | 2,024 → 1,765 |

A separate 128-arm case that shadows a live outer view on every arm
took 282.3 µs, 149,144 bytes and 1,760 allocations on the revised checker.
The baseline loses the outer loan on the first arm.

Run `go test ./borrowchecker -run '^$' -bench 'Benchmark(ReturnedMatchBorrow|BorrowCheckCallChain)$' -cpu=4 -benchmem -benchtime=200ms -count=5`
with the same benchmark on both revisions to repeat the comparison.

One backend gap remains reproducible on both revisions. A generic variant
carrying a view directly, such as `Boxed[View[u8,R]]`, passes source
checking. The C backend cannot specialize this argument shape and emits
`OAK_UNRESOLVED_VARIANT`, which Clang rejects. The runtime test uses a
named region-carrying record as its generic argument. Direct-view cases
exercise source checking and the Lean correspondence.
