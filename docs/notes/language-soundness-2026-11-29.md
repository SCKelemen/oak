# Language soundness review, 29 November 2026

This review tracks the meaning of an Oak program through the frontend, the checker, execution, and the evidence attached to a proof verdict. The review started at specification commit `b1bf37ab`. The comparison host was an Apple M5 Max running Darwin/ARM64, with Go 1.27.3 and Lean 4.33.1. The source tree pins its Lean toolchain.

## What the proofs cover

| Boundary | Checked property | Assumptions and implementation check |
| --- | --- | --- |
| Result provenance | A descriptor selected from several inputs retains a permitted owner after aliasing and nested result selection. | `Oak.RegionResultOrigins` models source provenance. Compiler tests check returned descriptors, aggregate fields and caller diagnostics. |
| Buffer custody | A successful abstract check rules out a use or move of an already moved outer buffer in the control model. | `Oak.BufferCustodyControl.no_custody_fault` covers sequences, nondeterministic choices, loops and breaks. The Go checker is compared with independently enumerated reachable states in 432 generated examples. |
| Scalar typing and discharge | The supported scalar elaborations preserve their fixed-width interpretation. Discharge of a disjunction preserves evaluation of its potentially partial left operand. | `Oak.ScalarElaboration` and `Oak.RefinementGuard` cover the rules they state. Integration cases inspect the checks produced by the implementation and evaluate their results. |
| Operand order | When deferred reads stay stable across later successful captures, staged operands return source-order values and preserve state, including the state at the first trap. | `Oak.OperandSequencing.correct` is parameterized by the actions and their stability. Executable regressions cover scalar, aggregate, atomic and SIMD examples. |
| Bounded quantifiers | Nested guarded loops and a short-circuit traversal of the lexicographic product have the same result and final state for every finite domain, initial state and body action. | `Oak.QuantifierExecution.correct` permits observable state changes and traps. The interpreter and C are checked on visit order, short circuiting, exits and enclosing storage. The pure symbolic rule has a separate admission check. |
| ARM64 arithmetic leaves | Twelve specific source programs and their complete emitted arithmetic leaf objects execute the expected operation on every pair of inputs at the specified width. | `Oak.AArch64ScalarLeaf` covers addition, subtraction, multiplication, AND, OR and XOR at 32 and 64 bits. The theorem states entry, image loading and alignment premises. Object changes are checked against the proof inputs. |
| Signed compare flags | Signed LT, GE, GT and LE computed from subtraction flags agree with two’s-complement ordering at every bit width. | `Oak.AssemblerSemantics` derives this from the sign and overflow cases. It replaces sixteen fixed-width native-evaluation dependencies on the path to scalar elaboration. |
| Nested ARM64 calls | The 45-step execution of a pair of linked functions gives the specified result for every 32-bit input and restores x19 through x29, LR, SP and the return PC, and preserves every byte outside its 208-byte stack footprint. | `Oak.AArch64NestedCall` takes arbitrary initial registers and stack bytes subject to its image, alignment and non-wrapping premises. A Go bridge checks the proof against 156 actual linked Darwin ARM64 bytes. |
| Compiled witness batches | Each witnessed theorem ran and returned true. An observed failure identifies the false row, and encoding a first-failure index in the exit status is exact through 255 rows. | `Oak.WitnessEvidence` uses the extracted classifier. The driver must return the first failing index on normal exit. |

The model theorems quantify over their stated semantics. A proof about arbitrary model inputs alone does not establish that arbitrary Oak source elaborates to the model. The native leaf proofs connect particular source and object artifacts. The complete parser, type checker, optimizer, assembler, executable loader, external C toolchain and unsafe/FFI behavior do not have a single end-to-end theorem here.

## Findings exercised through the compiler

- A returned view could lose one of its possible backing owners when bound to a local. Aggregate fields could acquire their loans twice or in a different order from the source. The checker now preserves the alternatives and acquires fields once in written order.
- Lexical shadows, machine overflow and partial expressions could invalidate the premises for skipping guards. The frontend now retains widths, definedness and scope at the affected checks. Names for package functions, receiver methods and generic instances must identify their source declarations.
- An ownership move could be accepted on successive loop iterations. The checker now joins reachable branch exits and validates repeated visits, including quantifier bodies. An exclusive borrow also constrains a load or store inside a quantifier or its callee.
- Native inlining could read a caller variable after its later argument changed that variable. A SIMD store could use an index modified by its value expression. Cross-backend regressions observe ordinary in-range results of 11 and 42. They execute the verified Mach-O programs as well as comparing interpreter and C results.
- A machine exit status could wrap at theorem 256 and falsely witness a batch. Protocol induction labels could acquire evidence for a different row. Evidence now checks the bounded batch exit, the source declaration, the generated obligation and the reachability conditions relevant to the verdict.
- Reordering a finite quantifier body can change its result when the body writes an outer variable or another assignment would trap. The symbolic prover admits an order-independent fragment. Other cases use executable semantics within their supported budget.

- C and Oak disagreed on the Darwin ARM64 calling convention for a nested record containing two floats. The physical Clang-to-Oak call returned the smallest positive f32 in place of 7. Recursive aggregate classification now delegates homogeneous floating-point shapes to the compatible path. The tests exercise both register directions and mixed-field counterexamples.
- A loop return could execute deferred actions in the wrong order or include a registration that control never reached. The fix passed 80 compiled and interpreted combinations. `Oak.DeferredExit` proves the selected trace is the reached registrations in reverse order, including nested frames.
- In a match used as an operand, generated C could evaluate a scalar scrutinee twice or omit an entire tagged-union value. The regression checks the observed call count, the selected payload, and skipped and taken effects in a Boolean expression.
- The finite evaluator could mask an out-of-width shift count. Real solver exits, complete SAT assignments and partial or conflicting status lines also needed checks before they could support a verdict.

## Measurements

Measurements compare the relevant change with its parent or the stated base. CPU and allocation measurements cover distinct workloads. The host ran other jobs during this review, so small wall-clock differences require particular care.

| Workload | Before | After |
| --- | ---: | ---: |
| Check numeric kernels, bytes allocated | 575.8 MB | 302.3 MB |
| Check time simulator, bytes allocated | 522.3 MB | 316.2 MB |
| Check record with 128 borrowed fields, median | 21.68 ms | 0.55 ms |
| Check one returned view with 128 alternative owners, median | 0.33 ms | 0.50 ms |
| Sequence 1,024 pure operands, median | 2.242 ms, 2,051 allocations | 0.029 ms, zero allocations |
| Exact f32 dot product, 4,096 elements | 2.904 ns/element | 1.244 ns/element |
| Exact f64 dot product, 4,096 elements | 3.483 ns/element | 1.320 ns/element |
| Interpreter, first u16 quantified input decides | 560 µs, 65,540 allocations | 281 ns, 5 allocations |
| Interpreter, last u16 quantified input decides | 6.59 ms, 2.62 MB | 4.90 ms, 1.60 MB |
| Interpreter, nested u8 quantifiers | 5.40 ms, 515 allocations | 5.09 ms, 15 allocations |
| Prepare 512 unrefined laws | 183 ms, 874,636 allocations | 129 ms, 346,760 allocations |
| Check 16 structural generic specializations | 1.116 ms, 249,738 bytes | 1.373 ms, 250,283 bytes |
| Prepare 128 unrefined laws | 19.1 ms | 19.4 ms |
| Validate a 4,096-variable SAT model | 951 µs, 1.281 MB | 787 µs, 0.990 MB |

The quantifier timings are medians of eight alternating pairs. Each binary ran the same Go benchmark harness on the same host.

The SAT watch policy retains the existing search order for short clauses and uses a circular search for wide clauses. A uniform policy exhausted the proof budget on the 6,442-clause regression. The corrected policy produced a checked certificate within that budget. Three pigeonhole inputs produced identical proof bytes before and after in every timing pair. The largest produced 89,976 additions and 80,473 deletions. Median CPU times across eight measured pairs were 797.85 ms before and 788.36 ms after. The smallest went from 6.18 to 6.26 ms. The full timing series and certificate hashes are in `benchmarks/solver/width-aware-watch-2026-11-29.json`.

The dot-product comparison used 11 alternating samples, 4,096 calls per measured run and bitwise comparison of the outputs. Host C measured 1.185 ns/element for f32 and 1.283 for f64. The command below reproduces the native workload. It requires a supported ARM64 host.

```sh
go run ./benchmarks/native/exact_fma -workload dot -n 4096 -calls 4096 -samples 11 -out /tmp/oak-dot.json
```

## Reproducing finite checks

The solver differential compares the Go and self-hosted implementations with a finite oracle. Its original campaign had 256 seeds, 4,352 laws and 201,654,272 concrete assignments. Both implementations agreed on the truth of every closed verdict. The report retains open rows separately. A lack of disagreement in a finite campaign gives evidence only over the generated inputs.

An independent 4,096-formula campaign checked 2,523 satisfying assignments against their clauses. The Go and Oak LRAT kernels accepted all 1,573 UNSAT traces and rejected all 99 traces substituted onto satisfiable formulas. Four sampled one-conflict runs returned Unknown.

The scalar differential emits Oak kernels and an independent C ABI driver around expected results computed with Python integers. It compares full-width words across the checked interpreter, compiled C and linked ARM64 objects. Signed division uses truncation toward zero. The generator includes minimum signed words, nonzero divisors, width-limited shifts and explicit bit reinterpretation. Each JSONL row retains native diagnostics, including the form of evidence the compiler reported.

```sh
python3 tools/scalar_differential/sweep.py --profile narrow --seed 61000 --batches 1024 --output /tmp/oak-narrow.jsonl
python3 tools/scalar_differential/sweep.py --profile wide --seed 81000 --batches 256 --output /tmp/oak-wide.jsonl
(cd spec/lean && lake build)
```

In the narrow profile, seeds 61000 through 61684 each supplied 128 oracle rows, for 87,680 checked input cases. A short host-process deadline interrupted 109 original batches. Each of those inputs was replayed from its retained source and expected rows. The replay grouped independently renamed kernels in packages of eight seeds and checked all 13,952 input cases through the interpreter, C and linked ARM64. The wide profile supplied 31,360 full-width cases across 98 seeds, beginning at 81000.

The parser/type-checker fuzz target ran for 45 minutes and completed 9,288,133 executions. A race-enabled run over ten packages recorded 3,050 passing tests and subtests with three skips. These counts describe measured runs on review snapshots. Generated tests, model proofs and the final integration runs have different coverage.

## Integration coverage

The first review merged into `specification` at `22df3437` in PR #835 after a 443-target Lean build. Three C match cases initially exceeded a shared compilation and execution deadline. Every captured binary returned 42 when compiled and run independently. The combined six-case test also passed after compilation and execution received independent deadlines.

The full Go suite on an intermediate snapshot was retired after it reproduced the SAT budget failure and the match-test deadlines. Subsequent runs verified those fixes. Dedicated package, hardware, fuzz, race, proof and differential results above identify the checks performed.

## Follow-up on region paths and proof assumptions

At `5c64c5db` the checker rejected a region-preserving identity through
20 record layers or two nested generic boxes. It also accepted a region
signature whose visible view field hid a second, untrackable array of
views in a generic payload. The compiler regressions check both identity
functions, rejected local owners and the distinction between an array of
bytes and an array of views.

The field-path enumerator and Lean's finite shape model agree on 36
instantiations. A separate reachability oracle exhausts 12,288 rooted
three-record graphs, including cycles with outgoing paths to borrowed
storage. The Go checker also agrees on all 12,288 roots with a single
execution of Lean's finite-graph solver. Lean proves the solver finds a
descriptor exactly when a finite path reaches one, including in cyclic
graphs. Additional theorems cover path membership, type-argument
substitution and convergence of monotone transfers. A general proof that
the Go traversal and its generic cache satisfy the transfer hypotheses
remains open.

| 128 possible owners | Before | After |
| --- | ---: | ---: |
| Returned view, median time | 194 µs | 126 µs |
| Returned view, bytes per check | 459,009 | 276,696 |
| Returned record, median time | 261 µs | 194 µs |
| Returned record, bytes per check | 514,194 | 335,817 |

The comparison used ten alternating pairs on the same Apple M5 Max,
1,400 checks per sample and two Go scheduler threads. The inputs were
parsed and typed before timing. The binaries used `5c64c5db` and
`b7a79683`. Earlier measurements used different snapshots and host loads.

```sh
go test ./borrowchecker -run '^$' -bench '^BenchmarkRegionResultOrigins$/(view|record)/^128$' -benchtime=1400x -benchmem -cpu=2
```

Two 15-node record graphs test recursive storage queries. Each record
has two edges to the same child. The last record points either to itself
or to the root. Across five paired runs, median time fell from 5.43 ms
to 3.45 µs and from 5.13 ms to 3.16 µs, respectively. Allocations fell
from 32,771 to nine in both cases. An independent synchronous oracle
agreed on all 96,000 queried states of 12,000 generated recursive pairs
of generic definitions (53,219 borrowed, 42,781 owned). The number of
possible borrow-presence vectors still grows exponentially with the
number of generic parameters. Field-path enumeration has a 65,536-node
budget. When it reaches the limit, borrow-free storage can still be
recognized, and a partial list of borrowed paths is never accepted.

The Base64 and temporal proof changes preserve the signatures of 59
public declarations. Before the change, 29 depended on a total of 26
distinct native-decision axioms. Their replacements use only standard
Lean axioms, and ten declarations require no axioms. The two ISA modules
that timed out during the earlier review also rebuilt successfully with
their original sources.

Across five alternating single-threaded elaborations per version, the
decimal calendar proof fell from 3.057 s to 1.210 s and signed periods from
1.078 s to 0.722 s. Base64 rose from 14.314 s to 16.689 s as its round-trip
theorem shed 13 native-decision axioms. The four measured compiled Lean
modules together fell from 24.56 MB to 9.89 MB.

## Follow-up on expression returns

The final hardware run covered 46 source cases with early returns from
scalar expressions, aggregate initializers, variant payloads, indexed
reads, slices, stores and loop conditions. Each checks both the function
result and its effect trace. A separate workload checks all 256 branch
combinations in a three-element array followed by an indexed store and a
loop guard. It compares a Go reference with the checked interpreter,
optimized C and a mixed Darwin ARM64 executable. In the mixed executable,
both the 256-case function and its driver were compiled as C. An
instrumented link counted 54 calls to the Oak ARM64 trace helper after
sharing the continuations, down from 162.

Of the 46 subject functions, ten had proven Oak native bodies, four
had trusted native bodies and 32 used the C fallback. Five dynamic scalar
functions also ran in a verified Mach-O and against an independent Clang caller. Three standalone
aggregate or field-store programs ran on two inputs each as verified
Mach-O executables. A Clang caller also linked directly to the verified
array-return function and received `[3,39]` and `[10,11]` for its two
inputs. Measuring the early-return initializer and call
operand on an Apple M5 Max gave medians of 3.14 and 3.18 ns/call. The
corresponding explicit guards took 2.04 and 2.32 ns/call.

Lean proves value, early-exit and trace preservation for an arbitrary
operand list and for every finite loop unrolling. These theorems use the
`Oak.ReturnValues` expression model. The compiler regressions check
concrete source programs through to execution. Another trace theorem
proves that saving a Boolean discriminator and evaluating only its selected
arm's leading exit guards preserves returns, tail values and effects.

On the 256-input workload the compiled C function shrank from 836 to
472 bytes of ARM64 machine code. Across eleven interleaved samples its
median runtime increased from 2.514 to 2.827 ns per input. The parser's
growth regressions cover arrays, records and inferred functions at widths
2, 4, 8 and 16. With seven independently branching scalar array operands,
normalized syntax fell from 10,991 bytes to 1,329 bytes. Continuations can
still expand exponentially when non-scalar or inferred operands declare local values before their return
guards. A record with six such fields produced 16,604 bytes of normalized
syntax, up from 172 bytes for one field.

A captured record field now receives its declared type in standalone
and imported nominal records, generic instantiations, assignments,
ordinary named calls and function results. The checker retains fixed-width
integer range diagnostics. Contextual record construction also now emits
a typed C compound literal when a return or assignment needs a C
expression. Compiler-generated names keep their identity across module
qualification. Tests cover source names that resemble those temporaries
and package-reserved spellings.

Explicit array element types and lengths survive early returns through
blocks, match arms and nested arrays. The checker rejects a three-element
result where two elements were declared. Fully untyped function literals now keep a return inside the
correct function in the interpreter. The C backend still lacks support
for those literals even when the body has no early return.


Across 16 packages, 3,875 Go tests and subtests passed. The five skips comprised
the opt-in golden writer, one official memory-model check requiring herd7,
and three RISC-V checks requiring a cross-compiler. Separate runs passed
141 compiler tests and subtests and 85 root-level certificate, solver and
witness tests. All 86 Go packages compiled. The race-enabled parser,
typechecker and borrowchecker passed. A 60-second frontend fuzz run
completed 1,111,156 executions. A build from an empty Lean cache passed
452 jobs, and the combined proof tree passed all 456 jobs after upstream
additions.

## Follow-up on borrow presence, theorem execution and native stores

A sealed sum can hide its constructors and still store a view. The checker
now carries the checked payload table into the sealed type. An unannotated
forwarder for a sum containing `[]u8` receives the same escape diagnostic
through a sealed or transparent import. The owned-payload controls pass.

`Oak.BorrowSources.solve_exact` proves that a finite unfolding with stored
borrows has a witness in the all-owned binding or in one singleton binding.
This bounds the number of nominal borrow contexts for an arity-`k` sum by
`k+1`. The production Go implementation agreed with the executable model on
1,568 decisions over 196 mutually recursive generic graphs. A mutation
that always selected the first parameter failed this comparison. On a
12-parameter recursive permutation with no stored borrow, median query time
fell from 1.637 ms to 8.079 µs and allocations fell from 31,462 to seven.
With a stored parameter the same query fell from 65.2 µs to 6.5 µs. These
are medians of nine alternating runs of 80 queries per process.

Nested returns after arm-local declarations now share the continuation when
the guard is a literal or a stable Boolean parameter. Each executed path
retains its declarations, loan origins, and side effects.
`Oak.ReturnValues.factorLocalGuards_correct` proves the transformation for
the trace model. With eight independently guarded fields the parser emitted
one final consumer and 1,987 normalized bytes, down from 256 consumers and
82,231 bytes. Median parse time fell from 204 ms to 0.54 ms and allocated
memory fell from 81.9 MB to 0.55 MB. The original lowering remains available
for mutable and effectful guards, where independent operands can still
produce exponential output. The frontend also keeps distinct type facts for
generated blocks and scalar expressions that share a source token. In the
regression, both the interpreter and compiled C produce effect traces 35,
12 and 45 on the normal, early-return and alternate paths.

The proof deciders now retain traps on reached constant-folded shifts,
preserve index and scrutinee effects, and use the checked width for compound
integer operands. The standalone Oak solver merges each branch's writes
alongside its result. Its snapshot table grows by 128 KiB per lowerer.
An unmergeable conditional write through a caller-owned span leaves the
standalone theorem open. A 64-element dynamic lookup fell from 110 to 61 µs
and from 1,161 to 519 allocations after type inspection stopped executing
the index. Checking a previously omitted constant shift trap added about
0.65 µs and five allocations in the lowering microbenchmark.

The self-hosted solver used to decide that arrays of 65 elements were equal
after comparing only their first 63 elements. The regression now refutes
that claim at the final element, field and variant payload. The new cursor
reuses its frame for the last child, including a tested chain of 70 records.
`Oak.AggregateEquality.root_exact` proves complete traversal for every
reported verdict in the cursor model. Exhausting the implementation's
bounded stack leaves the obligation open. Floating record fields and
active sum payloads now use IEEE equality in the interpreter and solver.
The tests exercise NaN and both signs of zero.

Production Go and compiled Oak now validate live hint IDs even on a
tautological LRAT addition. Lean checks the liveness rule on the extracted
Oak loop and the existing proofs of propagation soundness and scratch
restoration. The production Go checker also consumes DIMACS fields
incrementally and takes ownership of its parsed clauses. On a 4,096-variable
implication chain, nine alternating runs gave median checking times of
741 and 603 µs. Allocations fell from 16,436 to 8,242.

On ARM64, a sliced view must check an index against its own length before
translating it to an offset in the owner. `Oak.Extents.checkedSubviewIndex_exact`
proves the high-word check, relative bound and final 32-bit addition give the
mathematical owner offset for every valid view. A negative machine control that
traps at a valid subview index now receives a mismatch. Native indexed
stores retain source order when evaluating the receiver, index and value.
On a physical Darwin/ARM64 host a signed index of -2 traps for both a load
and a store on a span of length 4,294,967,295. Index zero returns 42 in
generated C and the verified native object. The native verifier's existing
contract compares results and effects where Oak returns and requires a
source trap for each machine trap. Checking that the machine also traps
on every source-trapping input is a stronger obligation.

Stable local store operands also allow the compiler to inline the final
helper calls in the 256-mask return fixture. Across two independent sets
of 11 interleaved physical runs the median fell from 3.967 to 3.613 ns/mask
and from 3.533 to 3.240 ns/mask. All 256 results and effect traces matched.
The measured driver was C in the mixed ARM64 build. The linked driver
shrank from 472 to 420 bytes and made no helper calls in this fixture.

Call liveness now follows receiver, index, value order. A native
receiver failure occurs before a calling subscript mutates shared memory.
The physical successful control increments the same counter exactly once.
The existing slot-bound and nested-loop elision checks still demand the
original number of redundant checks removed. The stage-two replica exercises
the resulting register lifetimes through a calling index.

Two profile limits were also reproduced on the clean specification branch.
Loading a measured global needs the C startup path. The Darwin fixture now
checks refusal from the all-native linker and runs the same system-linked
image with defaults (40), valid overrides (84), and an invalid override
that aborts before main. At `8027e22e` the verifier lacked the guarded
induction summary for the SIMD search helper `literal_at`, and the
assertions in `TestE2ENativeLiteralsVerdicts` failed.

## Follow-up on finite proofs, scalar storage and guarded calls

The Go finite prover could certify that a scalar view of a record with two
byte fields was always empty. Its record enumerator omitted field order. It
could also omit the only inhabitant of a unit payload. The regressions
compare the interpreter with compiled C, refute the empty-view theorem and
verify declaration order over all 65,536 byte pairs. A record literal still
evaluates each initializer in source order. The evaluator places the results
in declaration order for a subsequent storage read.
`Oak.SolverDomain.decode_encode` and `decode_in_range` prove coverage and
the rank round trip for the mixed-radix model, including empty factors and
zero-field records.

Compiled witnesses keep calls to the original `main` intact through a
separate `--entry` driver. The Go and self-hosted drivers also preserve
parameter bindings and stop on the first failing valuation, including when
a later valuation would trap. The selected-entry executable was exercised
on Darwin/ARM64.

A writable cast could turn a field refined to positive bytes into an
unrestricted byte span. Either cast could reveal a public opaque record's
fields. The checker now enforces representation visibility,
base scalar targets, and base fields for writes. A read can erase a field
refinement. The review retained the base-target rule adopted in #876.
`Oak.ViewRefinement.scalar_base_cast` proves that every field can flow to
a base read and that two-way flow at a base target requires a base field,
under all interpretations of the refinement names.
`scalar_flat_fits` and `scalar_flat_get` prove the u32 result-length guard
and each row/lane read for every fixed-width row projection.
The C tests exercise writes into the original storage, checked descriptor
length, base alignment, and a zero-length control. The generated Lean for
read-only casts models logically aligned storage. Writable aliases and C
pointer provenance are outside that proof.

The interpreter and C now agree on high-word `u128` patterns and contextual
literal widths. `Oak.ArithmeticRefinement.U128` proves literal matching,
carry and borrow in the two-word model. The Go implementation agreed with an
independent arbitrary-precision oracle on 9,442 boundary and randomized
arithmetic results. The arithmetic correspondence assumes the specified
semantics of Go's word primitives.

| Measured workload | Before | After |
| --- | ---: | ---: |
| Enumerate an eight-Boolean record, 256 values | 107.9 µs, 1,584 allocations | 40.9 µs, 778 allocations |
| Interpret the checked `u128` branch-and-add workload | 928 ns, 22 allocations | 410 ns, 6 allocations |
| ARM64 rotate by a named constant, per call | 0.764 ns | 0.650 ns |
| ARM64 variable `u16` right shift, per call | 1.263 ns | 1.019 ns |

The record figures are medians of nine alternating samples, 300 enumerations
per sample. Allocated memory fell from 205,873 to 99,521 bytes. The `u128`
figures are medians of eight interleaved samples. Under concurrent load the
unchanged `u64` control also moved from 567 to 495 ns. The ARM64 measurements
are from twelve interleaved runs of 32 million calls on the review host. For
28 functions the instruction text shrank from 736 to 696 bytes. Executing
the C and verified object versions produced 580,672 correct result checks
and 26 expected traps. `Oak.Shifts.shr_zero_extend` establishes when the
post-shift mask can be omitted.

Generated C again uses the checked word packs in the JSON reader. The
sequencer keeps the lanes together and evaluates their first offset at
Oak's arithmetic width. A wrap from the greatest `u32` to zero reads the
first byte. `Oak.ViewRefinement.pack_bounds_iff` proves the packed guard
accepts exactly when every modular lane index is in range. A source call
through a function pointer also retains its complete C declarator across
self and mutual tail backedges.

Across nine alternating samples on the review host, the median time to
scan a 19-digit unsigned JSON integer moved from 8.79 to 8.31 ns. Each
sample parsed 1,024 distinct inputs 3,000 times through a separately
compiled C bridge. Every magnitude and the accumulated sum were checked.

The ARM64 verifier accepted two machine-only traps on paths where Oak
skipped a call or never entered the loop. The regression for one rotated
loop passed 342 sampled inputs before the fix. Both negative controls
now prevent a `Proven` verdict. The verifier also checks callee traps in
the induction phase where the calls execute. In the trap model,
`Oak.TrapDomainAdmission.guard_coverage` proves the case-split admission
rule and `admit_extra_machine_entry` accounts for the extra header.
`Oak.Uninterpreted.instantiate_shared` justifies abstracting a shared
expression under a fresh universally quantified input. The selector and
Go-to-model translation remain implementation assumptions.

The complete literal-scanner gate proved the 3-, 13-, and 32-loop
functions, including `step_first`, `count`, and `find_from`. Its isolated
cache run took 176.45 s cold and 7.63 s warm on this host. An earlier
version of the guarded proof search was stopped after 11 min 49 s. The
timings include the entire gate.

The real-thread increment stress fixture occasionally exhausted its
linearization search budget even when hundreds of other histories showed
the lost update. An independent check for two completed increments with
the same return value can decide those histories. The kernel proves
`Oak.Linearizability.duplicate_increment_refutes` from the sequential
counter model. The fixture continues to require a counterexample found by
the generic search and a verdict for every round.

An ordinary loop header could change a loop-carried value where a proof
treated the condition as a pure test. At input 1,234 the Oak program
returned 1,235 and the assembled ARM64 returned 1,233. Nineteen concrete
inputs had agreed. The verifier now declines induction for that pair.
The same machine code paired with the read-only source still proves.
Concrete unrolling evaluates the header on each iteration. The updated
verdict cache invalidates earlier induction results. The literal scanner
passed again in 151.05 s with an empty cache after the header fix.

The stage-two page-table test now proves all eight native units and runs
the resulting executable to exit 42 on Darwin/ARM64. On one worker the
previous proof search took 334.24 s and left two units unproved. The same
gate took 23.53 s after factoring the shared expression and preserving its
high bit. A separate run on the combined branch took 62.91 s. The
pool-store change removed three instructions from a 36-instruction case.
`Oak.BitwiseCanonical.comparison_and_high_mask` covers masking a comparison
result. An arbitrary 64-bit value retains its top bit.

### Checking source before inlining

A direct call could supply the same writable span for both parameters.
The source checker rejected it, but a build could erase the call before
the loan check. The compiler now validates the original call before
inlining. It records how the checker resolved the callee, including when
a declaration shares an intrinsic's spelling. Disjoint writable spans
still compile. A proposal declined after checking reuses that analysis.

Seven alternating source-to-C samples on a shared M5 Max gave the following
medians. The kernel and module workloads emitted byte-identical C in the two
compared revisions. Host contention limits interpretation of timing changes.

| Compilation workload | Before | After source validation |
| --- | ---: | ---: |
| Small program with no proposed inline | 0.104 ms | 0.110 ms |
| Disjoint spans | 0.886 ms | 1.420 ms |
| Guarded helpers | 2.561 ms | 2.934 ms |
| Project modules | 2.604 ms | 3.089 ms |
| Project kernels | 496.5 ms | 472.1 ms |

For modules, allocated bytes rose from 649,468 to 864,256. For kernels,
allocation moved from 420.6 to 431.2 MB. In a separate nine-pair run,
reusing the first check when every proposal was declined reduced the
median for that case from 570 to 368 µs and allocations from 1,570 to
1,392 per compile.

Lowering now distinguishes generated indexing and slicing from ordinary
functions and callbacks with the same names. An Oak function named
`core_index` used to return a byte from its argument instead of its
declared result. The regressions call the package functions, call a local
function pointer, and index and slice the same values. For an open upper
bound, generated code now takes the length from the receiver it already
evaluated. A side-effecting receiver previously appeared twice in the
generated C, which also gave the length temporary the wrong type.

### Integration evidence

The base-target refinement check agreed with the specification branch on
72 generated sources spanning ordinary fields, fixed arrays and generic
records. Sixteen were admitted and 56 were rejected. The Go and Lean
frontend checks also agreed on 1,408 parsed scalar functions and 4,224
valuations. The borrow-storage comparison covered 12,288 record graph
roots.

On the combined tree, Lean built all 495 jobs in `spec/lean` and all 100
jobs in the ARM Sail bridge project under `spec/sail/lean`. The new kernel
lemmas concern the modeled operations. Translation of arbitrary Oak
programs through the complete frontend, optimizer, linker and runtime is
still outside the end-to-end theorem.

After merging the specification branch's v1 regression corpus at
`190366df`, the Darwin/ARM64 run executed all 102 cases and all 281 lane
checks, including the native and sanitizer lanes that those cases specify.
259 passed and 22 reproduced failures already recorded in
`regressions/ledger.txt`. There were no new failures or skipped lanes.

Two 75-second fuzz runs exercised 217,669 parser inputs and 62,195 checker
inputs without a failure. The checker compares acceptance and diagnostics
across two runs of each input. The WASI CLI build and execution tests ran
with the repository's Zig 0.15.2 and Wasmtime 51.0.0 versions.

The standard ARM64 CI solver configuration checks nine native functions.
It passed the complete 17-file solver-agreement corpus in 302.96 s on a
shared host with two Go workers. Building the executable took 46.76 s cold,
14.87 s from 17 restored verdict files, and 0.17 s for an executable-cache
hit. The CI retry check now reads the same directory used to save and
restore those verdicts. Full native solver qualification is substantially
more expensive. Three candidates for `failure_rows` alone consumed 146 s
in the verifier and exhausted the loop-diagram budget. All three remained
witness-checked on seven inputs.

### Wide sequence bounds

A two-byte view accepted a slice ending at `2^64 + 1` after the generated
C converted that endpoint to one. The interpreter also refused an in-range
`u128` operand. Checked lowering now saturates wide operands to `UINT64_MAX`
before the ordinary bounds check. That value exceeds every Oak descriptor
length, even when the length is `UINT32_MAX`. The interpreter tests the
high word before consuming the low word. Both paths still evaluate later
operands before the operation's range trap. Tests exercise element reads
and writes, explicit and omitted endpoints, named subslices, and empty
windows. The broad `u128` fixture runs through the C fallback on ARM64.

`Oak.ViewRefinement.wide_bound_cast` and `wide_bound_words` relate the
emitted unsigned conversion and the interpreter's two-word representation
to the same saturation function. `wide_bound_comparisons` and
`wide_slice_bounds` prove its equivalence to checking the original
mathematical values, including the inclusive slice endpoint. The ordinary
`u32` workload emitted byte-identical C and object code. Seventeen
interleaved samples measured a median of 2.45 µs before and 2.42 µs after
for lowering, and 529.5 µs before and 518.9 µs after for source-to-C
compilation. The sample ranges overlapped.

The self-hosted bit-level solver also shortened an array selector to
32 bits before recording its range obligation. For a two-element array,
it could certify that a read at `2^32` returned element zero. The
928-step LRAT certificate established the shortened formula. Both
self-hosted modes now carry the high-word obligation into the formula.
They refute the unsigned counterexample at 4,294,967,296 and the analogous
signed case, and still decide properly guarded reads. Constant stores
check the element index and the full-width leaf offset before narrowing.
`Oak.ViewRefinement.solver_index_guard` proves the original comparison
equivalent to the high-word and low-word obligations for every array
length through `2^32`. The regression checks all four solver modes.
For `u128` indexing, the Go finite evaluator now decides the in-range
control, refutes a wrong in-range value and leaves a trapping constant
read open. The raw-source solver leaves this width outside its subset.

At `865ddca5`, the 89-package Go run recorded 9,035 passing tests and
subtests and 15 skips. The separate assembler run recorded 2,468 passing
tests and subtests and 104 skips, including optional external toolchains
and saved proof fixtures. With the verdict cache disabled, the stage-two,
literal scanner and page-map gates took 20.39 s, 196.37 s and 133.35 s
respectively. A further six full-width differential batches checked 1,920
cases through the interpreter, C and linked ARM64.
