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
storage. The proofs cover path membership and type-argument substitution.
The graph oracle exercises the Go checker's recursion and caching rules.

| 128 possible owners | Before | After |
| --- | ---: | ---: |
| Returned view, median time | 300 µs | 171 µs |
| Returned view, bytes per check | 459,010 | 276,697 |
| Returned record, median time | 433 µs | 274 µs |
| Returned record, bytes per check | 514,195 | 335,817 |

The comparison used ten alternating pairs on the same Apple M5 Max,
1,400 checks per sample and two Go scheduler threads. The inputs were
parsed and typed before timing. The baseline is `5c64c5db`; earlier
measurements in this report used different snapshots and host loads.

```sh
go test ./borrowchecker -run '^$' -bench '^BenchmarkRegionResultOrigins$/(view|record)/^128$' -benchtime=1400x -benchmem -cpu=2
```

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
