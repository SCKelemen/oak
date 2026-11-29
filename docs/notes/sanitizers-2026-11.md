# Sanitizers and race detection for Oak

Status: investigation and plan, 2026-11-29. The question: does Oak need its
own versions of AddressSanitizer, UndefinedBehaviorSanitizer and the other
sanitizers, the way Go has its own race detector? Rust is the other point of
comparison.

## Answer in brief

Oak does not need its own sanitizer runtimes. The LLVM compiler-rt runtimes
(ASan, UBSan, TSan, MSan, LSan, HWASan) are the industry's shared
implementation. Rust builds on them. Go's compiler is not LLVM, yet its race
detector reuses ThreadSanitizer's runtime from compiler-rt rather than
replacing it.

Oak does need three things those runtimes cannot give it:

1. **Integration.** One `--sanitize` flag on `oak build`, `oak run` and
   `oak test`, with these properties:
   - availability checked per target;
   - refusals that say why;
   - reports that point at Oak source lines;
   - CI jobs on both arm64 hosts.
2. **Oak-specific checkers**, which only the Oak compiler can build:
   - an elision audit;
   - an interpreter that checks unsafe and FFI code (the analog of Rust's
     Miri);
   - a systematic concurrency checker over Oak's own memory model (the
     analog of Rust's loom), which is the review's CS-10 generalized.
3. **Later, and only if needed:** instrumentation in the native backend that
   calls the compiler-rt runtimes, the way Go's compiler does.

## What exists today

| Piece | State |
| --- | --- |
| `oak test --sanitize` | ASan and UBSan for test binaries on the host (`testrunner/native.go`). A boolean: no choice of sanitizer. |
| Regression corpus `sanitize` lane | ASan and UBSan at `-O0` with `-fstrict-flex-arrays=3` (`regressions/regressions_test.go`), run in CI on x86-64. |
| `testing.yml` | One libFuzzer harness built with ASan and UBSan. |
| `oak build`, `oak run` | No sanitizer flag. |
| ThreadSanitizer | Used once, by hand, in a rings test (`compiler/e2e_rings_test.go`). The review asks for it on the arm64 hosts (CS-12). |
| Memory model | Chapter 66 specifies happens-before and the data-race predicate. `semir/memory_model.go` implements both over caller-supplied executions, and Lean models them. Nothing produces those executions from Oak programs. |
| Checked interpreter | Sequential. It refuses foreign calls: "extern bindings require the native backend". |
| Native backend | Emits calls to external symbols (`call26` relocations), so it could call a sanitizer runtime. It does not instrument anything today. |

A probe confirms that the sanitizers find real bugs in Oak programs. It
mallocs 4 bytes, claims 8 with `c.own[u8](p, 8)` inside `unsafe`, and reads
index 6. Oak's bounds check trusts the claimed length and passes. UBSan's
object-size check reports the read in the generated view-index helper, and
ASan reports it as a heap-buffer-overflow when UBSan is off.

## How Go and Rust do it

**Go.** Go's standard toolchain (gc) does not use LLVM: it has its own
compiler, assembler and linker. `go build -race` makes gc insert calls to
`raceread` and `racewrite` at every memory access, plus function entry and
exit. The runtime adds happens-before edges for channels, mutexes and
goroutine creation. The race detection itself is ThreadSanitizer's runtime:
`src/runtime/race` holds prebuilt objects (`race_<os>_<arch>.syso`) built
from compiler-rt's `lib/tsan/go` sources, which Go's own linker links. So
the instrumentation is Go's own, and the race algorithm is TSan's. Oak's
native backend is in Go's position: its own compiler and linker, no LLVM.

Go has no ASan for pure Go code, because Go is memory safe. `-asan` and
`-msan` exist only so that Go code interoperates with C code built under
those sanitizers.

**Rust.** Safe Rust is memory safe. `-Zsanitizer=address,thread,memory,...`
uses LLVM's instrumentation and compiler-rt's runtimes, mainly for unsafe
code and FFI. Two tools go beyond them:
- **Miri** interprets Rust's MIR and reports undefined behavior in unsafe
  code: out-of-bounds and use-after-free, uninitialized reads, alignment,
  aliasing violations (Stacked or Tree Borrows), and data races through its
  own vector clocks.
- **loom** explores the thread interleavings of a concurrent test against
  the C11 memory model.

The pattern: the runtimes are shared, even by a compiler that is not LLVM.
The instrumentation belongs to each compiler, and the language-specific
checkers are where the language's own rules are enforced.

## Where bugs remain in Oak

Safe Oak rules out the usual sanitizer targets by construction:
- every index is checked;
- arithmetic wraps or traps by definition;
- borrows are checked statically;
- the language has no threads.

Bugs remain in four places:

| Place | Example | What finds it |
| --- | --- | --- |
| Unsafe code and FFI assumptions | A `c.own` length longer than the allocation; two owners of one pointer; a `c.borrow` past its lifetime | ASan or UBSan on the C path; an Oak-level checker with the program's own names |
| Compiler bugs | An unsound check elision (#838, #846, #884), an operand evaluated twice, a width modeled wrong | UBSan on emitted C finds C undefined behavior; an elision audit finds unsound elisions directly; differential testing against the interpreter |
| Concurrency at the FFI seam | A ring shared with C threads, an atomic missing an order | TSan on the C path for real runs; a systematic checker over the chapter 66 model for small tests |
| Native backend | A body that is witnessed or trusted rather than proven | Translation validation already covers proven bodies; sanitizers cannot see machine code |

## Plan

### Layer 1: integrate compiler-rt (in progress)

`--sanitize[=list]` on `oak build`, `oak run` and `oak test`. A bare flag
means `address,undefined`, which keeps `oak test --sanitize` as it is.

| Sanitizer | darwin/arm64 | linux/arm64 | linux/amd64 | Other targets |
| --- | --- | --- | --- | --- |
| `address` | yes | yes | yes | no |
| `undefined` | yes | yes | yes | trap mode, no runtime |
| `thread` | yes | yes | yes | no |
| `memory` | no (Linux only) | yes | yes | no |
| `leak` | no (no LeakSanitizer on Apple platforms) | yes | yes | no |
| `hwaddress` | no | yes (tagged pointers) | no | no |

Rules:
- At most one of `address`, `hwaddress`, `thread` and `memory`. `leak`
  combines only with `address` and `undefined`.
- A foreign target gets `undefined` in trap mode, which needs no runtime, so
  freestanding and WASI builds still catch C undefined behavior.
- `core/wasm32` has no C, so it refuses.
- Native bodies (`--native`, `--link oak`, `--verified`) refuse: machine
  code is not instrumented, and partly instrumented programs give false
  results under TSan and MSan.
- Under `thread` and `memory`, asm units default to `--asm c`.
- Sanitized builds carry Oak line directives and `-g`, so reports name Oak
  lines.
- `oak run` and `oak test` set defaults for `ASAN_OPTIONS` and the others
  when the environment does not, and name the sanitizer when it reports.
- The corpus, `oak test` and `oak build` share one recipe.

CI gets two jobs on both arm64 hosts. One runs ASan and UBSan over the
stdlib and e2e suites. The other runs the threaded rings under TSan,
natively on arm64, where x86-64's strong ordering cannot hide a missing
acquire (CS-12).

### Layer 2: checkers only Oak can build

1. **Elision audit** (`--sanitize=elision`, size S; first version landed
   with this note's second PR). Every check the compiler elided under a proof
   stays in the program: `IndexProven` answers false under the audit, so the
   C, Metal and native backends all keep their checks through their ordinary
   checked paths, and the index is evaluated exactly as in any build. A
   check that fails where the plain build elided it is an unsound proof, a
   compiler bug. It targets the soundness bug class the review found most
   often.
   - Next: give such a failure its own message ("an elided check failed at
     file:line: the compiler proved it in range") rather than the ordinary
     trap.
   - Next: extend the audit to the native backend's own reduction rewrites
     (`rewriteProvenIndex`).
2. **Unsafe and FFI checker** (size M to L; the Miri analog). Tests run
   under the checked interpreter with ownership and provenance kept for
   `c.Ptr`, `Buffer` and `c.borrow`, and models for allocation and
   deallocation. Violations are reported in Oak terms, such as "Buffer `b`
   claims 8 bytes of a 4-byte allocation". It needs a foreign-function model
   in the interpreter, which today refuses externs.
3. **Systematic concurrency checker** (size L; the loom analog,
   generalizing CS-10). Version 1 is the `modelcheck` package. Its
   `Explore` takes:
   - the thread bodies, each a function or an Oak call such as
     `consume(span(&cursor), span(&storage), u32(3))`;
   - an optional setup call and a final check function.

   It runs every schedule within a preemption bound on the checked
   interpreter and checks each execution:
   - Atomic operations are the scheduling points (`evaluator.MemoryObserver`),
     and plain element and field accesses are recorded.
   - Each execution becomes a `semir.MemoryExecution`, with reads-from,
     modification order and release, release-sequence and fence edges, and
     `FirstDataRace` decides its races.
   - The threads' assertions and the final check run.
   - A thread re-reading unchanged cells spins and runs only when no other
     thread can, and every thread spinning at once is reported as a
     livelock.

   Its tests check that:
   - release/acquire publication is race-free, and the relaxed version
     races on its payload;
   - a split load and store loses an update, and `fetch_add` keeps both;
   - a spin-wait completes, and a spin with no writer is a livelock;
   - the standard SPSC ring (226 schedules) and the MPSC ring with two
     producers (426 schedules at bound 1) are race-free and deliver in
     order;
   - a hand-written ring is race-free with release/acquire and races on a
     slot with relaxed orders.

   Limits of version 1:
   - Only sequentially consistent interleavings are explored. Outcomes only
     weak memory allows (relaxed store buffering) need reads-from
     exploration.
   - Plain accesses are tracked for array and span elements and record
     fields, not for scalar globals.
   - A bounded spin loses the schedules where the spinner runs while
     another thread could.

   `oak test` runs them as concurrent tests, `Name: concurrent { setup {
   ... } thread { ... } thread { ... } check { ... } }`
   (`docs/spec/110-testing.md`, "Concurrent tests"). The compiler turns
   each block into a function before checking.

   Next steps:
   - reads-from exploration;
   - partial-order reduction;
   - checked certificates for `Never` verdicts (CS-10).

   The parts of the design:
   - Thread bodies are compiled from Oak source.
   - The checker enumerates their interleavings and reads-from choices.
   - Each execution is checked with chapter 66's happens-before and
     data-race predicates, which `semir` already implements, and with the
     test's assertions.
   - It is the implementation-level half of replacing Stateright, and the
     same machinery answers the litmus questions CS-10 asks of herd.

### Layer 3: native-backend instrumentation (deferred)

If native bodies run outside the verified profile in unsafe or concurrent
code, the native backend would call compiler-rt's stable entry points, as
Go's gc compiler does without any LLVM. The runtime would be linked as a
prebuilt object, as Go links its race `.syso`:
- for ThreadSanitizer, `__tsan_read<n>`, `__tsan_write<n>`, function entry
  and exit, and the atomics;
- for AddressSanitizer, `__asan_load<n>` and `__asan_store<n>`, plus
  redzones for stack frames and globals.

ThreadSanitizer is the smaller job (one call per access). AddressSanitizer
also needs frame and global layout changes. Neither is needed while
sanitized builds take the C path.

## Order

1. Layer 1: the flag, the target matrix, the shared recipe, CI. Then the
   elision audit.
2. The concurrency checker, starting from the eleven scalar litmus cases
   (CS-10), then the rings and the `sync` package.
3. The unsafe and FFI checker once the interpreter has a foreign-function
   model.
4. Layer 3 only on evidence that native bodies need it.
