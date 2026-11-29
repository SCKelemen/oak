# Effects, discipline profiles, allocation and the memory model: v1.0.0 readiness

Reviewer `effects-discipline-memory`. Snapshot `specification` @ `6152059b` (`$OAK`), host darwin/arm64.
Every reproduction was re-run with `$OAK_HEAD` (built at `40d236d3`); each finding says whether it
reproduces at head. Probe programs and outputs are under
`probes/effects-discipline-memory`
(called `$WORK` below); `$WORK/recheck.sh <compiler> <tag>` re-runs all of them and
`$WORK/out/recheck_snap.txt` / `recheck_head.txt` hold the two result tables.

## 1. Scope covered

Read in full: `compiler/effects.go`, `compiler/effects_walk.go`, `discipline/discipline.go`,
`discipline/loops.go`, `docs/spec/60-effects-allocation.md`, `docs/spec/85-discipline.md`,
`stdlib/arena.oak`, `stdlib/slab.oak`, `stdlib/pagesnative.oak`, issues #113, #171, #174.
Read in part: `typechecker/genericfn.go` (specialization clone), `typechecker/extents.go` and the
block checkers in `typechecker/typechecker.go` (extent facts over globals), `compiler/compilation.go`
(pipeline order), `compiler/inline.go`, `compiler/closures.go`, the effect-clause parser,
`borrowchecker/global_effects.go`, `asm/verify.go` (extern gate), spec `65` (§5, §9, placement),
`66` (scope, §7, §8, §11, §12), `96-aarch64-mmio` §2–§5, `92-ffi` §2.10 and §2.12, `83-modules` §3–§4,
`75-standard-library` §9, `125-verification` §3 and §7, `50-borrowing` (global cursor rule),
`STABILITY.md`, `spec/lean/Oak/BoundedLoop.lean`.

Ran: about 60 effect probes, 33 discipline probes, 33 trap probes and 39 memory, global and unsafe
probes, on the C path, `--native` and `--link oak`; two small Go programs over the `discipline` package
(`$WORK/tool/loopcount`, `$WORK/tool/loopext`) to count and classify standard-library loops.

Not covered: effects of asm units (an `svc` inside a unit declared `effects { }` was not probed);
trap behavior on linux/arm64 and Wasm (no emulator or engine here) and in the interpreter; atomics
and chapters 67–69; measured constants beyond reading the spec; the `steady` directive beyond
reading the code (it is the same engine as `forbids`); Lean proofs were read, not built.

## 2. What is solid (checked)

- `forbids` over named calls: direct, transitive, mutual recursion, cross-package, uniform call
  syntax, pipeline, operator bindings, `defer`, `dispatch` realizations and loop conditions are all
  rejected with `OAK-E0101` and the call path.
- Fail-closed cases that work: typed function-value parameters and locals, a call through an array
  element, a field accessor, `c.msg_send`, an undeclared extern (also across packages): `OAK-E0103`.
- Row checks at arguments, typed declarations and record literals (`OAK-E0105`), including a generic
  callee, an untagged record literal and a value arriving through a parameter.
- Function types cannot instantiate type parameters; shadowing is rejected; capturing closures
  outside the specializable shape are rejected (`OAK-T0401`).
- `Buffer` custody: `c.own` outside `unsafe` (`OAK-F0107`), a view alive at `c.disown`
  (`OAK-B0000`), a borrow stored in an aggregate (`OAK-B0109`).
- Extent facts over **local** indices: eight kill variants (assignment in a nested branch, loop,
  bare block, match arm, condition block, after a loop, wrapping decrement) all keep the check.
- Static initialization: forward reference, call and division by zero in an initializer are
  `OAK-T0501`; function-typed storage needs an initializer (`OAK-T0801`); an initializer may read an
  imported package's global and is folded. There is no run-time initialization order to get wrong.
- A trap is the same signal (SIGTRAP, shell status 133) on the C path and under `--native` for
  `assert`, array, view, span and `subslice` bounds, `/` and `%` by zero, shift by the width, and a
  trapping `trunc`, and under `--link oak` for the three it builds (`assert`, array bounds,
  division); `MIN / -1` is `MIN` as `20-types.md` says.
- A strict root module can import the standard library, generic functions included
  (`compiler/e2e_strict_prelude_test.go`, and `$WORK/strict/gen_sort`, `gen_alist`).
- `arena` and `slab` hand out offsets and slot indices over storage the caller owns, so they cannot
  produce a dangling reference; exhaustion is an explicit `ok: false`.

## 3. Direct answers to the seven questions

1. **Effects.** An effect is any `Ident.Ident` pair; clauses are `effects { ... }` (declared) and
   `forbids { ... }` on functions, and rows on function types. Effects of Oak functions are inferred
   as the closure over named callees; externs and asm declarations must declare. The check runs
   after specialization and operator rewriting (`compiler/compilation.go:645`). It has seven
   independent holes (F2–F8).
2. **Vocabulary.** Open: no name is validated (`parser/parser.go:2355`). Two namespaces carry
   compiler meaning anyway (`Memory.Allocate` for `steady`; `Host.*` for the native verifier's
   extern gate, `asm/verify.go:8946`). Parameterized effects are a syntax error today, so they can be
   added compatibly; their overlap rule cannot (FR2).
3. **Profiles.** `default` and `strict`, per module (`profile` in `oak.mod`, `--profile` for the
   root). `OAK-D0101` (stack recursion) is an error in both; `OAK-D0102` (tail cycle not lowered) and
   `OAK-D0103` (loop without evident bound) are warnings that strict rejects; `OAK-D0104` is planned.
   The "199" is what `oak vet` prints for a program that says `import(std)`; the whole library has
   367 (F15). Strict users can import the library today; what they cannot do is claim bounded
   execution for it.
4. **Recursion, traps.** F10–F12 and F16–F18.
5. **Allocation.** No general-purpose allocator and no growable container. Dynamic memory is
   `pagesnative_map` (the only standard-library source of `Memory.Allocate`), owned as a
   `Buffer[T]` inside `unsafe`, then carved by `arena` (offsets) or `slab` (slots with generation
   handles). Out of memory is always an explicit result; `arena_failing` injects failures for tests.
6. **Unsafe.** `unsafe { }` admits a short list (`c.own`, `c.borrow*`, `c.fn_at`, `c.msg_send`,
   writable-disjointness). Extern calls, asm units and machine intrinsics need no block (F8, F19).
   Greppable markers: `unsafe {`, `c.extern(`, `.oakasm`, `arm64.`. The standard library (61 `.oak`
   files, 17,245 lines) has no `unsafe` block at all: its trust is 40 extern bindings in 10 files,
   one `.oakasm` file (`hash.arm64.oakasm`, whose declarations in `hash.oak` assert `effects { }`),
   and the C shims the code generator emits.
7. **Globals.** Every top-level binding is a mutable static, writable by any function of its
   package; initializers are compile-time constants or zero; nothing else runs before `main` except
   the measured-constant constructor. F1 and FR6.

## 4. Findings

Status is CONFIRMED unless marked. "Head" is the result with `$OAK_HEAD`.

### F1. A stale bounds fact over a global index lets safe code read and write out of bounds on the C backend
**critical** · CONFIRMED · reproduces at head

`50-borrowing.md` (the "cursor that is a global" rule) says a fact over a global "dies at any
assignment to the global and at any call to a program function (a callee may write it)". The kill,
`killGlobalIndexFacts`, is called from `checkBlockStatement` only (`typechecker/typechecker.go:5666`).
`checkBlockExpressionContext` and `checkDeferredBlock` call only `killFactsAfterStatement`
(`:5742`, `:5767`, `:5783`), and those check every function body, conditional arm and match arm. Nothing kills a fact
inside one expression either.

```oak
IDX: u32 = 0

Pair: type = struct { table: [4]u32, canary: u32 }

smash: (): () {
  j: u32 = u32(0)
  while j < u32(1) {
    IDX = u32(4)
    j = j + u32(1)
  }
}

put: (t: [*]u32): () {
  assert(IDX < len(t))
  smash()
  t[IDX] = u32(3735928559)
}

main: (): i32 {
  p: Pair = Pair { table: [u32(0), u32(0), u32(0), u32(0)], canary: u32(7) }
  put(span(&p.table))
  p.canary == u32(7) ? i32(0) | i32(1)
}
```

```text
$ oak build -o c01 crit/c01_oob_write_canary.oak && ./c01; echo $?            -> 1   (canary overwritten)
$ oak build --profile strict -o c01 crit/c01_oob_write_canary.oak && ./c01    -> 1
$ oak build --native -o c01 crit/c01_oob_write_canary.oak && ./c01            -> 133 (trap)
generated C:  void oak_put( oak_span_u32 t ) { oak_assert(...); oak_smash(); ( t ).base[ IDX ] = ((u32)( 3735928559 )); }
```

No `unsafe`, no extern, no asm; the strict profile accepts it. The same happens with the guard as a
condition (`crit/c02_guard_branch.oak`), with the write inside a loop body (`c05`), with the callee
in the same expression (`IDX < len(t) && smash() ? { t[IDX] = ... }`, `c03`), and as a read 4 MB past
a 16-byte array that returns normally (`glob/g07_bce_local_index_via_span_alias.oak`, exit 0 on C,
133 native). A bare brace block is the one form that traps (`c04`). The C path and the native path
disagree on a safe program, and the C path is the one that corrupts memory. The rule also assumes
one execution context: an interrupt handler or a foreign thread that writes the global defeats it
even once the kill is complete.

### F2. A call through a function value bound without a type annotation is treated as effect-free
**high** · CONFIRMED · reproduces at head

`collectBodyFacts` knows a name holds a function value only when its declared type is written as a
function type or its initializer is a literal (`compiler/effects.go:518`, `:532`, `:544`). Any other
callee identifier that is not a top-level function falls through to the comment "Builtins and
conversions ... carry no effect" (`:579`). The spec says such a call "is rejected (`OAK-E0103`)".

```oak
sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")
hot: (): i32 forbids { Os.Syscall } = {
  f := sys
  i32(f(c.Int(33)))
}
main: (): i32 = hot() == i32(33) ? i32(0) | i32(1)
```

```text
$ oak build -o p04 eff/p04_inferred_local.oak && ./p04     -> prints "!", exit 0
```

Same root cause, each builds and prints `!` under `forbids { Os.Syscall }`: a record field read into
`r := s.run` (`p09`); the parameter of an immediately invoked literal (`p13`); `f := flag ? sys | pure`
(`p57`); `g := f` where `f` is a parameter whose row *contains* the effect (`p84`); and
`f := lib.emit` across packages (`mod1/app_b`). The same hole reaches `steady` entry points.

### F3. `forbids` and `effects` clauses are silently dropped from generic functions and from methods
**high** · CONFIRMED · reproduces at head

`substituteFunctionAST` builds the specialized function from `Token`, `EndToken`, `Name`,
`Parameters`, `ReturnType` and `Body` only (`typechecker/genericfn.go:505`). `analyzeEffects` skips
every function with a receiver (`compiler/effects.go:131`).

```oak
sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")
ghot[T]: (x: T): i32 forbids { Os.Syscall } = i32(sys(c.Int(33)))
main: (): i32 = ghot(u32(1)) == i32(33) ? i32(0) | i32(1)
```

```text
$ oak build -o p21 eff/p21_generic_forbids.oak && ./p21    -> prints "!", exit 0
```

Also: `gdecl[T]: (...) effects { Os.Syscall } = ch` called from a `forbids { Os.Syscall }` function
builds (`p20b`; the non-generic twin `p20c` is rejected); a method
`fn (d: Dev) emit(ch: c.Int): c.Int forbids { Os.Syscall } = sys(ch)` builds and prints `!` (`p92`);
a method declaring `effects { Os.Syscall } forbids { Os.Syscall }` builds without `OAK-E0102` (`p93`).
Calls *to* a method fail closed with `OAK-E0103` "a call through a value at (" (`p16b`), so a
forbidding function cannot use methods at all.

### F4. A value with an effect row can be replaced after its row was checked
**high** · CONFIRMED · reproduces at head · documented as unchecked in `60-effects-allocation.md` §2a

```oak
sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")
pure: (ch: c.Int): c.Int = ch
hot: (): i32 forbids { Os.Syscall } = {
  f: (c.Int) -> c.Int effects { } = pure
  f = sys
  i32(f(c.Int(33)))
}
main: (): i32 = hot() == i32(33) ? i32(0) | i32(1)
```

Builds and prints `!` (`p41`). So do assignment to a rowed record field followed by a read of it
(`p42`) and assignment to a rowed parameter (`p55`). §2a says these flows "are not checked", and the
same section cites `Oak.EffectRows.forbids_sound` for the feature; the theorem is about a model with
no assignment. Either the assignment is checked or a rowed place is single-assignment.

### F5. Misspelled or unknown effect names are accepted, so a typo turns `forbids` off
**high** · CONFIRMED · reproduces at head

```oak
sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")
hot: (): i32 forbids { Os.Sycall } = i32(sys(c.Int(33)))
main: (): i32 = hot() == i32(33) ? i32(0) | i32(1)
```

Builds and prints `!` (`p46`); `forbids { os.syscall, Memory.allocate }` likewise (`p46b`). There is
no registry and no "unknown effect" diagnostic.

### F6. Effect names have no implication order and the library labels the same system call three ways
**high** · CONFIRMED · reproduces at head

```oak
import("host")
hot: (): Bool forbids { Os.Syscall, Thread.Block, Memory.Allocate } = host.host_write_all(host.host_stdout(), text_literal("!"))
main: (): i32 = hot() ? i32(0) | i32(1)
```

Builds and writes `!` with `write(2)` (`p59`), because `host_write` declares `Host.Write` only.
`forbids { Os.Syscall, Thread.Block }` also passes through `entropynative_fill` (`getentropy`, `p60`)
and `forbids { Os.Syscall }` through `pagesnative_map`/`unmap` (`mmap`, `p61`). The spec's own example
is `forbids { Memory.Allocate, Thread.Block, Os.Syscall }`. In use across the repository:
`Os.Syscall` 81, `Thread.Block` 47, `Host.Read` 10, `Host.Write` 8, `Host.Entropy` 5,
`Memory.Allocate` 5. Adding the missing effect to a library function after 1.0 breaks every caller
that forbids it, so the labelling has to be right at the freeze (FR1).

### F7. The compiler's own machine effects are invisible to `forbids`
**medium** · CONFIRMED · reproduces at head

SemIR defines `Memory.MMIORead/MMIOWrite`, `Memory.VolatileRead/VolatileWrite`,
`Machine.SysRegRead/SysRegWrite`, `Machine.EventControl`, `Machine.ControlTransfer`,
`Machine.Barrier`, `Machine.AssumeMmioRegister` and the atomic effects (`65` §5, `96` §4). The source
checker returns "no effect" for every `c.*`, `simd.*` and `arm64.*` member call
(`compiler/effects.go:583`). `forbids { Memory.MMIOWrite }` on a function that calls
`arm64.mmio_write_rw_u64` builds (`unsafe/u01_mmio_arbitrary_write.oak`). There are two effect
systems that do not meet.

### F8. Machine-assumption intrinsics need no `unsafe` block and record no assumption
**high** · CONFIRMED · reproduces at head · deferral acknowledged in `96-aarch64-mmio.md` §2

```oak
poke: (addr: u64, value: u64): () forbids { Memory.Allocate, Os.Syscall, Memory.MMIOWrite } {
  reg := arm64.mmio_unsafe_rw_u64(addr)
  arm64.mmio_write_rw_u64(reg, value)
}
main: (): i32 {
  poke(u64(4096), u64(42))
  i32(0)
}
```

```text
$ oak build --profile strict -o u01 unsafe/u01_mmio_arbitrary_write.oak && ./u01   -> exit 139 (SIGSEGV)
$ oak vet --profile strict unsafe/u01_mmio_arbitrary_write.oak                      -> "no recorded assumptions", rc 0
```

This is a write to an arbitrary aligned address from a program with no `unsafe` block that the strict
audit calls clean, on a hosted target. The spec says "a later language revision should require these
constructors to occur inside ... `unsafe`"; that revision rejects programs that compile today, so it
has to land before the freeze. By the brief's definition this is memory-unsafety from safe code; I
rate it high rather than critical because the constructor is spelled `unsafe_` and the gap is
recorded. System-register writes, `eret` and TLB invalidation are in the same position.

### F9. An `effects` clause on a function with an Oak body is not checked against the body
**medium** · CONFIRMED · reproduces at head

`quiet: (ch: c.Int): c.Int effects { } = sys(ch)` compiles with no diagnostic (`p90`). Callers still
see `sys` through the call graph, so this is not a bypass, but the clause means three different
things in three positions: an upper bound on a function type, an assertion on an extern, and a
decoration on a function with a body. Decide before the freeze (FR3).

### F10. The strict profile certifies loops that never terminate
**high** · CONFIRMED · reproduces at head

`boundedWhileShape` (`discipline/loops.go:155`) checks syntax only. `Oak.BoundedLoop` is stated over
`Nat` with an exclusive `<`; the recognizer also admits `<=` and fixed-width counters that wrap.

```oak
main: (): i32 {
  i: u8 = u8(0)
  while i < u8(255) {
    i = i + u8(2)
  }
  i32(0)
}
```

```text
$ oak build --profile strict -o l03 disc/l03_u8_step_wrap.oak && ./l03    -> never returns (killed after 3 s)
```

Also accepted by strict and non-terminating: `while i <= u8(255)` with step 1 (`l02`); the `i8` twin
(`l12`); `while i <= n` with step 2 and `n` the largest `u32` (`l13`); the single advance sitting in
an inner loop that runs zero times (`l06`); a global counter that a callee resets (`l05b`). A global
bound that a callee raises is accepted and the loop runs 2^32 times instead of 4 (`l04b`).

### F11. Loops in some expression positions are never examined
**high** · CONFIRMED · reproduces at head

`forEachWhileInFunction` descends into block expressions, match arms and function literals reached
from statements, and nothing else (`discipline/loops.go:251`).

```oak
apply: (f: (u32) -> u32, x: u32): u32 = f(x)
main: (): i32 {
  i32_bits_u32(apply(fn(x: u32): u32 {
    k: u32 = x
    while true { k = k + u32(1) }
    k
  }, u32(1)))
}
```

`oak build --profile strict` accepts it and it runs forever (`disc/l10_loop_in_literal_arg.oak`).
`oak vet --profile strict` reports "no recorded assumptions" for a `while true` inside a conditional
that is a call argument (`l15`) or a record field (`l16`); those two fail later only because the C
backend emits invalid C for them (O3).

### F12. Stack recursion through a function value, a method, a variant payload or a literal is not seen
**high** (critical on a freestanding target without a guard page) · CONFIRMED · reproduces at head

`collectCallEdges` records an edge only when the callee is an identifier naming a top-level function
(`discipline/discipline.go:425`) and its expression walk has no case for variant expressions,
function literals or method calls.

```oak
Box: type = Full: u32 | Empty
open: (b: Box): u32 = b ?
  | .Full(v) => v
  | .Empty => u32(0)
rec: (n: u32): Box = n == u32(0) ? Box.Empty | Box.Full(open(rec(n - u32(1))) + u32(1))
main: (): i32 = i32_bits_u32(open(rec(u32(50000000))) & u32(0))
```

```text
$ oak build --profile strict -o r03 disc/r03_recursion_in_variant_payload.oak && ./r03   -> exit 139 (SIGSEGV)
```

With `--profile strict --opt 0` the same crash comes from `rec` passing itself to `apply` (`r02`),
from a method calling itself (`r04`) and from recursion through an invoked literal (`r05`). The direct
form is correctly rejected (`OAK-D0101`, `r01`). "Stack depth must be statically bounded" does not
hold for accepted programs.

### F13. The ordinary self-tail-recursive idiom is not lowered to a loop and overflows the stack at `--opt 0`
**high** · CONFIRMED · reproduces at head

```oak
count: (n: u64, acc: u64): u64 = n == u64(0) ? acc | count(n - u64(1), acc + u64(1))
main: (): i32 = count(u64(300000000), u64(0)) == u64(300000000) ? i32(0) | i32(1)
```

```text
$ oak build --opt 0 -o r06 disc/r06_self_tail_loop.oak && ./r06     -> exit 139 (SIGSEGV)
$ oak build -o r06 disc/r06_self_tail_loop.oak && ./r06             -> exit 0  (clang removed the call at -O1)
$ oak vet disc/r06_self_tail_loop.oak                               -> warning[OAK-D0102]
generated C:  return oak_count( oak_sub_u64( n, 1 ), oak_add_u64( acc, 1 ) );
```

`LowerableMatchShape` requires the scrutinee to be an identifier (`discipline/discipline.go:358`), and
`cond ? a | b` with a comparison is the language's only conditional. Binding the comparison to a
local first, or matching `n` against a literal, lowers correctly (`r06b`, `r06c`). §2 says tail calls
are lowered "rather than trusting a downstream C compiler"; here the result depends on the C
optimization level, and the build prints no warning (F14). `--native` runs it at both levels.

### F14. Default-profile builds print no discipline warnings, and `vet` and `build` disagree
**medium** · CONFIRMED · reproduces at head

`oak build` on a program with an `OAK-D0103` loop or an `OAK-D0102` cycle prints only `Built ...`
(`disc/l00_fresh.oak`, `disc/r06_fresh.oak`); §1 says the default profile's analyses "run and report".
Separately, the discipline analysis runs on the tree as written under `oak vet` and on the tree
after source-level inlining under `oak build` (`compiler/compilation.go:527` then `:634`;
`InlineHelpers` is set by the code-emitting stages only):

```text
$ oak vet   --profile strict disc/l04_global_bound_moved_by_callee.oak   -> rc 0, "no recorded assumptions"
$ oak build --profile strict disc/l04_global_bound_moved_by_callee.oak   -> rc 1, OAK-D0103 "the bound LIMIT is reassigned inside the loop body"
```

The build is right only because the callee happened to be inlined; make it larger and both accept
(`l04b`).

### F15. The standard library has 367 loops without an evident bound; "199" counts the flat prelude only
**medium** · CONFIRMED · reproduces at head

`oak vet` on `import(std)` / `main: (): i32 = i32(0)` prints 199 `OAK-D0103` warnings, all in the
spliced prelude (`$WORK/strict/use_std.oak`). That misses the qualified packages and every loop in
an uninstantiated generic function: calling `sort_span` on a `[4]u32` in the same program raises the
count to 218 (`$WORK/strict/use_std_sort.oak`). `discipline.UnboundedLoops` over each `stdlib/*.oak`
(`$WORK/tool/loopcount`) gives 367, and reproduces the per-file figures in the brief exactly:
strings 55, iosim 34, json 30, sort 23, float 20, url 19, encoding 18, path 18, tensor 15,
literals 12, objsim 11, std 11, hash 10; 59 are in simulation and testing packages. No test counts
them. By cause (the first failing part of the shape):

| Count | Cause |
| --- | --- |
| 95 | condition is `i < n && extra`, first conjunct a counter test |
| 94 | other `&&` conditions (`flag && i < n`, `!done && ...`, block loops `len(s) >= 64 && off <= len(s) - 64`) |
| 47 | bound is `len(x)` |
| 32 | bound is a field read `s.n` |
| 22 | countdown `x > k` / `x >= k` |
| 21 | bound is a call |
| 16 | shape fits but the advance is missing, doubled or not a constant (binary search `low < high`, variable-width scanners) |
| 13 | flag loops (`while running`, `while !done`) |
| 12 | left side is not an identifier |
| 15 | `!=`, `==`, `||`, arithmetic or indexed bound |

There is no bound annotation today; "declared bounds with checked runtime guards" is listed as
planned. A syntactic estimate (`$WORK/tool/loopext`) of three recognizer extensions: accepting a
conjunction that contains a canonical counter test certifies 74; adding `len(x)` and unwritten
field-path bounds brings it to 163; adding countdown loops, 186. The other 181 need a rewrite or a
declared variant (strings 38, iosim 24, json 15, float 12, sort 11). The extensions must not repeat
F10: each needs the no-wrap condition and the "advance on every path" condition.

### F16. `--native` drops the located assertion message
**medium** · CONFIRMED · reproduces at head

```text
$ oak build -o t trap/t01_assert.oak && ./t            -> "oak: assertion failed at trap/t01_assert.oak:4", exit 133
$ oak build --native -o t trap/t01_assert.oak && ./t   -> no output, exit 133
```

A natively lowered body traps with a bare `brk`. `85-discipline.md` §5 promises the message for "a
hosted build" and describes only the C lowering. `assert_eq` and the trapping arithmetic forms keep
their messages because those bodies stay with C. `--link oak` builds `assert`, bounds and division
probes (silent trap) and refuses `assert_eq`, a shift and `u32_trapping_add` ("main stayed with the C
backend").

### F17. An assertion in an inlined helper reports a synthetic file name
**medium** · CONFIRMED · reproduces at head

```oak
check: (n: u32): u32 {
  assert(n == u32(1))
  n
}
main: (): i32 = i32_bits_u32(check(u32(0)))
```

```text
single file:        oak: assertion failed at inline:check:1:2
package directory:  oak: assertion failed at main.oak|inline:check:1:4
```

The inliner's context string (`compiler/inline.go:718`) replaces or decorates the file. Small
functions that assert their arguments are exactly the ones inlined. `compiler/e2e_assert_source_file_test.go`
passes because its helper is `pub` in another package and is not inlined.

### F18. Bounds, division and shift traps carry no message, and the exit status is unspecified
**medium** · CONFIRMED · reproduces at head · unspecified rather than contrary to spec

Array, view, span and `subslice` bounds failures, `/` and `%` by zero and a shift by the width end in
SIGTRAP with empty stderr on every path (`trap/t03`–`t10`, `t13`). The spec defines the message for
assertions, arithmetic overflow, NULL `c.fn_at` and `c.cstr` only, and says nothing about the status:
it is 133 from a shell, and `oak run` reports 255.

### F19. Extern bindings and their effect assertions are not recorded assumptions
**medium** · CONFIRMED · reproduces at head

```oak
c_malloc: (n: c.Size): c.Ptr effects { } = c.extern("malloc")
c_free: (p: c.Ptr): () effects { } = c.extern("free")
main: (): i32 forbids { Memory.Allocate } {
  p: c.Ptr = c_malloc(c.Size(u32(16)))
  c_free(p)
  c_free(p)
  i32(0)
}
```

Builds under `--profile strict`; `oak vet --profile strict` prints "no recorded assumptions"
(`unsafe/u02_extern_free_in_safe_code.oak`). `c.borrow` and `c.fn_at` are recorded
(`OAK-B0110`, `OAK-B0122`) with the note "the assumption is the binding author's, as for an extern
prototype", but the extern prototype itself and its `effects { }` claim are not. The strict audit
trail therefore omits the largest class of trust.

### F20. `c.own[T](f(), n)` with a call as the pointer argument emits invalid C
**medium** · CONFIRMED · reproduces at head

```oak
c_malloc: (n: c.Size): c.Ptr effects { Memory.Allocate } = c.extern("malloc")
c_free: (p: c.Ptr): () effects { Memory.Allocate } = c.extern("free")
main: (): i32 {
  unsafe {
    b: Buffer[u8] = c.own[u8](c_malloc(c.Size(u32(16))), u32(16))
    c_free(c.disown(b))
  }
  i32(0)
}
```

```text
program.c: __typeof__( c.own[ u8 ] ) oak__seq_0 = c.own[ u8 ];    error: use of undeclared identifier 'c'
```

Naming the pointer first works (`unsafe/u05c_own_named_ptr.oak`). This is the single entry point for
dynamic memory.

### F21. `Memory.Allocate` means different things in three chapters
**medium** · CONFIRMED by reading

`60` §6: "An arena operation has an allocation effect scoped to that arena identity." `75` §9: "An
operation that creates or grows storage must ... carry `Memory.Allocate`", with arena, slab and pool
as policies. Implemented and documented in `stdlib/pagesnative.oak` and tested in
`host_capabilities_cli_test.go:430`: `arena_reserve` carries no effect and code that reserves "can
say `forbids { Memory.Allocate }`". If arenas ever gain `Memory.Allocate[a]`, the spec's own overlap
rule makes every existing `forbids { Memory.Allocate }` hot path that reserves stop compiling (FR2).

### F22. A callee could write a global while the caller had lent a view or span of it
**medium** · CONFIRMED at the snapshot · **fixed at head** by `2c9142b8` (#831, `borrowchecker/global_effects.go`)

`glob/g01_alias_global_span.oak` and `g02_alias_global_view.oak` built and ran at the snapshot (the
view observed the write); head rejects them with `OAK-B0102` and `OAK-B0103`.

### F23. Every top-level binding is a mutable static and there is no way to say otherwise
**medium** · CONFIRMED · reproduces at head · unspecified

Any function of the package may assign any global (`disc/l04b`, `glob/h06`). A later initializer
folds the *initial* value of an earlier global (`CELLS: u32 = ROWS * 10` stays 40 after `ROWS`
changes). Another package cannot assign `lib.LIMIT = ...`, but only because the parser reads it as a
field store on a package (`OAK-M0107`), not by a stated rule. A constant initializer wraps silently
(`A: u8 = 200 + 100` is 44, `glob/h03`). `66` §7 gives a racy execution no portable meaning, and
nothing ties a plain global to one execution context.

### Summary of the effect probes (question 1)

About sixty programs. Nineteen build although a forbidden effect is performed or a clause is
ignored (F2: 6 probes, F3: 4, F4: 3, F5: 2, F6: 3, F7/F8: 1); they reduce to the seven root causes
F2–F8. One more clause is simply not checked (F9). Function values in generic type arguments, ADT
payloads and globals could not be used as a channel only because those forms are rejected or do not
compile (O2).

## 5. Freeze risks

- **FR1. Effect labels on the standard library are part of the API.** Adding an effect to an
  existing function, extern or intrinsic breaks callers that forbid it or pass it into a row.
  Decision: the v1 vocabulary, its implication order, and a complete labelling of every extern and
  intrinsic. Recommendation: a closed table of built-in names with implications
  (`Host.Write`, `Host.Read`, `Host.Entropy` imply `Os.Syscall`; state which imply `Thread.Block`),
  unknown names an error, user effects declared per package.
- **FR2. The overlap rule for parameterized effects.** "An unparameterized effect ... overlaps every
  `Memory.Allocate[x]`" decides today what `forbids { Memory.Allocate }` will mean once arenas are
  labelled. The bracket syntax can be added later; this meaning cannot change later. Recommendation:
  `Memory.Allocate` means taking memory from outside the program's owned storage; reservations in
  owned storage get a different class name if they ever get one. Fix `60` §6 and `75` §9.
- **FR3. What `effects { }` means on a function with a body** (F9). Recommendation: an upper bound,
  checked, as on a function type.
- **FR4. Rowed places and assignment** (F4). Recommendation: check assignments like initializers.
- **FR5. Which operations need `unsafe`** (F8, F19). Tightening is breaking. Recommendation: MMIO
  constructors, system-register writes, `eret` and TLB invalidation require `unsafe` and record an
  assumption; extern calls stay outside `unsafe` but every extern binding is a recorded assumption.
- **FR6. Global mutability** (F23). Recommendation: state that a global never assigned in its
  package is a constant, forbid cross-package assignment by rule, and decide whether an explicit
  marker is wanted before 1.0, since adding immutability later is breaking.
- **FR7. The canonical loop shape is a compatibility surface.** Fixing F10 rejects programs strict
  accepts today (`while i <= max`, steps above 1 without a no-wrap fact). Do it before the freeze.
- **FR8. `OAK-D0101` is an error in every profile**, so Oak 1.0 has no non-tail recursion. That can
  be relaxed compatibly (declared depth bounds), but it should be a stated decision.
- **FR9. Trap contract.** Message format, which traps are located, and the exit status are
  observable behavior that scripts will depend on.
- **FR10. Package API names.** `arena.arena_new`, `slab.slab_alloc`, `pagesnative.pagesnative_map`
  still carry the flat-prelude prefix that `bytes` and `array_list` have dropped; the spec's
  `Arena[R]`, `Slab[T, N]`, `Handle[T]` name types that do not exist. Settle the names in the v1 cut.
- **FR11. Issue #113.** `STABILITY.md` marks clauses and rows "stabilizing" and parameterized effects
  "direction". With F2–F9 open I would not mark the clauses frozen; the syntax can freeze, the
  checking rules cannot yet.

## 6. Gaps against what a 1.0 user expects

| Gap | Addable after 1.0? |
| --- | --- |
| No general-purpose allocator, no growable container, no typed allocation from a byte arena | Yes, as new packages; needs FR2 decided first |
| No bound or variant annotation for loops; no declared recursion depth | Yes (new clause, programs only become accepted) |
| No non-tail recursion at all | Yes |
| No compile-time function evaluation; tables are generated by Python scripts | Yes |
| Methods cannot be called under `forbids` (F3) | Yes, but it is a soundness fix as well |
| No effect polymorphism: a generic combinator cannot say "performs what its argument performs" | Yes, with care for FR1 |
| No located message for bounds and division traps; none on the native lane | Yes |
| Leaking a `Buffer` (never calling `c.disown`) is silent | Yes (a warning) |
| No single inventory of trusted constructs for an auditor | Yes |
| `OAK-D0104` unused results | Yes as a warning; as a strict rejection it is breaking for strict modules |

## 7. Debt and maintainability

- `discipline` has five hand-written tree walks (`collectCallEdges`, `countCalls`,
  `forEachWhileInFunction`, `countAssignments`, `findAssignment`), each covering a different subset
  of node kinds and none failing closed on an unknown kind. F11, F12 and part of F10 are the result.
  The effect checker uses one reflective walker and has no such gap.
- The effect checker decides "is this a function value" from type *syntax* instead of the checker's
  recorded types (`compiler/effects.go:518–546`); `rowContext` already has the type checker.
- `analyzeEffects` keeps the first function of a name and drops later ones (`:134`).
- The verdict of an analysis depends on whether the inliner ran (F14); the located-assertion test
  does not exercise an inlined helper (F17).
- No test pins the number of `OAK-D0103` loops in the standard library, so it can only grow.
- `OAK-E0103` for a method call reads "a call through a value at (".
- `Oak.BoundedLoop` and `Oak.EffectRows` prove properties of models that the Go code does not
  implement (F10, F2–F4); nothing checks the correspondence.

## 8. Connecting discipline to the native prover

Today the three discipline obligations reach a proof only through Lean: `OAK-D0103` is stated by the
REPL's `:lean` over `Oak.Loops`, the rank certificate's meaning is `Oak.Discipline`, and an `assert`
is a trap obligation only inside a theorem body. To replace Lean here:

- **Loops.** Treat the shape recognizer as a hint and emit one bit-level condition per loop: under
  the guard, the counter after the step is greater than before (no wrap), and the bound is not
  written on any path of the body. `oak prove`'s bit-level decider already has wrapping arithmetic
  and counted loops; it would refute `l02`, `l03`, `l12` and `l13` with a counterexample in
  microseconds. A loop outside the shape takes a variant written in Oak (`decreases expr`), decided
  on the same ladder. Strict then means "no open or refuted loop obligation", and `admit` names
  obligations, not a whole code.
- **Recursion.** The rank certificate is already computed natively. State `Ranked` and the two
  theorems in `spec/oak/` as was done for effects and patterns, and check the certificate against a
  call graph that includes indirect edges (F12 first).
- **Assertions and bounds.** The extent-fact engine is already a prover for index bounds, written as
  dataflow in Go with no kernel behind it; F1 is what that costs. Either its facts become
  obligations the bit-level decider confirms, or it is differentially tested against the native
  lane, which trapped on every F1 program. Per-function discharge of `assert` conditions fits the
  same path.
- **Effects.** `spec/oak/effects.oak` decides laws of a three-function model. Write the closure and
  row check itself in Oak and run the Go checker against it on generated programs; every bypass in
  F2–F4 is a five-line program that such a comparison finds.
- **Speed.** These conditions are one comparison and one addition over at most 64 bits each; cache
  them by function hash and they cost nothing on a warm build.

## 9. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| W1 | Kill global-index extent facts in every block form and within an expression | F1 | `crit/c01`, `c02`, `c03`, `c05` and `glob/g07` exit 133 on the C path; new test covers function body, conditional arm, deferred block and `&&` right operand; C and native agree on all five | S | P0 | |
| W2 | Resolve effect-checker callees by checked type and fail closed | F2 | `p04`, `p09`, `p13`, `p57`, `p84`, `mod1/app_b` give `OAK-E0103` | M | P0 | |
| W3 | Keep clauses through specialization; analyze methods and calls to them | F3 | `p21`, `p20b`, `p92` give `OAK-E0101`; `p93` gives `OAK-E0102`; `p16b` gives `OAK-E0101` with a named path | S | P0 | |
| W4 | Check assignments to rowed locals, parameters and fields | F4 | `p41`, `p42`, `p55` give `OAK-E0105` | S | P0 | FR4 |
| W5 | Closed effect vocabulary with implications; relabel the library | F5, F6, FR1 | `p46` is an error; `p59`, `p60`, `p61` give `OAK-E0101`; a test enumerates every `c.extern` in `stdlib/` against a table | M | P0 | maintainer decision 2 |
| W6 | Decide `Memory.Allocate` and align `60` §6, `75` §9, `85` §4 | F21, FR2 | The three chapters state one rule; `host_capabilities_cli_test.go` pages test cites it | S | P0 | maintainer decision 1 |
| W7 | Require `unsafe` and record an assumption for machine-assumption intrinsics; expose machine effects to `forbids` | F7, F8 | `unsafe/u01` is rejected outside `unsafe`; inside, `oak vet` lists the assumption; `forbids { Memory.MMIOWrite }` gives `OAK-E0101` | M | P0 | W5 |
| W8 | Make the loop recognizer sound | F10, FR7 | `l02`, `l03`, `l12`, `l13`, `l06`, `l05b`, `l04b` give `OAK-D0103` under strict | M | P0 | |
| W9 | One fail-closed walker for all discipline analyses | F11, F12 | `l10`, `l15`, `l16` give `OAK-D0103`; `r02`–`r05` give `OAK-D0101` | M | P0 | |
| W10 | Lower tail calls for any scrutinee | F13 | `r06` exits 0 at `--opt 0` with 3e8 iterations; test builds at `-O0` | S | P0 | |
| W11 | Run discipline on one tree for `vet` and `build` | F14 | `vet` and `build` give the same strict verdict on `l04` and `l04b` | S | P0 | W8 |
| W12 | Print discipline warnings on default builds | F14 | `oak build disc/l00_fresh.oak` prints the `OAK-D0103` line | S | P1 | |
| W13 | Standard library clean under strict, with a ratchet | F15 | A test counts `OAK-D0103` per package and fails on an increase; zero for the v1 cut | L | P1 | W8 |
| W14 | Located traps for bounds, division and shift, on both lanes; fix the inlined file name | F16–F18 | `trap3/t01` prints `file:line` under `--native`; `trap3/t03` prints an index message; no message contains `inline:` | M | P1 | |
| W15 | Specify trap status and `oak run`'s status for a signalled program | F18, FR9 | `90-backend.md` states it; a CLI test pins it | S | P1 | |
| W16 | Record extern bindings and effect assertions as assumptions | F19 | `oak vet` on `unsafe/u02` lists both externs; strict needs `admit` | S | P1 | maintainer decision 3 |
| W17 | `c.own` with an expression argument | F20 | `unsafe/u05b` builds and exits 0 | S | P1 | |
| W18 | Check `effects { }` on functions with a body | F9, FR3 | `p90` is rejected | S | P1 | |
| W19 | State and enforce the global mutability rule | F23, FR6 | `83-modules.md` states cross-package assignment is illegal; a test pins the diagnostic | S | P1 | maintainer decision 6 |
| W20 | Loop and recursion obligations on the `oak prove` ladder | §8 | `oak prove` reports each strict loop obligation as decided, refuted or open; `l03` is refuted with a counterexample | L | P1 | W8, W9 |
| W21 | Declared loop variants and recursion depth bounds | gaps | A binary search with a `decreases` clause is accepted under strict | L | P2 | W20 |
| W22 | Parameterized effects | STABILITY | `forbids { Memory.Allocate[a] }` checks | L | P2 | W5, W6 |

## 10. Open questions for the maintainer

1. Does `Memory.Allocate` mean "takes memory from the host" only? Recommended: yes; reservations in
   owned storage carry no effect, and if they ever do it is under another name.
2. Closed or open effect vocabulary? Recommended: closed built-in table with implications, plus
   per-package declarations for user effects, so an unknown name is an error.
3. Should calling an extern require `unsafe`? Recommended: no; record every extern binding and its
   effect clause as an admissible assumption instead.
4. May a rowed binding be reassigned? Recommended: yes, with the same check as its initializer.
5. Is a strict-accepted loop allowed to wrap its counter? Recommended: no; require the no-wrap
   condition, by proof or by rejecting `<=` and steps above 1 without it.
6. Are top-level bindings mutable by default in 1.0? Recommended: keep it, state the rule, forbid
   cross-package writes explicitly, and treat never-assigned globals as constants in the spec.
7. Should strict be able to cover dependencies, so a program can claim bounded execution end to
   end? Recommended: add a whole-program report in `oak vet` for 1.0 and make the library clean (W13).
8. Is "no non-tail recursion" the 1.0 rule? Recommended: yes for 1.0, said plainly in the book.
9. What does a trap promise? Recommended: one located line on fd 2 for every trap class on every
   hosted lane; termination by the platform's trap signal; `oak run` returns 128 + signal.

## 11. Outside my scope

O2, O3 and F20 are failures of the C compiler on generated C. `specification` has since gained #826
(`df791979`, C-stage failures as Oak diagnostics), which is newer than `$OAK_HEAD`; I did not test
with it, and it changes how such a failure is reported, not whether the program builds.

- **O1.** `derive.hash` on a record with signed fields fails inside the generated function. It is the
  example in `83-modules.md` §6.6. `Point: type = struct { x: i32, y: i32 }` /
  `point_hash: (v: Point): u64 = derive.hash` gives
  `error[OAK-T0000]: __derive_hash_Point:0:6: cannot widen i32 to u64` (`$WORK/misc/derive_hash_i32.oak`).
  Reproduces at head.
- **O2.** A function that returns a function type emits invalid C:
  `keep: (f: (c.Int) -> c.Int): (c.Int) -> c.Int = f` gives "void function 'oak_keep' should not
  return a value" (`eff/p40b`). A variant with a function payload gives "field has incomplete type
  'void'" (`eff/p12`). Reproduce at head.
- **O3.** A conditional whose arm is a block with statements, used as a call argument, operand,
  record field or indexed-store value, emits statements inside a C `?:` (`disc/l15`, `l16`, `l07`,
  `l09`, `l14`). Reproduces at head.
- **O4.** `--native` rejects a valid program: for `IDX < len(t) && smash() ? ...` the verifier reports
  "asm unit put ... disagrees with its Oak body ... asm yields 0, Oak yields 4"; its Oak-side model
  applies the callee's global write without the short circuit (`crit/c03`). Reproduces at head.
- **O5.** `OAK-B0106` prints a Go pointer: `writable span "$argument:1:0x241169aa28f0" may overlap`
  (`glob/g03`), so the diagnostic text differs from run to run.
- **O6.** SUSPECTED, seen once and not reproduced in four retries: an executable written by
  `--link oak` over a path that had just held a C-linked binary was killed with SIGKILL on first run.
