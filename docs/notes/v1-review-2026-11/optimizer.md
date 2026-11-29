# Oak v1.0.0 readiness review: optimizer and optimization levels

Reviewer `optimizer`. Snapshot `specification` @ `6152059b` (`$REPO`),
compiler `$OAK`. Every reproduction was re-run with `$OAK_HEAD` (newest `specification`, `40d236d3` per the
coordinator; the binary carries no VCS stamp, so I could not confirm its commit myself). Host: darwin/arm64,
Apple clang. Probe programs and logs are under
`probes/optimizer/`
(`probes/`, `diff/`, `repro/`).

## 1. Scope covered

**Read in full:** `compiler/inline.go`, `compiler/canonical.go`, `compiler/canonical_integer.go`,
`compiler/optimize.go`, `compiler/native_search.go`, `compiler/verdict_cache.go`, `compiler/wasm.go`,
`cbuild.go`, `build_cmd.go`, `opt_level_cli_test.go`, `codegen/byte_pack.go`, `codegen/dispatch.go`,
`codegen/aarch64_no_neon_test.go`, `.github/workflows/no-neon.yml`, `docs/notes/optimization-2026-09.md`,
`docs/notes/cpu-dispatch-design-2026-09.md`, issue #541, commit `c3590656` (#821), PR #797 (description and
file list), head commit `f1f963e1`.

**Read in part:** `opt/search.go` and `opt/candidate_artifacts.go` (selection rule), `nativegen/opt.go`
(all 41 transform definitions), `nativegen/rewrite.go`, `nativegen/inline.go`, `nativegen/vector_fold.go`,
`nativegen/multiply_add.go`, `compiler/native_bodies.go`, `compiler/compilation.go` (pipeline order),
`optir/sccp.go` (constant evaluation), `asm/blast.go` and `asm/verify.go`/`asm/loops.go` (budgets, verdict
construction, order racing), `typechecker/extents.go` (header), `toolchain/toolchain.go`,
`testrunner/native.go`, `docs/spec/90-backend.md` §15–§16, `docs/spec/10-syntax.md` §3d,
`docs/spec/85-discipline.md` §2, Lean files `StrengthReduction`, `Reduction` and the theorem lists of the
other law files.

**Ran:**
- Differential run: 114 programs with a `main` (17 `golden/`, 21 `examples/`, 76 `compiler/testdata/`), each
  built with `--opt 0`, `1`, `2`, `3` and `--native`, exit status and output compared (570 builds).
- The emitted C of the 92 buildable programs compiled with `-fsanitize=address,undefined` and run.
- 20 targeted probes (inliner, byte pack, bounds-check elimination, tail calls, dispatch, stack arguments,
  vectorization on a freestanding target, fast-math flags), each against the interpreter (`oak repl`).
- Determinism: three `--native --verify-fresh` builds each of three programs, hashes compared.
- `go test ./compiler -run 'TestE2ENativeIfConversion$|TestE2ENativeVectorMap$' -count=1 -v` (issue #541).

**Not done:** a line-by-line read of `optir/` (17.8k lines) and `nativegen/` (30.7k); the notes
`optimizer-search`, `proof-guided-optimization`, `llvm-optimization-catalog`, `optimizer-artifact-dag`,
`native-optimization` and `stateful-copy-contract` were skimmed by heading plus selected sections only. The
RV64 lane and linux/arm64 were not executed (no user-mode QEMU). Lean was not built. `oak test`'s dispatch
check was not run. No exploit was attempted for the verdict-cache finding.

## 2. What is solid

Only things I checked.

- **Behavior is the same at `--opt 0`–`3`** for 91 of 92 buildable corpus programs, and `--native` agrees
  with the C path on 89 of 90 (the one exception is finding 5). Caveat: the corpus is a weak oracle — 69 of
  the 92 exit with status 42 and only two print anything.
- **No undefined behavior detected in emitted C**: 92 of 92 programs run clean under ASan and UBSan with the
  same exit status. The arithmetic prelude computes in unsigned space, traps on division by zero and
  out-of-range shifts, and handles `MIN / -1`.
- **Floating point is pinned.** `-ffp-contract=off` is in the fixed flag list (`cbuild.go:96`,
  `testrunner/native.go:196`) and is appended after `OAK_CFLAGS`, so it wins; the emitted C carries
  `#pragma STDC FP_CONTRACT OFF` and an `FLT_EVAL_METHOD` check; `-Ofast` is refused by `parseOptLevel` and a
  test pins that; the native `multiply-add` transform is integers only (`nativegen/multiply_add.go:47`); a
  fused multiply-add is emitted only for the `fma` intrinsic; float fold vectorization keeps the additions
  in source order.
- **No aliasing or range assumptions reach the C compiler.** The emitter writes no `restrict`,
  `__builtin_assume` or `assume_aligned` (grep of `codegen/`), so a borrow-checker hole cannot become C
  undefined behavior by that route.
- **Bounds-check elimination held on four adversarial probes** (wrapped `len(v) - 4` without a minimum-length
  fact; index advanced after the loop guard; assignment inside a guarded arm; loop bound unrelated to the
  view): all trap with status 133 on the C path and natively.
- **Verifier and search budgets are step counts, not time.** No `time.Now`, timeout or CPU-count dependence
  in `asm/`, `opt/`, `optir/`, `nativegen/` or `compiler/` outside trace output and the protocol-refinement
  tool. Three fresh native builds of each of three programs were byte-identical.
- **The gate worked on a real allocator bug.** At the snapshot the `reallocate` transform dropped the stores
  of outgoing stack arguments; the verifier returned `trusted` ("unbound register read at line 12 (bl tail)"),
  and because `reallocate` is gated the search kept the plain lowering, which proved. Head commit `f1f963e1`
  fixes the transform. Both compilers return 43 for the probe.
- **SCCP constant folding** (`optir/sccp.go:559-634`) matches Oak's semantics on what I read: wrap at the
  type's width, `MIN / -1` and `% -1`, and division by zero or a shift count at or past the width left
  unfolded so the trap stays.
- **Dispatch probes** use the correct bits on linux/arm64 and the correct sysctl names on darwin/arm64; a
  feature in the build baseline is selected statically; realizations are no longer forced inline (#821).
- An invalid `OAKOPT` or `--opt 7` is refused with a clear message.

## 3. Findings

**Head status.** F1, F2, F3, F4, F5, F8 and F11 were re-run with `$OAK_HEAD` and reproduce. For F6, F7, F12
and F13 the cited code is unchanged at head: `git diff 6152059b origin/specification` is empty for
`compiler/inline.go`, `codegen/byte_pack.go`, `opt/search.go`, `compiler/verdict_cache.go`,
`codegen/dispatch.go` and `nativegen/opt.go`. F9, F10 and F14 were measured at the snapshot only. Nothing
below is fixed at head; the one optimizer fix there, `f1f963e1`, is the `reallocate` bug described in
section 2.

| # | Finding | Severity | Status |
| --- | --- | --- | --- |
| F1 | Source inliner reorders effects; globals passed by name | critical | CONFIRMED |
| F2 | Byte pack drops `u32` wrap: C path traps, native and interpreter return a value | critical (narrow, fail-closed) | CONFIRMED |
| F3 | `--native` ships optimized bodies on `trusted` and zero-input `witnessed` verdicts | high | CONFIRMED |
| F4 | Native lane emits NEON on freestanding ARM64, no opt-out | high | CONFIRMED |
| F5 | Tail recursion overflows the stack at `--opt 0` (and mutual under `--native`); `oak build` silent | high | CONFIRMED |
| F6 | Verdict cache: shared temp directory, unauthenticated, keyed on executable size and mtime | high / medium | CONFIRMED by reading |
| F7 | Eight undocumented variables change generated code | medium | CONFIRMED |
| F8 | `--native` hard-fails on a function that never returns | medium | CONFIRMED |
| F9 | #541 stale; which forms prove is not pinned | low / medium | CONFIRMED |
| F10 | Default `-O1` is 5–7× behind `-O2`; `oak test` builds differently | medium | CONFIRMED |
| F11 | Callers of dispatched functions "proven" on an unstated assumption | medium | CONFIRMED |
| F12 | Lean laws linked by name only; one citation dangling | low | CONFIRMED |
| F13 | `oak vet` and `oak build` check different trees | low | structure CONFIRMED |
| F14 | `OAK_CFLAGS=-ffast-math` accepted | low | CONFIRMED build, no changed result |

### F1. The source-level inliner reorders side effects and turns call-by-value into call-by-name

**Severity: critical (miscompile). Status: CONFIRMED. Reproduces at head.**

`source.inline.leaf.v1` (`compiler/inline.go`) runs before type checking in every code-emitting stage
(`compiler/compilation.go:526-527`), at every `--opt` level and under `--native`, and cannot be switched
off. Four independent defects, one root cause: the pass models only writes through span parameters as
effects.

1. A helper that assigns a package global (or a global array element, or performs an atomic operation) is
   treated as pure: `collectWrites` records writes to parameters only (`inline.go:985-1000`).
2. Hoisting a helper's body in front of the statement moves it ahead of operands already evaluated to its
   left. Only a non-inlined, non-builtin call sets `blocked` (`inline.go:578-588`); a read of a global, an
   element read and `atomic_load_*` do not (`inline.go:620`, `663-676`).
3. Each argument of a call filling a statement slot gets a fresh `hoister` (`inline.go:500-502`, `553-557`),
   so `blocked` does not carry from one argument to the next: an inlined helper in argument 2 runs before a
   non-inlined call in argument 1.
4. A plain identifier argument is substituted for the parameter by name, and `declaredAs` accepts package
   globals (`inline.go:724-727`, `948-957`). The callee then reads the global at each use instead of the
   value at the call.

The specification is unambiguous (`docs/spec/10-syntax.md` §3d: "two operands that could each observe the
other's effects — a call and a call, a call and a read of state the call may write — happen in source
order"), the interpreter follows it, and `compiler/e2e_evaluation_order_test.go` does not cover these shapes
(its only effectful helper writes through a span, which is never hoisted).

Reproduction A (call-by-name; the "exchange" idiom):

```oak
current: u32 = 1

exchange: (next: u32, old: u32): u32 {
  current = next
  old
}

main: (): u32 {
  exchange(u32(7), current)
}
```

```
$ for l in 0 1 2 3; do oak build --opt $l -o x eo7.oak; ./x; echo -n "O$l=$? "; done
O0=7 O1=7 O2=7 O3=7
$ oak build --native -o x eo7.oak; ./x; echo $?
native: native backend: asm unit main: proven equal to its Oak body (linear normal form 7 (mod 2^32)) and the package state it writes (current)
7
$ (interpreter, same program with the last line as an expression)   ->  1
$ oak build --emit-c ...:   current = ((u32)( 7 )); return current;
```

Reproduction B (two calls reordered):

```oak
journal: u32 = 0

slow_a: (): u32 {
  i: u32 = 0
  while i < u32(1) {
    i = i + u32(1)
  }
  journal = journal * u32(10) + u32(1)
  u32(1)
}

mark_b: (): u32 {
  journal = journal * u32(10) + u32(2)
  u32(2)
}

pair: (a: u32, b: u32): u32 = a + b

main: (): u32 {
  r: u32 = pair(slow_a(), mark_b())
  journal + r - u32(3)
}
```

Compiled: 21 at `--opt 0`–`3` and `--native`. Interpreter: 12. The emitted `main` runs `mark_b`'s body, then
calls `oak_slow_a()`.

Reproduction C (read before a writing sibling) and D (atomics):

```oak
g: u32 = 0
bump: (): u32 {
  g = g + 1
  g
}
main: (): u32 {
  g * 10 + bump()
}
```

Compiled 11, interpreter 1. The same with `counter: Atomic[u32]`,
`atomic_load_relaxed(counter) * 10 + bump()` and `bump` using `atomic_fetch_add_relaxed`: compiled 11,
interpreter 1. With a global array (`t[0] * 10 + poke()`): compiled 11, interpreter 1.

Three consequences beyond the wrong results:

- **The native verifier certifies the miscompiled program.** `asm.Verify` judges machine code against the
  body after this pass, so it reports `proven` for the wrong value (output above). The inliner is therefore
  in the trusted base of `--native` and `--verified`, with no validation of its own. (`--verified` refuses
  programs with globals, which keeps the global-based reproductions out of it today.)
- **`oak prove`, the Lean extraction and the interpreter see the program as written**
  (`compiler/compilation.go:83-88`), so a property proved of the source can be false of the binary.
- **Comments change behavior.** The candidate rule is a source line span
  (`fn.EndToken.Line-fn.Token.Line > 12`, `inline.go:282`). Reproduction A with eleven comment lines inside
  `exchange` returns 1; without them, 7.

Why it matters for 1.0: this is a silent wrong-code bug in ordinary safe code at the default settings, on
the tier-1 C path, in a pass a user cannot disable. The standard library's I/O simulator is built on package
globals (about 49 scalar, array and atomic global declarations in `stdlib/*.oak` by a regex count), which is
the state shape the bug needs. I did not find an affected call site in the standard library; I did not
search exhaustively.

### F2. Byte-pack recognition replaces wrapping `u32` index arithmetic with 64-bit arithmetic

**Severity: critical by the brief's definition (miscompile, C path disagrees with the native path); narrow
and fail-closed. Status: CONFIRMED. Reproduces at head.**

`codegen/byte_pack.go` rewrites `u32(v[o+K]) | u32(v[o+K+1]) << 8 | …` into
`oak_byte_pack_le_u32(v, (u64)(o) + K)` (`byte_pack.go:137-139`) with one range check
(`byte_pack.go:122`). Oak's `o + u32(K)` wraps modulo 2^32; the helper's offset does not. When the wrapped
indices are in range the source yields a value and the C traps.

```oak
pack4: (v: []u8, o: u32): u32 {
  u32(v[o + u32(4)]) | (u32(v[o + u32(5)]) << u32(8)) | (u32(v[o + u32(6)]) << u32(16)) | (u32(v[o + u32(7)]) << u32(24))
}

main: (): u32 {
  data: [8]u8
  data[0] = u8(7)
  v: []u8 = view(&data)
  off: u32 = u32(4294967292)
  pack4(v, off) & u32(255)
}
```

```
$ oak build -o x bp1.oak; ./x; echo $?            133   (trap; same at --opt 0, 2, 3)
$ oak build --native -o x bp1.oak; ./x; echo $?   7     ("proven equal to its Oak body (linear normal form 7)")
$ interpreter                                     7
```

The `_proven` twin is not affected as far as I can tell: the extents checker only proves offsets from the
wrap-free spelling `i < len(v) - K` (`typechecker/extents.go:21-26`), under which no wrap occurs. Why it
matters: one program, two answers depending on `--native`; and in-tree Oak code uses this spelling with a
nonzero base (`asm/selfhost/objects.oak:171`).

### F3. Under `--native`, optimized bodies ship without a proof, including on a "witnessed" verdict backed by zero inputs

**Severity: high. Status: CONFIRMED (selection rule read; shipped forms observed). Reproduces at head. No
wrong result demonstrated.**

`docs/spec/90-backend.md` §16 rule 3 (line 1157) says a body the checker and verifier refuse "is re-lowered
without the transform" and "No optimization is trusted because its pass is believed correct."
`asm/verify.go:10659` says "Trusted is a refusal to prove, never a proof verdict." The search does this
instead (`opt/search.go:392`, `opt/candidate_artifacts.go:404-425`): the strongest verdict wins, the cheaper
body on a tie, and only a body carrying a *gated* transform is replaced when the best verdict is `trusted`.

- 18 of the 41 transforms are not gated (`nativegen/opt.go:207-717`): `strength-reduce`, `elide-guards`,
  `reuse-flags`, `unroll-reductions`, `unroll-fills`, `vectorize-reductions`, `vectorize-maps`,
  `unroll-vector-maps`, `vectorize-lanes`, `unroll-constant`, `vectorize-folds`, `unroll-vector-folds`,
  `hoist-invariants`, `vector-homes`, `late-cleanup`, `multiply-add`, `value-select`, `vector-blocks`. They
  ship on a `trusted` verdict whenever the plain lowering is also only `trusted`.
- All 41 ship on `witnessed` when the plain lowering is `witnessed`.
- `witnessed` can mean no evidence at all: `asm/loops.go:4481` builds the verdict with the count of inputs
  checked, which may be 0.

Observed with `oak build --native --opt-report`:

```
examples/strings/strings.oak, text_trim_space:
  passed    hoist-invariants   1 site(s), trusted
  passed    late-cleanup       1 site(s), trusted
  missed    verify   the identity form was judged trusted: asm unit text_trim_space: not verified (the Oak body contains a call to text_require whose body contains a condition that is not a comparison (*ast.InvocationExpression))
  analysis  search   73 candidate(s) considered, 73 lowered, 3 verified; selected hoist-invariants+late-cleanup (trusted, cost 8778.0; identity 9290.0)

examples/stdlib_intrusive_queue.oak, slist_remove_Task:
  missed    verify   the identity form was judged witnessed: ... agrees with its Oak body on 0 concrete inputs (evidence, not proof: loop 1's continue conditions were not proven equal)
  analysis  search   66 candidate(s) considered, 66 lowered, 3 verified; selected hoist-invariants+schedule+reallocate+trim-callee-saves+elide-redundant-guards+late-cleanup+post-schedule-cleanup (witnessed, cost 13849.0; identity 14518.5)
```

Across the 92 native builds of the corpus the final verdicts were 228 proven, 33 not verified and 15
witnessed, 8 of those on 0 inputs. The project's own record says where this leads: the September `blake3`
miscompile was "in a body the verifier trusts" and "the verifier's trust boundary is where miscompiles live"
(`docs/notes/optimizer-search-2026-09.md:999-1021`). Why it matters: the maintainer's stated v1 direction is
that verification is the point; today the unverified sixth of native bodies are also the ones that receive
unverified loop-invariant motion and cleanup. Memory safety of guard elision is separately held by the seam
checker, which I did not audit.

### F4. The native lane introduces NEON on freestanding ARM64 with no way to forbid it

**Severity: high for kernel and bare-metal users (freestanding is not tier 1). Status: CONFIRMED.
Reproduces at head.**

```oak
pub sum: (v: []u32): u32 {
  i: u32 = 0
  acc: u32 = 0
  while i < len(v) {
    acc = acc + v[i]
    i = i + u32(1)
  }
  acc
}
```

```
$ oak build --target freestanding/arm64 --native -o vec1.o vec1.oak && objdump -d vec1.o | head
       0: 4f00e401   movi  v1.16b, #0x0
      30: 3dc00150   ldr   q16, [x10]
      3c: 4eb08421   add   v1.4s, v1.4s, v16.4s
```

The source names no vector type. The vector transforms are registered `arm64Only` with no target or feature
condition, the lane has no general-registers-only mode (no hit for such a switch in `nativegen/`,
`compiler/native*.go`, `target/`, `machine/`), and the only opt-out is the undocumented
`OAK_OPT_SKIP`. Kernel code that has not enabled FP/SIMD traps on the first instruction; kernel code that
does not save vector registers on entry corrupts user state. The C path has exactly this covered
(`OAK_SCALAR_SIMD`, `-mgeneral-regs-only`, the `no-neon.yml` job); the native lane does not.

### F5. Stack use of tail recursion depends on `--opt` and `--native`, and `oak build` says nothing

**Severity: high. Status: CONFIRMED. Reproduces at head. This is the one cross-level mismatch the
differential run found.**

The natural spelling of direct self tail recursion is enough:

```oak
count: (n: u32, acc: u32): u32 = n == u32(0) ? acc | count(n - u32(1), acc + u32(1))

main: (): u32 {
  count(u32(3000000), u32(0)) & u32(127)
}
```

```
--opt 0: exit 139 (SIGSEGV)    --opt 1: exit 64 (correct)    --native: exit 64
$ oak build -o x st1.oak        (prints nothing)
$ oak vet st1.oak
warning[OAK-D0102]: 1:59: tail recursion through [count] relies on tail-call elimination the backend does not guarantee yet
```

Mutual recursion (`is_even`/`is_odd` over 3,000,000, same conditional shape) gives exit 139 at `--opt 0`
**and** under `--native`, and exit 0 at `--opt 1`–`3`; using one parameter name in both functions does not
change that.

`docs/spec/85-discipline.md:66-68` requires tail calls to cost no frame "rather than trusting a downstream C
compiler". The C backend lowers only matches over an identifier scrutinee with literal patterns; a
conditional on a comparison is left to the C compiler and recorded as OAK-D0102, which only `oak vet`
shows. I rate it high rather than critical because the difference is stack exhaustion on a recorded
obligation, not a wrong value. For a 1.0 user it means a program that works at the default level crashes
when rebuilt at `--opt 0` for debugging, or (mutual case) with `--native`.

### F6. The verdict cache decides what ships and what `--verified` accepts, and it is keyed and stored weakly

**Severity: high for the integrity of `--verified` on shared hosts; medium otherwise. Status: CONFIRMED by
reading; poisoning not attempted (SUSPECTED exploitability).**

- Location: `filepath.Join(os.TempDir(), "oak-verify-cache")` (`compiler/verdict_cache.go:59`), outside
  `OAKCACHE`. My private `OAKCACHE` did not isolate it ("10 of 10 verdicts from the verdict cache" on a first
  build). On Linux that is `/tmp/oak-verify-cache`.
- `os.MkdirAll(dir, 0o700)` (`verdict_cache.go:247`) succeeds on a directory someone else created; entries
  are plain JSON `{version, kind, message, callees}` with no authentication. A local user who can compute a
  key (same compiler, same source) can plant `"kind":"proven"`.
- `--verified` reads the cache (my `--verified` run reported "1 of 1 verdicts from the verdict cache"); only
  `--verify-fresh` bypasses it.
- The compiler's identity in the key is the executable's size and modification time
  (`verdict_cache.go:72-76`), not its content or a verifier revision. Packaging that normalizes mtimes makes
  two compiler builds of equal size share verdicts.
- No size bound: 18,801 files on this machine.

`docs/notes/optimizer-artifact-dag-2026-09.md` §8 lists what a persistent cache needs (implementation and
verifier revisions, corruption detection, bounded storage); this cache predates it and has none of them.

### F7. Eight undocumented environment variables change the generated machine code

**Severity: medium. Status: CONFIRMED.**

`OAK_VERIFY_BUDGET`, `OAK_OPT_SKIP`, `OAK_OPT_BEAM`, `OAK_NATIVE_UNROLL_SMALL`,
`OAK_NATIVE_LOOP_RESULT_HOMES`, `OAK_NATIVE_ONLY`, `OAK_VERIFY_OFF`, `OAK_VERIFY_ONLY`
(`compiler/native_search.go:202-233`, `asm/blast.go:119-133`, `compiler/native_bodies.go:37`,
`asm/verify.go:10662`). None appears in `oak help environment` or the table in
`docs/spec/115-tooling.md`, none is echoed in build output, and unknown names in `OAK_OPT_SKIP` are ignored,
so a typo silently does nothing. A stray variable in a CI environment changes the binary with no trace.

### F8. `oak build --native` fails on a function that never returns

**Severity: medium. Status: CONFIRMED. Reproduces at head.**

```oak
main: (): i32 {
  i: i32 = 0
  while true {
    i = i + 1
  }
  i
}
```

```
$ oak build --native -o x unbounded_loop...oak
error[OAK-0000]: native backend: the checker refuses the lowering of main: main:4: label done_5 has no known stack displacement: it is only reachable by a later branch
```

The same refusal hits `golden/tail_recursion_0_source.oak` (`countdown` with no base case). The C path
builds both. A checker refusal of the plain lowering is a hard error rather than a fallback to C for that
function.

### F9. Issue #541 is stale; the mechanism behind it is not gated

**Severity: low (issue hygiene) plus a medium structural gap. Status: CONFIRMED.**

Both tests the issue names pass at the snapshot:

```
--- PASS: TestE2ENativeIfConversion (2.68s)
--- PASS: TestE2ENativeVectorMap (3.27s)
```

What it meant for a user: two verifier commits on 2026-09-16 changed node allowances, the if-converted and
vectorized candidates of five functions fell from `proven` to `witnessed`, and the search kept the slower
proven forms. Same source and flags, new compiler, slower code, and no message unless `--opt-report` is on.
Nothing but those two shape tests pins which forms prove; a budget change can demote any other form
unnoticed.

### F10. The default level is `-O1`, 5–7× behind `-O2`/`-O3`/native on a reduction loop, and `oak test` builds differently from `oak build`

**Severity: medium (a default that will be frozen). Status: CONFIRMED.**

A `u32` sum over 4096 elements, 400,000 rounds, best of five: `--opt 1` 0.67 s, `--opt 2` 0.13 s, `--opt 3`
0.09 s, `--native` 0.09 s (`--opt 0`: about 8 s). The published comparisons with Rust and C are at `-O2` or
`-O3` (`BENCHMARKS.md:24`, `benchmarks/native/README.md`), not at what `oak build` produces. `oak test`
compiles with a fixed `-std=c11 -O1 -g` (`testrunner/native.go:196`) and has no `--opt` or `--native`, so
tests never run the level or lane a user ships, and they use a different C standard from the build's
`-std=c99`.

### F11. A caller of a dispatched function is reported "proven" on the assumption that the realization equals the body

**Severity: medium. Status: CONFIRMED. Reproduces at head.**

```oak
wrong: (x: u32) -> u32 dispatch { crc: wrong_realization } = x + u32(1)

wrong_realization: (x: u32) -> u32 = x + u32(2)

main: () -> i32 = i32_bits_u32(wrong(u32(1)))
```

```
$ oak build --native -o x dp1.oak; ./x; echo $?
native: native backend: asm unit main: proven equal to its Oak body (linear normal form 2 (mod 2^32)) (callees taken at their Oak bodies: wrong)
3
```

The design note says the claim is "never assumed by the verifier"; the verdict message does not mention the
assumption. `oak test` compares a realization with its body only for functions with an integer or Bool
result and no span parameter (`codegen/dispatch.go:210-221`), so realizations that write through a span are
never compared.

### F12. Lean justifies nine rewrites by name only, and one cited theorem does not exist

**Severity: low. Status: CONFIRMED.**

Law-backed rewrites cite `Oak.BlockedFill.blocked_fill_eq`, `Oak.ConstantUnroll.loop_eq_unrolled`,
`Oak.Fold.blocked_eq`, `Oak.Lanes.blocks_eq`, `Oak.Map.blocked_eq`, `Oak.Map.grouped_eq`,
`Oak.Reduction.unrolled4_eq`, `Oak.Reduction.vector16_eq`/`vector8_eq` and `Oak.SpanForward.let_forward`
as strings; the Go matcher that decides a loop is an instance of the schema is unchecked, and the verifier
then judges machine code against the rewritten body. `nativegen/opt.go` (the `vectorize-reductions` entry)
cites `Oak.Reduction.vector4_eq`, which is not in `spec/lean/Oak/Reduction.lean`.

### F13. `oak vet` and `oak build` check different programs

**Severity: low. Status: CONFIRMED structure; consequences SUSPECTED.**

Inlining and canonicalization run before the borrow checker, the discipline analysis and the effect check
(`compiler/compilation.go:526`, `562`, `621`), but only in code-emitting stages. I did not find a program
the two judge differently; finding one would confirm a consequence.

### F14. `OAK_CFLAGS` can turn on fast-math with nothing to stop it

**Severity: low. Status: CONFIRMED that the build succeeds; no changed result demonstrated.**

`OAK_CC=cc OAK_CFLAGS=-ffast-math oak build --opt 2` builds; clang warns only that `-ffp-contract=off`
overrides the contraction part. The emitted C has no `#error` under `__FAST_MATH__`.

### Outside my scope

- **Package globals are emitted under their raw C names.** `remove: u32 = 0` or `stderr: u32 = 0` fails the
  build with a C error (`redefinition of 'remove' as different kind of symbol`); `log` fails under
  `--native`. Owner: C backend.
- `view_as`/`span_as` emit their argument twice (`codegen/codegen.go:3603-3609`); harmless only while the
  argument cannot have effects. Owner: C backend.
- `no-neon.yml` triggers on pull requests only, so direct pushes to `specification` skip it. Owner: CI.
- `oak_cpu_init` is an external symbol in every emitted translation unit, so two Oak-built objects in one C
  program would collide (SUSPECTED, read only). Owner: FFI.

## 4. Answers to the assignment's questions

### Q1. Pass inventory, pipelines and levels

`--opt` and `OAKOPT` set the C compiler's `-O` level and nothing else (`cbuild.go:98-141`;
`90-backend.md` §16 rule 5). No Oak pass reads it. **No level disables Oak's own optimization**: `--opt 0`
still inlines, canonicalizes, elides proven checks, recognizes byte packs and forces helpers inline
(`always_inline`), and under `--native` the full candidate search runs at every level.

| Pass | Where | C path | Native | Wasm | Tied to `--opt` |
| --- | --- | --- | --- | --- | --- |
| `source.inline.leaf.v1` | `compiler/inline.go` | yes | yes | no | no |
| `source.canonical.bool.v1`, `.integer.v1` | `compiler/canonical*.go` | yes | yes | no | no |
| Bounds-check elimination from extent facts | `typechecker/extents.go`, consumed in `codegen/` and by `elide-guards` | yes | yes (seam checker re-derives) | n/a | no |
| Byte-pack recognition | `codegen/byte_pack.go` | yes | no | no | no |
| Forced-inline emission, codec hot helpers | `codegen/codegen.go:2137` | yes | n/a | no | no |
| Self tail recursion to loop, mutual to trampoline | `codegen/`, `discipline/` | yes, for identifier-scrutinee matches only | self yes, mutual no (F5) | no | no |
| Constant globals folded | `codegen/globals.go`, `compiler/native_bodies.go` | yes | yes | no | no |
| C compiler `-O0`–`-O3` | `cbuild.go` | yes | only the C remainder | no | **yes, default 1** |
| Layer A rewrites (strength reduction, helper expansion, 9 law-backed loop rewrites) | `nativegen/rewrite.go` and siblings | no | yes | no | no |
| 41 lane transforms through `opt.Search` (beam 4, 3 validations) | `nativegen/opt.go`, `machine/` | no | yes (34 AArch64 only, 7 on both lanes) | no | no |
| OptIR: SCCP, phi cleanup, GVN, DCE, LICM, MemorySSA, DSE, load forwarding | `optir/` | no | only through gated `optir-emit` | raw CFG only, unoptimized | no |
| CPU dispatch | `codegen/dispatch.go` | yes | left to C | no | no |

Recommended default: see freeze risk R1.

### Q2. Evidence per pass, and the risk ranking

| Rank | Pass | Evidence today | Gap |
| --- | --- | --- | --- |
| 1 | Source inliner | e2e tests on three files; no unit test file; no validation; no Lean | F1: wrong code, always on, inside the trusted base of `--verified` |
| 2 | Byte pack | JSON e2e tests | F2 |
| 3 | Ungated native transforms on unverified bodies (`hoist-invariants` 1253 lines, `late-cleanup` 613, the vectorizers) | seam checker; verifier only where it can judge | F3 |
| 4 | Law-backed loop rewrites | Lean schema plus e2e shape tests | matcher unchecked; verifier compares against the rewritten body (F12) |
| 5 | Gated native transforms on `witnessed` | verifier witnesses, possibly none | F3 |
| 6 | Bounds-check elimination on the C path | `Oak.Extents`, `Oak.ExtentsRefinement`, differential views test, my probes | no second checker on the C path |
| 7 | OptIR passes | 186 unit tests, no fuzzing, no semantic model ("This is not a formal OptIR refinement") | reaches code only through a gated transform |
| 8 | Canonicalizers | 8 tests; operand-preserving by construction | low |
| 9 | Forced inline, tail loops, constant folding | e2e tests; ordinary C semantics | F5 for unlowered cycles |

Existing differential tests compare the interpreter with compiled C at one level
(`compiler/differential_*_test.go`); nothing compares levels or lanes.

### Q3. Hazards checked

| Hazard | Result |
| --- | --- |
| Trap preservation (bounds, division, shifts) | Held on probes; SCCP leaves trapping operations in place. The inliner's own comment accepts reordering one trap past another (`inline.go:660-662`); whether trap identity is observable is unspecified (open question 4). |
| Evaluation order of effects | **Broken by the inliner (F1).** The C sequencing pass itself is sound on what I tested. |
| Wrapping arithmetic versus C undefined behavior | Clean under UBSan on 92 programs. **Byte pack changes wrap semantics (F2).** |
| Floating point | Pinned; no fast-math; no contraction. Only F14. |
| Volatile, MMIO, atomics | OptIR treats volatile accesses as roots; the scheduler keeps atomics and system instructions in place (`machine/schedule.go:37`). **The inliner reorders atomic operations (F1, reproduction D).** MMIO was not exercised. |
| Aliasing from borrow facts | Nothing reaches the C compiler. The native verifier does assume span non-aliasing; a borrow-checker hole would surface there as a wrong `proven`. Not tested. |
| Facts checked before use | Extent proofs: re-derived by the seam checker natively, trusted on the C path. Law-backed rewrites: not checked (F12). Inliner "facts" are assertions in a report string (`inline.go:234-237`). Dispatch claims: unchecked for most shapes (F11). |

### Q4. Differential testing

114 candidates; 22 are negative fixtures that do not compile; 92 build on the C path at all four levels; 90
also build natively. Mismatches: one across levels and lanes (F5); two native build refusals (F8). Targeted
probes found F1 (five programs) and F2. Logs: `diff/results.txt`.

### Q5. Budgets and reproducibility

Where the budgets are: `asm/blast.go:100` (2,000,000 BDD nodes) and `:113-134` (escalation),
`asm/cnf.go:28`, `asm/loops.go:2281`, `2410`, `2418`, `2847`, `6437`, `6551`, `6577-6578`, `7984`,
`8134-8135`, `8969-8976`, `asm/verify.go:1333`, `2607-2636`, `8038-8051`, `8309`, `8320`, `10771`, `11673`,
`opt/search.go:144-152`, `nativegen/inline.go:29`. All are node, step or work counts.

The same source can produce different machine code depending on: the compiler version (budget constants,
as in #541); the eight variables of F7, `OAK_VERIFY_BUDGET` among them; and a stale or planted verdict-cache
entry (F6). It does not depend on machine speed or wall-clock time. One residual: the BDD variable orders
race and the first to finish supplies the verdict (`asm/verify.go:12144-12157`); the code's stated invariant
is that the kind does not depend on the order, so only the cached and printed message can vary. I did not
verify that invariant; taking results in a fixed order would remove the question.

### Q6. Vectorization and dispatch

Run-time dispatch worked on this host (the `crc` realization was selected at every level). Open points: F11;
on freestanding ARM64 the probe reads the ID registers, which say a feature exists, not that the current
exception level has it enabled (SUSPECTED; confirm by running an SVE realization at EL1 with `CPACR_EL1.ZEN`
clear under `qemu-system-aarch64`).

`no-neon.yml` ("Freestanding SIMD") runs on pull requests: it cross-compiles one emitted probe for
`aarch64-none-elf` three ways (`-mgeneral-regs-only -mstrict-align`; the same with `-D__ARM_NEON=1
-DOAK_SCALAR_SIMD=1`; NEON) and inspects the assembly text: `mrs`, `isb`, `str` and the `CurrentEL` read
survive, no vector or FP register appears in the two scalar builds, `umin` appears in the NEON build; a
second test requires explicit NEON intrinsics to fail to compile without NEON. It also runs the golden
corpus test and `gofmt` on two files. Nothing is executed, and the native lane is not covered (F4).

### Q7. Debuggability

Available: `--opt 0..3`; `--native` on or off; `OAK_NATIVE_ONLY=f,g` or `shard:I/N` (bisect by function);
`OAK_OPT_SKIP=name,…` (bisect by transform); `--opt-report`; `OAK_NATIVE_DUMP=1|candidates`;
`--verify-fresh`; `--emit-c`; `--lines`. Missing: any switch for the Oak-level passes on the C path (F1
reproduces at `--opt 0`); a way to run a file through the interpreter (only the REPL); documentation of the
knobs (F7). Today's bisect of a C-path miscompile ends at "it is not the C compiler".

## 5. Verification direction: what rests on Lean, and what a native replacement needs

Rests on Lean today: the nine loop-rewrite laws (F12); `Oak.StrengthReduction` (redundant: each site is
already decided by the in-tree bit-level decider); `Oak.Extents`/`ExtentsRefinement` for check elision;
`Oak.Dispatch`; `Oak.Discipline`; `Oak.LoopArrayHomes`/`LoopResultHomes`; three models of OptIR certificate
checkers. Rests on nothing: the source inliner, the canonicalizers, byte pack, every OptIR transform's
semantic preservation, and every machine-level transform on a body that is not `proven`. PR #797 (draft)
would add a Lean execution semantics for OptIR and prove one unoptimized CFG.

A native replacement needs:

1. **The reference body is the checked source before any Oak-level rewrite.** Today it is the body after
   the inliner and after Layer A's law-backed rewrites.
2. **Oak-to-Oak loop equivalence in the native decider.** The loop-coupling engine already relates machine
   loops to Oak loops; pointing it at original versus rewritten body gives every law-backed site a decided
   obligation and retires nine Lean laws and their matchers from the trusted base.
3. **Per-transform validation for OptIR**, or OptIR as a third machine for the symbolic executor. The same
   work is what the Wasm emitter needs ("translation NOT formally verified").
4. **One evidence grade that licenses optimization: `proven`.** See R3.
5. **A content-addressed, authenticated verdict store** (F6); it is also what makes verification fast on
   rebuilds. Fresh verification cost 23.5 s against 1.4 s for the C path on `examples/strings/strings.oak`,
   with 46–86 candidates lowered per function.
6. **An honest statement for the C path**: no translation validation is possible through a C compiler, so
   its assurance is differential testing and sanitizers. That should be a standing gate (W3).

## 6. Freeze risks

| # | Surface | Decision needed | Recommendation |
| --- | --- | --- | --- |
| R1 | `--opt`, `OAKOPT`, default 1 | What the flag means once the native lane matters, and the default | Define `--opt N` as Oak's level covering both lanes: 0 = no Oak-level rewriting and `-O0`; 2 = default. Or rename today's flag `--cc-opt` and reserve `--opt`. Do not freeze `-O1` as the default. Note `--profile` is taken by the discipline profile. |
| R2 | The inlining rule as a stated guarantee ("the same helpers are inlined at every optimization level", 12 source lines) | Whether a line count is part of the language's cost model | Keep "small private leaf helpers are inlined" as a non-normative note; drop the line count, or count statements. Comments must not change code generation. |
| R3 | Verdict vocabulary `proven`/`witnessed`/`trusted` and what each licenses | Whether evidence may license an optimization | Only `proven` selects a non-identity body; zero witnesses is `trusted`. Freeze that as the meaning of `--native`. |
| R4 | Trap ordering | Whether which trap fires first is observable | Specify: all traps are one indistinguishable abort; order among traps is unspecified; order of a trap against an effect is preserved. |
| R5 | Tail-call guarantee | Whether OAK-D0102 programs are valid 1.0 programs | Either guarantee it (W8) or make it an error in the default profile. |
| R6 | `dispatch` realizations as unchecked author claims | Whether the verifier may assume them | Keep the claim; the verdict must name it as an assumption, and `--verified` must refuse or list it. |
| R7 | Transform names in `--opt-report` and `OAK_OPT_SKIP` | Stability | Declare them unstable. |
| R8 | Environment variable naming (`OAKOPT`, `OAKCPU` beside `OAK_CC`, `OAK_OPT_*`) | One scheme | Pick one before the CLI freeze. |

## 7. Gaps against a 1.0 user's expectations

| Gap | Addable after 1.0? |
| --- | --- |
| A debug build mode with no Oak-level rewriting | The flag yes; the meaning of `--opt` no (R1) |
| `oak test --opt N` and `--native` | Yes |
| An interpreter entry point for a file (`oak eval`) for bisecting | Yes |
| A no-SIMD mode for the native lane | Yes, but it gates calling freestanding/arm64 native usable |
| Warnings (OAK-D0102) shown by `oak build` | Yes |
| Documentation of the tuning and bisect knobs | Yes |
| Optimization report for the C path (what was inlined, which checks were elided) | Yes |

## 8. Debt and maintainability

- `inlineHelperLines = 12` is defined twice (`compiler/inline.go:41`, `codegen/codegen.go:2130`) and the two
  candidate rules differ in their exclusions; "the two rules are one rule" is a comment.
- `rewriteSitesOf` (`nativegen/rewrite.go:42`) is a package-level map keyed by pointer that is never
  cleared.
- The inliner has no unit test file; its coverage is three e2e files.
- `optir/` has 186 tests and no generator-based or fuzz test; the repository has six `Fuzz` functions, none
  in the optimizer.
- The differential corpus cannot discriminate: 69 of 92 programs return 42 and take no input.
- The search lowers 46–86 candidates per function to validate at most three.
- Verdict cache grows without bound in the temporary directory.
- Issue #541 is open with both of its tests green.

## 9. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| W1 | Make the source inliner effect-correct | F1 | Rows added to `TestE2EEvaluationOrderIsLeftToRight` for reproductions A–D and the global-array case; each equals the interpreter at `-O0`–`-O3` and `--native`. Global identifiers are never substituted by name; a helper that writes a global or calls an effectful builtin is hoisted only when nothing sensitive precedes it; `blocked` carries across arguments. | M | P0 | — |
| W2 | Byte pack keeps wrapping semantics | F2 | The F2 program returns 7 on the C path; a test with offset `0xFFFFFFFC` and base 4 covers checked and `_proven` forms. | S | P0 | — |
| W3 | Standing differential gate across build modes | Q2, Q4 | A CI job runs interpreter, `--opt 0`–`3` and `--native` over the corpus plus generated programs with effectful helpers and globals; any disagreement fails. The corpus gains programs whose results depend on inputs. | M | P0 | W1, W2 |
| W4 | Only `proven` selects a non-identity native body | F3, R3 | `opt` tests: a `trusted` or `witnessed` best verdict always yields the identity; zero witnesses maps to `trusted`. `oak build --native --opt-report examples/strings/strings.oak` prints no `selected <non-identity> (trusted` or `(witnessed` line. Spec rule 3 and the code agree. | M | P0 | — |
| W5 | Decide and implement the level and default story | R1, F10 | `115-tooling.md` defines each level for both lanes; a level with no Oak-level rewriting exists and F1's reproduction A returns 1 there even before W1; the default is recorded in `STABILITY.md`. | M | P0 | maintainer decision |
| W6 | Native lane honors a no-FP/SIMD target | F4 | `oak build --target freestanding/arm64 --native` on the F4 program emits no `v`/`q`/`d` register unless the target or `--cpu` grants FP/SIMD; a test in the style of `TestAArch64SimdWithoutNeon` covers the native object. | M | P0 for freestanding, else P1 | — |
| W7 | Harden the verdict cache | F6 | Cache lives under `OAKCACHE`; key includes a content hash of the compiler or a verifier revision constant; the directory's owner and mode are checked; size is bounded; `--verified` verifies afresh or authenticates entries. Test: a planted entry is ignored. | M | P0 | — |
| W8 | Constant stack for every accepted tail call, or reject | F5, R5 | The F5 program exits 0 at `--opt 0` and under `--native`, or `oak build` rejects it in the default profile; `oak build` prints OAK-D0102 while it remains a warning. | M | P0 | maintainer decision |
| W9 | Document and validate the knobs | F7 | `oak help environment` lists every variable that changes output; an unknown `OAK_OPT_SKIP` name is an error; a build with any of them set prints one line naming them. | S | P1 | — |
| W10 | Native refusal of the plain lowering falls back to C | F8 | The F8 program builds with `--native` and runs as on the C path. | S | P1 | — |
| W11 | Verifier reference is the pre-rewrite body | F1, section 5 | With W1 reverted in a test build, `--native` reports a mismatch for reproduction A instead of `proven`. | L | P1 | — |
| W12 | Pin which forms prove | F9 | A checked-in table of verdict and selected form per kernel function; CI fails when one falls from `proven`. Close #541. | S | P1 | — |
| W13 | `oak test` builds like `oak build` | F10 | `oak test --opt N` and `--native` exist; the C standard matches the build's. | S | P1 | W5 |
| W14 | Dispatch assumptions are visible | F11, R6 | The verdict for a caller of a dispatched function names the assumption; `--verified` lists it; the F11 program is no longer reported plainly as proven. | S | P1 | — |
| W15 | Decided obligations for law-backed rewrites | F12, section 5 | Each rewrite site carries a decider verdict for original versus rewritten body; the nonexistent `vector4_eq` citation is gone. | L | P1 | W11 |
| W16 | Generator-based tests for `optir/` | Q2 | Random CFGs over the scalar vocabulary; an OptIR interpreter agrees before and after each transform. | M | P2 | — |
| W17 | Refuse fast-math in emitted C | F14 | `#error` under `__FAST_MATH__`; test with `OAK_CFLAGS=-ffast-math`. | S | P2 | — |

## 10. Open questions for the maintainer

1. **Is `--native` part of the 1.0 promise?** Recommendation: only `--verified` is, plus `--native` once W4
   lands; until then mark `--native` experimental in `STABILITY.md`.
2. **May evidence short of proof ever select an optimized body?** Recommendation: no (R3).
3. **What is the default level, and is there a debug mode?** Recommendation: default equivalent to `-O2`,
   an explicit level 0 with no Oak-level rewriting, `--debug` (PR #828) implying it.
4. **Is the identity or order of traps observable?** Recommendation: R4.
5. **Should source rewrites keep running before type checking?** Recommendation: move the inliner after
   checking so it can use the checker's effect information and so `oak vet` and `oak build` judge one
   program.
6. **Is the interpreter the normative reference at 1.0?** §3d says so. Recommendation: yes, and give it a
   command-line entry point.
7. **Should the 12-line inlining rule stay in the specification?** Recommendation: no (R2).
