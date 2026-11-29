# verify-backends: critical and high findings re-run at `da15f551`

Verifier `verify-backends`. Compiler under test: `$OAK_TIP`, built from `specification` @ `da15f551`
(15 commits after `40d236d3`, which the reviewers re-checked against). Reports covered:
`c-backend.md` (findings 1–14), `optimizer.md` (F1–F6, F8, F11), `compiler-pipeline.md` (F1–F8),
`native-arm64.md` (F1–F4), `wasm.md` (F1–F4), `targets-rv64-cross.md` (F1–F3).

## Result

- **41 findings re-run. 41 reproduce at tip.** None is fixed, changed or overstated, and none
  was skipped as a whole.
- Nine findings have a part that was not run: too large for the time and memory limits, or in
  need of a tool or host this machine lacks. Those parts are listed under "Parts not run".
- None of the 15 commits after `40d236d3` changes a verdict on an assigned finding. Three of them
  change findings that were not assigned to me (see "Effect of the newer commits").

How it was run: one job at a time, every build under a timeout of 120 to 175 seconds, probes
copied into `probes/verify-backends/`
(`cb/`, `op/`, `cp/`, `na/`, `wa/`, `tr/`). The load average was between 130 and 315 throughout,
so cost findings are reported in CPU seconds, instructions retired and peak memory, not wall time.
For each finding I read the specification section it cites at `da15f551`; where the specification
is silent or the cited rule needs a qualification, the Notes column says so.

## Table

| Report | ID | Title | Claimed severity | Verdict at tip | Observed | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| c-backend | 1 | An indexed store evaluates its index twice, so the write is unchecked | critical | REPRODUCES | Default build exits 0 (7 expected). Emitted `oak_store( buf.v, 4, (u64)( cursor ), oak_next_byte(  ) );`. UBSan `local-bounds`: "access out of bounds … in oak_main". Call-as-index variant: ASan `stack-buffer-overflow` at `-O0` and `-O2`; its default build aborts (134). | `10-syntax.md` §3d does not name assignment order, but neither order permits the observed write. |
| c-backend | 2 | An owned-array slice emits each bound twice | critical | REPRODUCES | Default build exits 145 (8 expected). ASan `stack-buffer-overflow`, READ of size 1 in `oak_sum`, "'a' … offset 40 overflows this variable". | |
| c-backend | 3 | `string` literals are spelled as C literals (trigraphs, greedy `\xHH`) | critical | REPRODUCES | `"what??!"`: exit 1 (33 expected), ASan `global-buffer-overflow`. `"bell\x07a!"`: exit 122 (7 expected). `"\x00abc"` and `"é1"`: C error "hex escape sequence out of range". | `10-syntax.md` §2a: `\xHH` is exactly two digits. |
| c-backend | 4 | Arithmetic in global initializers and literal-only expressions follows C promotion | critical | REPRODUCES | Exit 1; `static const u16 g = ((u16)( ( ((u8)( 200 )) + ((u8)( 100 )) ) ));`. Five further variants: all five wrong in C (exit 31) where the interpreter gives 240, 1, 254, 22, 1852516352. `2147483647 + 1` shows clang's `-Winteger-overflow`. | |
| c-backend | 5 | `^x` on `u8`/`u16` is emitted as `~( x )` and not truncated | critical | REPRODUCES | C build exits 1, `--native` exits 0. Variants: C path 7 (three of three wrong), native 0; `table[u32(^x)]` traps (133) on the C path and returns 42 natively; interpreter prints `-1`. | |
| c-backend | 6 | A scalar match on a call evaluates the call once per arm | critical | REPRODUCES | Exit 1; `( ( oak_next(  ) == 0 ) ? … : ( oak_next(  ) == 1 ) ? … )`. | |
| c-backend | 7 | `x := expr` is declared as C `i32` | critical | REPRODUCES | Exit 1; `i32 x = oak_add_u64( a, ((u64)( 3 )) );`. Ten of ten further shapes are declared `i32`. | |
| c-backend | 8 | A bare global read beside a call that writes it is not sequenced | high | REPRODUCES (the confirmed half) | `oak_add_u32( g, oak_tick( ((u32)( 9 )) ) )` and `oak_add_u32( oak_tick( ((u32)( 1 )) ), g )`, no temporaries, against `90-backend.md` §15. | The suspected gcc/clang divergence was not shown: the only GCC here (`riscv64-elf-gcc` 16.2) orders both shapes left to right at `-O0`, `-O1` and `-O2`. No hosted GCC to run. |
| c-backend | 9 | A span over a `struct(packed)` field is a misaligned typed pointer | high | REPRODUCES | UBSan: "store to misaligned address … for type 'u64' … which requires 8 byte alignment". Default build exits 0. | |
| c-backend | 10 | `int`, `uint`, `uptr`, `byte`, `rune` type-check and fail in the C compiler | high | REPRODUCES | Five of five: "use of undeclared identifier 'oak_<name>'". | Same defect as targets F1. |
| c-backend | 11 | User names share C's namespace | high | REPRODUCES | All 44 programs from the finding's table fail in the C compiler with raw C errors. | #826 (`df791979`) checks only `export("…")` names. |
| c-backend | 12 | Three match and declaration shapes produce invalid C | high | REPRODUCES | (a) "use of undeclared identifier 'other'"; (b) "expected expression" at `( /* match expression */ )`; (c) "initializing 'i32' … with an expression of incompatible type 'oak_view_u32'" and `'string'`. | |
| c-backend | 13 | Extern prototypes use the real C name beside libc headers; variadic functions cannot be bound | high | REPRODUCES | `printf`, `puts`: "conflicting types". `strlen`: "incompatible redeclaration of library function". `open` creates the file with mode `-rwx------` or `-r-x------` (0644 requested; differs between runs). | |
| c-backend | 14 | External linkage everywhere; two Oak objects cannot link; header guards collide | high | REPRODUCES | `nm -g`: `_oak_helper`, `_oak_scale`. "ld: 22 duplicate symbols". Both headers open with `#ifndef OAK_MAIN_H`, so "call to undeclared function 'oak_twice'". | |
| optimizer | F1 | The source inliner reorders effects and passes globals by name | critical | REPRODUCES | A: 7 at `--opt 0`–`3` and `--native` ("proven … linear normal form 7"), interpreter 1. B: 21, interpreter 12. C, D (atomics) and the global array: 11, interpreter 1. With eleven comment lines A returns 1. | |
| optimizer | F2 | Byte-pack recognition drops `u32` wrap | critical (narrow, fail-closed) | REPRODUCES | C path exits 133 at `--opt 0`–`3`; `--native` exits 7 ("proven"); interpreter 7. | |
| optimizer | F3 | `--native` ships optimized bodies on `trusted` and zero-input `witnessed` verdicts | high | REPRODUCES | `slist_remove_Task`: "selected hoist-invariants+schedule+reallocate+… (witnessed, cost 13849.0; identity 14518.5)" with "agrees with its Oak body on 0 concrete inputs". `text_trim_space`: "selected hoist-invariants+late-cleanup (trusted, cost 8778.0; identity 9290.0)". | The strings example was limited to that function with `OAK_NATIVE_ONLY` to bound memory. |
| optimizer | F4 | The native lane emits NEON on freestanding ARM64 | high | REPRODUCES | `movi v1.16b, #0x0`, `ldr q16, [x10]`, `add v1.4s, v1.4s, v16.4s`; 17 vector instructions. | The specification has no rule on this; the finding is a gap against the C path's scalar mode. |
| optimizer | F5 | Tail recursion overflows the stack at `--opt 0`, and mutual recursion under `--native` | high | REPRODUCES | Self: `--opt 0` exits 139, `--opt 1` 64, `--native` 64; `oak build` prints nothing; `oak vet` prints OAK-D0102. Mutual: 139 at `--opt 0` and `--native`, 0 at `--opt 1`–`3`. | |
| optimizer | F6 | The verdict cache is shared, unauthenticated and keyed on size and mtime | high / medium | REPRODUCES | Code unchanged. Cache is under `$TMPDIR`, not `OAKCACHE`. `--verified`: "1 of 1 verdicts from the verdict cache". An edited entry's message is printed verbatim and an edited kind changes the selected body; `--verify-fresh` bypasses it. | Another user's pre-created directory on Linux was not exercised (single-user macOS host). |
| optimizer | F8 | `--native` fails on a function that never returns | medium | REPRODUCES | "error[OAK-0000]: … label done_5 has no known stack displacement"; the C path builds. Same for `golden/tail_recursion_0_source.oak`. | |
| optimizer | F11 | A caller of a dispatched function is "proven" on an unstated assumption | medium | REPRODUCES | "asm unit main: proven … (linear normal form 2 …) (callees taken at their Oak bodies: wrong)"; the binary exits 3. | |
| compiler-pipeline | F1 | Generic instance names are not injective | critical | REPRODUCES | `m1v` exits 87 (98 correct), both calls are `oak_pick_u8_u16`. `m2v` exits 176 (161 correct). `m3`: "OAK-T0000 … cannot assign A to field first of type A_B". `Option_u8` beside `Option[u8]`: raw C errors. `oak vet`: "no recorded assumptions". | |
| compiler-pipeline | F2 | `oak prove` reports `decided` for theorems whose body traps | critical | REPRODUCES | "decided" twice, exit 0, also with `--witness` and `--solver go`; the compiled program exits 133. | `125-verification.md` says a theorem whose body traps is refuted. |
| compiler-pipeline | F3 | A generic function cannot be instantiated at an instantiated generic type | high | REPRODUCES | "expected Box_u8, got Box_u8"; "expected Option_u8, got Option[u8]"; the explicit form fails the same way. | |
| compiler-pipeline | F4 | User names collide with the C runtime namespace | high | REPRODUCES | "redefinition of 'oak_add_u8'"; a function named `store`: "too few arguments provided to function-like macro invocation"; keyword-named locals: raw C errors. | |
| compiler-pipeline | F5 | Missing front-end checks surface as C compiler or linker errors | high | REPRODUCES | Six of six rows: "redefinition of 'oak_f'"; "'oak_record_oak_T_has_no_supported_C_layout' declared as an array with a negative size"; `Undefined symbols … "_main"` twice; "variable has incomplete type 'void'"; a C error for the oversized record. | The record-layout wording comes from `df791979`; it is still a C compiler error. |
| compiler-pipeline | F6 | The REPL cannot call generics, prints large `u64` as negative, does not trap on wide shifts | high | REPRODUCES | "identifier not found: plus_u8", "identifier not found: option_or_u8", `-1`, `0`. | |
| compiler-pipeline | F7 | Type checking is quadratic; no front-end work is cached | high | REPRODUCES | `oak vet` on 1,000 / 2,000 / 5,000 / 10,000 functions: 6.1 / 12.2 / 40.9 / 123.9 billion instructions, 0.44 / 1.02 / 4.29 / 15.69 CPU-s, 74 / 141 / 268 / 466 MB. A "(cached)" build of the 5,000-function program still takes 8.7 CPU-s. | Linear to 2,000; 5,000 to 10,000 costs ×3.0 instructions and ×3.7 CPU (the report measured ×4.4 wall). |
| compiler-pipeline | F8 | The native route is super-polynomial in call-chain depth | high | REPRODUCES | Chain of 20 / 40 / 50: 1.7 / 10.3 / 19.5 CPU-s and 203 / 621 / 1,618 MB. Chain of 60: unfinished after 175 s (83 CPU-s), stopped. | Up to 50 the instruction count grows as the square of the length; the blow-up starts past 50. |
| native-arm64 | F1 | `--native` rejects valid programs with internal errors; no fallback to C | high | REPRODUCES | Five of five. (a) "str touches record bytes [16, 20) … outside its 17 bytes", also for `mx.fp4_quantize:105`. (b) "set5 (the span s.a) disagrees … asm yields 2, Oak yields 89". (c) linux/arm64: "ldr reads the vector parameter i other than whole into a vector register". (d), (e) "the machine traps where Oak yields a value". C path: 11, 42, 42, 133, 133. | |
| native-arm64 | F2 | The verifier's Oak-side model is not the language semantics | high | REPRODUCES | Four of four rows. `at64`: "asm yields 1, Oak yields 0 (asm term (((i shr 32) ne 0) and (i lo len(v))); Oak term 0)". `set3`: "at i=0, len(s)=0: asm yields 1, Oak yields 0". NaN truncation and the array-field store as in F1(e) and F1(b). | Row 1 was run on a minimal program holding the same function. |
| native-arm64 | F3 | `--verified` trusts an unauthenticated verdict cache | high | REPRODUCES | `--verified` exits 1 ("2 bodies are not proven … main (via bump)"). After rewriting each cached kind to 1: "Built wide.oak -> v2 (linked by the Oak assembler)". `--verify-fresh` refuses again. | The wrong-code case stays specific to the snapshot: tip exits 12 on every lane, the snapshot exits 65. |
| native-arm64 | F4 | Validation cost is superlinear, unbounded and memory-heavy | high | REPRODUCES | CPU-s, C path against fresh native: `p01` 0.19 / 1.26 (175 MB); `p09` 0.19 / 3.01; `p13` 0.18 / 2.29 (702 MB); `p10` 0.19 / 20.5 (1,543 MB); 240-statement loop body 0.19 / 35.5. Loop bodies of 60 / 120 / 240 statements: 1.9 / 6.2 / 35.5 CPU-s. | Within about 11% of the snapshot figures. |
| wasm | F1 | The direct emitter does not eliminate tail calls | high | REPRODUCES | C, `--native`, `--link oak` and `wasip1`: 42. `core/wasm32` (admitted, 131 bytes): "RangeError: Maximum call stack size exceeded". Mutual recursion: the same. | The report's example carries a recorded OAK-D0102 assumption; see "Worse than reported". |
| wasm | F2 | The WASI build is not fail-closed | medium | REPRODUCES | `sig.oak`: "Built", exit 0, `WebAssembly.validate` is false ("local.set[0] expected type i64, found call of type i32"). `nomain.oak`: "Built", exit 0; running it gives "RuntimeError: unreachable". | |
| wasm | F3 | Host requirements of a WASI module come from toolchain defaults | medium | REPRODUCES | Hello world: 257 initial pages, no maximum, stack pointer 16777216. Default build: 20 bulk-memory and 1 sign-extension instructions; `--cpu mvp`: none; `--cpu lime1`: byte-identical to the default. CI pins Zig 0.15.2. | Zig 0.16 route only. |
| wasm | F4 | The default WASI link removes the name section | medium | REPRODUCES | 2,861 bytes and no custom section. The same C linked without `--strip-debug`: 939,911 bytes, including `name` (612 bytes). | |
| targets-rv64-cross | F1 | `int`, `uint`, `uptr`, `byte`, `rune` are accepted and do not compile | high | REPRODUCES | Locals: "use of undeclared identifier 'oak_int'" (five of five). Parameters: "unknown type name 'oak_int'". | The width tables still disagree: 32-bit in `typechecker/mono.go` and `target/target.go`, 64-bit in `repl/lean.go`. |
| targets-rv64-cross | F2 | linux/riscv64: a program with a dispatched function fails in the C compiler | high | REPRODUCES | "call to undeclared function 'syscall'"; `zig cc --target=riscv64-linux-musl` exits 1. linux/arm64 and the host build. | |
| targets-rv64-cross | F3 | The clang and GNU fallback drivers do not produce the zig driver's target | high | REPRODUCES | clang only: "unsupported argument 'cortex_m4' to option '-mcpu='" (also `generic_rv64+m`, `generic_rv32+m`). GNU only: "Flags: 0x5, RVC, double-float ABI"; zig: "Flags: 0x0". `--cpu rv64gcv`: "unknown CPU". | |

## Findings that did not simply reproduce

No finding has the verdict FIXED, CHANGED, OVERSTATED or NOT RUN. Two verdicts carry a
qualification:

- **c-backend 8.** The missing sequencing reproduces. The visible divergence between compilers,
  which the reviewer marked SUSPECTED, did not appear with the one real GCC on this machine
  (`riscv64-elf-gcc` 16.2, read from its assembly output). The claimed severity depends on that
  half, which stays unconfirmed.
- **compiler-pipeline F8.** Growth is quadratic in instruction count up to a chain of 50 and
  breaks down at 60. "Super-polynomial" is consistent with that, but the sizes that settle it
  (80 and 500) were not run.

### Parts not run

| Finding | Part | Reason |
| --- | --- | --- |
| compiler-pipeline F7 | The `--emit-c` timing series; the 2,000-to-50,000-term expression and nested-call series | Multi-minute under this load; the `oak vet` series and one cached build show the growth. |
| compiler-pipeline F8 | Chains of 80 and 500 | Minutes of CPU and more than 2 GB (1.6 GB already at 50). |
| native-arm64 F4 | `p19_mixed` (106 CPU-s), the 1,200-statement body (over 369 s), the library-mode standard-library modules (up to 236 s and 3.5 GB) | Over the time and memory limits. |
| wasm F2 | The solver-sized build that ends in a `wasm-ld` signature warning | A 23,000-line build through Zig. |
| wasm F3 | The clang plus `wasm-ld` route (64 KiB stack) | No wasi-libc sysroot; the reviewer also left it SUSPECTED. |
| c-backend 8 | A run through a hosted GCC | None installed. |
| optimizer F6, native-arm64 F3 | A cache directory pre-created by another user on Linux | Single-user macOS host; the reviewers also left it unexercised. |
| targets-rv64-cross F1 | The effect of the 64-bit widths on `:lean` proofs | Needs a built Lean tree; the reviewer left it SUSPECTED. |

Sanitizer runs used Apple clang only; the reviewers' Homebrew LLVM and `zig cc` lanes were not repeated.

## Effect of the newer commits

`git log 40d236d3..da15f551` has 15 commits. None changes a verdict above. For the assigned
"accepted program fails in the C compiler" findings (c-backend 10–13, compiler-pipeline F4 and F5,
targets F1 and F2), `df791979` (#826) changes only the wording of the record-layout error. Three
commits change findings outside my list:

- **targets-rv64-cross F12 (low):** fixed by `df791979`. The ELF section spelling on darwin is
  the C error "mach-o section specifier requires a segment and section" at `40d236d3` and
  `error[OAK-R0401]` from Oak at tip.
- **wasm F8 (medium):** `8412ee9a` and `cc7b1a84` admit local owned arrays in Core Wasm. A
  `[4]u8` local with index assignment is refused at `40d236d3` and builds and returns 42 at tip,
  so the refusal table in that finding is out of date. An unreferenced `f64` helper still refuses
  the whole program.
- **wasm F6 (medium):** `e86cca88` adds `--require-execution` to `tools/lanes` and uses it in the
  WASI CI job, which addresses the "cannot fail on refusals" point. Read, not run.

## Worse than reported

- **wasm F1:** the tail-recursion shape the specification says compiles to a loop (a match on the
  parameter; `oak vet` records no assumption; the C path returns 42 at `--opt 0`) also overflows
  the engine stack in `core/wasm32`.
- **c-backend 7:** `x := helper()` is also declared `i32` when `helper` is a one-line function,
  because the source inliner replaces the call before emission; the "direct call" exception holds
  only for functions that are not inlined.
- **compiler-pipeline F8:** peak memory rises from 621 MB at a chain of 40 to 1,618 MB at 50.

## Incident

While timing compiler-pipeline F8, the chain-of-60 `--native` build did not exit on the timeout's
SIGTERM and ran on as an orphan for about half a minute until I sent SIGKILL. No other build was
started while it ran. This is the behavior compiler-pipeline F9 (medium, not assigned) describes,
seen at tip. Later runs used `timeout -k`.

## Deviations from the reports' commands

- optimizer F3: the strings example was restricted to `text_trim_space` with `OAK_NATIVE_ONLY`.
- native-arm64 F2, row 1: a minimal program holding the same `at64` function, not the reviewer's
  larger probe.
- Cost findings: CPU seconds and instructions retired (`/usr/bin/time -l`), not wall time.
- targets F3: my own restricted `PATH` directories, with the same symbolic links as the reviewer's.
- WASI and Core Wasm modules were run under Deno, as the reviewer did; there is no Wasmtime here.
