# Red team: arithmetic, representation and lane agreement

Reviewer `redteam-arith-types`. Snapshot `6152059b`; every finding below was re-run with `$OAK_HEAD` (`40d236d3`) and **reproduces at head** unless it says otherwise. Host: darwin/arm64.

Evidence lives under `$WORK` = `probes/redteam-arith-types`:

- `repro/rNN_*.oak`: one minimal program per finding; `repro/run.py <oak> <tag>` runs each through `oak prove` (both solvers), C `--opt 0`, C `--opt 3`, `--native`, `--verified` and `core/wasm32` (deno). `repro/snap.log` and `repro/head.log` hold the two runs; every cell of the matrix in the appendix is the same in both.
- `lib/gen.py`, `lib/run.py`, `lib/oracle.py`: the differential harness. `oracle.py` is a reference written from `docs/spec/20-types.md` §11 only (integers as Python integers, floats as exact rationals rounded once), self-checked against the host's IEEE arithmetic and `math.fma`. `g_<group>/run.log` and `g_<group>/report.json` hold per-group results.

## 1. Scope covered

**Read**: `docs/spec/20-types.md` §11–§11.3.8, `10-syntax.md` §3a–§3e, `25-type-inference.md` §3a, `40-records.md` §6b, `90-backend.md` §8a, `91-wasm.md` §1–§2.4, `125-verification.md` §2–§3, `STATUS.md` rows for arithmetic, floats, layout; the code behind each root cause cited below.

**Ran**: 1,015 probe functions (cases) in 16 groups, about 500,000 input vectors, each compared with the spec-derived expectation on these lanes (the table in §2 says which lanes each group ran on):

| Lane | What it is |
| --- | --- |
| C `--opt 0`, C `--opt 3` | `oak build`, helpers private (so Oak's source inliner runs) |
| UBSan | `oak build --emit-c`, then `clang -std=c99 -ffp-contract=off -O1 -fsanitize=undefined` (recover mode in batch, `-fno-sanitize-recover` to confirm). `-fsanitize=integer` was not used, so no unsigned-wrap reports were ignored. |
| C pub | `oak build --opt 1` with every probe `pub` (not inlined by Oak) |
| native | `oak build --native` on the `pub` variant; a unit whose validation fails is recorded and excluded |
| wasm | `--target core/wasm32`, run under `deno` through `WebAssembly.instantiate`; refused functions recorded and excluded |
| interp | closed theorems under `oak prove --solver go` (the Go interpreter); trapping inputs as their own theorems |
| bit | the same claims with `u64` parameters pinned by a hypothesis (the bit-level decider) |
| k / g | the same operation over literal operands in a function body (k) and as a top-level initializer (g), on C, native, wasm and the interpreter |

Plus about 45 hand-written probes: literal typing, evaluation order, short-circuit, conditional arms, inlined helpers, index and subslice bounds, array lengths at 2^32, record equality with padding, sum types with 255 to 65,537 variants, `static_assert`, layout builtins, float literal rounding (176 literals), signaling NaNs, float-to-integer constructors, `u128`, and the `oak test` lane (`-std=c11 -O1`) for a subset.

**Not reached**: `int`/`uint`/`uptr` (owned by `targets-rv64-cross`), the `f16`/`bf16`/`f8` storage formats, SIMD lanes, `math` transcendentals, rv64, linux/arm64 execution, and `--verified` beyond the reproductions (it shares the native lowering; most probes are refused there because they print through an extern).

**Process note for the coordinator**: to stop one of my own stuck `oak prove` processes I once ran `pkill -f "oak prove --solver go laws.oak"`, a pattern that was not restricted to my process. My own matching process was still running afterwards with its elapsed time unchanged, so the command most likely matched nothing, but if another reviewer lost an identically named process at about 01:30 this was the cause. Later stops were by verified PID, parent and working directory only.

## 2. What is solid

Counts are mismatches / vectors compared. A dash means the lane was not run for the group or does not admit it.

| Group | Cases | Vectors | C `--opt 0` | C `--opt 3` | UBSan | C pub | native | wasm | interp wrong value | interp missed trap | bit level wrong | k: C | k: wasm | g: C | g: native |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| int_u8 | 50 | 21,934 | 309/18,980 | 309/18,980 | 309/18,980 | 309/18,980 | 0/18,980 | 0/18,667 | 124 | 25 | 0 | 27/452 | 0/371 | 110/371 | 28/371 |
| int_u16 | 50 | 24,572 | 347/21,506 | 347/21,506 | 347/21,506 | 347/21,506 | 0/21,506 | 0/20,954 | 150 | 58 | 0 | 26/451 | 0/370 | 111/370 | 27/370 |
| int_u32 | 50 | 24,572 | 0/21,506 | 0/21,506 | 0/21,506 | 0/21,506 | 0/21,506 | 0/20,954 | 150 | 58 | 0 | 0/451 | 0/370 | 0/370 | 27/370 |
| int_u64 | 50 | 21,676 | 0/19,155 | 0/19,155 | 0/19,155 | 0/19,155 | 0/19,155 | 0/18,742 | 0 | 0 | 0 | 0/449 | 0/369 | 0/369 | 0/369 |
| int_i8 | 32 | 17,290 | 0/16,563 | 0/16,563 | 0/16,563 | 0/16,563 | 0/16,563 | 0/13,690 | 0 | 0 | 0 | 0/315 | 0/225 | 1/225 | 0/225 |
| int_i16 | 32 | 19,042 | 0/18,351 | 0/18,351 | 0/18,351 | 0/18,351 | 0/18,351 | 0/15,073 | 0 | 0 | 0 | 0/316 | 0/226 | 3/226 | 0/226 |
| int_i32 | 32 | 19,042 | 0/18,351 | 0/18,351 | 0/18,351 | 0/18,351 | 0/18,351 | 0/15,073 | 0 | 0 | 0 | 0/316 | 0/226 | 0/226 | 0/226 |
| int_i64 | 32 | 19,042 | 0/18,351 | 0/18,351 | 0/18,351 | 0/18,351 | 0/18,351 | 0/15,073 | 0 | 0 | 0 | 0/316 | 0/226 | build rejected (finding 4) | same |
| conv | 62 | 2,129 | 0/2,129 | 0/2,129 | 0/2,129 | 0/2,129 | 0/2,129 | 0/2,129 | 0 | 0 | 0 | 0/571 | 0/571 | 2/462 | 2/462 |
| mixed | 264 | 51,744 | 0/51,648 | 0/51,648 | 0/51,648 | not valid (note) | build fails validation (finding 1) | all 264 refused | 0 | 0 | not finished | - | - | - | - |
| mixed32 (subset of mixed) | 44 | 8,624 | 0/8,608 | - | - | - | **1,098/7,832** | - | 0 | 0 | 34 | - | - | - | - |
| impl | 155 | 51,264 | 58/50,214 | - | - | - | - | - | 78 | 26 | **460** | - | - | - | - |
| u128 | 35 | 84,303 | 0/80,329 | - | - | - | - | - | 0 | 0 | - | - | - | - | - |
| f32 | 44 | 53,483 | 168/53,483 | 168/53,483 | 168/53,483 | 168/53,483 | 168/53,483 | - | 2 | 0 | 0 | not built (finding 8) | - | 0/150 | 0/150 |
| f64 | 44 | 56,765 | 176/56,765 | 176/56,765 | 176/56,765 | 176/56,765 | 176/56,765 | - | 0 | 0 | 0 | 1/435 | - | 0/149 | 0/149 |
| fconv | 66 | 14,707 | 0/12,683 | 0/12,683 | 0/12,683 | 0/12,683 | 1/12,683 | - | 0 | 0 | 19 | 0/642 | - | - | - |
| fx | 17 | 20,060 | 0/20,060 | 0/20,060 | - | - | 0/20,060 | - | 0 | 0 | - | - | - | - | - |

Notes: the vector counts in the lane columns exclude inputs the specification says trap; a sample of those (about 12 per case) is run one process each and is included in the mismatch counts. "interp missed trap" counts trapping inputs the interpreter evaluated to a value. "bit level wrong" counts sampled claims (about 10 per case) where the bit-level decider refuted a true claim or decided a trapping one; it leaves 32-bit `* / %` and the checked families `open`. The `mixed` C-pub column was invalidated by my own harness (it stubbed cases while the native lane was retrying) and is discarded; the three other C lanes cover it. Lanes marked `-` were not run for that group. The UBSan lane printed no report in any group.

Read with the findings, this says:

| Class | Verdict |
| --- | --- |
| `+ - * / %`, unary minus, all six comparisons, both operands of one type, at `u8`..`u64` and `i8`..`i64`, about 400 boundary pairs per operator and width | Solid on every lane (C at both levels, UBSan, native, wasm, interpreter). `MIN / -1` is `MIN`, `MIN % -1` is 0, a zero divisor traps, everywhere. |
| The same operators with operands of two widths | Solid on C and the interpreter (264 cases). Wrong on native and at the bit level (finding 1); refused by wasm. |
| `& | ^ << >>` on unsigned types | Solid on every compiled lane. Shifts trap at the width on C, native and wasm. The interpreter does not (finding 7). |
| Prefix `^` (complement) | Solid at `u32`/`u64` on C, at every width on native and wasm. Wrong at `u8`/`u16` on C and at `u8`/`u16`/`u32` in the interpreter (finding 2). |
| All 62 integer conversion functions (`T(x)` widening, `trunc`, `saturating`, `checked`, `bits`) | Solid on every lane, wasm and interpreter included (2,129 vectors, 571 literal forms). |
| `checked`/`saturating`/`trapping` `add sub mul` | Solid on C and the interpreter; native leaves them to C; wasm refuses them. |
| `f32`/`f64` `+ - * /`, comparisons with NaN and signed zero, `min max copysign total_order sqrt abs floor ceil trunc round round_even fma`, classification | Bit-exact against the rational oracle on C at both levels, UBSan and native: 110,248 vectors, the only differences being `min_num`/`max_num` with a signaling NaN (finding 13). The interpreter agrees with the oracle on every `f64` vector and on every `f32` vector except two `total_order` inputs (finding 13). |
| No contraction, no reassociation: `a*b+c`, `a+b+c`, `a+b*c`, `a/b*c`, `x-x`, `x*0.0`, `x+0.0` | Solid on C `--opt 0`/`--opt 3` and native. |
| Float ↔ integer conversions (`round`, trapping `trunc`, `saturating`, `checked`, 16 integer × 2 float types, boundary and neighbor values) | Solid on C with no UBSan report. One native boundary error (finding 10). |
| Float literal rounding, decimal and hexadecimal, including double-rounding traps and subnormal ties | 176 of 176 correct on C, native and as global initializers. |
| UBSan over the arithmetic helpers | No report in about 330,000 vectors. The undefined behavior found is outside the helpers (findings 3, 5). |
| `u128` through `u64` halves: `+ - *` with carries, `/ %`, `<< >>` with the trap at 128, `^`, unary minus, comparisons, `trunc`/`saturating`/`checked` down | Solid on C and the interpreter (35 cases, 80,329 vectors). Native and wasm do not admit the type. |
| `fma` where rounding through `f64` first would differ (60 constructed `f32` inputs), and 20,000 random-operand vectors for `+ - * / sqrt fma` | Solid on C at both levels, native and the interpreter. |
| Structural `==` on records with padding | Field-wise in the emitted C; equal on C at both levels and native after dirtying the stack. |
| Sum types with 255, 256, 257, 300, 65,536, 65,537 payload-free variants | Tags, `==` and match are right on C at every size (65,536 variants: 67 s to build) and on native up to 300; exhaustive theorems decide up to 65,536 and are `open` above. |
| Index and `subslice` bounds with `u64`, negative `i64`/`i32` and wrapped `u8` indices, `start + len` overflow | Trap on C at both levels and native; interpreter agrees. |
| `core/wasm32` on its admitted integer subset | 0 mismatches in 140,355 vectors. It is the only lane with no wrong value in this review. |

## 3. Findings

Lane columns in the tables: `prove` is `oak prove` (default solver unless stated), `C` is `oak build --opt 0` and `--opt 3` (identical unless stated), `native` is `--native`, `verified` is `--verified`, `wasm` is `core/wasm32`.

### 1. Mixed-width integer operations use the wrong width or extension in the shared term lowering: `--native` and `--verified` miscompile them and `oak prove` decides false theorems

Severity **critical** (wrong values from the verified profile; unsound proofs, one with an LRAT certificate). **CONFIRMED**, reproduces at head.

§11.1: within one signedness widths promote, widening is value-preserving, and each operator wraps in its own width at the expression itself. The C lane and the interpreter do this on all 264 mixed-width cases (51,648 vectors, 0 mismatches). The term lowering shared by the native backend, its validator and the bit-level decider does not.

**(a) Signed operands are zero-extended, and a comparison takes the width of its left operand.**

```oak
pub add: (a: i64, b: i32): i64 = a + b
pub less: (a: i32, b: i64): Bool = a < b
nonneg: theorem (b: i32) { add(i64(0), b) >= i64(0) }
main: (): i32 = (add(i64(0), i32(-1)) == i64(-1) ? 0 | 1) + (less(i32(0), i64(9223372036854775807)) ? 0 | 2)
```

| Lane | Result |
| --- | --- |
| C `--opt 0`, `--opt 3` | exit 0 |
| `--native` | exit 3: `i64(0) + i32(-1)` is 4294967295 and `0 < 9223372036854775807` is false |
| `--verified` | exit 3, built as proven (`Built ... (linked by the Oak assembler)`) |
| `oak prove` (both solvers) | `decided nonneg: at the bit level (64 BDD nodes)`. The claim is false at `b = -1`. |
| wasm | refused: `operator + has unsupported mixed scalar types i64, i32 -> i64` |

The unsigned form is `repro/r26_native_mixed_compare.oak`: `less: (a: u32, b: u64): Bool = a < b` and `same: ... = a == b` give `5 < 4294967296` false and `0 == 4294967296` true under `--native` and `--verified` (exit 3; the log says `asm unit less: proven equal to its Oak body (the same term on both sides)`), and `oak prove` decides `never_less: theorem (a: u32, b: u64) { b != u64(4294967296) || !less(a, b) }` while refuting its true opposite (`repro/r25_mixed_compare.oak`).

Harness group `mixed32` (the 40 `u32`/`u64` and `i32`/`i64` operator cases that pass native validation; `$WORK/g_mixed32/run.log`): C 0 of 8,608 vectors wrong; interpreter 0; **native 1,098 of 7,832 wrong in 26 cases, with all 84 units reported `proven`**; bit level 34 of 426 sampled true claims `refuted`. Wrong on native: `i32 + i64`, `i32 - i64`, `i32 * i64` and their mirrors (`i64(0) - i32(-1)` is `0xFFFFFFFF00000001`), `i64 / i32`, `i64 % i32` (`1 / i32(-1)` is 0), and all six comparisons for `u32` with `u64`, `i32` with `i64` and `i64` with `i32`. Right on native: unsigned `u32`/`u64` `+ - *`, and comparisons with the `u64` on the left. `u32 / u64`, `u32 % u64`, `i32 / i64` and `i32 % i64` failed validation and were excluded.

With an 8- or 16-bit operand the lowered code masks correctly and only the model is wrong, so the build fails closed instead: `asm unit quot disagrees with its Oak body ... (asm term (udiv32(... and 255), (... and 65535)) and 65535); Oak term (udiv8(a, b) and 255))` for `quot: (a: u8, b: u16): u16 = a / b` (`repro/r24_native_mixed.oak`).

**(b) Arithmetic that is implicitly widened afterwards is modeled at the wider width.**

```oak
wid32: (x: u32): u64 = x + 1
never_zero: theorem (x: u32) { wid32(x) > u64(0) }
main: (): i32 = never_zero(u32(4294967295)) ? 1 | 0
```

`x + 1` is a `u32` addition that wraps to 0 before the result widens (the literal is typed by the typed operand, `25-type-inference.md` §3a rule 3). The theorem is false at `x = 4294967295`.

| Lane | Result |
| --- | --- |
| `oak prove` | `decided never_zero: at the bit level (1521 BDD nodes; lowered and decided in Oak); the Go lowering and decider agree` |
| `oak prove --solver sat` | `decided ... the certificate rung agrees (an LRAT certificate of 501 steps, ... checked in Go and in Oak ...)` |
| C `--opt 0`, `--opt 3` | exit 0: the theorem is false in the compiled program. REPL: `wid32(u32(4294967295))` is 0 |
| `--native`, `--verified` | build fails: `asm unit never_zero disagrees with its Oak body at x=4294967295: asm yields 0, Oak yields 1` |
| wasm | build fails: `wasm: wid32: compiler: OptIR function wid32 produced u32, checked return is u64` |

The opposite direction also fails: `theorem (x: u32) { wid32(x) <= u64(4294967295) }` is `refuted: counterexample x=4294967295`. The same wrong term appears for a declaration (`y: u64 = x + 1`), a call argument, a comparison operand, a mixed-width sum and unary minus (`$WORK/h3/laws.oak`: 7 false theorems decided, 4 true ones refuted). For `widp: (x: u8): u16 = x + 1` the validator prints `asm term (((x add 1) and 255) and 65535); Oak term (x add 1)`. Explicit `u64(x + y)` is modeled correctly.

Harness group `impl` (155 cases: `+ - *`, unary minus, a literal operand, `^` and `<<`, each implicitly widened by a return, a declaration, an argument, a mixed-width sum or a comparison, over 7 type pairs; `$WORK/g_impl/run4.log`): the C lane is right on all 50,214 vectors except the 58 of finding 2, and the interpreter agrees with it. At the bit level 111 of the 155 cases have a wrong verdict: 455 of 1,490 sampled true claims `refuted` and 5 trapping ones `decided` (by context: return 181, declaration 95, argument 76, mixed-width sum 66, `<` 37, `==` 5).

Why it matters: this is the engine meant to replace Lean for machine arithmetic, and the native validator trusts the same lowering, so in case (a) the proof of the miscompiled body succeeds. Both solvers and the certificate rung agree with each other because they share the lowering; cross-checking does not help. Every wrong program here uses only `+`, `<` and `==` on integers of two widths.

### 2. Prefix `^` is not truncated to its operand width on the C lane (`u8`, `u16`) or in the interpreter (`u8`, `u16`, `u32`)

Severity **critical** (miscompile on the reference backend; lanes disagree). **CONFIRMED**, reproduces at head.

```oak
wide_not: (x: u8): u64 = u64(^x)
not_small: theorem (x: u8) { wide_not(x) <= u64(255) }
main: (): i32 = not_small(u8(0)) ? 0 | 1
```

| Lane | Result |
| --- | --- |
| C `--opt 0`, `--opt 3`, `oak test` | exit 1: `u64(^u8(0))` is `0xFFFFFFFFFFFFFFFF` |
| native, verified, wasm | exit 0: `0xFF` |
| `oak prove --solver go` | `refuted not_small: counterexample x = 0` (a true theorem refuted) |
| `oak prove` | `open not_small: the Go interpreter disagrees with the Oak enumeration: Go refuted ..., Oak decided` |

Root cause: `codegen/codegen.go:3351-3358` emits `^x` as C `~( x )`, which promotes a `u8`/`u16` operand to `int`; `evaluator/evaluator.go:724-727` computes `int64(^uint64(v))` without masking. Affected shapes, from the harness: `u64(^a)`, `(^a) == b`, `(^a) < b` on C (309 of 18,980 `u8` vectors, 347 of 21,506 `u16` vectors), and in the interpreter also `(^a) >> b` and plain `^a` at `u8`/`u16`/`u32`. With literal operands the C lane is also wrong for `(^u8(255)) / u8(1)` (`0xFFFFFFFFFFFFFF00`).

The false direction is decided and "witnessed": for `cplx: (x: u8): u64 = u64(^x)`, `big: theorem (x: u8) { cplx(x) > u64(1000) }` gives `decided big: all 256 cases; witnessed in the compiled program` under `--solver go --witness`, because the interpreter and the C lane share the defect, while native, wasm and the bit-level decider say it is false for every `x`.

### 3. Arithmetic over literal-only operands is emitted as plain C `int` arithmetic

Severity **critical** (miscompile; a decided theorem is false for every input on the C lane; undefined behavior in emitted C for signed types). **CONFIRMED**, reproduces at head.

```oak
below: theorem (n: u8) { !(n < 255 + 1) }
half: (): u8 = (255 + 1) / 2
main: (): i32 = (below(u8(7)) ? 0 | 1) + (half() == u8(0) ? 0 | 2)
```

`25-type-inference.md` §3a: a literal-only operand takes the type of the typed operand or the declared type and has "the same wraparound rule", so `255 + 1` is the `u8` value 0.

| Lane | Result |
| --- | --- |
| `oak prove` (both solvers) | `decided below: all 256 cases` |
| C `--opt 0`, `--opt 3`, `oak test` | exit 3: `n < 256` is true for every `n`, and `half()` is 128 |
| native, wasm | exit 0 |
| `oak prove --solver go --witness` | `refuted below: the compiled program disagrees with the interpreter (all 256 cases)` |

Emitted C: `Bool y1 = ( n < ( 255 + 1 ) );`, `u8 x1 = ( ( 255 + 1 ) / 2 );`. Root cause: `codegen/codegen.go:3249-3252` ("literal-only operands keep the plain operator so C integer constant expressions stay constant"). More values from `$WORK/h1` and `$WORK/h4` (spec, native and interpreter on the left, C on the right): `x: u8 = (0 - 1) / 2` 127 vs 0; `x: u16 = (65535 + 1) / 2` 0 vs 32768; `x: i8 = (127 + 1) / 2` -64 vs 64; `x: u32 = (4294967295 + 1) / 2` 0 vs 2147483648; `x: i16 = (32767 + 1) / 2` -16384 vs 16384. For `x: i32 = (2147483647 + 1) / 2` and `x: i64 = 9223372036854775807 * 2` the emitted C overflows a signed constant expression (clang: `warning: overflow in expression`), which is undefined behavior even though clang happens to wrap.

### 4. Top-level initializers are evaluated three different ways, and none matches the specification

Severity **critical** (every compiled lane contradicts a decided theorem; tier-1 wasm included). **CONFIRMED**, reproduces at head.

```oak
wrapped: u64 = u64(u8(255) + u8(1))
lmin: i64 = i64(-9223372036854775807) - i64(1)
bits: u64 = u64_bits_i64(i64(-4294967297))
globals_ok: theorem () { wrapped == u64(0) && lmin < i64(0) && bits == u64(18446744069414584319) }
main: (): i32 = (wrapped == u64(0) ? 0 | 1) + (lmin < i64(0) ? 0 | 2) + (bits == u64(18446744069414584319) ? 0 | 4)
```

| Lane | Result |
| --- | --- |
| `oak prove` (both solvers) | `decided globals_ok: all 1 cases` |
| C `--opt 0`, `--opt 3` | exit 5: `wrapped` is 256, `bits` is `0xFFFFFFFFFFFFFFFF` |
| native, verified, wasm | exit 6: `lmin` is **0**, `bits` is `0xFFFFFFFFFFFFFFFF` |

Three mechanisms:

1. **C lane, operators**: a file-scope initializer keeps plain C operators (`static const u64 g1 = ((u64)( ( ((u8)( 255 )) + ((u8)( 1 )) ) ));`), so narrow arithmetic is done in `int`. Harness: 110 of 371 `u8` constants and 111 of 370 `u16` constants are wrong (`u64(u8(0) - u8(1))` is `0xFFFFFFFFFFFFFFFF`, `u64(u8(255) * u8(255))` is `0xFE01`, `u8(255) << u8(1)` is `0x1FE`, `(u8(255) + u8(1)) == u8(0)` is false, `(-i8(-128)) < i8(-1)` is false). `u16(65535) * u16(65535)` is a signed overflow in a C constant expression.
2. **Oak's fold, used by native and wasm for every constant global and by the C lane for conversion calls** (`codegen/globals.go:360-401`, `compiler/native_bodies.go:660-680`): arithmetic the checker recorded no width for wraps at 32 bits. `i64(-9223372036854775807) - i64(1)`, the documented spelling of `i64` MIN, reads as 0 on native and wasm. `u64_bits_i64(i64(-2615339532118955160))` is `0x5D036B68` on every lane (emitted `static const u64 g_485 = ((u64)(1560505192));`), and `i32_saturating_i64(i64(-82671577842171468))` is `0x51B241B4` instead of `i32` MIN (`repro/r14_sat_global.oak`: exit 1 on C, native, verified and wasm). The native fold also gets `^` wrong at `u8`/`u16`/`u32` (27 of 370 `u32` constants, where the C lane is right).
3. **Spurious rejection**: `gl: i64 = i64(5) / (i64(-9223372036854775807) - i64(1))` fails with `global gl does not fold for later initializers: division by zero`.

The interpreter behind `oak prove` gets all 19 values in `$WORK/h11/lg.oak` right, so a closed theorem about a constant is decided and then false in every compiled lane.

### 5. Integer constructors accept floating-point operands and lower to an undefined C cast

Severity **critical** (accepted-invalid; undefined behavior in emitted C from safe code; result depends on `--opt`). **CONFIRMED**, reproduces at head.

```oak
pub cast: (x: f64): u8 = u8(x)
main: (): i32 = i32(cast(300.7))
```

§11.3.4 gives float-to-integer only as `trunc`/`saturating`/`checked`, and §11.3.2 makes a float literal in an integer context an error. The checker accepts `u8(x)` for an `f64` variable and `u64(1.5)`, `u8(300.7)`, `i32(1e10)` for literals.

| Lane | Result |
| --- | --- |
| C `--opt 0` | exit 44 |
| C `--opt 3` | exit 1 |
| native | exit 44 |
| UBSan | `runtime error: 300.7 is outside the range of representable values of type 'unsigned char'` at `return ((u8)( x ));` |
| interpreter | `ERROR: primitive constructor u8 requires an integer argument, got FLOAT` |
| verified | refused (`conversion of a float to u8 (the narrow saturation is not modeled)`) |

With literals in one function (`$WORK/h10/fim.oak`): `u8(300.7)` is `0x78` at `--opt 0` and `0x01` at `--opt 3`; `i32(1e10)` is `0x02B08000` and 1.

### 6. Oak's source inliner changes program meaning: by-value arguments and argument order

Severity **critical** (miscompile in the default pipeline, C at every level and native). **CONFIRMED**, reproduces at head. The same programs with the helpers marked `pub` (which the inliner skips) are correct, and so is the interpreter.

(a) An argument that is a global the helper writes is substituted by name, so the helper reads its own write:

```oak
g: u64
bump: (x: u64): u64 {
  g = g + u64(100)
  x
}
twice: (x: u64): u64 {
  g = g * u64(2)
  x + x
}
main: (): i32 {
  g = u64(1)
  a: u64 = bump(g)
  g = u64(3)
  b: u64 = twice(g)
  (a == u64(1) ? 0 | 1) + (b == u64(6) ? 0 | 2)
}
```

C `--opt 0`, `--opt 3`, native: exit 3 (`bump(g)` is 101). `pub bump`/`pub twice`: exit 0. REPL: 1. It also happens when the write is one call deeper (`repro/r19_inline_shapes.oak`: `keep(x) { touch(); x }`, exit 12). Root cause: `compiler/inline.go:724-726` renames the parameter to the argument identifier whenever the callee does not assign the parameter, without asking whether the identifier is a global the callee can reach.

(b) Arguments are evaluated right to left when the left one needs two rounds of inlining:

```oak
seen: u64
tick: (k: u64): u64 {
  seen = seen * u64(10) + k
  k
}
deep: (k: u64): u64 = tick(k) + u64(0)
pair: (x: u64, y: u64): u64 = x * u64(10) + y
main: (): i32 {
  r: u64 = pair(deep(1), tick(2))
  seen == u64(12) && r == u64(12) ? 0 | 1
}
```

C `--opt 0`, `--opt 3`, native: exit 1 (`seen` is 21). With `pub deep`/`pub pair`: exit 0. REPL: 12. `10-syntax.md` §3d fixes left to right for call arguments. The same inversion appears for `arr[u32_trunc_u64(deep(1))] = tick(2)` (`repro/r09_order.oak`). Binary operators, array and record literals, comparisons, `&&`/`||` and conditional arms kept their order in 30 scenarios (`$WORK/h5`, `$WORK/h12`).

Why it matters: the inliner runs before the type checker on every build at every optimization level, the same helpers are inlined everywhere, and whether a helper is inlined depends on its line count and `pub`.

### 7. The provers miss traps: narrow shifts in the interpreter, constant-expression shift counts and float `trunc` in the bit-level decider

Severity **critical** by the assignment's rule (a theorem reported as holding whose compiled form traps); `125-verification.md` §3 says such a theorem is `refuted` at the trapping input. **CONFIRMED**, all three reproduce at head.

| Program | `oak prove` | Every compiled lane |
| --- | --- | --- |
| `shl_ok: theorem (v: u8, n: u8) { n > u8(63) \|\| ((v << n) >> n) <= v }` | `decided shl_ok: all 65536 cases` (both solvers, also with `--witness`) | `shl_ok(u8(1), u8(8))` traps on C, native, verified and wasm |
| `pub shr: (v: u32): u32 = v >> (16 + 16)` with `unchanged: theorem (v: u32) { shr(v) == v }` | `decided unchanged: at the bit level (33 BDD nodes; the Oak solver); the Go decider agrees` | traps for every input |
| `pub cut: (x: f64): i32 = i32_trunc_f64(x)` with `total: theorem (x: f64) { cut(x) == cut(x) }` | `decided total: at the bit level (97 BDD nodes ...)` | `total(1.0e10)` traps on C and native |

Root causes: `evaluator/evaluator.go:912-923` checks the count against 64, not the operand width (its comment says so), so the exhaustive rung never sees a trap for counts from the width to 63 at `u8`/`u16`/`u32` (the harness: 25, 58 and 58 trapping vectors decided). The bit-level lowering records no trap obligation for a constant count that is an expression rather than a bare literal (the checker's static check, `OAK-T1503`, also only fires for a bare literal, and `u8(1) << u8(8)` is not caught either), nor for the trapping `trunc` conversions (19 trapping vectors decided in the `fconv` group). The same theorem over `(u16, u16)` goes to the bit level and is correctly `refuted: the body traps`, so the verdict depends on which rung the parameter sizes select.

Related, lower severity: on the exhaustive rung a trapping body is reported `open: evaluation failed at ...` rather than `refuted` (zero divisor, `assert`, index, `trapping_add`, `trunc`), while the bit-level rung reports `refuted`.

### 8. A radix integer literal after a floating-point literal does not parse

Severity **high** (valid programs rejected on every lane). **CONFIRMED**, reproduces at head.

```oak
half: f64 = 0.5
mask: u64 = 0xFF
main: (): i32 = 0
```

`oak build`, `oak prove`, wasm: `parse failed: floating-point literal out of range: "16rFF"`. `2r1` fails the same way. A decimal integer literal between the two clears it. Root cause: `scanner/scanner.go:284` turns a number token into `FLOAT` when `lastNumberWasFloat` is set; the field is assigned at the end of the decimal path (`:433`) and only set, never cleared, on the radix path (`:382`). On a 6,700-line file with many such literals `oak prove` ran for 17 minutes before I stopped it, so error accumulation is also superlinear.

### 9. `static_assert` has C semantics, and the Oak-linked lanes do not check it

Severity **high** (frozen surface per `STABILITY.md`; a false layout claim passes the strictest profile). **CONFIRMED**, reproduces at head.

```oak
R: type = struct { a: u8, b: u32 }
static_assert(size_of[R]() == u32(999))
static_assert(u32(1) == u32(2))
main: (): i32 = 0
```

C and `--native`: `error: 'oak_static_assert_0' declared as an array with a negative size`. **`--verified` and `--link oak`: built and ran, exit 0.** `oak vet`: `no recorded assumptions`. wasm refuses any top-level `static_assert`.

Because the condition is a C constant expression, it also disagrees with Oak arithmetic: `static_assert(u8(255) + u8(1) == u8(0))` (true in Oak) fails the C build, and `static_assert(u8(200) + u8(100) > u8(250))` (false in Oak: 44) passes (`$WORK/h9/sa_wrap.oak`, `sa_wrap2.oak`).

### 10. `--native` gives a wrong trap at the lower bound of `i32_trunc_f32`

Severity **high** (native-lane miscompile, fail-stop). **CONFIRMED**, reproduces at head.

```oak
pub low: (x: f32): i32 = i32_trunc_f32(x)
main: (): i32 = low(f32(-2147483648.0)) == i32(-2147483647) - i32(1) ? 0 | 1
```

C `--opt 0`/`--opt 3`: exit 0. `--native`: trap. -2^31 is exactly representable and in range. It is the only one of 12,683 float-conversion vectors the native lane gets wrong; the build log reports the unit as `value/effect comparison proven`, so validation did not catch it.

### 11. `--native` fails to build valid programs

Severity **medium** (fails closed, but blocks the lane). **CONFIRMED**, reproduce at head.

- Array literal whose elements are calls with effects (`repro/r10_native_array.oak`: `a: [3]u64 = [3]u64{ tick(1), tick(2), tick(3) }`): `error[OAK-0000]: native backend: the checker refuses the lowering of main: main:7: read of x16 before any write or binding (uninitialized register)`.
- A global named like a C library function (`repro/r15_native_global_name.oak`: `log: u64`): `program.c: error: redefinition of 'log' as different kind of symbol`. The C lane builds it.
- Any body with implicit widening after arithmetic, and mixed-width `/ % < <= == != >= >` with an 8- or 16-bit operand (finding 1).

### 12. Array types longer than `u32` pass the checker

Severity **medium** (accepted-invalid). **CONFIRMED**, reproduces at head.

```oak
big: [4294967296]u8
main: (): i32 = len(view(&big)) == u32(0) ? 1 | 0
```

`oak vet` and the checker accept it; the C build fails with a C error (`initializer for aggregate with no elements requires explicit braces`). For `[4294967297]u8` the emitted view is `(oak_view_u8){ big2.v, 4294967297 }` with a `u32` length field, so `len` would be 1. §11.0 rejects a const-parameter length above the `u32` range; the literal path has no such check.

### 13. Signaling NaNs: the interpreter quiets `f32` bit patterns, and `min_num`/`max_num` disagree between lanes

Severity **medium** (interpreter and compiled lanes differ; §11.3.4 says `bits` is total in both directions). **CONFIRMED**, reproduces at head (`repro/r21_snan_bits.oak`).

- `u32_bits_f32(f32_bits_u32(u32(0x7F800001)))` is `0x7F800001` on C and native and is not in the interpreter (`refuted bits32`). The `f64` round trip is exact.
- `total_order(sNaN, qNaN)` is true on C and native (IEEE 754-2019) and false in the interpreter.
- `min_num(1.0, sNaN)` and `max_num` return a NaN on C and native (168 `f32` and 176 `f64` vectors) and the number in the interpreter. §11.3.5 says only "NaN loses"; IEEE 754-2008 `minNum` returns a quiet NaN for a signaling operand, so the compiled lanes follow the standard and the specification needs the sentence.

### 14. `core/wasm32` refuses valid scalar programs

Severity **medium** for a tier-1 target. **CONFIRMED**, reproduces at head.

- Implicit widening at a return: `wasm: wid32: compiler: OptIR function wid32 produced u32, checked return is u64`.
- `checked`, `saturating` and `trapping` arithmetic: `unknown or mismatched callee "u8_checked_add"` (all 72 such cases; `91-wasm.md` §2 lists only the conversions).
- Every mixed-width operator: `operator + has unsupported mixed scalar types u8, u16 -> u16` (all 264 cases of the `mixed` group, comparisons included), although the checker accepts them and §11.1 defines them.
- More than 128 functions: `wasm: need 1..128 functions` (documented in `91-wasm.md`).

### 15. Smaller items

- **C backend, binding catch-all arm over a sum type** (low, CONFIRMED, head): `idx: (e: E): u32 = e ? | .A => u32(0) | .B => u32(1) | other => u32(7)` fails in cc with `error: expected expression`; native, verified and wasm build it and return the right value. Same class as the integer-match bug in PR #832.
- **Implicit float widening is rejected** (low, CONFIRMED): `f: (a: f32): f64 = a` gives `expected return type f64, got f32` although §11.3.4 calls the widening implicit, while the integer form `(x: u32): u64 = x` is accepted. See freeze risk 1.
- **REPL** (low, CONFIRMED): `u64(18446744073709551615)` prints `-1` and `^u8(5)` prints `-6`; some single lines put it into continuation mode (`size_of[[2147483648]u32]()`, and a nested call with two hex literals); `i8(128)` reports the range error plus a spurious `undefined variable: i8`.
- **`--witness`** reports a lane disagreement as `refuted`, which reads as a false theorem (finding 3).
- **Bit-level budget and speed**: with every parameter pinned by a hypothesis, a single 32-bit `*`, `/` or `%` is `open ... the bit-level decision exceeded its node budget` (106 of 426 sampled `u32` theorems). The decider does not propagate constants through `a == K` hypotheses. The 2,640 such theorems of the `mixed` group had not finished after 9 minutes when I stopped the run; the 1,511 of `impl` took about 2 minutes.
- **Index-assignment order is unspecified**: §3d does not say whether `a[i()] = v()` evaluates `i()` first. The interpreter and the non-inlined C do; finding 6(b) does not.

## 4. Freeze risks

1. **Where implicit widening is allowed.** The checker accepts it for integers at returns, declarations, arguments and operands; rejects it for floats; the bit-level model computes it at the wrong width; wasm refuses it. Decide before the freeze. Recommendation: keep operand promotion, and require the constructor (`u64(x + 1)`) wherever an expression other than a name or a literal is widened by a return, declaration or argument. That removes the construct behind finding 1 and makes the wrap point visible.
2. **Literal-only arithmetic that leaves its type.** Today `x: u8 = 255 + 1` is 0 in the specification and 256-then-truncated in C. Recommendation: reject a literal-only expression whose exact value does not fit (Go's rule), which is compatible with "inference never widens a literal to escape a range error" and removes finding 3 and half of finding 4 without changing any helper.
3. **Constant shift counts.** "A constant count is statically checked" currently means a bare literal. Recommendation: any literal-only count expression is checked statically; constructor-wrapped literals (`u8(8)`) too.
4. **`static_assert` semantics.** Frozen in `STABILITY.md` while its meaning is "whatever C says". Recommendation: evaluate it in the compiler with Oak semantics (layout numbers from the proven layout model), keep the C assertion as a cross-check, and make every lane fail on a false claim.
5. **Integer constructors on floats.** Reject before the freeze; programs that compile today rely on a C cast.
6. **Prover statuses.** `open` versus `refuted` for a trapping body, and `refuted` for a lane disagreement, are user-visible exit statuses. Fix the vocabulary before tools depend on it.
7. **`min_num`/`max_num` and signaling NaNs; index-assignment order.** One sentence each in the specification.
8. **Array length domain.** State that a length is a `u32` value and enforce it for literals.

## 5. Gaps vs. a 1.0 user's expectations

| Gap | Compatible after 1.0? |
| --- | --- |
| `checked`/`saturating`/`trapping` arithmetic on wasm and in the bit-level decider | Yes |
| Mixed-width operators on wasm (the checker accepts them; the target refuses all of them) | Yes, if the refusal stays a clean error |
| Native lowering of `copysign`, `total_order`, classification, checked arithmetic (left to C today) | Yes |
| Bit-level decisions for 32/64-bit `* / %` under constant hypotheses | Yes |
| A way to spell `i64` MIN as a literal (`-9223372036854775808` is rejected, and the documented workaround is what finding 4 breaks on native and wasm) | Yes, but the workaround must work first |
| `--verified` cannot admit programs that print (extern), so the strictest lane cannot run a differential corpus that reports values | Yes |
| Rotations: `(x << k) \| (x >> (N - k))` traps at `k = 0` by the shift rule, with no rotate builtin | Yes |

## 6. Debt and maintainability

- **Four semantic engines with no shared corpus**: the C helpers, the interpreter, the bit-level term lowering and Oak's own fold each implement machine arithmetic, and the existing differential tests compare them on expressions that go through the helpers. Every critical finding here is on a path that bypasses the helpers: prefix `^`, literal-only operands, file-scope initializers, implicit widening, constructor casts, inlined calls. `compiler/differential_float_test.go` and the wrap-boundary checksum test do not generate those shapes.
- **The interpreter has untyped integers** (`object.Integer` with a width oracle beside it). Findings 2, 4 and 7 are all "an expression without a recorded width falls back to 64 or 32 bits". A typed integer value would make the fallback impossible.
- **`oak prove --solver go` and the default solver disagree** on findings 2 and 7 only because the Oak enumerator is compiled natively; the cross-check found the `^` defect and reported `open`, which nobody investigated because `open` is a normal status.
- **The native validator is not independent of the code it validates.** In finding 1(a) it reports `proven equal to its Oak body (the same term on both sides)` for a miscompiled comparison, because the operand widths of the specification term and of the lowered code come from the same place. In finding 10 it reports `value/effect comparison proven` for a unit that traps on a valid input. The harness found both by executing the code against an oracle that never saw the compiler.
- **The inliner rewrites source before type checking**, so its correctness argument cannot use types or effects; the two defects in finding 6 are aliasing and ordering questions that the later phases could have answered.
- The harness in `$WORK/lib` (generator, oracle, lane runner, about 900 lines of Python) found findings 1, 2, 4, 7, 10 and 13 mechanically and can be ported to a Go test over a sample.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| AR-01 | Give every mixed-width operation its promoted width and extension in the term lowering shared by the native backend, its validator and the bit-level decider; model implicit widening at the operand width (or reject it, freeze risk 1) | Finding 1 | `repro/r26`, `r27`: `--native` and `--verified` exit 0; `oak prove` reports `refuted` for `nonneg` (r27), `never_less` (r25) and `never_zero` (r01) under every `--solver`; harness groups `mixed32` and `impl` show 0 native and 0 bit-level mismatches; the 14 theorems in `h3/laws.oak` get the verdicts in their comments | M | P0 | decision 1 |
| AR-02 | Emit prefix `^` through a width helper (`oak_not_u8`) and mask it in the interpreter | Finding 2 | `r02_not.oak` exits 0 on C at `--opt 0/3`; `oak prove --solver go` and the default both report `decided`; harness group `int_u8`/`int_u16`/`int_u32` shows 0 mismatches on C and interp | S | P0 | |
| AR-03 | Reject (or wrap) literal-only arithmetic that leaves its type; never emit it as a C `int` expression | Finding 3 | `r03_literal.oak` is either a compile error naming the literal expression or exits 0 on every lane; no `-Winteger-overflow` warning from cc on `h4/main.oak` | S | P0 | decision 2 |
| AR-04 | One evaluator for top-level initializers: fold with the checker's widths and emit the folded constant on every lane | Finding 4 | `r04_global.oak` and `r14_sat_global.oak` exit 0 on C, native, verified and wasm; `h11` prints the specification row on all four; harness `g` lanes show 0 mismatches | M | P0 | AR-03 |
| AR-05 | Reject float operands of integer constructors | Finding 5 | `r05_floatcast.oak` fails with a type error at `u8(x)`; `u64(1.5)` fails at the literal | S | P0 | |
| AR-06 | Inliner: copy an identifier argument unless it is a local the callee cannot write; hoist operands in source order across inlining rounds | Finding 6 | `r16`, `r17`, `r19`, `r09` exit 0 on C and native; a new test runs each program with and without `pub` and requires equal results | M | P0 | |
| AR-07 | Trap parity in the provers: width-checked shifts in the interpreter; trap obligations for literal-expression counts and float `trunc` at the bit level; `refuted` for a trapping body on both rungs | Finding 7 | `r06`, `r20`, `r23` report `refuted` naming the trapping input under every `--solver`; `u8(1) << u8(8)` is a compile error | M | P0 | decision 3 |
| AR-08 | Clear `lastNumberWasFloat` on the radix path | Finding 8 | `r07_scan.oak` builds; scanner test with `0.5` followed by `0xFF` and `2r1` | S | P0 | |
| AR-09 | Evaluate `static_assert` in the compiler; fail on every lane | Finding 9 | `r08_static_assert.oak` fails under `--verified`, `--link oak`, `oak vet`; `sa_wrap.oak` builds; `sa_wrap2.oak` fails | M | P0 | AR-04 |
| AR-10 | Fix the native lower bound of `iN_trunc_f32` and add both exact bounds of every `trunc` pair to the native validator's witness inputs | Finding 10 | `r22_native_trunc.oak` exits 0 under `--native`; harness `fconv` shows 0 native mismatches | S | P0 | |
| AR-11 | Native: array literal of effectful calls; mangle global names | Finding 11 | `r10`, `r15` build and exit 0 under `--native` | S | P1 | |
| AR-12 | Reject array lengths outside `u32` | Finding 12 | `r11_bigarray.oak` fails in the checker with a positioned error | S | P1 | |
| AR-13 | Interpreter: carry `f32` as bits; specify `min_num`/`max_num` for signaling NaN | Finding 13 | `r21_snan_bits.oak`: all four theorems decided and `main` exits 0 on C and native | S | P1 | decision 7 |
| AR-14 | Differential corpus over the bypass paths: port the generator to a Go test (sample of each group including `mixed32` and `impl`, `k` and `g` variants, `pub` and private) run on C, native, wasm, interpreter and bit level against an oracle independent of the compiler | Section 6 | New test fails on the snapshot for findings 1–4, 6, 7, 10 and passes after AR-01..AR-10 | M | P0 | |
| AR-15 | wasm: admit implicit widening (or reject it in the checker), admit checked arithmetic | Finding 14 | `wid32` either builds on wasm or is a checker error on every lane | M | P1 | decision 1 |
| AR-16 | Bit-level: propagate constant hypotheses before blasting | Finding 15 | `theorem (a: u32, b: u32) { !(a == K1 && b == K2) \|\| a * b == K3 }` decides within the default budget | M | P1 | |
| AR-17 | C backend: binding catch-all arm in a sum match | Finding 15 | `r13_match_binding.oak` builds on C and exits 0 | S | P1 | |

## 8. Open questions for the maintainer

1. Is implicit widening of a computed expression part of the language at returns, declarations and arguments? Recommended: no; require the constructor there, keep operand promotion, and make floats and integers follow the same rule.
2. Is `x: u8 = 255 + 1` the value 0 or an error? Recommended: an error, like any literal that does not fit.
3. Should a shift count that is a compile-time constant in any spelling be checked statically? Recommended: yes.
4. Is `static_assert` an Oak-level check or a C-level one? Recommended: Oak-level, with Oak arithmetic, on every lane.
5. For a theorem whose body traps on some input, is the verdict always `refuted`? Recommended: yes, on both rungs, and a lane disagreement found by `--witness` gets its own status.
6. `min_num(x, sNaN)`: NaN (IEEE 754-2008, what C and native do) or `x` (what the interpreter does)? Recommended: NaN.
7. Does `a[i()] = v()` evaluate the index first? Recommended: yes, left to right like everything else in §3d.
8. Should the inliner remain a pre-typecheck source rewrite? Recommended: keep it, but restrict direct substitution to locals and literals and add the `pub`-versus-private differential test (AR-06) as a gate.

## Appendix: reproduction matrix

Exit status of `main` per lane for every file in `$WORK/repro` (0 means the lane agrees with the specification; `r06`, `r20` and `r23` are meant to trap; the `b`/`pub` files are the non-inlined controls for finding 6). `build fails` covers both refusals and compiler errors; the findings say which. Produced by `repro/run.py`; the snapshot and head runs (`snap.log`, `head.log`) give the same cell in every row.

| File | prove (go) | prove (default) | C `--opt 0` | C `--opt 3` | native | verified | wasm |
|---|---|---|---|---|---|---|---|
| `r01_widen.oak` | decided never_zero | decided never_zero | 0 | 0 | build fails | build fails | build fails |
| `r02_not.oak` | refuted not_small | open not_small | 1 | 1 | 0 | 0 | 0 |
| `r03_literal.oak` | decided below | decided below | 3 | 3 | 0 | build fails | 0 |
| `r04_global.oak` | decided globals_ok | decided globals_ok | 5 | 5 | 6 | 6 | 6 |
| `r05_floatcast.oak` | no theorems | no theorems | 44 | 1 | 44 | build fails | build fails |
| `r06_shift.oak` | decided shl_ok | decided shl_ok | trap | trap | trap | trap | trap |
| `r07_scan.oak` | parse failed | parse failed | build fails | build fails | build fails | build fails | build fails |
| `r08_static_assert.oak` | no theorems | no theorems | build fails | build fails | build fails | 0 | build fails |
| `r09_order.oak` | no theorems | no theorems | 1 | 1 | 1 | build fails | build fails |
| `r10_native_array.oak` | no theorems | no theorems | 0 | 0 | build fails | build fails | build fails |
| `r11_bigarray.oak` | no theorems | no theorems | build fails | build fails | build fails | build fails | build fails |
| `r13_match_binding.oak` | no theorems | no theorems | build fails | build fails | 0 | 0 | 0 |
| `r14_sat_global.oak` | no theorems | no theorems | 1 | 1 | 1 | 1 | 1 |
| `r15_native_global_name.oak` | no theorems | no theorems | 0 | 0 | build fails | build fails | build fails |
| `r16_inline_order.oak` | no theorems | no theorems | 1 | 1 | 1 | build fails | build fails |
| `r16b_inline_order_pub.oak` | no theorems | no theorems | 0 | 0 | 0 | build fails | build fails |
| `r17_inline_global_arg.oak` | no theorems | no theorems | 3 | 3 | 3 | build fails | build fails |
| `r17b_pub.oak` | no theorems | no theorems | 0 | 0 | 0 | build fails | build fails |
| `r18_inline_local_arg.oak` | no theorems | no theorems | 0 | 0 | 0 | 0 | build fails |
| `r19_inline_shapes.oak` | no theorems | no theorems | 12 | 12 | 12 | build fails | build fails |
| `r19b_pub.oak` | no theorems | no theorems | 0 | 0 | 0 | build fails | build fails |
| `r20_shift_literal_expr.oak` | decided unchanged | decided unchanged | trap | trap | trap | build fails | trap |
| `r21_snan_bits.oak` | refuted bits32; decided bits64; refuted order | refuted bits32; decided bits64; refuted order | 8 | 8 | 8 | build fails | build fails |
| `r22_native_trunc.oak` | no theorems | no theorems | 0 | 0 | trap | build fails | build fails |
| `r23_trunc_trap_theorem.oak` | decided total | decided total | trap | trap | trap | build fails | build fails |
| `r24_native_mixed.oak` | no theorems | no theorems | 0 | 0 | build fails | build fails | build fails |
| `r25_mixed_compare.oak` | decided never_less; refuted always_less; decided same | decided never_less; refuted always_less; decided same | 0 | 0 | 1 | 1 | build fails |
| `r26_native_mixed_compare.oak` | no theorems | no theorems | 0 | 0 | 3 | 3 | build fails |
| `r27_native_signed_mixed.oak` | decided nonneg | decided nonneg | 0 | 0 | 3 | 3 | build fails |

`r21_snan_bits.oak` exits 8 on C and native because its `main` compares `min_num(1.0, sNaN)` with one particular NaN pattern; the value returned is a NaN with a different payload.
