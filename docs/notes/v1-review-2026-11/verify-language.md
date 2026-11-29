# verify-language: critical and high language findings re-run at the tip of `specification`

Verifier `verify-language`. Verdicts are about `$OAK_TIP`, built from `specification` @ `da15f551`
(15 commits after `40d236d3`, the head the reviewers re-checked against).

**Result.** 53 findings were on my list. 49 reproduce at tip. 4 are fixed: two newly fixed since
the reviewers' re-check (borrowing-ownership F1 by `b1bf37ab`, syntax-frontend F3 by `c7443fc3`)
and two that the borrowing report already marked fixed and that I confirmed (F4 and F10, by
`2c9142b8`). Nothing is CHANGED, OVERSTATED or NOT RUN.

Four more findings in these reports are rated high but were not on my list (adt-patterns-records
F9, borrowing-ownership F15, types-as-proofs F5 and F6). I re-ran them too; all four reproduce.
They are in a separate table and are not counted in the totals above.

## How the runs were done

- Compilers: tip = `$OAK_TIP` (`da15f551`); head = `$OAK_HEAD` (`40d236d3`), used only to attribute
  a fix; snapshot = `$OAK` (`6152059b`), used twice for the same purpose. Host darwin/arm64,
  Apple clang 21.0.0. Every job ran alone, with a 120 s cap on builds, 150 s on `oak test` and
  170 s on `oak prove`.
- Each reproduction used the reviewer's own probe file, copied into my scratch directory
  (`probes/verify-language/`,
  subdirectories `ts`, `adt`, `bo`, `eff`, `sf`, `tp`), and the lanes the report names: default C
  build, `--native`, `--link oak`, `--verified`, `--profile strict`, `--opt 0`, `oak vet`,
  `oak prove`, `oak test`, `oak mod`, `oak lsp`.
- Borrow findings: `oak build --emit-c`, then two sanitizer builds of the emitted C. The
  coordinator's recipe is `clang -std=c99 -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w`;
  the borrowing report's own recipe is the same at `-O0` with `-fno-omit-frame-pointer`. Both ran
  with `ASAN_OPTIONS=detect_stack_use_after_return=1`. The two disagree on three programs (see
  "Noticed").
- The two reproductions that consume memory without bound or crash the compiler (type-system F6,
  F7; adt-patterns-records F7) ran under a watchdog that kills the process at a resident-size cap.
- Non-terminating programs were given a 4 s timer; "killed at 4 s" means still running then.

## Findings that did not simply reproduce

| Report | ID | Verdict | Reason |
| --- | --- | --- | --- |
| borrowing-ownership | F1 | FIXED by `b1bf37ab` (#834) | `p04b.oak` and `p36.oak` are now rejected with `OAK-B0113`, naming the local owner. `$OAK_HEAD` accepts both. `b1bf37ab` is the only commit in `40d236d3..da15f551` that touches `borrowchecker/`. It replaces the function-wide name maps the finding describes with bindings resolved per identifier occurrence in lexical scope. A sound variant of `p04b` (both matches over the parameter) is still accepted and runs clean under the sanitizer. |
| syntax-frontend | F3 | FIXED by `c7443fc3` | `oak vet` gives a parse error (rc 1) on `x: [0b]u8`, on `x: [99999999999999999999]u8` and on a file containing `buf: [0x`. `oak fmt` on the first reports `does not parse` (rc 1). `oak lsp` on the third exits 0. `$OAK_HEAD` panics in each of these runs (rc 2). The fix is a nil check in `parseArrayType` plus a parser test. One residue: `while ) {` still yields `error[OAK-T0000]: [type error] nil expression encountered (parser error)` with no position, as at head. PR #822 is not in `specification`. |
| borrowing-ownership | F4 | FIXED by `2c9142b8` (#831), confirmed | All five probes are rejected at tip (`OAK-B0109` four times, `OAK-B0000` once). The snapshot compiler accepts `p10.oak`. |
| borrowing-ownership | F10 | FIXED by `2c9142b8` (#831), confirmed | All six probes are rejected at tip (`OAK-B0105`, `OAK-B0102`, `OAK-B0103`). The snapshot compiler accepts `p12.oak`. |

The two commits the coordinator asked about each change exactly one verdict: `b1bf37ab` fixes
borrowing-ownership F1 and nothing else on my list (F2, F3 and F5 still reproduce; F4 and F10 stay
fixed); `c7443fc3` fixes syntax-frontend F3 and nothing else (F1, F2, F4, F5, F6 still reproduce).
Of the cases the coordinator saw reproduce at `40d236d3`, borrowing F1 and `x: [0b]u8` are fixed at
tip; type-system F1 and F3, adt-patterns-records F1 and F2, borrowing F5, effects F1 and
`c: i32 = a b` still reproduce.

## Totals

| | Count |
| --- | --- |
| Findings on my list, all re-run | 53 |
| REPRODUCES | 49 |
| FIXED, new at tip | 2 |
| FIXED, already reported fixed, confirmed | 2 |
| CHANGED, OVERSTATED, NOT RUN | 0 |
| High findings outside my list, re-run | 4, all reproduce |

By report: type-system 11 of 11 reproduce; adt-patterns-records 8 of 8; borrowing-ownership 7 of
10 (3 fixed); effects-discipline-memory 13 of 13; syntax-frontend 5 of 6 (1 fixed);
types-as-proofs 5 of 5.

## One row per finding

Exit statuses are the built program's unless a command is named. 133 is SIGTRAP (a trap), 139 is
SIGSEGV. "`vet` clean" means `oak vet` printed `no recorded assumptions` and returned 0.

| Report | ID | Title | Claimed severity | Verdict at tip | Observed | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| type-system | F1 | A signed index under an upper-bound-only guard is emitted unchecked: out-of-bounds read and write from safe code | critical | REPRODUCES | `vet` clean. C lane exits 99 (`oob_write`), 77 (`oob_read`), 100 (`oob_loop`). Emitted C: `p.b.v[ i ] = 99;`. The unguarded control (`int_index_neg_dyn`) traps, 133. | The sentence cited from `25-type-inference.md` §3a ("An array index or slice bound, which is `u32`") is an entry in the list of literal contexts: it types an index literal and does not by itself forbid a signed index variable. The finding rests on the elision, which is unsound either way. |
| type-system | F2 | Refined types can be entered without the checked construction; the resulting index is emitted unchecked | critical | REPRODUCES | Exits 67 (`rf_arith`, `rf_literal`, `rf_arith_direct`), 66 (`rf_param_literal`), 99 (`rf_write`, an out-of-bounds write). `f08`, `f17`, `f20`, `f18` accepted, exit 0. `rf_identity` accepted, traps (133). Emitted C: `p.table.v[ t ]`. | `20-types.md` §12 (lines 895–899) says what the report quotes. |
| type-system | F3 | `oak prove` decides theorems with a 64-bit `int`; the compiled program uses a 32-bit `int` | critical for the verification goal | REPRODUCES | `oak prove`: `decided no_wrap: all 1 cases`, rc 0. The binary exits 7. `oak prove --witness`: `refuted no_wrap: the compiled program disagrees with the interpreter`. `x: int = 2147483648` passes `vet` and fails `build` with `OAK-T1501`. | |
| type-system | F4 | `int`, `uint`, `ptr`, `uptr` are specified and type-checked but cannot be compiled | high (freeze) | REPRODUCES | `vet` clean, then C errors `use of undeclared identifier 'oak_int'` (also `oak_uint`, `oak_uptr`, `oak_ptr`; `unknown type name 'oak_int'` for parameters). `x := 5; f(x)`: `OAK-T1101 ... expected i32, got int`. `int_narrow_i8` exits 45. `x << 3` on `uint`: `OAK-T1503 shift count 3 out of range for uint (width 0)`. | The corpus count (0 of 183 files) was not re-counted. |
| type-system | F5 | Unknown type names are accepted as ADTs: C failures, silently different types, broken forward references | high | REPRODUCES | 25 probes, each with the verdict the reviewer recorded at head. Nine pass `vet` and fail in the C compiler (`unknown type name 'oak_Strng'`, `use of undeclared identifier 'oak_i128'`). `u12`, `u13`, `u18` build and run. `fwd01`: `field inner expects Inner, got Inner`. `fwd02`: `expected Body, got Body`. `q12`: `expected Pair_u8_u8, got Pair_u8_u8`. `q11`: `ADT type Option_u8 not found`. | The STATUS row the report cites ("Order-independent package scope") describes top-level value bindings; the spec says nothing about the order of type declarations. The text of the record-layout failure changed with `df791979`: `u05` now reads `'oak_record_oak_P_has_no_supported_C_layout' declared as an array with a negative size`. |
| type-system | F6 | Polymorphic recursion makes the checker run without bound | high | REPRODUCES | `oak vet q03_poly_recursion.oak` under a watchdog: 585 MB resident at 2 s, 990 MB at 4 s, killed at 1,055 MB after 4.5 s. No diagnostic was printed. | Run only to the 1 GB cap, per the memory rule. |
| type-system | F7 | Infinite-size types are accepted; one form crashes the compiler | high | REPRODUCES | `i06`: `runtime: goroutine stack exceeds 1000000000-byte limit`, `fatal error: stack overflow`, exit 2 after 1.4 s; frames in `compiler/closures.go:118`, `:243`, `:260`; 1.06 GB resident at the peak. `i01`–`i05`: `vet` clean, C compiler errors. | The spec does not define by-value recursive types. The defect is the crash and the C-stage failure. |
| type-system | F8 | Record shapes in value positions and record composition type-check and then fail in C | high | REPRODUCES | `k23`: `passing 'oak_AB' to parameter of incompatible type 'oak_u8_ab'`. `s/r04`: the same for `oak_Feet` and `oak_Meters`. `k12`: `field designator 'x' does not refer to any field in type 'oak_Point3'`. | `20-types.md`, second §5.1 (lines 164–178), contains the `u8_ab` example. |
| type-system | F9 | `any`, `never`, intersections and zero-field structs are admitted as value types | high | REPRODUCES | `y03`, `y04`, `y06`, `y09`, `y11`, `y12`, `y13`, `y16`: `vet` clean, C compiler errors (`use of undeclared identifier 'oak_any'`, `'oak_never'`, `variable has incomplete type 'void'`). `t1/e01`: `vet` accepts one empty struct where the other is expected. `a/k25`: `cannot instantiate Segment with these arguments`. | |
| type-system | F10 | An effect row can be bypassed by assignment after declaration | high (soundness of `forbids`) | REPRODUCES | `s/x03` and `s/x07` are accepted, build and exit 0. | `60-effects-allocation.md` §2a (lines 107–108) says these flows "are not checked", as the report states. The behavior is the specified one; the hole is in the specified rule. |
| type-system | F16 | Constant arithmetic that overflows its type wraps silently | medium (freeze) | REPRODUCES | `x: u8 = 200 + 100` is accepted; exit 44. | Unspecified, as the report says. |
| adt-patterns-records | F1 | The C lane ignores nested payload patterns: the wrong arm runs silently | critical | REPRODUCES | `n4` exits 1 (expected 2), `n3` 120 (expected 128), `n2` 90 (expected 210). The emitted C tests `w.tag` only, twice for `Some`. `--native`: `main left to the C backend (the payload pattern true)`, exit 1. | `35-pattern-analysis.md` §2 has the `.Some(true)` / `.Some(false)` example; `30-adts-patterns.md` says the first matching arm is chosen. |
| adt-patterns-records | F2 | A `()` function whose body ends in a match runs more than one arm, or traps | critical | REPRODUCES | `w2` exits 101 (expected 1), `w5` 105 (expected 5), `w6` 70 (expected 42), `w1` 133 (expected 14). Emitted C: two free-standing `if`s, then the wildcard arm unconditionally. `--native`: 1 and 14. | |
| adt-patterns-records | F3 | A non-exhaustive match is accepted when a nested pattern sits under a payload spelled as a type application | critical | REPRODUCES | `u5`: `vet` clean, the build succeeds, exit 41. `u4` exits 133. The one-level control `e01` gets `OAK-T0201`. | PR #745 is not in `specification`. The interpreter was not re-run. |
| adt-patterns-records | F4 | Type declarations are order-dependent; a forward reference to a record resolves to a phantom ADT | high | REPRODUCES | `f1`: `variant TTick payload: expected WakeArg, got WakeArg`. `f2`: `field inner expects Inner, got Inner`. `f4`: `index expression not supported for type: WakeArg`. `oak test .` fails in `i91/a` and `i91/c` (rc 2) and passes in `i91/b`. | Spec silent on the order of type declarations (see type-system F5). |
| adt-patterns-records | F5 | Tagged unions are emitted without dependency order | high | REPRODUCES | `o4`: `unknown type name 'oak_Result_i32_i32'`; the prototype is `oak_inner( void r )`. `o1`, `o5`, `f3`, `u1` fail the same way. `u2` emits `oak_T Put;`. `o2` builds. | |
| adt-patterns-records | F6 | Three specified pattern forms pass the checker and fail in the C compiler | high | REPRODUCES | `b1`, `e21`: `use of undeclared identifier 'k'`. `b2`, `b3`, `n1`, `e06`: `return ( /* match expression */ )`. `b4`: `invalid operands to binary expression ('string' and 'string')`. | `30-adts-patterns.md` §4 lists binding, literal and nested constructor patterns. |
| adt-patterns-records | F7 | Recursive types: a compiler crash, or a C error | high | REPRODUCES | `r8b`: `fatal error: stack overflow`, exit 2 (1.25 GB resident at the peak). `r8`: C compiler error. `r8c`: `must use 'struct' tag to refer to type 'oak_List'`. | Same root as type-system F7. `r8`'s text is now `'oak_record_oak_Node_has_no_supported_C_layout' declared as an array with a negative size` (`df791979`); it is still a C compiler error. |
| adt-patterns-records | F8 | Record composition `A & { ... }` produces a tag-only type | high | REPRODUCES | `r3`, `r3b`: `field designator 'x' does not refer to any field in type 'oak_Point3'`. Emitted type: `typedef struct oak_Point3 { u32 tag; } oak_Point3;`. `r19`: `size_of` refused. | STATUS marks record composition "partial" and STABILITY marks records frozen, as the report says. |
| borrowing-ownership | F1 | Returned-borrow provenance resolves match payload binders through a flat, last-wins name map | critical | FIXED by `b1bf37ab` (#834) | `p04b`: `error[OAK-B0113]: 10:8: function "leak" returns a borrow outside its region (elided)`, with the note `the result borrows local owner "local"`. `p36`: the same error for `leak3`. `$OAK_HEAD` accepts both. The sound variant is accepted and exits 20 with no sanitizer report at `-O1` or `-O0`. | See the table above. The commit also adds `compiler/returned_match_borrow_test.go`. |
| borrowing-ownership | F2 | `name#N` reborrows are invisible to the provenance check | critical | REPRODUCES | `p37`: `vet` clean. At `-O0`: `SUMMARY: AddressSanitizer: stack-use-after-return ... in oak_view_index_u8`. At `-O1`: no sanitizer report; exit 41, the first byte of the callee's dead local. | |
| borrowing-ownership | F3 | Elision is applied to function-typed parameters | critical | REPRODUCES | `p05b`: `vet` clean. At `-O0`: `SUMMARY: AddressSanitizer: stack-use-after-scope ... in oak_view_index_u8`. At `-O1`: no sanitizer report; exit 41. | `50-borrowing.md` line 566 puts indirect region-polymorphic callable values "outside that coverage"; the implementation admits them. |
| borrowing-ownership | F4 | A view or span of a block-local owner escapes through a conditional arm | critical at the snapshot; reported fixed | FIXED by `2c9142b8` (#831), confirmed | `p10`, `p02`, `p08`, `p20`: `error[OAK-B0109]: cannot establish the backing owner of this view or span`. `p17`: `error[OAK-B0000]: buffer "b" cannot be handed back while borrow "v" is live`. | `2c9142b8` is the only commit in `6152059b..40d236d3` that touches `borrowchecker/`. |
| borrowing-ownership | F5 | Borrows carried by a call scrutinee, including every `try`, are untracked | critical | REPRODUCES | `p41b` and `p35`: accepted, exit 97 (the read-only view observed the write). `oak build --lean` on `p35` gives the Lean term the report quotes. | The Lean term was not executed, by the reviewer or by me. The "0 against 97" disagreement comes from reading it. |
| borrowing-ownership | F6 | `Buffer` consumption is checked in one pass | high | REPRODUCES | `p51`: `SUMMARY: AddressSanitizer: heap-use-after-free` (WRITE of size 1) at `-O1` and at `-O0` (`in oak_span_store_u8`). `p15`: `double-free ... in oak_main` at `-O0`; no report at `-O1`. `p16`: rejected, `OAK-B0111`. | `92-ffi.md` line 713 promises `OAK-B0111` for a second `disown`. |
| borrowing-ownership | F7 | Unmarked resource parameters launder custody | critical | REPRODUCES | `r15`, `r32`, `r29`: `vet` clean; each exits 2 (closed twice, or published twice). | The spec defers the rule: "Unmarked parameters keep their ordinary meaning until a migration rule is chosen" (`50-borrowing.md` lines 682 and 749). This is an undecided default, not a contradiction of the spec. The `borrowed` guarantee is broken as shown by `r32`. |
| borrowing-ownership | F8 | A `borrowed` parameter can be retained in a global | high | REPRODUCES | `r33`: accepted, exit 4. Control `r30`: `OAK-B0112`. | The spec's no-retention rule lists returns and record or array literals; it does not mention assignment to a global. |
| borrowing-ownership | F9 | Terminal states have no source spelling; leaks are undetectable | high | REPRODUCES | No `terminal` spelling in `parser/*.go` or `compiler/protocols.go` at tip (the one grep hit is a comment in `parser/location.go` about terminal hyperlinks). `112-protocols.md` line 911 still says "source spelling pending". `r26` (opened, never closed) is accepted and exits 0. | |
| borrowing-ownership | F10 | Aliasing holes through conditionals, nested region calls, nested stores and global records | high at the snapshot; reported fixed | FIXED by `2c9142b8` (#831), confirmed | `p03b`: `OAK-B0105`. `p45`: `OAK-B0102`. `p06`: `OAK-B0105`. `p12`, `p12b`, `p42b`: `OAK-B0103`. | |
| effects-discipline-memory | F1 | A stale bounds fact over a global index lets safe code read and write out of bounds on the C backend | critical | REPRODUCES | `c01`: exit 1 on the C lane, also with `--profile strict`; 133 with `--native`. `c02`, `c05`, `c03`: exit 1. `g07`: exit 0 on C, 133 native. `c04` (bare block): 133. Emitted C: `oak_smash(); ( t ).base[ IDX ] = ...`. | `50-borrowing.md` lines 1349–1350 state the kill rule the report quotes. |
| effects-discipline-memory | F2 | A call through a function value bound without a type annotation is treated as effect-free | high | REPRODUCES | `p04`, `p09`, `p13`, `p57`, `p84`, `mod1/app_b`: each builds, prints `!`, exits 0. Baseline `p01`: `OAK-E0101`. | `60-effects-allocation.md` §2 requires `OAK-E0103` for a call through a function value. |
| effects-discipline-memory | F3 | `forbids` and `effects` clauses are dropped from generic functions and from methods | high | REPRODUCES | `p21` builds and prints `!`. `p20b` builds; its non-generic twin `p20c` gets `OAK-E0101`. `p92` builds and prints `!`. `p93` builds with no `OAK-E0102`. `p16b`: `OAK-E0103 ... a call through a value at (`. | |
| effects-discipline-memory | F4 | A value with an effect row can be replaced after its row was checked | high | REPRODUCES | `p41`, `p42`, `p55`: each builds and prints `!`. | Specified as unchecked in §2a; same rule as type-system F10. |
| effects-discipline-memory | F5 | Misspelled or unknown effect names are accepted | high | REPRODUCES | `p46` (`Os.Sycall`) and `p46b` (`os.syscall`): build, print `!`. | The spec defines an effect as any `Namespace.Name` and has no registry, so it does not require a diagnostic. This is a design gap. |
| effects-discipline-memory | F6 | Effect names have no implication order; the library labels one system call three ways | high | REPRODUCES | `p59`: builds, writes `!`, exit 0. `p60`, `p61`: build, exit 0. | Spec silent on implication. The usage counts were not re-counted. |
| effects-discipline-memory | F7 | The compiler's own machine effects are invisible to `forbids` | medium | REPRODUCES | `u01`, which declares `forbids { ..., Memory.MMIOWrite }` and calls `arm64.mmio_write_rw_u64`, builds under `--profile strict`. | |
| effects-discipline-memory | F8 | Machine-assumption intrinsics need no `unsafe` block and record no assumption | high | REPRODUCES | `u01`: the `--profile strict` build succeeds; the run exits 139. `oak vet --profile strict`: clean, rc 0. | `96-aarch64-mmio.md` line 58 defers the `unsafe` requirement to "a later language revision". |
| effects-discipline-memory | F9 | An `effects` clause on a function with an Oak body is not checked against the body | medium | REPRODUCES | `p90`: `vet` clean; builds; prints `!`. | |
| effects-discipline-memory | F10 | The strict profile certifies loops that never terminate | high | REPRODUCES | `l03`, `l02`, `l12`, `l13`, `l06`, `l05b`, `l04b`: the `--profile strict` build succeeds and each binary is killed at 4 s. | `85-discipline.md` §3 itself admits `while i < bound` "(or `<=`)" with any positive constant step and claims at most `bound - i` iterations. The recognizer follows the spec, so the fix needs a spec change as well. |
| effects-discipline-memory | F11 | Loops in some expression positions are never examined | high | REPRODUCES | `l10`: the `--profile strict` build succeeds; killed at 4 s. `l15`, `l16`: `vet --profile strict` clean; the build fails in C (`expected ')'`). Control `l00`: `OAK-D0103`. | |
| effects-discipline-memory | F12 | Stack recursion through a function value, a method, a variant payload or a literal is not seen | high | REPRODUCES | `r03` (`--profile strict`): exit 139. `r02`, `r04`, `r05` (`--profile strict --opt 0`): exit 139. Control `r01`: `OAK-D0101`. | |
| effects-discipline-memory | F13 | The self-tail-recursive idiom is not lowered to a loop and overflows the stack at `--opt 0` | high | REPRODUCES | `r06`: exit 139 at `--opt 0`, exit 0 by default. `vet`: `warning[OAK-D0102]`. Emitted C keeps `return oak_count(...)`. `r06b`, `r06c` and `--native --opt 0` exit 0. | `85-discipline.md` §2: tail calls are lowered "rather than trusting a downstream C compiler". |
| syntax-frontend | F1 | Statements need no terminator, so a deleted operator or `=` yields a different program | high | REPRODUCES | `j06` (`c: i32 = a b`): `vet` rc 0, default and strict; builds; exit 1. `x: i32 = 1 y: i32 = 2` and `x = 1 x = 2` on one line are accepted (exit 3, exit 2). | The spec states no termination rule, as the report says. The token-deletion study was not re-run. |
| syntax-frontend | F2 | Syntax errors reach the user with no position and no code | high | REPRODUCES | `typo1`: `parse failed: expected next token to be ')', received :; unknown REPL command: u32 (...); expected an expression, found '='`, from `vet` and `build`. Package mode: `error[OAK-P0000]: <absolute path>/main.oak: ...`, no line. LSP: three diagnostics at `1:1-1:1`, code `OAK-P0000`. | `15-diagnostics.md` specifies `OAK-P1001` to `OAK-P1006`. |
| syntax-frontend | F3 | Parser panic on a malformed array length kills `oak vet`, `oak fmt` and the language server | high | FIXED by `c7443fc3` | `x: [0b]u8`: `parse failed: could not parse "0b" as integer; ...`, rc 1. `x: [99999999999999999999]u8`: `integer literal out of range`, rc 1. `oak fmt`: `left alone: does not parse`, rc 1. `oak lsp` on `buf: [0x` exits 0. | See the table above for the residue (`while ) {`). |
| syntax-frontend | F4 | Malformed constructs are dropped with no diagnostic and the file passes `oak vet` | medium | REPRODUCES | `s01`, `s02`, `s03`, `j12`: `vet` rc 0. `s02` builds and exits 0: the `return` is gone. | |
| syntax-frontend | F5 | REPL directives are part of the file grammar | high for the freeze | REPRODUCES | `j11`, `s05`: `vet` rc 0. | |
| syntax-frontend | F6 | Top-level expression statements are accepted in files and not executed | high for the freeze | REPRODUCES | `j08`: `vet` rc 0; `oak run` prints nothing, rc 0. | |
| types-as-proofs | F1 | The bounds prover's own arithmetic wraps: `n <= 9223372036854775807` removes the bounds check | critical | REPRODUCES | `ovf_write`: `vet` clean; exit 99; emitted `...table.v[ n ] = v;`. `h2_guard`, `h_overflow`: read `secret[2]` and print the "OOB read" line. `nat_overflow`: exit 33 on C; `--link oak` prints `not verified (a call to read whose body contains the index 6 past [4]) — trusted` and the binary exits 33; `--verified` refuses, rc 1. | |
| types-as-proofs | F2 | A theorem about a measured constant is decided at one value, taken from the prover's environment | critical for the verification goal | REPRODUCES | `oak prove`: `decided` for `is_four`, `below_five`, `wide`. The binary exits 9 under `OAK_MEASURED_GROUPS=8`. With that variable set, `oak prove` prints `refuted` for all three. The `--link oak` binary of `measured.oak` returns 40 with the variable unset, at 8 and at 9; the C-lane binary returns 40, 80 and aborts (134). | The quoted sentence ("an opaque value of its type with the range as a hypothesis") describes the Lean extraction; the native prover's treatment is not specified separately. The same section says the constant "is not a compile-time constant". |
| types-as-proofs | F3 | `static_assert` is checked only by the C compiler | high | REPRODUCES | `sa2`: `vet` rc 0. `--verified` and `--link oak` build ("linked by the Oak assembler") and the binary exits 0. C lane: `'oak_static_assert_0' declared as an array with a negative size`. `oak prove sa.oak`: rc 2, `size_of is compile-time layout introspection; unavailable in the interpreter`. | `40-records.md` line 355: "a false claim fails the build". STABILITY marks `static_assert` frozen. |
| types-as-proofs | F4 | Laws are consumed unproven; `oak prove` never states a law on a function over a scalar type | high | REPRODUCES | `laws.oak` exits 9. `oak prove lawsdir`: `oak prove: no theorems`, rc 0. `vet --profile strict` lists each law as `declared, not checked`, rc 0. The hand-stated `scalar_assoc` is `refuted ... a=0, b=1, c=1`. The false `law_bsub_associative` is `open`. | `10-syntax.md` lines 1077–1081 say `oak prove` states each law "for operators and plain functions alike". |
| types-as-proofs | F7 | A theorem's meaning changes with the shape of its parameter list | high (freeze) | REPRODUCES | `decided len_only: invariant: base all 1 cases, step at the bit level (13802 BDD nodes, parameters in blocks)`. | Both readings are specified (`125-verification.md` §2 and §2a). This is the specified behavior and a design risk, which is how the report presents it. |

## High findings in these reports that were not on my list

Rated high by their reports, so `VERIFY.md` covers them, but the coordinator's list omits them.
Re-run the same way; not counted in the totals.

| Report | ID | Title | Claimed severity | Verdict at tip | Observed |
| --- | --- | --- | --- | --- | --- |
| adt-patterns-records | F9 | Built-in `==` disagrees with its specification in two places | high | REPRODUCES | `d5b`: `function definition is not allowed here` from the C compiler. `d6`: `vet` clean, then `invalid operands to binary expression ('oak_Opt_i32' and 'oak_Opt_i32')`. |
| borrowing-ownership | F15 | No read-only view of a span | high (API shape) | REPRODUCES | `e02`, `e21`, `e21b`: `OAK-T1101 ... expected []u8, got [*]u8`. |
| types-as-proofs | F5 | The theorem decider refuses the constructs a verified Oak program is built from | high | REPRODUCES | All ten rows of the report's table come back `open` with the same message (`ring_ref`, `ring`, `satadd`, `builtins`, `trapfree`, `ring3`, `pre`, `laws_manual`, `derive`, `bsearch_thm`). |
| types-as-proofs | F6 | No specification fact crosses a package boundary or reaches the API snapshot | high (freeze) | REPRODUCES | `oak mod api` gives byte-identical snapshots for the two library versions. `oak mod diff`: `required change: patch; required version: 1.0.1`. |

## Where the report's "expected" result is not what the spec says

None of these changes a verdict. They matter for how the work item is written.

- **type-system F1.** §3a types an index *literal* as `u32`. It is not a rule that only unsigned
  values may index. The spec needs that rule added, not only the checker.
- **type-system F5, adt-patterns-records F4.** The STATUS row "Order-independent package scope" is
  about top-level value bindings. No spec text promises that type declarations are
  order-independent.
- **type-system F7, adt-patterns-records F7.** The spec does not define by-value recursive types.
- **type-system F10, effects F4.** The unchecked assignment flow is written into
  `60-effects-allocation.md` §2a.
- **effects F5, F6.** The effect vocabulary is open by specification, and no implication order is
  specified.
- **effects F10.** `85-discipline.md` §3 admits `<=` and any positive constant step, and claims
  the bound holds. The specified rule is the unsound part.
- **borrowing F7, F8.** The spec defers the meaning of an unmarked resource parameter, and its
  no-retention rule does not list globals.
- **types-as-proofs F2.** The "opaque value" sentence is about the Lean extraction.
- **types-as-proofs F7.** Both readings of a theorem are specified.

## Noticed while re-running

One line each; none was investigated further.

1. **type-system F6:** at tip the checker's memory grows by about 230 MB per second (1 GB in
   4.5 s), much faster than the report's figure (8.7 GB in 186 s) suggests.
2. **borrowing F2, F3 and F6 (`p15`):** the `-O1` sanitizer recipe reports nothing for these three
   programs; only `-O0` does. A sanitizer lane built at the driver's own `-O1` would pass them.
3. **syntax-frontend F2:** when the opened file sat in a directory with about twenty other
   single-file probes, several of them unparseable, `oak lsp` at tip published zero diagnostics
   for the file with the syntax error. Alone in a directory, the same file gets three. Seen in
   two runs of one directory state.
4. **adt-patterns-records F4:** the `i91` output at tip includes
   `variant Some payload: expected TwoCmd, got %!s(<nil>)`, a Go formatting artifact in a
   diagnostic.
5. **PR #826 (`df791979`):** it converted none of the "checker accepts, C compiler rejects"
   failures in these reports into Oak diagnostics. All still print `program.c:<line>` errors with
   a temporary path. Only the text of the unplaceable-record failure changed.

## Parts of findings that were not re-run

- syntax-frontend F1: the token-deletion study (it needs the reviewer's Go driver built against
  the tip sources). F5: the `:typeof(...)` case inside a function. F6: the 1 MB file of `""`.
- Corpus counts quoted in type-system F4, effects F6 and syntax-frontend F1.
- adt-patterns-records F1 and F3: the interpreter's behavior.
- borrowing F5: execution of the extracted Lean term.
- types-as-proofs F4: the `--cases 20000000` refutation of the false record law.
- type-system F6: anything past the 1 GB watchdog cap.

## Re-running

```sh
. review/env.sh verify-language
. $WORK/lib.sh        # br, vet, probe, one, asan, asan0, emitc, pv; all use $OAK_TIP with timeouts
cd $WORK/bo && asan bo_p37 p37.oak && asan0 bo_p37      # emit C, then -O1 and -O0 sanitizer runs
cd $WORK/ts && perl $WORK/memwatch.pl 1024 30 $OAK_TIP vet probes/q/q03_poly_recursion.oak
```

Probe copies: `$WORK/ts` (type-system), `$WORK/adt`, `$WORK/bo`, `$WORK/eff`, `$WORK/sf`
(syntax-frontend; written from the report), `$WORK/tp` (types-as-proofs). Build outputs and
emitted C are in `$WORK/out`.
