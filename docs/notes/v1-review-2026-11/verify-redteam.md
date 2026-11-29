# verify-redteam: red-team findings re-run at the tip of `specification`

Verifier `verify-redteam`. Verdicts are about `$OAK_TIP`, built from `specification` @ `da15f551`
(15 commits after `40d236d3`, the head the reviewers re-checked against).

**Result.** 23 critical and high findings were re-run: 13 from `redteam-memory-safety.md` (MS-1 to
MS-13) and 10 from `redteam-arith-types.md` (findings 1 to 10). **All 23 reproduce at tip.** Nothing
is FIXED, CHANGED, OVERSTATED or NOT RUN.

- **Memory safety.** The C that tip emits is byte-identical to the reviewer's emitted C for all 33
  probes that have one (30 from head, 3 from the snapshot), so the defects are the same code, not
  look-alikes. The natively lowered bodies kept their guards in all 19 probes the report lists.
- **Duplicates.** Five of the 13 MS findings are the same defect as a finding in another report;
  eight are only in this report. Merged with the eight findings named in my assignment, the review
  holds **12 distinct memory-safety defects** (15 distinct defects when the miscompiles and MS-12
  are included). The counting rule and the mapping are in "Duplicates" below.
- **Arithmetic.** `redteam-arith-types.md` appeared at 01:41 and was rewritten at 01:53 while I
  worked; finding 1 gained a new part (a). My verdicts are about the 01:53 version, which still
  holds four unfilled placeholders (`LANE_TABLE_PLACEHOLDER`, `IMPL_PLACEHOLDER`, `FX_PLACEHOLDER`,
  `WASM_TOTAL_PLACEHOLDER`). Anything its reviewer adds later is not covered here.

## How the runs were done

- Compiler: `$OAK_TIP` (`da15f551`) for every verdict. Host darwin/arm64, Apple clang 21.0.0,
  deno 2.9.6. Every job ran alone, with a 120 s cap on builds, 170 s on `oak prove` and `oak test`,
  60 s on a run. No job came near the caps.
- Programs: the reviewers' own files, copied unchanged into
  `probes/verify-redteam/p/`
  (memory safety: 47 programs, controls included, and `m01`–`m06` for one side check) and
  `probes/verify-redteam/ar/`
  (arithmetic: 30 programs). I wrote no new programs. Logs are in
  `probes/verify-redteam/out/`.
- Memory-safety lanes, per probe: the default C build; the emitted C under two sanitizer builds;
  `--native`. The report's sanitizer recipe is
  `clang -std=c99 -ffp-contract=off -Wno-parentheses-equality -g -O0 -fsanitize=address,undefined -fstrict-flex-arrays=3 -fno-sanitize-recover=all -fno-omit-frame-pointer ... -lm`.
  The coordinator's recipe is `clang -std=c99 -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w`.
  Both ran with `ASAN_OPTIONS=detect_stack_use_after_return=1`. The table quotes the report's
  recipe; the two disagree on three probes (see "Noticed").
- Also run where the report names them: `--verified` (`v01`, `k05`), `--opt 0` and `--opt 2`
  (`f02`), `oak prove` and `oak prove --witness` (`pv/t1`, `pv/t2`, `pv/t3`).
- Arithmetic lanes, as in the reviewer's `repro/run.py`: `oak prove --solver go`, `oak prove`
  (default solver), C `--opt 0`, C `--opt 3`, `--native`, `--verified`, `core/wasm32` under deno;
  plus `--solver sat`, `--witness`, `--link oak`, `oak vet`, `oak test` and the UBSan build where
  a finding names them. I did not re-run the differential harness (about 530,000 vectors); counts
  the report quotes from it are the reviewer's.
- Spec: each claim was checked against the tip text of the section it cites
  (`git show da15f551:docs/spec/...`). None of the cited sections changed between the snapshot
  and tip; `10-syntax.md`, `40-records.md`, `50-borrowing.md` and `125-verification.md` changed
  only elsewhere.
- Not re-run: medium and low findings (MS-14 to MS-16; arithmetic 11 to 15), and the report's
  "what is solid" classes apart from the controls listed below.

## Table

Exit 133 is the defined trap. "Sanitizer" is the report's recipe; file and line refer to the
emitted C. "Spec" says whether the expected result in the report is what the specification
requires.

| Report | ID | Title | Claimed severity | Verdict at tip | Observed | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| redteam-memory-safety | MS-1 | The C emitter writes an operand twice in three bounds-checked forms; the check sees one value and the access another | critical | REPRODUCES | `f01`: C build exits 3 (specified 78); UBSan `557:5 index 6 out of bounds for type 'u8[4]'`; native 78. `f02`: UBSan `535:5 index 6`; C build 133; native 133. `f03`: ASan `stack-buffer-overflow 557 in oak_sum`; C 208; native 162. `f08`, `f09`: ASan `stack-buffer-overflow 572` / `578 in oak_peek`; C 200; native 0. | Spec: `10-syntax.md` §3d and `90-backend.md` §15 require one left-to-right evaluation; `50-borrowing.md` §7 forbids undefined behavior. Emitted: `oak_store( a.v, 4, (u64)( oak_next(  ) ), 77 )`. (a) is c-backend critical 1; (b) is c-backend critical 2; (c) is only here. Native is unsafe where the body is left to C (`f03` `main`, `f08`/`f09` `peek`). See "Noticed" 1 and 2 for `f02`. |
| redteam-memory-safety | MS-2 | A literal match on an effectful scrutinee evaluates it once per arm | critical (miscompile) | REPRODUCES | `y01` exits 30 (specified 20); `y02`, `y03` exit 32 (specified 21). No sanitizer report (not a memory error). `oak prove pv/t3.oak`: `decided pick_is_20: all 1 cases`; the binary exits 30. `--native`: build refused, `OAK-0000 ... disagrees with its Oak body`. | Spec: `30-adts-patterns.md` §5, "evaluate the scrutinee exactly once". Same defect as c-backend critical 6. `b1bf37ab` (#834) moved the hoist into `prepareADTMatch`, still for sum types only. |
| redteam-memory-safety | MS-3 | Bounds proofs are keyed by source position; `defer` clones one statement to several exits, so a proof for the guarded copy elides the check of the unguarded copy | critical | REPRODUCES | `d01` (a write): C 1; ASan `stack-buffer-overflow 517 in oak_poke`; native 133. `d02`: C 1; ASan `536 in oak_peek`; native 133. `r17`: C 1; UBSan `526:12 index 999 out of bounds for type 'u8[4]'`; native 0 (no trap). | Spec: `10-syntax.md` §4b rule 2 (the deferred statement runs at the end of every iteration), so the unguarded copy must trap. Distinct: no other report has it. |
| redteam-memory-safety | MS-4 | A fact about a global cursor survives a call that writes the cursor, in every block expression, inside the condition itself, and through any function named `cap` | critical | REPRODUCES | `h03`, `h04`, `h05`, `h07`, `h08`: C 0; UBSan `index 6 out of bounds for type 'u8[4]'`; native 133. `h09` (a write): C 1; UBSan `553:7 index 6`; native 133. `r16`: C 0; UBSan `529:12 index 999`; native 0 (no trap). Control `h06`: 133 on every lane. | Spec: `50-borrowing.md`, global-cursor rule: the fact "dies ... at any call to a program function"; `cap` is not in its list of non-program calls. Same defect as effects-discipline-memory F1 (the kill is missing in block expressions and inside one expression). The `cap` gap (`h07`) and the refinement route (`r16`) are only here. |
| redteam-memory-safety | MS-5 | An upper bound on a signed index proves the access; a negative index is read and written unchecked | critical | REPRODUCES | `g01`: C 1; UBSan `512:22 index -3 out of bounds for type 'u8[4]'`; native 133. `g02` (a write): C 1; UBSan `512:7 index -3`; native 133. `v01`: C 1; UBSan `524:14 index -3`; native 133; `--verified` builds it and it traps. `g04`: C 1; UBSan `514:12 index -3`; native 1 (no trap). Control `g03`: 133. | Spec: the literal-bound rule and `20-types.md` §12 do not require an unsigned index or base, so the rule as written licenses the elision; `50-borrowing.md` §7 is the guarantee it breaks. Same defect as type-system F1. The refinement over a signed base (`g04`, which also escapes `--native`) is only here. |
| redteam-memory-safety | MS-6 | A lower bound is kept through a loop whose trailing `i = i + c` wraps | critical | REPRODUCES | `k05` (a write): C 7; UBSan `510:7 index 255 out of bounds for type 'u8[48]'`; native 133; `--verified` refused ("every path traps"). `k01`: C 0; UBSan index 255. `k03`: C 203; UBSan `index 240 ... 'u8[234]'`. `k04`: C 190; UBSan index 4294967295. Native 133 for all four. Control `k02`: 133. | Spec: the rule's own sentence ("because the increment cannot wrap") is false without `U + c <= 2^w`, the hypothesis of `increment_without_wrap` (`spec/lean/Oak/Extents.lean:207`). Distinct. It is not types-as-proofs F1, which is the checker's own `int64` overflow of `K + 1`. See "Noticed" 3. |
| redteam-memory-safety | MS-7 | The loop-entry kill does not see an assignment nested in an array literal, record literal, index, slice bound or variant payload | critical | REPRODUCES | `m07`: C 1; UBSan `586:39 index 6 out of bounds for type 'u8[4]'`; native 133. | Spec: facts are "refused, not weakened" in a scope that reassigns a participating binding. Distinct. `m01`–`m06` still fail in the C compiler at tip (see "Noticed" 5). |
| redteam-memory-safety | MS-8 | Facts remembered for a `Bool` binding outlive the branch that assigned it, and are never cleared between functions | critical | REPRODUCES | `n02`: C 1; ASan `stack-buffer-overflow 529 in oak_main`; native 133. `n04`: C 0; ASan `stack-buffer-overflow 547 in oak_evil`; native 133. Control `n03`: 133. | Distinct. I read the mechanism at tip: `boolFacts` is one map keyed by the binding's name (`typechecker/extents.go:837-850`, `1120-1133`), with no scope and no reset per function. The spec gives no scope rule for these facts. |
| redteam-memory-safety | MS-9 | "Minimum through a conditional" accepts an effectful operand | critical | REPRODUCES | `n01`: C 248; ASan `stack-buffer-overflow 553 in oak_peek`; native 133. | Emitted, abridged: `u32 limit = ( oak_next(  ) < len ) ? oak_next(  ) : len`, then `( v ).base[ i ]` under `i < limit`. The spec's rule speaks of "operands" and does not require them to be pure. Distinct. |
| redteam-memory-safety | MS-10 | `span_as` writes base values into refinement-typed fields | critical | REPRODUCES | `r08`: C 1; UBSan `579:12 index 999 out of bounds for type 'u8[4]'`; native 1 (no trap). | Spec: `50-borrowing.md` §8d admits a record "whose every field is `U`", and `20-types.md` §12 says "Nothing else produces a refined value", so the program should be rejected. Distinct from type-system F2 (literals and arithmetic keep the refined type): same invariant, another route, other code. |
| redteam-memory-safety | MS-11 | A value-less binding of a sum type holds a refined payload outside its refinement | critical | REPRODUCES | `r15`: C 1; UBSan `554:12 index 4294967295 out of bounds for type 'u8[4]'`; native 0 (no trap). Emitted `oak_V v = {0}`. | Spec: `20-types.md` §12, a value-less binding "is admitted only when zero satisfies every refinement its type holds" (`OAK-T0602`). Distinct from type-system F2. type-system's "what is solid" list says zero-initialization is covered; for sums it is not. |
| redteam-memory-safety | MS-12 | `view_as` over a record with trailing padding reads padding, and `oak prove` decides a theorem the binary falsifies | high | REPRODUCES | `c02` exits 49 on the C build, both sanitizer builds and native (sum 1, length 3); no sanitizer report. `oak prove pv/t2.oak`: `decided view_as_reads_fields: all 1 cases`. `oak prove --witness`: `refuted view_as_reads_fields: the compiled program disagrees with the interpreter`. Compiled `t2` exits 197, so `rowsum()` is 1, not 7. | Spec: §8d states "no padding" as the premise, but its rule does not exclude `struct(align: N)`, so the spec is silent on the case. Not out of bounds, as the report says. Distinct (c-backend low 24 is the `u32` width of `len * K`). |
| redteam-memory-safety | MS-13 | Generic instantiations are cached by a flat mangled name: `both[A_B, C]` runs `both[A, B_C]`; refinement arguments are erased; `Opt[Slot]` panics the compiler | critical (miscompile, narrow) | REPRODUCES | `x08` exits 141 on every lane (specified 149). `x02`: `OAK-T1101 ... argument 1: expected A, got A_B`. `r18`: `expected Pos, got u32`. `r21`, `r22`: `expected Slot, got u16`. `r23`, `r20`: compiler panic, nil dereference in `codegen.(*CodeGenerator).emitMatchReturn`, `codegen/codegen.go:1378`, exit 2. | Spec: `20-types.md` §11.2. Same defect as compiler-pipeline F1 (type-system F13, medium, is the user-namespace side of the same scheme). The erased refinement arguments and the panic are only here. No memory error through this route, as the report says. The panic line moved from 1375 to 1378 because #826 added three lines above it. |
| redteam-arith-types | 1 | Mixed-width integer operations use the wrong width or extension in the shared term lowering: `--native` and `--verified` miscompile them and `oak prove` decides false theorems | critical | REPRODUCES | (a) `r27`: C exits 0; `--native` 3; `--verified` 3, every unit "proven equal to its Oak body" and `main` proven to be 3; `oak prove` (both solvers) `decided nonneg`, false at `b = -1`. `r26`: C 0; native 3; verified 3. `r25`: `decided never_less` and `decided same` (both false), `refuted always_less` (true). `r24`: native build fails closed. (b) `r01`: `decided never_zero` under the default solver, `--solver go` and `--solver sat` (LRAT certificate of 501 steps); C 0; native and verified builds fail (`asm yields 0, Oak yields 1`); wasm refuses. `h3/laws.oak`: 7 false theorems decided, 4 true ones refuted. | Spec: `20-types.md` §11.1 (value-preserving widening within one signedness; operators wrap in their own width at the expression). Only in this report. native-arm64 F2 states the structural cause (the validator's model of the Oak body is not the language semantics). |
| redteam-arith-types | 2 | Prefix `^` is not truncated to its operand width on the C lane (`u8`, `u16`) or in the interpreter (`u8`, `u16`, `u32`) | critical | REPRODUCES | `r02`: C `--opt 0` and `--opt 3` exit 1; native, verified, wasm exit 0; `--solver go`: `refuted not_small: counterexample x = 0` (a true theorem); default solver: `open ... the Go interpreter disagrees with the Oak enumeration`. `oak test`: `TestComplementWidens` fails. `w1`: `--solver go --witness` gives `decided big: all 256 cases; witnessed in the compiled program` (a false theorem). | Emitted `((u64)( ~( x ) ))`. The C side is c-backend critical 5, which also notes the interpreter. |
| redteam-arith-types | 3 | Arithmetic over literal-only operands is emitted as plain C `int` arithmetic | critical | REPRODUCES | `r03`: `decided below: all 256 cases` (both solvers); C exits 3 at both levels; native 0; wasm 0; `--solver go --witness`: `refuted below: the compiled program disagrees with the interpreter (all 256 cases)`. `oak test`: `TestLiteralArithmeticWraps` fails. Emitted `( n < ( 255 + 1 ) )`, `( ( 255 + 1 ) / 2 )`. | Spec: `25-type-inference.md` §3a ("the same wraparound rule"). Same defect as the literal half of c-backend critical 4. type-system F16 (medium) asks whether such an expression should be an error instead. |
| redteam-arith-types | 4 | Top-level initializers are evaluated three different ways, and none matches the specification | critical | REPRODUCES | `r04`: `decided globals_ok` (both solvers); C exits 5; native, verified, wasm exit 6. `r14`: exit 1 on C, native, verified, wasm. `oak test`: `TestGlobalNarrowAdd` and `TestGlobalBits` fail. Emitted `static const u64 wrapped = ((u64)( ( ((u8)( 255 )) + ((u8)( 1 )) ) ));`, `static const u64 bits = ((u64)(-1));`. | Same defect as the initializer half of c-backend critical 4. The 32-bit fold used by native and wasm (`lmin` reads 0) is only here. |
| redteam-arith-types | 5 | Integer constructors accept floating-point operands and lower to an undefined C cast | critical | REPRODUCES | `r05`: C `--opt 0` exits 44; `--opt 3` exits 1; native 44; verified and wasm refuse. UBSan: `643:13 runtime error: 300.7 is outside the range of representable values of type 'unsigned char'` at `return ((u8)( x ));`, under both recipes. | Spec: `20-types.md` §11.3.4 lists `trunc`, `saturating`, `checked` as the only float-to-integer moves; §11.3.2 rejects a float literal in an integer context. Only in this report. |
| redteam-arith-types | 6 | Oak's source inliner changes program meaning: by-value arguments and argument order | critical | REPRODUCES | `r17`: exit 3 on C `--opt 0`, `--opt 3` and native; `r17b` (`pub`): 0. `r16`: 1; `r16b`: 0. `r19`: 12; `r19b`: 0. `r09`: 1. Control `r18`: 0. | Spec: `10-syntax.md` §3d (call arguments left to right); `90-backend.md` §9 ("The pass refuses rather than reorders"; a name substitutes only "when the caller declares it"). Only in this report. |
| redteam-arith-types | 7 | The provers miss traps: narrow shifts in the interpreter, constant-expression shift counts and float `trunc` in the bit-level decider | critical | REPRODUCES | `r06`: `decided shl_ok: all 65536 cases` (both solvers, and with `--witness`); the program traps on C, native, verified and wasm. `r20`: `decided unchanged: at the bit level (33 BDD nodes)`; traps on C, native, wasm. `r23`: `decided total: at the bit level (97 BDD nodes)`; traps on C and native. | Spec: `125-verification.md` §3, "a theorem whose body traps is `refuted` at the trapping input rather than read as true". The first case is compiler-pipeline F2 (a), prove-engine F2 and cli-dx 1. The other two are only here. `d84058c3` (float comparisons in the solver) did not change `r23`. |
| redteam-arith-types | 8 | A radix integer literal after a floating-point literal does not parse | high | REPRODUCES | `r07`: `parse failed: floating-point literal out of range: "16rFF"` from `oak prove`, the C build, `--native` and wasm. | Only in this report. `c7443fc3` changed the parser's array-length path, not the scanner flag. |
| redteam-arith-types | 9 | `static_assert` has C semantics, and the Oak-linked lanes do not check it | high | REPRODUCES | `r08`: C and `--native` fail with `'oak_static_assert_0' declared as an array with a negative size`; `--verified` builds and exits 0; `--link oak` builds and exits 0; `oak vet`: `no recorded assumptions`; wasm refuses. `sa_wrap` (true in Oak) fails the C build; `sa_wrap2` (false in Oak) builds and exits 7. | Spec: `40-records.md` §6b, "a false claim fails the build". Same defect as types-as-proofs F3. |
| redteam-arith-types | 10 | `--native` gives a wrong trap at the lower bound of `i32_trunc_f32` | high | REPRODUCES | `r22`: C exits 0 at both levels; `--native` 133; `--verified` refuses. | Spec: §11.3.4, `trunc` traps only outside the target range or on NaN; -2^31 is in range. Only in this report. The native log says `value/effect comparison proven (evidence, not proof: the machine trap-domain obligation is not proven ...)` and the build succeeds. |

## Findings that did not simply reproduce

None. Three observations differ from the reports' stated output without changing a verdict:

- `f03` exits 208 on the C build and 162 natively (the report has 135 and 186). The value is a
  sum of bytes read past the array, so it varies with the stack; the emitted C is identical.
- The `r23`/`r20` compiler panic is at `codegen/codegen.go:1378` (the report has 1375).
- `f02` exits 133 on the default C build. The report gives no status for it; see "Noticed" 1.

## Duplicates (memory-safety report)

Counting rule: one defect per root cause. A finding with several code sites counts once.

| MS finding | Same defect as | What only this report has |
| --- | --- | --- |
| MS-1 | c-backend critical 1 (`oak_store`) and critical 2 (owned-array slice bounds) | the third site, a record element through a view that is not a name (`f08`, `f09`) |
| MS-2 | c-backend critical 6 | nothing |
| MS-3 | none | all of it |
| MS-4 | effects-discipline-memory F1 | the `cap` name in `isProgramCall` (`h07`); the refinement route (`r16`) |
| MS-5 | type-system F1 | a refinement over a signed base as index evidence (`g04`) |
| MS-6 | none (not types-as-proofs F1) | all of it |
| MS-7 | none | all of it |
| MS-8 | none | all of it |
| MS-9 | none | all of it |
| MS-10 | none (same invariant as type-system F2, another route) | all of it |
| MS-11 | none (same invariant as type-system F2, another route) | all of it |
| MS-12 | none | all of it |
| MS-13 | compiler-pipeline F1 | erased refinement arguments (`r18`, `r21`, `r22`); the compiler panic (`r20`, `r23`) |

type-system F2 (a refined type entered by a literal or by arithmetic) and types-as-proofs F1 (the
bounds prover's own `int64` arithmetic wraps) match no MS finding.

**Counts.**

- The 13 MS findings are 13 distinct defects. Five are also reported elsewhere (MS-1, MS-2, MS-4,
  MS-5, MS-13); eight are only here (MS-3, MS-6 to MS-12).
- Ten of the 13 let safe code read or write out of bounds (MS-1, MS-3 to MS-11). MS-2 and MS-13
  are miscompiles with no memory error shown. MS-12 reads padding inside the owner.
- Merged with the eight named findings (type-system F1, F2; effects-discipline-memory F1;
  c-backend critical 1, 2, 6; compiler-pipeline F1; types-as-proofs F1): the two lists hold 16
  memory-safety entries, which are **12 distinct memory-safety defects** (the ten above plus
  type-system F2 and types-as-proofs F1). Counting every entry, 21 entries are 15 distinct defects.
- If the roadmap counts MS-1's three emission sites separately, add two to each figure.

## Commits after the reviewers' re-check

| Commit | Effect on these findings |
| --- | --- |
| `b1bf37ab` (#834, match payload ownership) | None. It refactors the scrutinee hoist for sum-type matches (`prepareADTMatch`); literal matches are still not hoisted (MS-2), `r15` is unchanged (MS-11), and the `Opt[Slot]` panic remains (MS-13). |
| `c7443fc3` (invalid array lengths; checked front end) | None. It guards a nil array length in the parser. It does not touch the scanner flag behind arithmetic finding 8. |
| `df791979` (#826, C-stage failures as Oak diagnostics) | None. `m01`–`m06` still reach clang and fail there with raw C errors. Its three added lines are why the MS-13 panic is reported at line 1378. |
| `d84058c3`, `da15f551` (solver changes) | None. Arithmetic findings 1 and 7 give the same verdicts and node counts as at head. |

Of the files the memory-safety report cites, only `codegen/codegen.go` and
`typechecker/typechecker.go` changed between head and tip. `typechecker/extents.go`,
`typechecker/refinements.go`, `codegen/sequence.go`, `codegen/slices.go`, `typechecker/mono.go`,
`typechecker/genericfn.go` and `parser/defer.go` are unchanged.

## Noticed

Each item is stated once and was not investigated further.

1. **MS-1, `f02`: the default build's trap is the C optimizer, not Oak's guard.** At `--opt 0` the
   binary exits 1 with the out-of-range store executed. At the default level and at `--opt 2`
   clang turns the undefined store into `brk`, so the status is 133. A regression test that only
   checks for "no trap" or "trap" on the default build would misjudge this probe.
2. **MS-1: the lanes disagree on the order of an indexed store.** `--native` traps on
   `a[IDX] = modify()` (`f02`; `h09` behaves the same way), so it reads the index after the
   right-hand side, where the report gives `a[0] = 77` as the specified result of `f02`. §3d does
   not name the target and the value of an assignment; `redteam-arith-types.md` item 15 says the
   same. The order needs a sentence in the spec and a row in `TestE2EEvaluationOrderIsLeftToRight`.
3. **MS-6: a sanitizer gate without `-fstrict-flex-arrays=3` misses it.** Under the coordinator's
   recipe `k01`, `k04` and `k05` run to completion with no report (exits 0, 205 and 7). ASan does
   not flag these far out-of-range accesses, and without the flag UBSan does not bounds-check the
   array inside `struct { u8 v[48]; }`, as the report says. The gate proposed as MS-W11 needs the
   report's flags. All other memory-safety probes report under both recipes.
4. **MS-3, MS-4, MS-8: the native verifier already sees the bad index.** Its log for `h03`, `h04`,
   `h08`, `d01`, `d02`, `n02` and `n04` says `not verified (the Oak body contains the index 6 past
   [4])` (or `a call to poke whose body contains ...`) and marks the body "trusted". The evidence
   that the C lane's proof was wrong exists at build time and is not used. types-as-proofs F12
   records the same behavior for its own finding.
5. **MS-7 has not widened yet.** `m01`–`m06` (a block conditional in operand position) still fail
   in the C compiler at tip, with clang's own errors. The report warns that a backend fix for that
   failure widens the hole.
6. **Arithmetic finding 1 (a): the verified profile proves the wrong answer.** For `r27` and `r26`
   the `--verified` log says `asm unit main: proven equal to its Oak body (linear normal form 3
   (mod 2^32))`, and 3 is the wrong exit status.
7. **MS-14 (medium, not on my list), seen in passing:** `--native` still refuses `y01`–`y03` at
   tip. For `y02` the refusal reads `asm yields 21, Oak yields 20`, and 21 is the specified value.

## Totals

| Report | Re-run | Reproduce | Fixed | Changed | Overstated | Not run |
| --- | --- | --- | --- | --- | --- | --- |
| redteam-memory-safety (MS-1 to MS-13) | 13 | 13 | 0 | 0 | 0 | 0 |
| redteam-arith-types (1 to 10, version of 01:53) | 10 | 10 | 0 | 0 | 0 | 0 |
| Total | 23 | 23 | 0 | 0 | 0 | 0 |

## Appendix: memory-safety probes, lane by lane, at tip

"Report recipe" and "coordinator recipe" are the two sanitizer builds of the emitted C. A
sanitizer run that reports exits 134. "none" means no sanitizer report; the exit status follows.

| Probe | Finding | Default C build | Report recipe | Coordinator recipe | `--native` |
| --- | --- | --- | --- | --- | --- |
| `f01` | MS-1 | 3 | UBSan `557:5` index 6, `u8[4]` | UBSan, store | 78 |
| `f02` | MS-1 | 133 (1 at `--opt 0`) | UBSan `535:5` index 6, `u8[4]` | UBSan, store | 133 |
| `f03` | MS-1 | 208 | ASan stack-buffer-overflow `557`, `oak_sum` | ASan `575`, `main` | 162 |
| `f08` | MS-1 | 200 | ASan stack-buffer-overflow `572`, `oak_peek` | ASan `572` | 0 |
| `f09` | MS-1 | 200 | ASan stack-buffer-overflow `578`, `oak_peek` | ASan `578` | 0 |
| `y01` | MS-2 | 30 | none, 30 | none, 30 | build refused |
| `y02` | MS-2 | 32 | none, 32 | none, 32 | build refused |
| `y03` | MS-2 | 32 | none, 32 | none, 32 | build refused |
| `d01` | MS-3 | 1 | ASan stack-buffer-overflow `517`, `oak_poke` | UBSan, store | 133 |
| `d02` | MS-3 | 1 | ASan stack-buffer-overflow `536`, `oak_peek` | UBSan, load | 133 |
| `r17` | MS-3 | 1 | UBSan `526:12` index 999, `u8[4]` | UBSan, load | 0 |
| `h03` | MS-4 | 0 | UBSan `546:36` index 6, `u8[4]` | UBSan, load | 133 |
| `h04` | MS-4 | 0 | UBSan `547:22` index 6, `u8[4]` | UBSan, load | 133 |
| `h05` | MS-4 | 0 | UBSan `556:33` index 6, `u8[4]` | UBSan, load | 133 |
| `h06` | control | 133 | none, 133 | none, 133 | 133 |
| `h07` | MS-4 | 0 | UBSan `559:36` index 6, `u8[4]` | UBSan, load | 133 |
| `h08` | MS-4 | 0 | UBSan `548:32` index 6, `u8[4]` | UBSan, load | 133 |
| `h09` | MS-4 | 1 | UBSan `553:7` index 6, `u8[4]` | UBSan, store | 133 |
| `r16` | MS-4 | 0 | UBSan `529:12` index 999, `u8[4]` | UBSan, load | 0 |
| `g01` | MS-5 | 1 | UBSan `512:22` index -3, `u8[4]` | UBSan, load | 133 |
| `g02` | MS-5 | 1 | UBSan `512:7` index -3, `u8[4]` | UBSan, store | 133 |
| `g03` | control | 133 | none, 133 | none, 133 | 133 |
| `g04` | MS-5 | 1 | UBSan `514:12` index -3, `u8[4]` | UBSan, load | 1 |
| `v01` | MS-5 | 1 | UBSan `524:14` index -3, `u8[4]` | UBSan, load | 133 |
| `k01` | MS-6 | 0 | UBSan `518:39` index 255, `u8[48]` | **none, 0** | 133 |
| `k02` | control | 133 | none, 133 | none, 133 | 133 |
| `k03` | MS-6 | 203 | UBSan `518:39` index 240, `u8[234]` | ASan `525`, `main` | 133 |
| `k04` | MS-6 | 190 | UBSan `518:39` index 4294967295, `u8[48]` | **none, 205** | 133 |
| `k05` | MS-6 | 7 | UBSan `510:7` index 255, `u8[48]` | **none, 7** | 133 |
| `m07` | MS-7 | 1 | UBSan `586:39` index 6, `u8[4]` | ASan `603`, `main` | 133 |
| `n02` | MS-8 | 1 | ASan stack-buffer-overflow `529`, `oak_main` | UBSan, load | 133 |
| `n03` | control | 133 | none, 133 | none, 133 | 133 |
| `n04` | MS-8 | 0 | ASan stack-buffer-overflow `547`, `oak_evil` | UBSan, load | 133 |
| `n01` | MS-9 | 248 | ASan stack-buffer-overflow `553`, `oak_peek` | ASan `570`, `main` | 133 |
| `r08` | MS-10 | 1 | UBSan `579:12` index 999, `u8[4]` | UBSan, load | 1 |
| `r15` | MS-11 | 1 | UBSan `554:12` index 4294967295, `u8[4]` | UBSan, load | 0 |
| `c02` | MS-12 | 49 | none, 49 | none, 49 | 49 |
| `x08` | MS-13 | 141 | none, 141 | none, 141 | 141 |

In the 19 probes the report lists as trapping natively (`d01`, `d02`, `h03`–`h05`, `h07`–`h09`,
`g01`, `g02`, `v01`, `k01`, `k03`–`k05`, `m07`, `n01`, `n02`, `n04`) no body was left to the C
backend, so the trap comes from the natively lowered code. Where `--native` does not trap (`r17`,
`r16`, `g04`, `r08`, `r15`, `f03`, `f08`, `f09`) the log names the body left to C.
