# verify-prover-tooling: verdicts at `da15f551`

## Summary

**Totals.** 37 findings re-run across the seven reports (cli-dx 2 only for its verdict-file part, as instructed). 36 reproduce at tip, 1 is fixed, none changed or overstated. None of `d84058c3`, `da15f551`, `df791979`, `c7443fc3` or `033a3d7b` changes a verdict.

**Did not simply reproduce**
- **testing-infra F6** (misnamed Go test files): FIXED by `2c9142b8` (#831), as the report itself says. There is still no guard against recurrence.
- **cli-dx 2, solver-executable part**: NOT RUN, by instruction. The verdict-file part reproduces.

**Conditional runs**
- **replace-tla F1**, 20 runs: the false invariant is `decided`, exit 0, in 11 and `refuted` in 9. A true invariant is `refuted` in 8 of 20.
- **prove-engine F3** ran with Lean 4.33.1 (the projection imports only `Std`): three theorems whose compiled bodies trap are `proved`, exit 0.
- **modules-packages F5** ran: I rebuilt the harness offline against tip sources.

**Spec caveats** (the behavior reproduces, but the spec specifies it or is silent)
- prove-engine F3: `95-extraction.md` §3 documents giving traps a value.
- replace-tla F2: `125-verification.md` §2a specifies `refuted` past the bound.
- modules-packages F8: `83-modules.md` §4.2 specifies the maximum version.
- prove-engine F6 and testing-infra F3: the spec is silent.

**Worse than reported**
- prove-engine F2: `--solver self` prints `the Go ladder agrees on 1 of 1 rows` although `--solver go` says `decided` and self says `open`.
- prove-engine F7c: the dead witness run exits 0 with empty stderr.
- cli-dx 6: the build case orphans two processes, not one.
- replace-tla F1: the violating state named also varies between runs.

---

## Full report

Compiler under test: `$OAK_TIP` = `da15f551`. Lean 4.33.1, Apple clang 21.0.0, load average 290 to 380 throughout. All jobs ran one at a time in a private `TMPDIR`. Evidence is under `probes/verify-prover-tooling/` (`pe/`, `tla/`, `tap/`, `cli/`, `ti/`, `mp/`, `dg/`, `snip/tipv/`).

### Table

| Report | ID | Title | Claimed severity | Verdict at tip | Observed | Notes |
|---|---|---|---|---|---|---|
| prove-engine | F1 | False theorem `decided` when two others are named `<name>__base` and `<name>__step` | critical | REPRODUCES | `decided p: invariant: base all 1 cases, step all 1 cases`, exit 0, default and `--solver go` | `125` §2a: only a theorem over `(NameState, NameData)` is an invariant candidate |
| prove-engine | F2 | Exhaustive rung reads a shift count in [width, 64) as a value | critical | REPRODUCES | All eight table rows identical: law file `decided … 65536 cases` exit 0 (default, go, `--witness`); self `open`; sat `open … model n=8, x=255`; package default `refuted … n=8, x=0`; package go `decided`; compiled exit 133. Quantified form `decided` under all four solvers, compiled 133 | `10-syntax` §3b and `125` §3 support the expected result |
| prove-engine | F3 | `proved` awarded to theorems whose bodies trap | critical | REPRODUCES | `3 proved`, exit 0; compiled `idx_div(view, 0)` exits 133; ladder `refuted div_le … x=0, y=0` while Lean accepts the same projection | `95-extraction` §3 documents this choice, so the Lean rung behaves as specified; the conflict is with `125` §3 |
| prove-engine | F4 | Oak prover drops trap obligations under a quantifier binder | critical (self-hosted path) | REPRODUCES | Default `open` (Go and Oak disagree); `--cross none` `decided … enumerated in Oak`, exit 0; `--solver self --cross none` `decided`, exit 0 | `10-syntax` §3e: enumeration starts at `x = 0`, so every `y` traps |
| prove-engine | F5 | `decided` while the compiled program returns false (match forms) | critical | REPRODUCES | `decided t_m_bump`, `decided t_m_nested`, exit 0; built program exits 3 | `b1bf37ab` (#834) touched codegen and did not change it |
| prove-engine | F6 | Theorems read and write package state; verdict depends on order | high | REPRODUCES | Both `decided`, exit 0; program exits 7; `fresh` alone is `refuted x = 0` | Spec silent, as the report says |
| prove-engine | F7 | `--witness` gives false assurance (a to d) | high | REPRODUCES | a: `decided bad256 … witnessed`, exit 0, `refuted` as second of two. b: `t_m_bump` `witnessed` in `m1.oak`, `refuted` alone. c: `decided`, exit 0, stderr empty. d: line 8 `refuted`, line 9 `decided … witnessed` | |
| replace-tla-modelcheck | F1 | Shared variant name gives random invariant verdicts | critical | REPRODUCES | False invariant, two protocols, 20 runs: 11 `decided` (exit 0), 9 `refuted`, 0 `open`. True invariant: 12 `decided`, 8 `refuted`. One protocol: 1 `decided`, 19 `refuted`. Plain theorem `--solver go`: 16 `decided`, 4 `refuted`; default: 16 `open`, 4 `refuted`. `--solver self`: 5 of 5 `refuted` | `evaluator/` unchanged since head |
| replace-tla-modelcheck | F2 | True non-inductive invariant `refuted` when the bound is hit | high | REPRODUCES | Default: `decided … holds on all 5120 reachable states`, exit 0. `--cases 4000`: `refuted mutex: invariant is not preserved … more than 4000 reachable states`, exit 1. 16-bit counter at the default bound: `refuted` | `125` §2a specifies this; it contradicts §3 and §2c, as the report says |
| replace-tla-modelcheck | F6 | `--solver self` disagrees with the Go ladder and misprints arrays | medium | REPRODUCES | Six rows `decided`, then `the Go ladder disagrees on mutex: Go open, Oak decided`, exit 1 (default exit 0). Arrays print as `{flag: true, pc: 1, turn: 0}`. Payload steps `open … (reason 11)` plus `unrecognized Oak result row`. 65,536-state protocol: `more than 65536 reachable states` | Go explores it at the default bound and stops at `--cases 65535` |
| types-as-proofs | F2 | Measured-constant theorem decided at one value from the environment | critical | REPRODUCES | `3 decided`, exit 0; `OAK_MEASURED_GROUPS=8` gives `3 refuted`; built program exits 9 under 8. `--link oak` binary returns 40 for unset, 8 and 9 (C lane: 40, 80, abort 134); built with 8 it returns 80 when unset | `60-effects` §10 says "not a compile-time constant"; its "every value the load may admit" sentence is written about the Lean extraction |
| cli-dx | 1 | `decided` for a theorem whose compiled body traps | critical | REPRODUCES | `decided shl8: all 65536 cases`, exit 0, same with `--witness`; `shl32` `refuted`; compiled exit 133 | Same defect as prove-engine F2 |
| cli-dx | 2 | Verdicts taken from unauthenticated temp files | critical | REPRODUCES (verdict-file part) | First `--verified` build refused, exit 1. After `"kind":0` to `1` in the two new `.verdict` files: `1 of 1 verdicts from the verdict cache`, `Built … (linked by the Oak assembler)`, exit 0. `--verify-fresh` refuses again; `oak clean --cache` leaves the cache | Same-user only. Directory is 0700, so cross-user needs pre-creation (untested, SUSPECTED in the report). Solver part NOT RUN by instruction |
| cli-dx | 3 | `-o /dev/null` poisons the build cache | critical | REPRODUCES | `Built demo.oak -> demo (cached)`, exit 0, 0-byte file, `./demo` exits 0, `oak run` gives `exec format error`. A good entry is replaced the same way. `OAK_CC=/usr/bin/true`: `Built`, exit 0, no file | |
| cli-dx | 4 | `oak build ./...` fails in the linker on library packages | high | REPRODUCES | `Built m -> hello`, then `Undefined symbols … "_main"`, exit 1 | `115-tooling` promises Go's behavior |
| cli-dx | 5 | Accepted programs fail in the C compiler | high | REPRODUCES | `program.c:1589:5: error: redefinition of 'oak_main'`, `oak vet` exit 0; `oak_int`, `oak_uint`, `oak_uptr` undeclared; two clang warnings on a valid program, four on first `oak prove` | #826 covers other causes. Two `f` of different arity in one file give `conflicting types for 'oak_f'` at head and tip, not a silent replacement |
| cli-dx | 6 | One signal to `oak` does not stop `run` or `build` | high | REPRODUCES | Signal to `oak` only: two signals needed, exit -15 or -2 after 6.0 s, child orphaned, temp dir leaked. Process group: 130 or 143 at once. `oak run divz.oak` exits 255 with no output (binary alone: 133) | |
| cli-dx | 7 | REPL disagrees with compiled code; breaks on a typo | high | REPRODUCES | REPL `2147483648`, `false`, shifts `0`, `w - 1` is `-1`; compiled: true, trap 133, max value. `1 +* 2` swallows all later input; 200 KB line gives over 1 MB of prompts; `"héllo 木"` becomes `"hllo "`; second Ctrl-C kills the REPL; exit status 0 | `83-modules` §10 specifies the evaluator as the REPL engine |
| cli-dx | 8 | `oak doc` cannot show the standard library; prints mangled names | high | REPRODUCES | `oak doc bytes`: `open …/oak.mod: no such file`; `--package bytes`: `(no public declarations)`, exit 1; `pub scaled_length: fn(example_dcom_shello_sgeometry__Shape)->i32`; `oak list std` fails | `115` only promises the module's API snapshot; the mangled name violates `82` §1 |
| testing-infra | F1 | `oak test` uses C11, `oak build` C99: false PASS | critical | REPRODUCES | `PASS …/TestSettleOdd`, exit 0; built binary still running at 5 s. Emitted C returns at once under `-std=c11 -O1`, loops under `-std=c99` or `-O0`. `TestHangs`: `crash: exit:exit status 124` | Flags unchanged: `testrunner/native.go:204`, `cbuild.go:96` |
| testing-infra | F2 | `oak test` cannot build for the WASI target | high | REPRODUCES | `C compilation: exit status 1`; `pipe`, `fork`, `dup2` undeclared; exit 2 | `110-testing` says the harness is built for the target |
| testing-infra | F3 | Theorems in `*_test.oak` are checked by nobody | high | REPRODUCES | `oak test .` PASS, exit 0; `oak prove .`: `no theorems`, exit 0; `oak prove calc_test.oak`: `OAK-T1001`, exit 2; moved into `calc.oak`: `refuted … a=0, b=127`. `examples/testing` at tip: 18 theorems, `no theorems` | Spec silent |
| testing-infra | F6 | 64 Go tests in misnamed files never ran | medium | FIXED (`2c9142b8`, #831) | Tip has no `*_test_*.go` file outside `_test.go` (snapshot: 15) and no `func Test` outside `_test.go` | The report says fixed at head; still no CI guard |
| modules-packages | F1 | `oak mod api`, `diff`, `bump`, `pack` fail on common struct fields | high | REPRODUCES | `public ABI projection failed: cannot resolve layouts for S`; private `Hidden` fails too | #826 changed record codegen, not this |
| modules-packages | F2 | Effects are not in the API snapshot | high | REPRODUCES | `required change: patch … 1.0.1 is the exact required bump`; client then fails `OAK-E0101` | `82` §1 and §2 require effects |
| modules-packages | F3 | Theorems, refinements, tags, protocols outside the snapshot | high | REPRODUCES | `alias(u16)`, `fn(u16)->u16`, `fn(u8)->Bool`, no `wire`; all three edits `patch`; client traps (133) or fails `OAK-M0105` | |
| modules-packages | F4 | Cache entries trusted by `path@version` | critical | REPRODUCES | `cached`, `all 1 cached module(s) verified`, `Built` against a different pinned digest; symlinked source compiled; split blob and rewritten record both verify | `115` specifies verify against the co-located record; `83` §4.4 claims the digest is the trust anchor |
| modules-packages | F5 | Remote dependencies work one level deep | high | REPRODUCES | Root-only and mid-before-lib downloads fail `OAK-M0112 … lib@v0.1.0 has no oak.mod`; lib-before-mid succeeds; `tidy --write` deletes the pin; unpinned download silent, exit 0; `edit --require` drops URL and digest; `replace` archive uninstallable; missing `a@v1.0.0` fails | Harness built with `GOPROXY=off` against tip sources |
| modules-packages | F6 | `oak mod compat` and `upgrade` give wrong answers | high | REPRODUCES | `snapshot exports fn(example_dorg_sf6_sshape__Shape)->i32`, `1 sealed member(s) incompatible`; empty 9.0.0 snapshot `compatible`, `require example.org/f6 9.0.0` | |
| modules-packages | F7 | Exact-bump rule cannot express 1.0.0 | high | REPRODUCES | `patch API change requires version 0.5.1; declared 1.0.0`; renaming `T` to `U` is `semantic type changed (major)` | `82` lines 55 to 58 are normative |
| modules-packages | F8 | Version selection crosses majors silently | high (freeze) | REPRODUCES | Program exits 22; `verify` lists only `a 1.0.0` and `b 1.0.0` | `83` §4.2 specifies the maximum version; a design question, not a deviation |
| diagnostics | 1 | Syntax errors have no position or code | high | REPRODUCES | `parse failed: expected next token to be ')', received IDENTITY`; package: `error[OAK-P0000]: …/shape.oak: expected …` | `15-diagnostics` §1 and §10 require both |
| diagnostics | 2 | `oak build` panics on valid programs | high | REPRODUCES | `panic: interface conversion … *ast.AssignmentStatement` at `compiler/inline.go:194`, exit 2; `oak vet` accepts the file | |
| diagnostics | 3 | `oak build` type-checks an inlined tree | high | REPRODUCES | vet `3:24: argument 2: expected i32, got Bool`; build `3:20: variable __inl1_arg1: expected type i32, got Bool`; build adds a second error on `main` | |
| diagnostics | 4 | Missing front-end checks surface as raw C output | high | REPRODUCES | No `main`, empty file, `Main`, `main(argc)`: `Undefined symbols … "_main"`; `redefinition of 'oak_helper'`; `unknown type name 'oak_int'`; `n == 4` builds with `-Wunused-value` | #826 does not cover these |
| diagnostics | 5 | Language server hides classes of errors | high | REPRODUCES | Multi-file package: both files published with no diagnostics while the build fails `OAK-P0000`. One-file directory: line 0, character 0, path in the message. No related information, notes or help | `lsp/` unchanged since head |
| diagnostics | 6 | Diagnostic codes are not unique | high (freeze) | REPRODUCES | `OAK-F0110`, `OAK-M0301`, `OAK-T0601` each defined twice at the cited lines, with two meanings in `docs/spec`; no uniqueness test | |

### Findings that are FIXED, CHANGED, OVERSTATED or NOT RUN

- **testing-infra F6: FIXED** by `2c9142b8` (#831), before head, as the report states. The "no guard" half still holds at tip.
- **cli-dx 2, part (a): NOT RUN.** The solver-executable part was excluded by the coordinator. Part (b) reproduces.
- No finding is CHANGED or OVERSTATED.

### Totals

- 37 findings re-run (one of them partially, by instruction).
- 36 reproduce at tip; 1 fixed.
- Commits checked for effect: `d84058c3`, `da15f551`, `df791979`, `c7443fc3`, `033a3d7b`, plus `b1bf37ab`. None changes a verdict.

### How the conditional reproductions were run

- **Lean (prove-engine F3).** `lean` on PATH resolves to 4.33.1 through the `lean-toolchain` file, with nothing downloaded and no `lake build`.
- **Go harness (modules-packages F5).** A copy of the reviewer's `main.go` in `mp/harness`, built with `GOPROXY=off` against `scratchpad/src-tip`. I checked that tree blob for blob against `da15f551` for `modules/`, `packageapi/`, `compiler/`, `typechecker/`, `parser/` and `codegen/` (1,097 blobs, no mismatch). The build took 25 s.
- **Signals (cli-dx 6).** My own variant of the reviewer's script, which waits for the child to exist and kills only PIDs it started.
- **Verdict cache (cli-dx 2).** `$TMPDIR` was confirmed private first; only the two verdict files the probe created were edited.

### Worse than reported (one line each, not investigated)

- **prove-engine F2:** under `--solver self` the footer reads `the Go ladder agrees on 1 of 1 rows` although `--solver go` prints `decided` and self prints `open` for the same theorem.
- **prove-engine F7c and cli-dx 1:** the run whose witness binary dies exits 0 with empty stderr (the report had not captured the status).
- **cli-dx 6:** in the build case both the compiler wrapper and its child survive, so two processes are orphaned.
- **replace-tla F1:** the reachable state named in the `refuted` row also varies between runs (`{n: 1}`, `{n: 2}`, `{n: 3}`).
- **Load artifact, not counted:** the first `oak test .` on the testing-infra F3 probe reported `liveness: timeout` for the passing `TestSmall` and saved a replay artifact into the package's `testdata/`. Three re-runs passed.
