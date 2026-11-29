# Oak v1.0.0 readiness review: `oak test` and the compiler's test estate

Reviewer `testing-infra`. Snapshot `specification` @ `6152059b` (`$REPO`), re-checked
with `$OAK_HEAD` (built at `40d236d3`) and by reading `origin/specification` @ `df791979`.
Paths are relative to the repository root. All probes live under
`probes/testing-infra`
(`$WORK` below).

**In one paragraph.** `oak test` is a strong *engine* (isolation, deterministic
generation, shrinking, strict replay, simulation, campaigns: all worked as specified
when I drove them) wrapped in a weak *product* (no source locations, numeric IDs
instead of messages, no summary or timing, two package modes with different
capabilities) and it has one soundness hole: it compiles tests under different C
semantics than `oak build`, so a test can pass for code that hangs in the shipped
binary. It does not run on the Wasm tier-1 target at all, and it is disconnected from
`oak prove`: theorems written in test files are checked by nobody. The compiler's own
test estate is large (3,987 Go tests, 214k lines) but only 5% of it runs on tier-1
hosts, that tier-1 workflow has never been green, 10% of top-level tests skip on the
main lane with no ledger proving they ran elsewhere, and about 90% of the Oak test
programs are Go string literals that a second implementation cannot run.

---

## 1. Scope covered

**Read in full:** `docs/spec/110-testing.md`, `testrunner/README.md`,
`testrunner/{command,runner,discover,native,native_resident,engine,campaign,fuzz}.go`,
`testrunner/adapter.go` (`packageCompilation` only), `stdlib/testing.oak`,
`tools/hosttests/main.go`, `tools/lanes/{main.go,main_test.go,README.md}`,
`cmd/generate_golden/main.go`, `cmd/verify_golden/main.go`,
`serialize/golden_verify.go`, `.github/workflows/{ci,arm64-hosts,golden,testing}.yml`,
`.github/scripts/{compiler_shards,package_shards}.py`, `golden/README.md`,
`compiler/testdata/{syntax,diagnostics}/README.md`.
**Skimmed:** `docs/spec/STABILITY.md` (testing rows), `docs/spec/125-verification.md`
(§1, statuses), `docs/checklists/correctness.md` (§8 only),
`docs/notes/production-arm64-wasm-2026-11.md`, `serialize/golden_cases.go`,
`.github/scripts/required_backend_tests.py` (header), `spec/stateright/README.md`,
PR #830 description, the existing roadmap (PR #832).

**Ran:** about 40 `oak test` / `oak prove` / `oak build` probes over 12 scratch
packages (unit, property, fuzz, simulation, table; clause-less and module packages);
every flag in `oak help test` except `--adapter`, `--device`, `--cc`, `--cpu`,
`--build-timeout`, `--shrink-timeout` and `--trace-processes` (the libFuzzer harness
was exported, not compiled); `tools/lanes` on a 6-program sample (all lanes) and on the
whole 82-program corpus (`c` lane only); `tools/hosttests` in list mode;
`go vet` and `gofmt -l` on `testrunner`, `tools/*`, `cmd/*_golden`, `serialize` (clean);
`gh run list/view` for `ci.yml` (300 runs) and `arm64-hosts.yml` (72 runs), the full
logs of all 13 shards of CI run 46186466667 and the failed darwin job of run
46168026013. All reproductions re-run with `$OAK_HEAD` (table in §3, last column of
each finding).

**Not covered:** `stdlib/sim_sched.oak` and `stdlib/sim_storage.oak` line by line (I
read their specification and ran the bundled examples: 53 tests pass in 10.7 s);
native adapters, `Launch` targets, trace schemas and typed command derivation (spec
only); the `testrunner` Go tests themselves (not run); the full lane matrix (numbers
below are from PR #830's description plus my partial runs); the formal, Sail and
solver workflows; Windows.

---

## 2. What is solid (checked)

- **Isolation and classification.** Traps, assertion failures, timeouts and discards
  never took the runner down; each came back with the right class except the case in
  F1. Exit codes were 0 / 1 / 2 as `oak help exit-codes` says in every probe.
- **Determinism.** `--workers 1` and `--workers 8` produced byte-identical `--json`
  output for a failing property (300 runs); the same seed reproduced the same failing
  attempt; a campaign resumed from 200 to 500 accepted cases with consistent counts.
- **Shrinking.** Three failing properties shrank to their boundary: `[101]` for a
  `> 100` bug, a 250-byte tape for `2·len < 500`, a 300-byte tape for `len < 300`.
- **Replay and artifacts.** `--replay` reproduced and exited 1; artifacts are written
  atomically (temp file + rename, `testrunner/engine.go:293-308`) and parsed strictly.
- **Module packages.** With a `package` clause and `oak.mod`, assertion and compile
  errors carry the right `file:line:column`.
- **Sanitizers** (`--sanitize`) work on darwin/arm64. Table targets report the failing
  row and both values.
- **CI partition scripts.** `compiler_shards.py` and `package_shards.py` check that the
  live `go test -list` inventory is partitioned exactly once before running;
  `required_backend_tests.py` rejects nested skips for its named suites;
  `tools/hosttests` fails a whole-test skip on a host that satisfies its gates.
- **On-disk corpora have explicit contracts**: `compiler/testdata/syntax` (expectation
  in the file name: `.parse.oak`, `.check.oak`, `.exitN.oak`) and
  `compiler/testdata/diagnostics` (`<case>[.strict].error.<stage>.<OAK-X0000>.oak`).
- **Lane agreement on what runs:** 0 disagreements on 82 programs (PR #830's evidence;
  my `c`-lane run of all 82 and my 6-program all-lane sample agree with its table).

---

## 3. Findings

Status key: CONFIRMED = reproduced or read at the cited line. "Head" = result with
`$OAK_HEAD`, or by reading `origin/specification` @ `df791979` where stated.

### F1. `oak test` compiles under C11, `oak build` under C99: a test passes for code that never returns in the built program

- **Severity:** critical (miscompile of safe code in the test build; false PASS).
  **Status:** CONFIRMED. **Head:** reproduces (flags unchanged at `df791979`:
  `testrunner/native.go:204`, `cbuild.go:96`).
- **Cause.** `testrunner/native.go:196` builds tests with
  `-std=c11 -O1 -g -ffp-contract=off`; `cbuild.go:96` builds programs with `-std=c99`.
  C11 §6.8.5p6 lets a compiler assume that a loop with a non-constant controlling
  expression and no side effects terminates; Apple clang 21 does. C99 has no such
  rule, so the same generated C keeps its loop under `oak build`.
  `docs/spec/00-constitution.md:74`: "Safe Oak code must not have undefined behavior
  from ordinary language operations."
- **Reproduction** (`$WORK/hangpkg`):

```oak
// settle.oak
// Halve until 1. Bug: an odd value above 1 never changes, so the loop never ends.
settle: (x: u32): u32 {
  v: u32 = x
  while v != u32(1) {
    v = v % u32(2) == u32(0) ? v / u32(2) | v
  }
  u32(1)
}

main: (): i32 {
  settle(u32(3)) == u32(1) ? i32(0) | i32(1)
}
```

```oak
// settle_test.oak
import(testing)

TestSettleOdd: (): () {
  test_check_eq_u32(settle(u32(3)), u32(1), u32(1))
}
```

```
$ oak test .
PASS .../hangpkg/TestSettleOdd (1 cases, 0 discarded, seed 1)      # exit 0
$ oak build -o settle_bin settle.oak && ./settle_bin
(still running after 3 s: settle(3) never returns)
```

  Second symptom, a pure infinite loop inside a test
  (`TestHangs: (): () { i: u32 = u32(0)  while i < u32(10) { i = i % u32(5) } }`):
  `FAIL ... crash: exit:exit status 124` instead of `liveness: timeout`. 124 is the
  harness's "unknown test index" code: clang deleted the `case` arm as unreachable.
  Pure C confirmation: the C from `oak build --emit-c`, compiled with
  `cc -std=c11 -O1`, exits immediately with status 133 (trap); with `-O0` or
  `-std=c99` it loops.
- **Also affected:** the libFuzzer path is documented and run in CI with
  `clang -std=c11` (`testrunner/README.md:117`, `.github/workflows/testing.yml:36`),
  so fuzzing cannot find hangs of this shape.
- **Suspected (not run):** with GCC as `cc` on linux/arm64 the assumption is not made
  for C, so the same test would time out there: the verdict differs between the two
  tier-1 hosts. Confirm by running `$WORK/hangpkg` on a Linux host with `--cc gcc`.
- **Why it matters.** The promise "tests exercise what ships" is false today, and the
  failure direction is the dangerous one. Fix: one shared flag list for `oak build`
  and `oak test`, plus `-fno-finite-loops` for Clang and GCC on both paths so loop
  semantics do not depend on `-std`.

### F2. `oak test` cannot build for the Wasm tier-1 target

- **Severity:** high. **Status:** CONFIRMED. **Head:** reproduces.
- The harness includes the resident-worker code under `#ifndef _WIN32`
  (`testrunner/native.go:171`, `:429`); wasi-libc has no `pipe`, `fork` or `dup2`.

```
$ oak test --target wasip1/wasm32 --run TestClamp .
ERROR .../wasi1/ (0 cases, 0 discarded, seed 1)
  C compilation: exit status 1
.../test.c:2360:7: error: call to undeclared function 'pipe'; ...
.../test.c:2362:15: error: call to undeclared function 'fork'; ...
.../test.c:2366:8: error: call to undeclared function 'dup2'; ...            # exit 2
```

- No test mentions `wasip1` in `testrunner/*_test.go` or
  `required_backend_tests.py`. `toolchain/toolchain.go:218` already resolves Wasmtime
  as the runner for WASI, so only the harness is missing.
- **Why it matters.** G1 asks that tests run on the target's own engine; a user's
  package cannot be tested on one of the three tier-1 targets.

### F3. Theorems in `*_test.oak` files are checked by nobody, and `oak test` and `oak prove` share nothing

- **Severity:** high (verification is the stated point of v1). **Status:** CONFIRMED.
  **Head:** reproduces.
- **Reproduction** (`$WORK/tp`, first variant):

```oak
// calc.oak
buggy_abs_diff: (a: u32, b: u32): u32 =
  a >= b ? a - b | (b - a > u32(100) ? u32(100) | b - a)
```

```oak
// calc_test.oak
import(testing)

buggy_symmetric: theorem (a: u32, b: u32) { buggy_abs_diff(a, b) == buggy_abs_diff(b, a) }

TestSmall: (): () {
  test_check_eq_u32(buggy_abs_diff(u32(3), u32(10)), u32(7), u32(1))
}
```

```
$ oak test .           -> PASS .../TestSmall            exit 0   (false theorem present)
$ oak prove .          -> oak prove: no theorems        exit 0
$ oak prove calc_test.oak -> typecheck failed: undefined variable: buggy_abs_diff   exit 2
```

  Moved into `calc.oak`, the same theorem is refuted in 0.2 s
  (`refuted buggy_symmetric: counterexample a=0, b=127`).
- **In the repository:** `examples/testing` declares 18 theorems in four `*_test.oak`
  files (`double_ratchet_security_test.oak` 5, `security_protocols_test.oak` 6,
  `security_resources_test.oak` 4, `noise_security_test.oak` 3). On a copy,
  `oak prove .` prints `oak prove: no theorems`, exit 0. I found no Go test or
  workflow that names those files.
- **The only bridge that exists:** a theorem is an ordinary `Bool` function, so a
  hand-written property can call it (`125-verification.md:600`: "a theorem may be
  called from one"). I verified this: the property found the bug and shrank to tape
  `[101]`, but the report is `invariant:9001` with no argument values.
- **What does not exist** (searched `testrunner/`, `110-testing.md`,
  `125-verification.md`, `oak help prove`):
  - *Counterexample to regression test.* `oak prove` prints the assignment as text
    only, in two spellings (`a=0, b=127` from the bit-level decider, `a = 0, b = 101`
    from the enumerator), has no `--json`, saves nothing, and the bit-level
    counterexample is not minimal (101 is).
  - *Property to theorem.* A property is `(data: []u8): ()` code over a byte tape; the
    quantified statement has to be written a second time. `125-verification.md:20`
    says the same statement "drives the exhaustive decider, the property test, the
    Lean theorem"; no code derives a property test from a theorem
    (`110-testing.md:176`: "Automatic ADT/refinement derivation is future work").
  - *Exhaustive exploration.* `Sim` and `Property` targets only sample tapes (at most
    `--runs 1000000`). Nothing enumerates the choice tree, tracks visited states or
    reports completeness. The project's own checklist says so
    (`docs/checklists/correctness.md:783`: "tape enumeration for `Sim` tests: not
    stated"). Section 5.3 says what a native Stateright/TLC replacement needs.

### F4. The tier-1 host workflow runs 5% of the Go tests and has never passed

- **Severity:** high (gates G1 and G3). **Status:** CONFIRMED from `gh`. **Head:** no
  completed run at `6152059b` or later.
- `tools/hosttests` selects **204** host-gated tests at the snapshot (197 `./compiler`,
  4 root, 2 `./asm`, 1 `./testrunner`). Apart from three named tests on
  `ubuntu-24.04-arm` in `wasm.yml:134` and the solver workflows, the other ~3,780 run
  only on x86-64 Linux, which is not a tier-1 host (`checkpoint.yml` qualifies an
  example application on both hosts but runs no Go test). A C-backend or runtime
  difference that shows only on
  arm64 (for example unsigned `char` on linux/arm64) is outside both nets.
- `arm64-hosts.yml` history (all 72 runs, first on 2026-11-28 13:54Z): **0 success,
  9 failure, 55 cancelled**, 8 pending or running. linux/arm64 passes in 20 to 25
  minutes; darwin/arm64 fails every completed run.
- Failed darwin job of run 46168026013 (push `c4ab5dba`, before the four-way split):

```
== ./asm: 2 tests
FAIL TestWriteExecutableDarwinRuns (2.7s)
    macho_executable_test.go:523: a tampered image ended with exit status 1, want death by signal
== ./compiler: 197 tests, timeout 2h0m0s
NO RESULT ... (98 tests) : selected but never reported
FAIL	github.com/SCKelemen/oak/compiler	7201.700s
./compiler: 99 passed, ...
  slow 3735.7s TestE2ENativeStage2ReplicaProvenUnderEscalatedBudget
  slow 1409.9s TestE2ENativeLiteralsVerdicts
  slow  753.4s TestE2ENativeMapPageProvenByCases
  slow  540.5s TestE2ENativeDispatchingFunctionStaysWithTheCBackend
```

  This is "the 120-minute `./compiler` timeout" (`arm64-hosts.yml:62`). The project
  knows (the split into four shards is in the snapshot workflow); what is new here is
  that no run of the split has completed, one test alone takes 62 minutes, and
  `TestWriteExecutableDarwinRuns` is a real failure on `macos-15`.
- **Skips that can still hide a regression on a tier-1 host:**
  1. Subtest skips never fail the job (`tools/hosttests/main.go:589-595`: "Subtests
     that skip are reported, not failed"); a gated test whose subtests all skip for a
     missing tool is green.
  2. Only tests with a *positive* arm64/darwin/SME gate are selected. A test that is
     not host-gated but skips for a tool that happens to be missing on the arm64
     runner is not run there at all.
  3. `excluded` holds `TestOakShellAgreesNative` (run by the nightly native-solver
     workflow, whose three most recent runs were still queued). `knownFailures` is
     empty.

### F5. One in ten top-level tests skips on the main CI lane, with no ledger that it ran anywhere

- **Severity:** high (maintainability; G1/G3). **Status:** CONFIRMED from the logs of
  all 13 shards of CI run 46186466667 (commit `3b205d17`, x86-64, `-race`).
- **3,568 top-level tests passed, 405 skipped (10.2%), plus 112 skipped subtests.**

| Skip class (top-level tests) | Count | Enforced elsewhere? |
| --- | ---: | --- |
| Needs an arm64 or darwin host (193 are "asm units execute natively only on an AArch64 host") | 200 | `arm64-hosts.yml`, never green (F4) |
| Lean/`lake` unavailable | 93 | `formal.yml`, per-test `OAK_REQUIRE_*_LEAN` variables |
| Sail, Lem or Arm source trees absent | 40 | `formal-sail.yml` (`OAK_REQUIRE_ORACLES`) |
| QEMU or another emulator absent (30 are `qemu-system-riscv64`) | 34 | `cross-targets` job for a named list |
| Opt-in by environment variable | 12 | by design |
| zig or a Wasm engine absent | 9 | `wasm.yml` |
| Other tools (`llvm-mc`, clang targets, cadical, herd7, TLC) | 8 | mixed |
| Other | 9 | not traced |

- Static count: 235 `t.Skip` sites in the tree (my classification: 151 missing tool,
  21 platform, 23 environment opt-in, 1 known failure, 39 other; one short-mode skip,
  `compiler/e2e_test.go:574`). Many sit in helpers, so one site gates many tests.
- **Three unrelated enforcement mechanisms** exist: 29 distinct `OAK_REQUIRE_*`
  variables read by Go tests (set in 9 workflows), `required_backend_tests.py` (859
  lines of hand-synchronized test names), and `tools/hosttests` (gates inferred from
  the AST). None covers the 13 main shards, where a missing `cc`, zig or `lake` is a
  silent skip. Nothing answers "did every test pass on at least one lane for this
  commit?".

### F6. 64 Go tests in 15 misnamed files did not run for a year (fixed at head, no guard)

- **Severity:** medium. **Status:** CONFIRMED at the snapshot. **Head:** fixed by
  `2c9142b8` (#831); nothing prevents a recurrence.
- `parser/parser_test_*.go` (6 files) and `typechecker/typechecker_test_*.go` (9
  files) do not end in `_test.go`. `go list -f '{{.GoFiles}}' ./parser ./typechecker`
  lists them as production files, so their 64 `Test…` functions (2,918 lines) were
  compiled into the packages and never executed; the files date from `773c6346`
  (2025-12-07). `go list -deps . | grep -x testing` shows the `oak` binary linked the
  `testing` package at the snapshot.
- #831 renames them. Its diff shows the price of dormancy: the match-expression file
  changed 84 lines, the zoo file 78, and `typechecker_test_advanced_types.go` (94
  lines) was replaced by an 18-line file. The commit message does not mention it.
- At `df791979` the only non-test file importing `testing` is
  `internal/wasmtest/engine.go` (a helper, fine). I found no CI check for the pattern.

### F7. A failing test does not say where it failed

- **Severity:** high (usability a 1.0 user meets in the first hour). **Status:**
  CONFIRMED. **Head:** reproduces.

| Failure | What the user sees | Location? |
| --- | --- | --- |
| `test_check(cond, id)` | `correctness: invariant:2001` | none; the author-assigned number is the only identity |
| `test_check_eq_u32(got, want, id)` | `correctness: invariant:2002 (got 10, want 11)` | none |
| `assert(...)`, module package | `oak: assertion failed at calc_test.oak:10` | correct |
| `assert(...)`, clause-less package | `oak: assertion failed at .../<oak-test-package>:25` | wrong: the real site is `fail_test.oak:12` |
| index out of bounds | `crash: exit:signal: trace/BPT trap` | none, no index or length either |
| compile error, clause-less package | `error[OAK-T1101]: 6:3: ...` (real site `bad_test.oak:4:3`) | no file name, shifted line |

- Clause-less packages are concatenated with two extra lines per file
  (`testrunner/discover.go:169`); the spec admits it for compiler errors
  (`110-testing.md:40-42`). The README's first example is such a package.
- `--json` carries `file` and `line` of the *test declaration*, not of the failing
  check (`testrunner/discover.go:195`).
- The test binary is deleted when the run ends (`testrunner/runner.go:374-375`) and
  there is no flag to keep it, so a crash cannot be taken to a debugger.
- `test_check_ulps_*` and `test_check_bits_*` report no values
  (`stdlib/testing.oak:306-320` call plain `test_check`); there is no equality helper
  for `u8`, `u16`, `i8`, `i16`, byte views or text.

### F8. A saved failure larger than the default `--max-bytes` breaks every later plain `oak test`

- **Severity:** medium. **Status:** CONFIRMED. **Head:** reproduces. Specified
  ("oversized inputs reject", `110-testing.md:375`), but the result is hostile.

```oak
import(testing)
PropertyLongInput: (data: []u8): () { test_check(len(data) < u32(300), u32(3001)) }
TestAlwaysPasses: (): () { test_check(true, u32(3002)) }
```

```
$ oak test --max-bytes 1024 .     # finds the bug, saves a 300-byte artifact, exit 1
$ oak test .
ERROR .../PropertyLongInput (0 cases, 0 discarded, seed 1)
  invalid or unsupported replay artifact .../testdata/oak/PropertyLongInput/a4c3....json
                                                                           # exit 2
```

  The regression input is not run, the message does not name `--max-bytes`, and the
  artifact already records `max_bytes: 1024` (`testrunner/engine.go:264`, `:327`).
  Table targets solved the same problem with a `max_bytes` file.

### F9. Artifact, campaign and `--json` formats: versioned in name, undocumented in shape, and brittle on upgrade

- **Severity:** medium now, high if frozen as is. **Status:** CONFIRMED by reading.
- **Versioned?** Artifacts carry `version: 1`, `engine:
  "oak-test-v1-splitmix64-choice-bytes"`, `trace_version`, `input_format`; campaign
  state carries `version: 1` and the engine. The `--json` result stream has no version
  field at all (`testrunner/runner.go:57-99`). The launch sidecar is "the runner's
  own" (STABILITY).
- **Documented?** Only as prose lists of what a file contains
  (`110-testing.md:238-246`, `:225-229`); no key names, types or schema file. `--json`
  fields are mentioned piecemeal (`got`, `want`, `want_not`, `class`, `row`,
  `trace_text`, `trace_divergence`, `launches`, `device`, `attempts`); `cases`,
  `discards`, `seed`, `artifact`, `output`, `classes`, `commands`, `status` values
  (`pass`, `fail`, `error`, `list`, `built`) are not specified anywhere.
- **Upgrade hazards.**
  1. Ordinary runs load every corpus `.json` through `readArtifact`, which rejects any
     other `version` or `engine` string and any unknown field
     (`testrunner/engine.go:255-266`). The engine string names the generator's PRNG,
     which is irrelevant to replaying a stored input. The first 1.x release that
     changes the generator or adds a field turns every user's committed regression
     corpus into exit 2, and an older `oak` cannot read a newer artifact.
  2. Signatures embed host text: `exit:signal: trace/BPT trap` is Go's signal name on
     darwin; Linux spells it differently. Artifacts are therefore not portable between
     the two tier-1 hosts even in principle.
  3. Campaign state is named by a hash of the package's *absolute* path
     (`testrunner/campaign.go:38-41`). Confirmed: a moved copy of the same package with
     the same build silently started a second file instead of resuming.
  4. No `duration`, no summary record, no schema marker in `--json`: a consumer cannot
     tell a truncated stream from a complete one.

### F10. Failing unit tests write files into the package directory; the same failure is saved repeatedly

- **Severity:** medium. **Status:** CONFIRMED. **Head:** reproduces.
- Every failing `Test…` saves `testdata/oak/<Test>/<digest>.json` with `"input":
  null` (`testrunner/runner.go:564-567`). Unit tests take no input, so the file is
  never replayed by an ordinary run and never removed. Go, Rust and Zig write nothing
  to the source tree on a unit-test failure.
- The digest covers seed and attempt, so one minimized input was saved three times
  (first discovery, corpus replay with `attempt: -1`, and again under `--seed 7`).
  Loading dedupes by bytes, so this is litter, not repeated work.

### F11. The lane matrix can pass vacuously, and only two of eight lanes run in CI

- **Severity:** medium (gate G2). **Status:** CONFIRMED by reading and by running.
- **What is measured:** only the process exit status (`tools/lanes/main.go:100-117`).
  Output and memory are not compared.
- **Current numbers** (darwin/arm64, 82 programs, from PR #830; my runs agree):

| Lane | Admitted | Ran |
| --- | ---: | ---: |
| `c` (reference) | 80 | 79 |
| `native` | 79 | 79 |
| `oak-link` | 53 | 53 |
| `verified` | 47 | 47 |
| `oak-link-linux` / `verified-linux` | 53 / 47 | build only on darwin |
| `wasm` (direct emitter) | 46 | 45 |
| `wasip1` | 81 | 80 |

- **Vacuous passes.** If the reference is not a number or `timeout`, the program is
  dropped from comparison without a word (`tools/lanes/main.go:233-235`). 32 of the
  82 programs take their reference from the `c` lane rather than from an `.exitNN`
  name, so a C-backend regression that makes one of them refuse or crash removes it
  from the gate. Admission counts are "reported, not gated": a lane that falls from
  46 to 0 programs still exits 0. Today the `c` lane refuses two programs on darwin:
  `compiler/testdata/syntax/declarations/threadgroup.parse.oak` (expected, a kernel
  diagnostic) and `.../section.check.oak` (a raw C error, see "Outside my scope").
- **In CI at the snapshot:** only `--lanes c,wasip1` (`wasm.yml:114`). PR #830 adds
  the rest and a `--require` flag that fixes the unavailable-lane case, not the
  missing-reference case.

### F12. Golden files: regenerate-everything workflow, a stale binary in git, and two sources of truth

- **Severity:** medium. **Status:** CONFIRMED by reading (generator not run).
- `cmd/generate_golden/main.go:12-46` has no flag handling: any invocation rewrites
  all 29 cases × 8 stage files (232 files, 2.4 MB) into `./golden` relative to the
  current directory. `verify_golden` tells the user to do exactly that on any
  mismatch (`cmd/verify_golden/main.go:26`).
- `cmd/generate_golden/generate_golden` is a **tracked 3.5 MB Mach-O arm64 executable**
  last committed on 2025-12-08. Running it would rewrite the corpus with a
  year-old compiler.
- `serialize/generate_golden_test.go` is dead: behind `OAK_GENERATE_GOLDEN=1` it
  generates cases written in pre-current syntax (`fn add(a: i32, b: i32): i32 = {`).
- Sources live twice: as Go strings in `serialize/golden_cases.go` and as
  `golden/<name>_0_source.oak`. `VerifyGoldenCase` compares stages 1 to 7 and never
  the source file (`serialize/golden_verify.go:42-108`), while `tools/lanes` executes
  the `.oak` copy. The two can drift unnoticed.
- AST and lowering mismatches report only "JSON differs"
  (`serialize/golden_verify.go:85`).
- Six of the eight stages pin compiler-internal serializations (parser events, AST
  JSON, type environment, lowering JSON, borrow-checker stream, exact C text). They
  detect change, not incorrectness, and every refactor is answered by regenerating.

### F13. CI throughput: most pushes get no verdict

- **Severity:** medium. **Status:** CONFIRMED from `gh`.
- `ci.yml`: 13 shards, 286 to 311 job-minutes per run, longest shard 35 to 42 minutes
  with `-race`. `compiler-rest-n-z` took 35.1 of its 45 minutes in run 46186466667;
  shard time varies ±30% between runs (e2e-stdlib-rest-a-f: 42.0, 26.6, 33.2 min).
  Wall clock for the three successful runs I inspected: 122, 237 and 241 minutes.
- This week on `specification`: 20 success, 0 failure, **41 cancelled** (65% of
  pushes superseded before a verdict). The reviewed commit's own run (46197079530)
  was cancelled after 3 minutes; `6152059b` has no completed CI run.
- History of the last 300 `ci.yml` runs on `specification` (2026-09-20 onward): 108
  success, **149 failure**, 41 cancelled; 100 of the failures fall in ISO week 41.
  I opened three failed runs from weeks 43 and 44: in one every job failed in 0
  minutes (infrastructure, not tests), in one `packages` failed after 48 minutes
  against a 45-minute test deadline, in one `root-rest` failed after 13 minutes. I
  did not classify the rest.
- **Flakiness evidence:** none can be read from re-runs; `attempt` is 1 for all 300
  `ci.yml` runs and for the 400 most recent runs across all workflows. Failures are
  fixed forward or superseded.
- **Where the time goes** (run 46186466667): 77 top-level tests take 60 s or more and
  account for 188 of 306 test-minutes. Slowest: `TestSelfHostedCertifiedStream` 463 s,
  `TestE2EStdlibFloatDifferential` 443 s, `TestOakShellAgrees` 395 s,
  `TestE2EJsonArrayIndexedPath` 342 s, `TestTimehostCompilesEverywhere` 319 s,
  `TestE2EStdlibFloatHardCases` 319 s.

### F14. Clause-less test packages cannot import library packages

- **Severity:** medium. **Status:** CONFIRMED. **Head:** reproduces.
- `import("host")` in a `*_test.oak` without a `package` clause fails with
  `import: unsupported module "host"` (`compiler/stdlib.go:35`), while
  `oak build file.oak` accepts the same import. So the two `oak test` package modes
  differ in what they can import as well as in where they report errors (F7); the
  strict profile shows the same shifted coordinates (`warning[OAK-D0103]: 62:3`).

### F15. Small defects in the runner's output

- **Severity:** low. **Status:** CONFIRMED. **Head:** all reproduce.
  1. Five different misconfigurations (`--runs 0`, `--runs 2000000`, `--workers 100`,
     `--timeout 0s`, `--fuzz X --sim Y`) print only `invalid test configuration`
     (`testrunner/runner.go:135-138`).
  2. A timeout report leaks `read |0: file already closed`.
  3. `--replay` text drops the values: `reproduced invariant:2002` without
     `(got 10, want 11)` (`runner.go:441` overwrites the failure text).
  4. `--list` prints `(0 cases, 0 discarded, seed 1)` per test; "1 cases"; every line
     starts with the absolute package path; a build error prints `ERROR <dir>/` with
     an empty test name.
  5. No summary line, no per-test or total duration, in text or JSON.
  6. A foreign target without an emulator reports `BUILT` and exits 0: a CI job that
     lost its emulator passes.

### F16. `oak test` is hardly used by the project itself

- **Severity:** low as a defect, important as a signal. **Status:** CONFIRMED.
- 23 `*_test.oak` files exist (19 in `examples/testing`, one each in
  `examples/{time,timesim,protobuf,networking}`). `stdlib/` (the 52k lines of Oak a
  user depends on) has none; it is tested by Go tests that embed Oak programs as
  strings: 1,604 occurrences of `main: (): i32` in `*_test.go`, 1,419 of them in
  `compiler/`. The product's rough edges in F7, F10 and F15 are what one would expect
  from a tool its authors do not live in.

---

## 4. Freeze risks

| # | Surface | Why it hurts to keep | Decision needed | Recommendation |
| --- | --- | --- | --- | --- |
| R1 | Registration by name prefix (`Test`, `Property`, `Fuzz`, `Sim`, `Table`, `Launch`, `Generate…`; `testrunner/discover.go:237-247`) | A prefix added in 1.x (`Bench`, `Example`) captures or rejects helpers that exist in users' test files | Reserve now or switch to an attribute | Keep prefixes; reserve `Bench` and `Example` at 1.0 by rejecting such top-level functions in `*_test.oak` |
| R2 | `import(testing)` splices 77 public names unqualified: 35 `test_*`, 14 `testing_*`, 20 `sim_*`, 8 types | Two prefixes for one module (`test_check` beside `testing_classify`, `testing_trace`); raw host externs are `pub` (`testing_fail_host`, `testing_discard`); `Option` in typed commands ties to the `Optional` migration | One prefix; what is public | `test_` for everything a test calls, externs private, decide with the `Optional` cut. STABILITY.md has **no row** for this core API, the discovery rules, the signature grammar or the exit codes: add them |
| R3 | Choice-tape contract: `test_range` reads 4 bytes and reduces modulo; `test_bool` is the low bit of a byte; generation is SplitMix64 with four fixed seeds | Corpora and campaigns depend on the bytes-to-behavior mapping; the runner never learns a draw's arity, which blocks exhaustive enumeration and targeted shrinking | What exactly is frozen | Freeze *replay* (a stored tape reproduces the run). Declare the *generation* distribution unfrozen. Add an arity-reporting host hook before 1.0 so exploration can be added compatibly |
| R4 | Artifact, campaign and `--json` formats (F9) | Reject-on-any-difference makes every format change a breaking change for committed corpora | Evolution policy | Corpus load ignores unknown fields and the engine string; only `--replay` is strict. Add `schema` to `--json`. Publish JSON Schemas |
| R5 | Failure identity is an author-assigned `u32` | Collisions are undetected; the number is all a reader gets; a location-based identity cannot be retrofitted without changing what shrinking compares | Identity of a failure | Default identity = source location of the check; IDs stay optional for stateful tests that need stability across edits |
| R6 | Defaults: `--seed 1`, `--runs 100`, `--max-bytes 256`, `--timeout 2s`; tests run in the *runner's* working directory (`110-testing.md:91`) | A fixed seed means CI explores the same 100 cases forever; cwd-relative fixtures break between `oak test ./...` and `cd pkg && oak test` | Each default | Keep the fixed seed, add `--seed commit` and `--seed random` (printed); run each package's tests with cwd = package directory, as Go does |
| R7 | Signature strings (`exit:signal: trace/BPT trap`, `exit:exit status N`) | Host-dependent text inside a persisted format | Grammar | `crash:signal:SIGTRAP`, `crash:exit:N`; specify the grammar |
| R8 | Clause-less ("bootstrap") test packages | A second mode with fewer imports and wrong positions | Supported at 1.0 or not | Not supported: require a `package` clause for `oak test`; update README and `examples/testing` |
| R9 | Test build flags (`-std=c11 -O1 -g`, always the C backend) | F1; tests cannot run at the shipped optimization level or through the native lanes | What "the test build" means | "Exactly `oak build`'s lane and flags, plus the harness"; `--opt` and `--lane` select others |
| R10 | Corpus location `testdata/oak/<Test>/` and binary `Table` rows | Unit-test litter (F10); rows need a hex editor | Layout | Keep for generated targets only; add a text row form before freezing `Table` |
| R11 | Flags of first increments (`--adapter`, `--device`, `--resident`, `--trace-processes`, `--campaign`) | They sit in the same "stabilizing" row as `--run` and `--seed` | Which flags are in the 1.0 CLI promise | Freeze the core set; mark the rest unstable in `oak help test` |

---

## 5. Gaps against a 1.0 user's expectations

### 5.1 Against Go, Rust and Zig

"Later?" = can be added compatibly after 1.0 (so it need not gate), provided the
reservation in the last column is made.

| Capability | Go | Rust | Zig | Oak today | Gate 1.0? | Later? |
| --- | --- | --- | --- | --- | --- | --- |
| Failure shows location and both values | yes | yes | yes, with trace | values for five scalar types only; no location (F7) | **yes** | no: decide identity now (R5) |
| Free-text failure message | yes | yes | yes | no, numeric ID | **yes** | yes |
| Filter, list | `-run`, `-skip`, `-list` | substring, `--list` | `--test-filter` | `--run`, `--fuzz`, `--sim`, `--list`; no `--skip`, no file filter | no | yes |
| Skip at run time | `t.Skip` | `#[ignore]` | `error.SkipZigTest` | none; a unit test that discards fails | should | yes |
| Expected trap or panic | recover | `#[should_panic]` | `expectError` | none ("not yet", `110-testing.md:160`) | should; the conformance suite needs it | yes |
| Compile-fail tests | external | trybuild, `compile_fail` doctests | none built in | none | conformance suite needs it | yes |
| Subtests, named table cases | `t.Run` | macros | loops | `Table` over binary row files | no | reserve nothing |
| Setup, teardown, temp dirs | `t.Cleanup`, `t.TempDir` | RAII | `tmpDir`, leak-checking allocator | none | no | yes |
| Parallelism | `-p`, `t.Parallel` | threads | per build step | `--workers` for generated cases only; unit tests and packages sequential (`runner.go:322-376`) | no | yes |
| Timeout | 10 min per binary | none | none | 2 s per case | no | default is R6 |
| Machine output | `-json` | JSON unstable, JUnit via nextest | none | `--json`, unversioned, no duration (F9); no JUnit | **version it** | JUnit later |
| Code coverage | `-cover` | llvm-cov | kcov | none; `--cover` means class sample counts | no | rename risk: `--cover` is taken |
| Benchmarks | `-bench` | `cargo bench` | manual | none in `oak test` | no | reserve `Bench` (R1) |
| Fuzzing | built in, coverage-guided | cargo-fuzz | built in | mutation engine plus libFuzzer export | no | yes |
| Property testing, shrinking | libraries | libraries | none | **built in** | n/a | n/a |
| Deterministic simulation (clock, disk, scheduler, faults) | none | libraries | none | **built in** | n/a | n/a |
| Replay artifacts with build fingerprint | none | none | none | **built in** | n/a | n/a |
| Keep or debug the test binary | `-c` | `--no-run` | `--test-no-exec` | none (F7) | should | yes |
| Run tests as shipped (opt level, backend) | same toolchain | same | same | C backend at `-O1` only (R9) | **yes** for flags (F1); lanes should | yes |
| Run on every tier-1 target | yes | yes | yes | not on WASI (F2) | **yes** | n/a |
| Doc tests | examples | doctests | doctests | none | no | reserve `Example` (R1) |

Two items the existing roadmap already lists for G6 are also absent: a run-twice
determinism check and an allocation-failure helper.

### 5.2 `oak test` and `oak prove` today

| Question | Answer | Evidence |
| --- | --- | --- |
| Can a refuted theorem's counterexample become a regression test? | Not without retyping it. Text only, two spellings, no `--json`, nothing saved | F3 |
| Can a property be promoted to a theorem? | No. Different forms; no shared statement | F3 |
| Can a theorem be sampled as a property? | Only by hand: a property draws each argument and calls the theorem | F3, verified |
| Does either tool see theorems in test files? | No | F3 |
| Can simulation explore a small state space exhaustively? | No. Sampling only | F3; checklist line 783 |

What closing these needs, in dependency order:

1. `oak prove <dir>` loads `*_test.oak`; `oak test` lists the package's theorems and
   their status. (Small; removes the hole in F3.)
2. `oak prove --json`, one record per theorem with status, decider and the
   counterexample as typed values in one spelling.
3. `oak prove --save-counterexamples`: write each refutation under
   `testdata/oak/<theorem>/` as typed rows; `oak test` replays them by calling the
   theorem. Needs an encoding of theorem parameter types; `derive.test_encode` already
   does this for sums of `u8`/`u16`/`u32`/`Bool` and two-field records.
4. `oak test` samples every theorem that `oak prove` leaves `open`, with generators
   derived from the parameter types, and reports the fifth status `tested (N cases)`.
   This makes `125-verification.md:20` true.
5. Minimal counterexamples from the bit-level decider (it returned `b=127` where 101
   is minimal), or shrink them through step 3.

### 5.3 What a native replacement for Stateright and TLC needs from `oak test`

Stateright is used for one hand-written model (`spec/stateright`, 661 lines of Rust,
own workflow): bounded exhaustive search, three safety properties, mutants as negative
controls, counterexample replay. TLC is used through `OAK_TLA2TOOLS_JAR` by the
protocol tests (three test files) and `ci.yml` installs Java for it. To do this
natively:

1. **Draws must announce their arity.** Today `test_range` hides the bound inside Oak
   code, so the runner cannot enumerate a choice tree. A host hook
   (`oak_test_host_choice(bound)`) and a runner that walks the tree depth-first by
   re-execution is the smallest step and fits the fork-per-case design (R3).
2. **A completeness verdict.** A new result status, for example
   `explored: 18,432 states, depth ≤ 12, complete`, distinct from `tested`.
3. **Visited-state pruning.** A `testing_state(hash)` hook so two tapes reaching the
   same scenario state are explored once; without it the tree is exponential in depth
   where the state graph is not.
4. **Shortest counterexamples** by breadth-first order, instead of shrinking.
5. **Liveness under fairness.** `test_liveness` is a bounded convergence check;
   lasso detection over the explored graph is needed for what TLC calls temporal
   properties. `oak prove` already refutes `eventually` properties on protocol
   declarations (`125-verification.md:156`), so the explorer should share that
   definition of fairness.
6. **Speed.** The spec's own figure is 1,080 cases per second per resident worker
   (`110-testing.md:73-75`): about 15 minutes per million executions, each re-running
   its prefix. Explicit-state checkers work at roughly 10^4 to 10^6 states per second
   (general figures, not measured here). Exploration has to run in-process (fork at a
   choice point, or snapshot caller-owned state, which the simulation profile already
   forces to be explicit) to be "fast".
7. **Acceptance test:** port the remap/reclamation model to an Oak `Sim` scenario,
   match the state counts in `spec/stateright/results/2026-09-28.md`, catch the same
   mutants, then retire the Rust crate.

On the test estate itself: 93 top-level tests skip on the main lane for want of
`lake`, 40 for Sail, Lem or Arm sources, and 16 of the 29 `OAK_REQUIRE_*`
variables are Lean gates. Each oracle that moves into `oak prove` turns a
tool-gated, lane-specific test into an ordinary one and shrinks F5.

---

## 6. Debt and maintainability

**Size (snapshot).** 3,987 `Test…` functions in 1,341 `*_test.go` files, 213,635
lines; 866 `t.Run` sites; 36 benchmarks; 6 Go fuzz targets (3 in `testrunner`, 2 in
`wasm`, 1 in `lib/rpc`); front-end fuzzing is in open PR #822. Largest packages:
`compiler` 1,486 tests / 92,678 lines / 590 files, `asm` 615, `typechecker` 328,
`optir` 186, `machine` 173, root package `main` 157 tests in 69 files (it needs four
CI shards of its own).

**Corpus organization.**

| Corpus | Programs | How the expectation is declared | Usable by a second implementation? |
| --- | ---: | --- | --- |
| `compiler/testdata/syntax` | 84 | file name: 51 `.exitN.oak`, 28 `.parse.oak`, 5 `.check.oak`; canonical/compatibility classification in `compiler/syntax_contract_test.go` | yes |
| `compiler/testdata/diagnostics` | 44 | file name: stage and stable code (31 typecheck, 10 borrowcheck, 3 discipline) | yes, but no line, column or message is asserted |
| `golden/*_0_source.oak` | 29 | eight stage snapshots (F12) | sources yes, snapshots no |
| `examples/*.oak` with `main` | 14 | exit status agreement only | yes |
| `spec/oak/*.oak` laws | 264 theorems, 21 files | `oak prove` must decide each (`spec_laws_test.go`) | yes |
| Oak programs inside Go tests | about 1,600 | Go code; 448 substring checks on error text in `compiler/` | **no** |

  Parser diagnostics `OAK-P1001` to `OAK-P1006` have **no** on-disk negative witness
  (the file-name contract has no `parse` stage). 123 distinct `OAK-X0000` codes appear
  in non-test Go; 44 have an on-disk witness. None of the 128 corpus files cites a
  specification section.

**Other debt.**

- Three skip-enforcement mechanisms and 29 environment variables (F5).
- `tools/hosttests` infers gates from syntax (`runtime.GOARCH == "arm64"` inside an
  `if` that skips). A helper in another package, or a gate expressed through a
  constant, is invisible to it. It is clever and it is fragile; an explicit
  `testenv.Need(t, testenv.Arm64Host)` call would be both simpler and checkable.
- `required_backend_tests.py` is 859 lines of test names kept in sync by hand with a
  `--check` mode.
- Golden debt as in F12; `testrunner` has 46 tests for 3,400 lines of runner, none
  for WASI (F2), for the diverging-loop case (F1) or for a corpus above the default
  input limit (F8).
- Failing-test artifacts for unit tests (F10) will accumulate in every user
  repository.

---

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| TI-01 | One C flag set for `oak build` and `oak test`, loops never assumed finite | F1 | `testrunner` tests `TestDivergingPureLoopTimesOut` (pure loop reports `liveness: timeout`) and `TestHangingCalleeFailsItsTest` (the `settle` package fails) pass with clang and gcc; both paths pass `-fno-finite-loops`; README and `testing.yml` libFuzzer commands updated | S | P0 | C-backend owner |
| TI-02 | `oak test --target wasip1/wasm32` builds and runs | F2 | `oak test --target wasip1/wasm32 examples/testing` passes under Wasmtime and Node in `wasm.yml` with `OAK_REQUIRE_WASI_TESTS=1`; harness compiles without `fork` | M | P0 | |
| TI-03 | Theorems in test files are discharged | F3 | `oak prove examples/testing` reports 18 theorems; a false theorem in `x_test.oak` makes `oak prove .` exit 1; `oak test --list` shows theorems | S | P0 | |
| TI-04 | Green tier-1 host CI and a per-commit test ledger | F4, F5 | `arm64-hosts.yml` green on 20 consecutive `specification` pushes; no single test above 10 minutes on `macos-15` outside nightly; a subtest skip fails when its gates hold; a script merges `go test -json` from every lane of a commit and fails if any test has no PASS anywhere, except entries listed with a reason | M | P0 | #827, #830 |
| TI-05 | The whole Go suite on a tier-1 host | F4 | Nightly job runs the 13 shard scripts on `ubuntu-24.04-arm`; its result gates a release tag | M | P0 | TI-04 |
| TI-06 | Failures name their source location | F7 | For `test_check`, `test_check_eq_*`, `assert` and an out-of-bounds index, text and JSON carry `file:line` of the failing operation (and index/length for bounds) in both package modes; runner tests assert it | M | P0 | C-backend owner for traps |
| TI-07 | Decide and record the testing freeze | R1 to R11 | STABILITY rows for the core API, discovery, signatures, exit codes; `Bench`/`Example` reserved; one name prefix; corpus load tolerant, `--replay` strict; `--json` has `schema`, `duration_ms` and a final summary record; JSON Schemas under `testrunner/schema/` validated by a test and linked from `110-testing.md` | M | P0 | maintainer decisions in §8 |
| TI-08 | Conformance suite v0 (§9) | no implementation-independent test of the language exists beyond 157 programs | `conformance/` with a manifest; a runner that needs only compile, run, and diagnostics as JSON; all on-disk corpora migrated; every case cites a spec section; a coverage report lists sections without a test; witnesses for `OAK-P1001`–`P1006`; passes on all three tier-1 targets in CI | L | P0 | TI-02, TI-06 |
| TI-09 | Guard against dormant tests | F6 | CI fails on a tracked `*_test_*.go` that does not end in `_test.go` and on a non-test file importing `testing` outside an allowlist | S | P0 | |
| TI-10 | Corpus hygiene | F8, F10 | A corpus artifact is replayed under its own `max_bytes`; identical (test, signature, input) is saved once; unit-test failures write nothing unless `--save-failures`; the error names the flag | S | P1 | |
| TI-11 | `oak prove` and `oak test` share statements | F3, §5.2 | Steps 2 to 4 of §5.2: `oak prove --json`; saved counterexamples replayed by `oak test`; open theorems sampled and reported `tested` | M–L | P1 | TI-03 |
| TI-12 | Exhaustive exploration | §5.3 | `oak test --explore` on a `Sim` target reports states, depth and completeness; the ported remap model matches Stateright's counts and mutants; `model-check.yml` runs both until parity | L | P1 | R3 hook in TI-07 |
| TI-13 | Expected-trap and compile-fail test forms | §5.1 | A test can assert a trap class and a package can declare a file that must be rejected with a given code; used by `conformance/` | M | P1 | TI-06 |
| TI-14 | `oak test --lane` and `--opt` | R9 | `oak test --lane native examples/testing` and `--opt 2` run the same tests; results identical or the difference is reported as a lane disagreement | M | P1 | |
| TI-15 | Lane matrix cannot pass vacuously | F11 | A missing or crashing reference is an error; admitted counts are compared with a checked-in floor per lane; stdout is compared; all lanes in CI | S | P1 | #830 |
| TI-16 | Golden workflow | F12 | Tracked binary and dead test removed; `generate_golden --case NAME` and `--check`; a structural diff for JSON stages; one source of truth for case sources; internal stages dropped or moved behind an explicit refactor label | S | P1 | |
| TI-17 | Runner UX | F15 | Summary line and durations; package-relative paths; each configuration error names its flag; `--keep` leaves the binary and prints its path; `BUILT` without a run exits non-zero unless `--allow-unrun` | S | P1 | |
| TI-18 | CI gives every merged change a verdict | F13 | A merge queue or batching so that no `specification` commit lacks a completed run for more than N hours; a slow-test budget (the 77 tests above 60 s) reported per run | M | P1 | |
| TI-19 | Dogfood: standard-library tests in Oak | F16 | Each v1 `stdlib` package has a `*_test.oak` suite run by `oak test` in `stdlib.yml`; the Go e2e tests for it shrink accordingly | L | P1 | TI-06, TI-08 |
| TI-20 | Benchmarks, code coverage, parallel unit tests, fixtures, JUnit | §5.1 | Each ships behind its own flag without changing existing behavior | M each | P2 | TI-07 reservations |

---

## 8. Open questions for the maintainer

1. **Is the clause-less test package a 1.0 surface?** Recommended: no. Require a
   `package` clause for `oak test`; it removes F14 and half of F7.
2. **What identifies a failure: an author's number or a location?** Recommended:
   location by default, optional stable ID for stateful and simulation tests.
3. **Do theorems belong in test files?** Recommended: yes, and both tools must see
   them (TI-03). The alternative is to reject a `theorem` in `*_test.oak` outright;
   today's silent acceptance is the one wrong answer.
4. **Fixed default seed?** Recommended: keep `1` for local runs, have CI pass
   `--seed commit`, and print the seed in the summary.
5. **Is linux/amd64 tier 1?** It is the only platform where the whole suite runs.
   Recommended: either say so, or fund TI-05; do not leave the full suite on a
   platform the promise does not cover.
6. **Which `oak test` flags are in the 1.0 CLI promise?** Recommended: `--run`,
   `--fuzz`, `--sim`, `--list`, `--json`, `--seed`, `--runs`, `--max-bytes`,
   `--timeout`, `--shrink`, `--workers`, `--replay`, `--target`, `--sanitize`, `-v`;
   everything else marked unstable.
7. **Must a second implementation pass the conformance suite before 1.0?**
   Recommended: the suite must exist and the bootstrap compiler must pass it at 1.0;
   the self-hosted compiler passing it is the milestone for the verification track.
8. **Should `oak test` exit 0 when nothing ran (`BUILT`)?** Recommended: no.

---

## 9. Shape of a language conformance suite

**Goal.** A directory of Oak programs with declared expectations, indexed by
specification section, runnable by any implementation through a small driver.

**Layout and directives.**

```
conformance/
  manifest.json                 # language version, levels, target exclusions with reasons
  20-types/11.1-integers/wrap_add_u32.oak
  50-borrowing/07-exclusivity/owner_write_during_view.oak
  ...
```

Each file opens with comment directives, so no file-name grammar has to grow:

```oak
//! spec: 20-types.md#11.1
//! level: run
//! expect: exit 42
//! expect-stdout: "ok\n"
```

```oak
//! spec: 50-borrowing.md#7
//! level: check
//! expect-error: OAK-B0103 at 4:3
```

Levels: `parse` (accept or reject), `check` (accept, or reject with code and
position), `run` (exit status, standard output, or a trap class), `prove` (each
theorem `decided` or `refuted` with a stated witness), `test` (an `import(testing)`
package passes, for standard-library behavior).

**Driver contract** (what a second implementation must provide): compile a file or
package; emit diagnostics as JSON with code, file, line and column; run the result and
report exit status, output and trap class; for `prove`, a JSON verdict per theorem;
for `test`, the `oak_test_host_*` boundary, which then has to be specified as an ABI
rather than as "supplied by the host harness".

**Seeds that exist today.**

- `compiler/testdata/syntax` (84) and its README contract map directly onto `parse`,
  `check` and `run`; `compiler/syntax_productions_test.go` already demands a witness
  per parser production, which is the coverage idea in miniature.
- `compiler/testdata/diagnostics` (44) is the `check` level with code and stage; it
  lacks positions and any parser case.
- `spec/oak` (264 theorems) is the `prove` level, and the most valuable seed: semantic
  laws stated in the language itself.
- `tools/lanes` is already a driver that runs one corpus through eight
  implementations of the back half; the conformance driver generalizes it to the
  front half and to stricter expectations.
- `Table` targets are the right vehicle for numeric vectors produced by another
  implementation (floats, encodings).
- The 1,600 programs in Go tests are the bulk of the material. Most follow the same
  shape (source string, expected exit or error substring), so extraction can be
  mechanical: a one-off tool that rewrites `runExit(t, src, 42)`-style calls into
  files with directives, leaving Go tests only for compiler internals.

**What has to be built.** Stable section anchors in `docs/spec` (814 headings today,
none referenced by a test); a coverage report from `spec:` directives; trap classes at
run time (shared with TI-06); parser negatives; positions in diagnostic expectations;
a per-target exclusion list with reasons, in the manner of `tools/hosttests`.

**Acceptance for 1.0.** The bootstrap compiler passes every case on darwin/arm64,
linux/arm64 and WASI in CI; every frozen row of STABILITY.md maps to at least one
positive and one negative case; the report of uncovered sections is published with the
release.

---

## Outside my scope (evidence for the owning reviewers)

- **C backend:** loop semantics depend on `-std=c99` (F1). An explicit
  `-fno-finite-loops` would make it robust to a future change of dialect.
- **C backend, darwin:** `compiler/testdata/syntax/declarations/section.check.oak`
  fails `oak build` on darwin/arm64 with a raw C compiler error:
  `__attribute__((section(".shared")))` "mach-o section specifier requires a segment
  and section separated by a comma" (`$WORK/lanes-c/*/c.log`). It builds for `wasip1`.
- **C backend:** bounds checks are a bare `__builtin_trap()`; no message, index or
  location reaches the user (F7).
- **asm, darwin:** `TestWriteExecutableDarwinRuns` fails on `macos-15` runners
  (`macho_executable_test.go:523`); a PR branch `sam/darwin-tamper-check` exists.
- **`oak prove`:** counterexamples are spelled two ways and the bit-level one is not
  minimal (F3).
