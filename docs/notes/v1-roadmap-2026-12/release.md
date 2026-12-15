# Targets, CI and releases: what remains

Stream `release`: the road map's workstream R (rows R1 to R6; gates G1, G2,
G3, G4 and G6) and the production plan it builds on
(`docs/notes/production-arm64-wasm-2026-11.md`, gates G1 to G9, rows P0 to
P2), from the review reports `ci-release` (CIR-01 to CIR-24) and
`repo-hygiene-governance` (RH-01 to RH-19). The tree is `specification` @
`98c4b0fb3` (2026-11-30 22:09 UTC), read in the snapshot. GitHub's state
(runs, protection, settings) was read with read-only `gh` calls between
2026-11-30 23:19 and 23:51 UTC; every call answered on the first try.
Nothing was changed and no run was started. Times are UTC.

<!-- Complete. Evidence, raw JSON of every GitHub call, the probe runs
     and the scripts used: roadmap/release-work/ (NOTES.md first). -->

## 1. Finish line

What must hold at v1.0 for this stream. The gates are quoted from the
production plan ("The bar") and the road map (section 3, "Left for v1");
where the words are vague the checkable form follows, taken from the
acceptance criteria of the items the road map cites.

**G1, target CI.** "Tests run on the target's own hardware or engine for
the newest commit of `specification` and in a nightly full run, and a test
gated to that target cannot pass by skipping there." Left for v1: "A green
run of the whole suite on a tier-1 host for every commit, with a per-commit
ledger showing each test passed on some lane." Checkable:

1. Every commit on the default branch has a completed, successful required
   check. Over one week no commit lacks a verdict and the median time from
   entering the queue to the verdict is 60 minutes or less (CIR-02, RH-12).
2. `ARM64 hosts` (the host-gated tests on linux/arm64 and darwin/arm64, and
   the lane matrix on both) is green on the release commit and on
   consecutive nightlies. The reports name three thresholds: three
   nightlies (CIR-05), 14 nightlies (N-07), 20 consecutive pushes (TI-04).
   One has to be chosen (section 5, D7).
3. The whole Go suite, the 13 shards of `ci.yml`, runs on a tier-1 host at
   least nightly and its result gates a tag (TI-05, CIR-17).
4. A per-commit ledger: a script merges the per-test results of every lane
   of one commit and fails when a test has no PASS on any lane, except
   entries listed with a reason (TI-04).
5. A gated test, or a gated subtest, that skips on a host that satisfies
   its gates fails the lane. A test file that the Go tool does not compile
   as a test fails CI (TI-09).
6. Every nightly workflow concludes, and a failed nightly opens or updates
   one tracking issue (CIR-06).
7. The WASI lane runs each corpus program under an engine with
   `--require-execution` (R3).

**G2, agreement.** "The lane matrix (`tools/lanes`) runs in CI, and every
lane that runs a corpus program agrees with the C reference lane." The road
map: "Superseded in strength by G10", which is workstream A's (A18). This
stream owes only that the matrix runs to a verdict on both ARM64 hosts for
every commit that reaches the default branch.

**G3, known failures.** "Every known failure or excluded test is listed
with its reason (`tools/hosttests`), and the list is empty for a release."
Checkable: `excluded` and `knownFailures` in `tools/hosttests/main.go` are
empty; `regressions/ledger.txt` has no entry; the full native solver
workflow, which guards the one exclusion, has passed on both hosts; no test
is red on the release commit; an open issue that names a red test is closed
or listed.

**G4, releases.** "Semver tags, release notes, and checksummed `oak`
binaries for darwin/arm64 and linux/arm64 built from the tag; `oak version`
reports the tag." Left for v1: "Tag, archives for the hosts Q12 decides,
signing if Q13 says so." Row R4 adds: "a commit is qualified before it is
tagged; the pipeline passes end to end; archives for the hosts Q12 names
carry the notices third-party code requires, with attestations; a release
is tied to a completed formal run on its commit." Checkable: Appendix D of
the `ci-release` report, less the items Q12 and Q13 remove.

**G6, hosted runtime.** "What a CLI or service needs: arguments,
environment, exit status, stdio, files, clocks, randomness, and memory
beyond caller buffers, on all three targets (through WASI preview 1 on
Wasm)." Left for v1: "A general file package; Q9 decides whether hosted
programs are in the verified profile at 1.0." The package is S6, the
standard library stream's. This stream owes the evidence: the
hosted-runtime tests run on both ARM64 hosts and fail on a skip (hosted
H4), and file operations run under Wasmtime through the registered WASI
target (WASM-05).

**Rows without a gate of their own.**

- R2: a tier policy, an `oak targets` command, every registered target
  covered by a job or pruned, and a named, tested set of C compilers.
- R3: the WASI artifact contract pinned (feature level, stack size,
  exports), with a test that parses a built module.
- R5: processor names owned by Oak; the freestanding link contract written.
- R6: rulesets on the default branch and on `v*` tags; one required check
  behind a merge queue; a read-only workflow token, actions pinned by
  commit, downloads pinned by digest; secret scanning, push protection,
  private vulnerability reporting and a `SECURITY.md`; no tracked build
  output; written rules for agents and a claim mechanism.
- Of G5 (compatibility), the part these two reports raised: committed API
  snapshots compared in CI, release notes from a checked-in file, a written
  change process (CIR-13, RH-14; the road map's L10), and the Go packages
  moved under `internal/` or declared outside the promise (CIR-14; T7).

**By release** (road map section 5):

- `v0.1.0`: "Host tests pass on both ARM64 hosts; the commit is qualified
  before it is tagged." R4 and R6 "as far as the tag needs them (Q17,
  notices, tag protection)". "Release notes list the confirmed findings of
  this review as known failures."
- `v0.2`: G1, G2 and G3 hold (with G10 to G13, which are not this
  stream's).
- `v0.5`: the rest of R (R2, R3, R5, what is left of R4 and R6) and G6.
- `v1.0-rc`: every gate, on a candidate used for one cycle.

**Explicitly after 1.0.** amd64 beyond the tier Q12 gives it, RV64, the
freestanding boards, WASI preview 2 and a package registry (road map
section 1). From the two reports, each marked as addable after 1.0: a
Homebrew tap, an install script and a version manager (CIR-24); nightly
builds for users; cross-target networking archives; a prebuilt native
solver in the archive (CIR-23); a command that prints the notices of what
`oak build` links; migration tooling for deprecations. The history is not
rewritten (repo-hygiene question 5). The project carries no license file
(`e7d4dba0`); nothing here changes that.

## 2. Where it stands at `98c4b0fb3`

The machinery exists and gives no result. There is a workflow for every
gate (31 files), the release pipeline has passed three rehearsals on both
hosts, the archives carry the notices of what they contain, and this week
a contributing guide, a change log and an install guide landed. But hosted
CI no longer judges the branch: 646 commits have landed since the last
green `CI` run (three of them got a verdict, each red, 9 to 24 hours
after the push) and 201 since the last verdict of any workflow, and each
workflow's push slot on the branch is held by a run that has waited as
long as 40 hours for a runner. Nothing blocks a merge or a tag: there is
no branch protection and no ruleset, and no repository setting has
changed since the review. What checks a change today is one session's gate on the owner's
machine. `v0.1.0` is not tagged; of what it needs, the name (Q17), the
basis of the Arm-derived tables (Q18), a qualified commit and tag
protection are missing.

**Counts.** 58 items listed: the 6 rows of workstream R, 3 rows of the
production plan (P0 to P2), the 43 items of the two reports, and 6 that
neither has. Done 1, partly 21, open 27, decision 9, obsolete 0, not
determined 0. Parts of other reports' items that could not be determined
are in section 8.

**The gates.**

- G1, target CI: not met. No commit after `a4c367d8f` has a verdict from
  any workflow; `ARM64 hosts` has been green once in 634 runs on the
  branch; the whole suite has never run on a tier-1 host in CI; no ledger
  exists.
- G2, agreement: the lane matrix is in CI on both ARM64 hosts (#830) and
  has never finished a run. G10 supersedes it.
- G3, known failures: the lists are nearly empty (one exclusion, no known
  failure, an empty corpus ledger), but four tests were red at the
  snapshot and in no list, and the workflow that guards the exclusion has
  never finished.
- G4, releases: not met. No tag and no release. Three green rehearsals,
  the newest 578 commits behind the snapshot and older than the notices
  step.
- G6, hosted runtime: as the road map states it. The evidence this stream
  owes is open: the hosted-runtime tests run on x86-64 only (hosted H4
  reproduces at `712782a3`), and no test does file operations under
  Wasmtime through the registered target.

### 2.1 CI today, workflow by workflow

**Nothing blocks a merge.** `gh api
repos/SCKelemen/oak/branches/specification/protection` answers 404 "Branch
not protected"; `gh api repos/SCKelemen/oak/rulesets` answers `[]`; there
are no tags, no releases and no environments. The default workflow token is
read-write and may approve pull requests; any action is allowed and commit
pinning is not required; secret scanning, push protection, Dependabot
updates and private vulnerability reporting are off. All of this is as the
review found it on 2026-11-29.

**A verdict comes 9 to 24 hours late, to about one commit in two
hundred.** Read at 23:19:

| Fact | Evidence |
| --- | --- |
| The last 400 runs on `specification` cover 82 minutes and 22 commits: 353 cancelled, 22 skipped, 22 pending, 3 queued, none succeeded, none failed. | `gh run list --branch specification --limit 400` |
| The brief's 30-run listing: 20 runs pending for `8b72edf9a`, and for `3031e6320`, pushed 40 seconds earlier, 9 cancelled and 1 skipped. Repeated at 23:51: 29 runs without a conclusion and 1 skipped, for two newer commits. | `gh run list --limit 30 --json name,conclusion,headSha,createdAt` |
| 49 runs on `specification` are queued without a runner: 20 from pushes, 24 scheduled, 5 dispatched. A queued push run holds its workflow's one push slot, so every later push waits behind it and is replaced by the next. The `ARM64 hosts` slot has been held since 2026-11-29 06:44 (40 hours), the `CI` slot since 2026-11-30 09:32 (its 16 jobs have had no runner for 14 hours). | `gh run list --status queued`; `gh run view 46390123611` |
| The newest `CI` verdict is a failure on `8db8151d2`, pushed 2026-11-29 09:58 and concluded 2026-11-30 09:32. Its shards ran within five hours and three failed in their tests (`compiler-rest-a-m`, `compiler-rest-n-z`, `e2e-a-j`); the four three-second aggregate jobs then waited 18 to 19 hours for a runner. | `gh run view 46250019658` |
| The newest `CI` success is `ccdd88def`, pushed 2026-11-28 22:27. 646 commits have landed since; `CI` judged three of them, each red (`b65698694`, the nightly on `7302ac35f`, `8db8151d2`). | `gh run list --workflow ci.yml --status success`; `git rev-list --count` |
| The newest commit with a verdict from any workflow is `a4c367d8f` (pushed 2026-11-29 22:45; its one verdict arrived 24 hours later). 201 commits have landed since. | newest success and failure of each workflow |
| `ARM64 hosts`: 634 runs on `specification`, 1 success (`8412ee9a4`, 2026-11-28, before the lane matrix was added), 7 failures, the rest cancelled or waiting. The lane matrix job (#830) has never reached a verdict. | `gh api .../workflows/arm64-hosts.yml/runs` |
| Nightlies: 46 scheduled runs ever. The night of 11-29 ran: 14 green, 7 red (`ARM64 hosts`, `CI`, `Formal Verification`, `SPSC ring safety`, `Temporal library proofs`, `Standard library`, `Core Wasm and browser compiler`), the native solver never started. The night of 11-30 has not started: 23 queued, 1 pending, 20 hours on. No issue records a red nightly: the newest issue is #576 of 2026-09-17. | `gh api .../actions/runs -f event=schedule` |
| The first 100 queued runs repository-wide are pull-request runs created in the last ten minutes: pull requests take the runners that the branch's runs wait for. | `gh run list --status queued --limit 100` |

Runners are still assigned, about a day late: four workflows concluded
between 21:08 and 22:41, each on a commit pushed a day before. The cause
is demand: a push that no path filter narrows
starts 63 jobs (6 on macOS) and up to 77 when the filters match; 437
commits reached the branch on 2026-11-29 and 171 on 2026-11-30 before the
snapshot (124 of those through pull requests, each of which ran the matrix
once more for every update); and the review measured a ceiling of 40
concurrent jobs, 5 on macOS. The policy "a started
push run finishes, one pending run per workflow" assumed a started run gets
runners; it does not.

**What stands in for CI.** The fix effort's gate, run by hand on the
owner's machine before each merge it makes (`fixes/LEDGER.md`): the whole
`./compiler` package in shards (2,220 tests, 5,940 s at the last run), the
other packages and root tests by filter, the goldens, the regression corpus
in strict mode, and a differential of what 1,193 reviewers' programs return
before and after. It covers the merges of one session. Direct pushes and
the other sessions' merges pass through nothing: on 2026-11-30 a direct
push (`211de423`) turned two root tests red
(`TestProveEndsTheSolverOnASignal`, `TestProveTimeout`), another
(`5358599f`) added four rows to `STABILITY.md` that
`TestSourceSurfaceInventoryHasStrongestEvidenceLane` had no entry for, and
both were found by the next local run, hours later.

**The workflows.** 31 files (29 at the review; `fuzz.yml` and
`sanitizers.yml` are new). "Verdict" is the newest success or failure on
`specification`, with the date the commit was pushed. No workflow uses a
secret. "PR" says when the workflow reports on a pull request, which is
what a required check needs.

| Workflow (file) | Runs | Hosts | Needs | Events | PR | Newest verdict |
| --- | --- | --- | --- | --- | --- | --- |
| CI (`ci.yml`) | 13 shards of the Go tests under the race detector (`compiler_shards.py`, `package_shards.py`: every test in exactly one shard); the regression corpus with every lane required, in `packages-rest`; cross targets under QEMU; RV64 and AArch64 atomic lowering; the memory-model litmus tests under Herd; four aggregate jobs that keep old check names | `ubuntu-latest` (x86-64), `ubuntu-24.04` | Java and a TLC jar fetched from `releases/latest`, a RISC-V GCC, Zig 0.15.1, QEMU, opam and Herd at a pinned commit | push, PR, nightly | always | red, `8db8151d2` (11-29); green last on `ccdd88def` (11-28) |
| ARM64 hosts (`arm64-hosts.yml`) | The host-gated tests that `tools/hosttests` finds (a gated top-level test that skips on its own host fails; a subtest skip is only printed), the solver corpus with nine native functions, and the lane matrix `tools/lanes --require` | `ubuntu-24.04-arm`, `macos-15` (four shards, two at a time) | Node 22, Zig 0.15.2 | push, PR (no lane matrix on a PR), nightly | always | red, `87d00fdfe` (11-29 nightly); green once, `8412ee9a4` |
| Sanitizers (`sanitizers.yml`) | The sanitizer recipe, the `--sanitize` command lines, the threaded rings under ThreadSanitizer, the corpus's sanitize lane; nightly, every standard-library end-to-end program under ASan, UBSan and the elision audit | `ubuntu-24.04-arm`, `macos-15` | clang and its runtimes | push and PR only when 13 paths change; nightly | when paths match | red, `5b0e00f7` (11-29); never green on any branch |
| Core Wasm and browser compiler (`wasm.yml`) | Wasm bytes under Node, the browser compiler in Chrome, two fuzzers for 20 s, the WASI solver with fuel and memory budgets under Wasmtime, the `wasip1` target with `tools/lanes --lanes c,wasip1 --require-execution`, solver backend agreement | `ubuntu-24.04` (x86-64); one job on `ubuntu-24.04-arm` | Node, Zig 0.15.2, Wasmtime 51 (no checksum), Chrome, Deno through npm | push, PR, nightly | always | red, `75155d32` (11-29); green last on `8412ee9a4` |
| Standard library (`stdlib.yml`) | Generated-table drift, about 45 groups of library tests and `oak test` runs, five race shards that repeat `ci.yml`'s, the sync and CRDT TLA+ models under TLC and Apalache | `ubuntu-latest` | Java, TLC, Apalache | push, PR, nightly | always | red, `a16dd9db` (11-29); green last on `b3da74ac` (11-28) |
| Formal Verification (`formal.yml`) | SAT model and LRAT kernel soundness, verifier entry provenance, native image gates, and `lake build` of the whole Lean library with no cache | `ubuntu-24.04` | Lean through elan 4.2.2 (no checksum) | push, PR, nightly | always | red, `5d693cd7` (11-29); green last on `639a30f1` |
| Formal Verification (Sail) (`formal-sail.yml`) | Sail bridges and oracles, Arm Lem traces, the RV64 bridge against the Sail export (300-minute limit) | `ubuntu-24.04` | Sail, opam, Lean, pinned commits and checksums | push when one of 67 listed paths changes; every PR; nightly | always | green, `bc5e2117` (11-29) |
| Oak testing tools (`testing.yml`) | The test runner under the race detector, `oak test` on four example sets, `oak prove examples/testing`, a libFuzzer harness, three Go fuzzers | `ubuntu-latest` | clang | push, PR, nightly | always | red, `75155d32` (11-29); green last on `65de20dc` |
| Front-end fuzzing (`fuzz.yml`) | `FuzzScan`, `FuzzLayout`, `FuzzParse`, `FuzzCheck`: 90 s on a push, 20 minutes nightly | `ubuntu-latest` | nothing | push, PR, nightly | always | green, `7f50ad29` (11-29) |
| Golden File Verification (`golden.yml`) | `go run cmd/verify_golden/main.go` | `ubuntu-latest` | nothing | push, PR, nightly | always | green, `f0fa0775` (11-29) |
| Checkpoint application (`checkpoint.yml`) | Builds and qualifies the Checkpoint example as native and WASI archives, with an upgrade from the previous revision | `macos-15`, `ubuntu-24.04-arm` | Zig, Node, the Wasmtime Python package | push, PR, nightly | always | green, `75155d32` (11-29) |
| Kernel-checked bitwise bundle (`checked-bitwise-bundle.yml`) | Required-test inventories and the Lean-checked bundle admission | `ubuntu-24.04` | Lean 4.33.1 archive with a checksum | push, PR, nightly | always | green, `fa8fafe2` (11-29) |
| Kernel-checked complete-image bundle (`checked-image-bundle.yml`) | The same for complete images, and the self-hosted producers | `ubuntu-24.04` | Lean archive, cgo | push, PR, nightly | always | green, `a82e3b37` (11-29) |
| Source to complete image parity (`source-image-parity.yml`) | Source, Wasm and executable image parity with its auditor | `ubuntu-24.04` | Lean through elan | push, PR, nightly | always | green, `75155d32` (11-29) |
| ARM64 Conditional Branch Proofs (`arm64-conditional-proofs.yml`) | Six Lean modules and the matching Go tests | `ubuntu-24.04` | Lean through elan | push, PR, nightly | always | green, `a4c367d8f` (11-29), the newest commit with any verdict |
| Crypto foundation (`crypto.yml`) | `TestE2ECrypto*` vectors; Tamarin models | `ubuntu-latest` | Tamarin and Maude with checksums | push, PR, nightly | always | green, `75155d32` (11-29) |
| Oak libraries (`oak-libraries.yml`) | `TestE2EOakLibraries`, `make -C lib/net test` | `ubuntu-latest` | cgo | push, PR, nightly | always | green, `928c07a5` (11-29) |
| SPSC ring safety (`rings.yml`) | Ring runtime and borrow tests; the ring Lean model | `ubuntu-24.04` | Lean through elan | push and PR when paths match; nightly | when paths match | green, `75155d32` (11-29) |
| Temporal library proofs (`temporal.yml`) | Time extraction drift, Lean laws, calendar correspondence | `ubuntu-24.04` | Lean through elan | push and PR when paths match; nightly | when paths match | green, `244807d2` (11-29) |
| Invariant synthesis (`invariant-synthesis.yml`) | `TestSynthesis*` under the race detector | `ubuntu-latest` | nothing | push and PR when paths match; nightly | when paths match | green, `d29fc44c` (11-29) |
| Bounded protocol model checking (`model-check.yml`) | The Stateright model: format, clippy, tests, a report | `ubuntu-24.04` | Rust 1.91.1 | push and PR when `spec/stateright` changes; nightly | when paths match | green, `5f4e1ecb` (11-29 nightly) |
| JSON benchmark smoke (`json-benchmark.yml`) | JSON benchmark against simdjson, with and without sanitizers; uploads numbers, no threshold | `ubuntu-latest`, `macos-15` | simdjson at a pinned commit | push and PR when paths match; nightly | when paths match | green, `d1b3053a` (11-29) |
| Standard library benchmark smoke (`stdlib-benchmark.yml`) | Library benchmarks, with and without sanitizers; no threshold | `ubuntu-latest`, `macos-15` | nothing | push and PR when paths match; nightly | when paths match | green, `615a817b` (11-29) |
| API snapshots (`api-snapshot.yml`) | `TestAPISnapshot*`: the snapshot mechanism, not a baseline | `ubuntu-latest` | nothing | PR only | always | none on the branch by design |
| Generalization safety (`generalization.yml`) | The type checker under the race detector, the generic ring test, `gofmt` of a file list | `ubuntu-latest` | nothing | PR only | always | none on the branch |
| Freestanding SIMD (`no-neon.yml`) | Scalar and NEON lowering, the golden corpus | `ubuntu-latest` | clang | PR only | always | none on the branch |
| Resource boundary regressions (`resource-boundaries.yml`) | Region, custody and resource-flow tests under the race detector | `ubuntu-latest` | nothing | PR only, when paths match | when paths match | none on the branch |
| Full native solver (`native-solver.yml`, `native-solver-host.yml`) | On each ARM64 host: one test binary, 32 verification shards of up to 340 minutes, then the unrestricted solver on the agreement corpus | `ubuntu-24.04-arm`, `macos-15` | caches of verdicts between jobs | nightly, dispatch | never | never green; 5 runs queued, the oldest since 2026-11-28 |
| Release (`release.yml`) | Builds and qualifies both archives, compares the two WASI solvers, drafts a release for a tag | `macos-15`, `ubuntu-24.04-arm`, `ubuntu-latest` | Zig, Node; `contents: write` in the publish job only | a `v*` tag, dispatch | never | green rehearsal on `65de20dc1` (11-29); one queued since 2026-11-30 15:47 |
| Verification experiment (`verification-poc.yml`) | The solver experiment against Lean, TLC and other tools | `ubuntu-24.04` | a commit message with `[verify-poc]` | push (skipped without the marker), dispatch | never | skipped on every push |

**What would make a red run block a merge.** The same four things for
every workflow, and none exists today:

1. A ruleset on `specification` that refuses a direct push and requires
   named checks (CIR-01, RH-04). A check on a commit that is already on the
   branch can block nothing, and 47 of the 171 commits of 2026-11-30 carry
   no pull-request number.
2. A check that reports on every pull request. The 19 workflows marked
   "always" do. The 8 marked "when paths match" report nothing when the
   filter excludes the change, and a required check that never reports
   holds a pull request forever; the lane matrix, the nightly-only
   sanitized library and the native solver never run on one. Hence one
   aggregate job that depends on every gating job and is the only required
   check (CIR-03); `ci.yml`'s four aggregate jobs and
   `arm64-hosts.yml`'s `macos-result` are the pattern, kept for a
   protection that was never configured.
3. Runners. A required check that waits a day is a closed branch. Either
   the matrix a pull request starts shrinks to what the account can run
   (a fast lane on the pull request, the full matrix once per batch in a
   merge queue: CIR-02, RH-12), or capacity is added (CIR-22), or both.
   Whether a merge queue is available to a repository owned by a personal
   account was not confirmed by either reviewer or here.
4. A green baseline. The newest verdicts of `CI`, `ARM64 hosts`,
   `Sanitizers`, `Standard library`, `Formal Verification`, `Core Wasm and
   browser compiler` and `Oak testing tools` are red, on commits two days
   old. A required check that is red on the base closes the branch too.

### 2.2 The first tag, `v0.1.0`: what it needs and what exists

The road map (section 5): "Host tests pass on both ARM64 hosts; the commit
is qualified before it is tagged, because a pushed tag is a permanent Go
module version." Content: "R4 and R6 as far as the tag needs them (Q17,
notices, tag protection). Release notes list the confirmed findings of this
review as known failures." `docs/RELEASING.md` ("Before tagging") and the
items the hygiene report marks as preceding the first tag add the rest.

| Need | Exists at `98c4b0fb3` | Missing |
| --- | --- | --- |
| A decided name and module path, because the tag fixes both (Q17; RH-08, RH-09) | `go.mod` says `github.com/SCKelemen/oak`; the editor extension's publisher is `oak-lang` | The owner's decision, dated, in `docs/`; ownership of the `oak-lang` identifiers confirmed |
| A recorded basis for the tables generated from Arm's XML (Q18; RH-03) | A doc comment in `asm/internal/isagen/main.go`: "Only these derived facts are written" | `docs/third-party.md`; the regeneration test still skips (`asm/isa_xml_test.go:106`) |
| Notices in the archives for the third-party code they carry (RH-01) | Done: `tools/notices` with its test, run by `build-release.sh`; `THIRD-PARTY-NOTICES.txt` and `licenses/` asserted by `qualify-release.sh`; `stdlib/notices/` for fdlibm and musl (#856, `6c84be104`) | A hosted rehearsal that includes it: the three green rehearsals predate #856 |
| Notices kept in source derived from third parties (RH-02) | `stdlib/math.oak` and `MathExtracted.lean` carry the Sun notice | `spec/sail/arm_primitives.sail` (no BSD-3-Clause-Clear text), the generated Sail-to-Lean output, 442 decoder batch files, `asm/rv64_encodings_gen.go` (names its source, not its license) |
| A qualified commit: `CI`, `ARM64 hosts` and `Checkpoint` green on it (`RELEASING.md`) | `Checkpoint` green on `75155d32`; `ARM64 hosts` green once, on `8412ee9a4` | No commit has all three. The newest `CI` and `ARM64 hosts` verdicts are red |
| Host tests pass on both ARM64 hosts | Linux/arm64 and all four Darwin shards passed on `8412ee9a4` (2026-11-28) | The newest verdict (nightly, `87d00fdfe`) failed on linux/arm64 and on Darwin shards 0, 1 and 3; nothing has run since |
| The pipeline passes end to end | `release.yml`, `build-release.sh`, `qualify-release.sh`; three green rehearsals on both hosts (`9b5b5502`, `28922ab9`, `65de20dc1`); a rehearsal on `3d88ca81f` queued since 2026-11-30 15:47 | A rehearsal of the commit to be tagged (the newest green one is 578 commits behind the snapshot). The publish job has never run: no tag has been pushed |
| The commit is qualified before the tag (CIR-08) | A rehearsal mode (`workflow_dispatch` without a tag) and its section in `RELEASING.md` | A rule: `RELEASING.md` does not require a green rehearsal of the same commit and does not say a tag is never moved; the workflow accepts any tag |
| Archives with checksums for darwin/arm64 and linux/arm64 | `oak-<version>-<host>.tar.gz` with `oak`, `oak-libs/<os>/arm64/liboaknet.a`, `solver.wasm`, the notices; `SHA256SUMS`; the two hosts' WASI solvers compared byte for byte | Signing (Q13), attestation (RH-17), a reproducible tarball (CIR-19): none is a condition of `v0.1.0` in the road map |
| Tag protection (CIR-01, RH-04) | Nothing: `rulesets` is `[]` | A ruleset that restricts who creates `v*` tags |
| Release notes that list the review's confirmed findings as known failures | `CHANGELOG.md` with an `[Unreleased]` section (`c11b6402`); the three re-run notes | A notes file for the tag; `release.yml` still passes `--generate-notes`, which lists merged pull requests only. The list to carry: 27 findings reproduce, 21 are fixed in part, 1 was not run |
| The lists of `tools/hosttests` empty, or each entry named in the notes | `knownFailures` is empty; `excluded` holds `TestOakShellAgreesNative`; `regressions/ledger.txt` is empty | The exclusion named in the notes, or the native solver workflow green (it has never finished) |
| A tree fit to publish for good (RH-07) | `.gitignore` as at the review | Eight tracked build outputs, 8.1 MB, still in the tree and so in the module zip: `repro`, `repro2`, `repro3`, `main`, `k`, `variants`, `cmd/generate_golden/generate_golden`, `experiments/verification-poc/tools/tla2tools.jar` |
| A release build no third party can alter (RH-05, CIR-09) | A read-only token at the top of `release.yml`, write in the publish job only, draft-only publication | `mlugg/setup-zig@v2`, a movable tag, runs in the job that builds the archive; build and qualification share a job; the Go cache is restored |
| A way to report a vulnerability on the day of the release (RH-06) | Nothing | `SECURITY.md`; private reporting is off |

### 2.3 The whole suite, and what a per-commit ledger would take

**The suite.** `go run ./tools/localtest` builds each test binary once and
runs the tests in parallel chunks. The one whole-suite run on record
(`c10b3d3e`, 2026-11-30, `--jobs 8 --timeout 40m`): 1 h 09 m at a load
near 40, 5,624 tests pass, 14 fail or do not finish, each known. The
`./compiler` package alone is 2,220 tests and took 5,940 s in shards at the
last gate run. No lane runs all of it:

| Lane | Runs | Cannot run |
| --- | --- | --- |
| The owner's machine, darwin/arm64 | Everything that needs only Go, a C compiler and Zig | Lean-backed tests without a built `spec/lean/.lake`; Linux programs (the ELF lanes build only); WASI programs (no Wasmtime); QEMU targets; TLC (no JVM); the Linux half of `required_backend_tests.py --check` (`./bitwisecheck` lists two tests of a file built only on Linux) |
| `ci.yml`, x86-64 Linux, race detector | All 13 shards | Every test gated to arm64, to macOS or to the Objective-C runtime: about 10% skip (road map, G1) |
| `arm64-hosts.yml`, linux/arm64 and darwin/arm64 | Only the host-gated tests (312 at `712782a3`) and the lane matrix | The rest of the suite, about 19 tests in 20; the hash, crypto and hosted-runtime tests carry no host gate and so are not selected (hosted H4 reproduces at `712782a3`; `crypto.yml` has no arm64 leg) |
| `formal*.yml`, `rings.yml`, `temporal.yml` and others, x86-64 | Lean-, Sail-, TLC- and Tamarin-backed tests | Anything on arm64 |

**A ledger does not exist.** No script merges results across lanes.
`tools/localtest` keeps timings and failures and prints one count for
"passed or skipped"; `compiler_shards.py` and `package_shards.py` do not
write per-test results; `tools/hosttests` reads `go test -json` and fails a
top-level skip but only prints a subtest skip.

**What it would take** (TI-04's criterion: merge the results of every lane
of a commit, fail when a test has no PASS anywhere, except entries listed
with a reason):

1. One result format from four producers: `compiler_shards.py`,
   `package_shards.py`, `tools/hosttests` and `tools/localtest` each write
   `go test -json` events, or a reduction of them (package, test, pass,
   fail or skip, seconds), to a file named by commit and lane. S.
2. A lane identity in each file: host, race or not, which tools were
   present (Lean, TLC, QEMU, Wasmtime, Zig), the commit, and for a local
   run whether the tree was clean. S.
3. The inventory to compare against: `go test -list` per package, which
   both shard scripts already compute to check their shards. S.
4. A place to keep the files by commit. In CI: an artifact per job and a
   final job that fetches the artifacts of every workflow run of the
   commit. For local lanes: the same file, attached to the pull request or
   kept in a notes ref. This is the part that needs a decision (D8). S to
   M.
5. One exception list with reasons, replacing three: `excluded` and
   `knownFailures` in `tools/hosttests`, `regressions/ledger.txt`, and the
   red list the fix effort keeps by hand. This is G3's list, and it is
   empty for a release. S.
6. A subtest that skips where its gates hold becomes a failure, with an
   allowlist for tests that choose a path by host. **Partly landed:** the
   compiler ledger keeps subtest results and
   `.github/scripts/ledger_required_subtests.json` names the v1-critical
   subtests the x86 merge must observe passing; per-lane host-gated
   enforcement remains. S.
7. The first merged ledger will name tests that pass on no lane. Their
   number is unknown; the review found 64 tests that never ran. Emptying
   that list is the real cost. M.
8. "Per commit" has to mean "per batch". A full run is about 700
   runner-minutes on hosted runners, or 70 minutes of the owner's machine.
   At 171 to 437 commits a day neither gives one per commit; a merge queue
   that runs the full matrix once per batch does (CIR-02), and a commit
   inside a batch inherits the batch's ledger.

Items 1 to 6 are small and need no hosted runner: the local lane and the
x86-64 lane already produce everything but the file. Items 7 and 8 are R1.

## 3. Remaining work

An ID of the form `R1/CIR-05` is an item of a report under the road-map row
that cites it; `B3/CIR-11` is an item of these two reports that the road
map files under another stream's row; a bare `CIR-17` is cited by no row.
An `-x` ID is an item neither the road map nor the two reports has, with
the reason in its Source cell. "The report's" in the Acceptance column
means the criterion in section 7 of that report, unchanged. Items of other
reports that the R rows cite (TI-04, TI-05, TI-09, N-07, crypto C6, hosted
H4, targets T4 to T7, T9, T10, CB-12, WASM-02, WASM-05, FE-6) are named
inside the R rows and inventoried by the streams that hold those reports.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| R1 | Green CI on tier-1 hosts for every commit, darwin included, the whole suite on one of them, and a per-commit ledger; nightlies that run and report; a guard against tests that silently do not run | road map R1 | PARTLY | Exists: the host-gated tests and the lane matrix on both ARM64 hosts, sanitizers, fuzzing, nightly triggers. Missing: a verdict (section 2.1); the whole suite on a tier-1 host (TI-05: no workflow runs the shard scripts on arm64); the ledger; a failure for a subtest that skips on its own host; a guard against dormant test files (TI-09); arm64 legs for the hash, crypto and hosted tests (C6, H4); a private verifier cache in each CI job (N-07); a report from a red nightly | M | D1, D2; R6 | The seven points under G1 in section 1 | — |
| R1-x1 | Free the hosted queue and get one verdict on the tip | Not in the road map. Nothing else in R1 can be observed until a run finishes | OPEN | Cancel the 49 runs queued on `specification` (the oldest has held its slot since 2026-11-28) and the superseded pull-request runs, then hold pushes until one `CI`, `ARM64 hosts` and `Checkpoint` run on the tip has finished: about an hour of jobs once runners are free (the lane matrix has never run to its end, so its time is not known) | S | The owner: it pauses every session's pushes | `gh run list --branch specification --status queued` is empty and the tip has a `CI` and an `ARM64 hosts` conclusion | — |
| R1-x2 | No test red on the tip that is in no list | G3's state in the road map: "several compiler-package tests are red on the tip" | PARTLY | Red at the snapshot: `TestProveEndsTheSolverOnASignal` and `TestProveTimeout` (root, since `211de423`); `TestNativeShapesSearchElidesGuards` and `TestSourceSurfaceInventoryHasStrongestEvidenceLane` (compiler; the second fixed by #1180 after the snapshot); `TestOakShellAgreesNative/adts.oak` never finishes and is the one exclusion in `tools/hosttests`. Load-sensitive: `TestE2ERingsThreaded`, `TestE2ERingsThreadSanitizer`, `TestOakCNFGatesCompiled`. Issues #541 and #576 name red tests and are open | S each | — | A whole-suite run on the tip fails nothing outside the exception list; the two issues are closed or listed | #1185 (`sam/prove-signal-fixture`); `sam/prove-page-probe` in another session |
| R1/CIR-04 | Remove duplicate and unfiltered work | `ci-release` F11 | PARTLY | Done: notes-only pushes skip 12 workflows. Left: `stdlib.yml`'s five race shards repeat `ci.yml`'s (75 runner-minutes); `ci.yml`, `formal.yml`, `fuzz.yml` and `golden.yml` run on documentation-only changes; `formal-sail.yml` is unfiltered on pull requests (66 runner-minutes); `lake build` has no cache (42 minutes) | S | — | The report's: no `package_shards.py` in `stdlib.yml`; documentation-only changes start no test job; Sail filtered on pull requests; `.lake` cached; a full run at 560 runner-minutes or less | — |
| R1/CIR-05 | Make darwin/arm64 green | `ci-release` F3 | PARTLY | Done: four shards, the memory bound, the signature fallback, one green run. Left: the newest verdict is red on both hosts (`TestE2ENativeSelectAtComputedIndexProven`, `TestE2ENativeStage2AllocTableProven`, `TestE2ENativeDarwinExecutable`, `TestE2ENativeNestedZeroingLoopProven` at `87d00fdfe`; the local whole-package run on darwin/arm64 at the tip passes all four); a green run on the tip and on consecutive nightlies | M | R1-x1, R1-x2 | `ARM64 hosts` green on the newest default-branch commit and on three consecutive nightlies; no shard over 30 minutes | Another session: native validation and the red tests on the tip |
| R1/CIR-06 | A nightly that reports | `ci-release` F4 | OPEN | One night ran, 7 of 21 workflows red, and nothing recorded it; the next night has not started; the native solver nightly (68 jobs, shards of up to 340 minutes) has never started on its schedule | S | R1/CIR-05, D2 | Three consecutive scheduled runs of every nightly conclude; a failed nightly opens or updates one issue; the native solver finishes within 6 hours or runs weekly | — |
| R1-x3 | The per-commit ledger | Road map R1 and G1 name it; its item, TI-04, is in the testing report | OPEN | Section 2.3: one result format from four producers, a lane identity, the inventory, a store by commit, one exception list, subtest skips; then empty the list of tests that pass on no lane | S for the six pieces, M to empty the list | D8 for the store; R6/CIR-02 for "per batch" | A script merges the results of every lane of a commit and fails when a test has no PASS on any lane, except entries listed with a reason | — |
| R1-x4 | The CI inventory check runs on the owner's machine | Fix ledger, 2026-11-30: `required_backend_tests.py --check` fails on macOS because `./bitwisecheck` lists two tests of a file built only on Linux. Needed while the local gate is the only gate | OPEN | Select by build constraint, or list the tests per host | S | — | `python3 .github/scripts/required_backend_tests.py --check` passes on darwin/arm64 and on Linux | — |
| R2 | A tier policy, `oak targets`, every registered target either covered or pruned, and a named, tested set of C compilers | road map R2 (targets T4, T9; CB-12) | PARTLY | Done: a processor spelled for each driver (#1095); one C dialect list (#868). Left: no `oak targets` command and no tier in the target registry; `docs/targets.md` is written by hand and dated 2026-10-06; no statement of supported C compilers in `STABILITY.md` | M | Q12, Q10 | T4: `oak targets --json` lists tier, routes and driver for each target, and the document is generated from it and checked in CI. CB-12: compilers named with versions, the corpus run with each | — |
| R3 | The WASI artifact contract pinned: feature level, stack size, exports | road map R3 (WASM-02, WASM-05) | OPEN | No WASI stack or feature flag in `toolchain/*.go` (its `-mcpu` lines are for processors); no test parses a built module. Beside it: the `wasip1` lane runs in CI with `--require-execution` under Node and the WASI tests of `wasm.yml` run under Wasmtime; no test does file operations in a preopened directory | M | Q10 | WASM-02: a test asserts the initial pages, the stack pointer, the export set, imports limited to `wasi_snapshot_preview1` and the instruction baseline; `90-backend.md` section 2a records it | — |
| R4 | Releases: a commit is qualified before it is tagged; the pipeline passes end to end; archives for the hosts Q12 names carry the notices third-party code requires, with attestations; a release is tied to a completed formal run on its commit | road map R4 | PARTLY | Done: the notices. Left: every other clause (rows below); no linux/amd64 archive (targets T5, Q12); `release.yml` looks at no formal run (FE-6) | M | Q12, Q13, Q17 | G4 in section 1 | A rehearsal queued on `3d88ca81f` |
| R4/CIR-07 | The release pipeline passes end to end | `ci-release` F5 | PARTLY | Three green rehearsals on old commits. Left: a rehearsal of the candidate, the first to include the notices step; a tag that yields a draft with two archives and `SHA256SUMS`. The report asks for `v0.1.0-rc.1` first; a pushed tag is a Go module version for good, so which tag comes first is D10. The publish job has never run | S | R1-x1; Q17 | The report's | The rehearsal on `3d88ca81f`, queued since 2026-11-30 15:47 |
| R4/CIR-08 | Qualify before tagging | `ci-release` F6 | OPEN | `RELEASING.md` to require a green rehearsal of the same commit and to say a tag is never moved; `release.yml` to refuse a tag whose commit has no successful rehearsal | S | R4/CIR-07 | The report's | — |
| R4/CIR-09 | Harden the release path | `ci-release` F8, F9 | PARTLY | Done: the notices file. Left: the eight `uses:` of `release.yml` pinned by commit; build and qualification in separate jobs; no restored cache in the build; an environment with a required reviewer on the publish job; an attestation; a bill of materials | M | R4/CIR-07 | The report's | — |
| R4/RH-08 | Decide the name and reserve its identifiers | `repo-hygiene` F6 | DECISION | Q17 | S, or L for a rename | — | A dated decision in `docs/`; one package identifier everywhere; the Homebrew conflict in the install guide | — |
| R4/RH-09 | Decide the install path | `repo-hygiene` risk 2 | DECISION | D9, the module path; then `RELEASING.md` says a tag is a release for Go users and is never moved | S | Q17 | `go.mod` carries the chosen path; a rehearsal is recorded for the tagged commit | — |
| R4-x1 | Release notes for `v0.1.0` that list the review's confirmed findings as known failures | Road map section 5, the `v0.1.0` row. No item covers it | OPEN | A checked-in notes file made from the three re-run notes (27 findings reproduce, 21 are fixed in part, 1 was not run) and the exclusion in `tools/hosttests`; `release.yml` to pass it with `--notes-file` where it passes `--generate-notes` | S | R1-x2 for the list of red tests | The draft release for the tag carries the file's text | — |
| R5 | Processor names owned by Oak; the freestanding link contract written | road map R5 (targets T6, T7, T10) | PARTLY | Done: #1095 spells a processor for each driver and refuses one a driver cannot be told. Left: Oak's own names (Q33). T7 and T10: section 8 | M | Q33 | T6: for each target and driver present, the object's flags equal the target profile. T7: the specification lists every symbol a freestanding link needs | — |
| R6 | Repository protection and process: rulesets for the default branch and `v*` tags; one required check behind a merge queue; a read-only workflow token, pinned actions and digest-pinned downloads; security features on and a security policy; tracked build outputs removed; rules for agents and a claim mechanism | road map R6 | PARTLY | Of its six clauses only a contributing guide exists. Rows below | S each | D1 | R6 in section 1 | — |
| R6/CIR-01 | Protect the default branch and `v*` tags with rulesets | `ci-release` F10, F6 | DECISION | D1, then two rulesets. The tag ruleset depends on nothing and can be set today | S | D1; R6/CIR-03 for the branch | `gh api repos/SCKelemen/oak/rules/branches/<default>` lists pull-request, required-check, non-fast-forward and deletion rules with no bypass; a direct push and a `v*` tag push from a session are rejected | — |
| R6/RH-04 | Protect the default branch and release tags | `repo-hygiene` F3 | DECISION | The same rulesets as R6/CIR-01, and merge commits and rebase merges disabled, delete-on-merge on. Today both merge kinds are allowed and delete-on-merge is off | S | D1 | A direct `git push origin HEAD:specification` with an agent credential is rejected | — |
| R6/CIR-02 | A pull-request fast lane, and the full matrix in a merge queue | `ci-release` F1, F2 | OPEN | No workflow has a `merge_group` trigger; a pull-request update starts 67 jobs or more | M | D1, D2 | A pull-request update starts at most 15 jobs and reports in 15 minutes; over a week every commit on the default branch has a completed `CI` conclusion and the median time to a verdict is 60 minutes or less | — |
| RH-12 | One CI verdict per landing | `repo-hygiene` F3 (`testing-infra` TI-18) | OPEN | The goal of R6/CIR-02 without a merge queue: ready pull requests merged in batches into a staging branch, the default branch fast-forwarded to a batch that passed | M | R6/RH-04, D2 | Over a week no landing lacks a completed run | — |
| R6/CIR-03 | One required aggregate check | `ci-release` F10 | OPEN | `ci.yml` keeps four aggregate jobs named for a protection that does not exist; no job depends on the gating jobs of the other workflows | S | R6/CIR-02 | A single job `required` depends on every gating job; the four legacy jobs are deleted | — |
| R6/CIR-10 | Repository-wide configuration fixes | `ci-release` F9 | OPEN | As the review found it, and one more: 14 workflows declare no `permissions` (13 then; `fuzz.yml` is new); 0 of 158 action references are pinned by commit; `ci.yml:62` fetches the TLC jar from `releases/latest`; elan and Wasmtime are unchecked; `ubuntu-latest` in 16 workflows; the default token is read-write; triggers name `main`, `master`, `consolidation`, `docs/spec-consolidation` and `codex/*` branches | S | — | The report's | — |
| R6/RH-05 | Harden the workflows | `repo-hygiene` F2 | OPEN | The work of R6/CIR-10, and a CI script that finds a `uses:` without a commit or a download without a digest, `sha_pinning_required` on, Dependabot for actions | S | — | The report's | — |
| R6/CIR-15 | Security and support policy | `ci-release` F14 | OPEN | No `SECURITY.md`; private reporting off; `RELEASING.md` has no deprecation policy and no support window | S | D6 | The report's | — |
| R6/RH-06 | Turn on the security features and add `SECURITY.md` | `repo-hygiene` F10 | OPEN | Secret scanning, push protection, Dependabot alerts and private vulnerability reporting are off; the file is missing | S | D6 for the file's text; the settings depend on nothing | The report's | — |
| R6/CIR-16 | Branch model | `ci-release` freeze risk | DECISION | D3. Today: default branch `specification`; `master` exists (last commit 2026-03-08); 772 branches (434 at the review); delete-on-merge off | S | D3; R6/CIR-01 | The report's | — |
| RH-16 | Clean up branches and worktrees | `repo-hygiene` F11 | OPEN | 772 remote branches against a target of fewer than 40 | S | R6/RH-04 | The report's | — |
| R6/RH-07 | Remove tracked build outputs and stop new ones | `repo-hygiene` F7 | OPEN | The eight files are tracked (section 2.2). `.gitignore` is unchanged: `verify_golden` unanchored, no `/build/`, no `/.claude/`. No test on tracked executables, large files or root entries | S | repo-hygiene question 10 for the jar | The report's | — |
| R6/RH-10 | In-repository rules for agents and people | `repo-hygiene` F10 | PARTLY | Done: `CONTRIBUTING.md`. Left: `AGENTS.md` (the claim protocol, branch names, no push to the default branch, commit style, private `OAKCACHE` and `TMPDIR`), a pull-request template, a commit-message check | S | D1 | The report's | — |
| R6/RH-11 | Claim and track work through issues | `repo-hygiene` F11 | OPEN | No `tools/claim`; 14 open issues, the newest of 2026-09-17; no road-map item is an issue | M | R6/RH-04 | The report's | — |
| B3/CIR-11 | Deterministic prover effort | `ci-release` F12 | PARTLY | Done: the Go path. Left: the default solver. Eight runs of `oak prove spec/oak/patterns.oak` with the tip compiler printed five different outputs, and four runs with `GOMAXPROCS=1` printed three. The statuses agree; the Oak decider's winning order and node count do not (`exhaustive_or_counterexample`: 1,851 nodes in eleven of the twelve runs, 60,578 in one) | M | — | Twenty runs on every file of `spec/oak` print identical output, with and without `GOMAXPROCS=1`; a test asserts it | The prover session (BDD and SAT speed) |
| F6/CIR-12 | A prover performance gate | `ci-release` F12, Appendix C | PARTLY | Done: `oak prove --json`. Left: a committed baseline, the job that compares against it, the rule (a status change, 10% for a theorem, 2% in total) | M | B3/CIR-11 | The report's | A second measurement of performance at the tip |
| L10/CIR-13 | Compatibility gate and release notes | `ci-release` F14 | PARTLY | Done: `CHANGELOG.md`. Left: a committed API snapshot for each standard-library package and a job that runs `oak mod diff` against it; `release.yml` to take a notes file and fail without one | M | S4, the library cut, for what is snapshotted | The report's | — |
| L10/RH-14 | A change process for the language after 1.0 | `repo-hygiene` risk 6 | PARTLY | Done: `STABILITY.md` names a file that exists and `CONTRIBUTING.md` asks for an entry in it. Left: `docs/process/changes.md`; a CI rule that fails a change to a frozen chapter without an entry | M | G19 | The report's | — |
| T7/CIR-14 | Decide the Go API surface | `ci-release` freeze risk | OPEN | 45 importable package directories outside `internal/`; `RELEASING.md` is silent. The road map's T7 already says to move them | S | — | `go list ./...` shows no importable package outside `internal/`, `cmd/` and the root | — |
| E2/RH-02 | Retain upstream notices in derived source | `repo-hygiene` F4 | PARTLY | Done: the math files. Left: `arm_primitives.sail`; a header from the Sail-to-Lean and decoder-batch generators (442 files); the license named in `asm/rv64_encodings_gen.go`; `docs/third-party.md` and a test over the files it lists; a side-by-side read of `stdlib/float.oak` and Go's `strconv/decimal.go` | S | — | The report's | — |
| E2/RH-03 | Record the basis for the Arm-derived tables | `repo-hygiene` F5 | DECISION | Q18 | S to record, M to regenerate | — | `docs/third-party.md` states the source, its terms and the basis; if the tables are regenerated, `asm/isa_xml_test.go` runs in CI without skipping | — |
| CIR-17 | Test what ships | `ci-release` F13 | DECISION | Q12: the 13 shards on `ubuntu-24.04-arm`, or a linux/amd64 archive built and qualified | M | Q12; R6/CIR-02 | The report's | — |
| CIR-18 | macOS signing and notarization | `ci-release` F8 | DECISION | Q13; it needs an Apple Developer ID | M | Q13 | `codesign -dv` shows a Developer ID authority; a quarantined copy of the archive's `oak` runs on `macos-15` | — |
| CIR-19 | Reproducible archives and a rebuild check | `ci-release` F8 | OPEN | `build-release.sh:40` packs with `tar -czf`, without fixed times or owners; no job rebuilds on a second runner | S | R4/CIR-07 | The report's | — |
| CIR-20 | Test and settle the install channels | `ci-release` F7 | OPEN | Qualification does not run `go install`. `docs/install.md` describes the archive and a source build; it does not say whether `go install` of the module at a tag is supported or that the networking archive comes only with the release archive | M | D4, D5 | The report's | — |
| CIR-21 | Cache hygiene | `ci-release` F11 | OPEN | One reading: 9.12 GB in 21 caches (10.58 GB in 75 at the review). The workflows that save a cache per run are unchanged | S | — | Cache use under 8 GB for a week | — |
| CIR-22 | macOS capacity | `ci-release` F2, F3 | DECISION | D2 | M | D2 | Median macOS queue time under 10 minutes | — |
| CIR-23 | Ship a prebuilt solver | `ci-release` F12 | PARTLY | Done: `solver.wasm`, used by `--solver wasm`. Left: the default solver is compiled on first use: 21 s cold against 0.7 s warm with the tip compiler on this machine. After 1.0 by the report's priority | M | R4/CIR-07 | The first `oak prove` after unpacking finishes within twice the warm time | — |
| CIR-24 | Homebrew tap and install script | `ci-release` section 5 | OPEN | Nothing exists. After 1.0 by the report's priority | M | Q17, CIR-18, D5 | The report's | — |
| RH-13 | Empty the root | `repo-hygiene` F8 | OPEN | 274 root entries (163 at the review), 172 root test files (70 then), 23 Markdown files; the legacy documents have banners and are where they were | M | T7/CIR-14 | The root holds the 27 entries of the report's Appendix B; `go install` of the module still builds `oak` | — |
| RH-15 | Remove the conflict hot spots | `repo-hygiene` F11 | OPEN | `spec/lean/Oak.lean` is a hand-kept list of 563 imports; the longest line of `STATUS.md` is 50,565 characters; `94-assembler.md` is 799 KB | M | — | The report's | — |
| RH-17 | Provenance for release archives | `repo-hygiene` section 5 | OPEN | The attestation of R4/CIR-09, and a line in the install guide | S | R6/RH-05 | The report's | — |
| RH-18 | Portable benchmark records | `repo-hygiene` F12 | OPEN | 47 files under `benchmarks/` name `/Users/` or `/home/` (19 at the review) | S | — | No tracked file matches; a test enforces it | — |
| RH-19 | Settle the editor extension's license field | `repo-hygiene` F12 | PARTLY | Done: the field is gone. Left: a lockfile for `vscode-languageclient` | S | — | The report's | — |
| P0 | Test on the targets | production plan, P0 (G1, G3) | PARTLY | Its first deliverable exists as configuration: host-gated tests on both runners that fail on a skip, the nine-function solver on push, a nightly and a manual workflow for the unrestricted solver. No run of it is green on a current commit, and the unrestricted solver has never finished. The work is R1's | (R1) | R1 | G1 and G3 | — |
| P1 | Release engineering | production plan, P1 (G4, G5) | PARTLY | "The first tagged release is pending." The work is R4's | (R4) | R4 | G4 | — |
| P2 | WASI as a target | production plan, P2 (G1, G2, G6) | PARTLY | The target, `oak run` through Wasmtime, the `wasip1` lane and its CI job exist. The lane runs under Node, not Wasmtime, and the contract is not pinned. The work is R3's | (R3) | R3 | G1 for the WASI engine | — |
| R-x1 | An adversarial security review of the toolchain | Road map section 2: "One part of the review did not run" | OPEN | Not done; the owner's to commission | — | — | — | — |

## 4. Order

**Step 0. Decisions and the queue (hours; no code).**

1. The owner answers Q17 with D9 (the name and the module path), D1
   (direct pushes), D2 (capacity) and D10 (what "qualified" means for the
   first tag). Q18 can be answered by recording the basis.
2. R1-x1: the stale queued runs are cancelled and one run of `CI`, `ARM64
   hosts` and `Checkpoint` on the tip is allowed to finish.
   Until this happens no later step can be checked on a hosted runner.
3. Settings that depend on nothing and take minutes, the owner's: the
   `v*` tag ruleset (half of R6/CIR-01), a read-only default token, secret
   scanning, push protection, Dependabot alerts, private vulnerability
   reporting (the settings of R6/RH-06 and R6/CIR-10).

**Step 1. The first tag (`v0.1.0`).** Four tracks in parallel, then one
sequence.

- Tree: R6/RH-07 (the eight build outputs and a test that keeps them
  out), E2/RH-02 (notices in derived source), E2/RH-03 (the basis,
  recorded), the `SECURITY.md` of R6/RH-06.
- Red list: R1-x2 (in flight) and what the first hosted verdict shows
  (R1/CIR-05).
- Release path: R4/CIR-08 (the two rules in `RELEASING.md` and the check
  in `release.yml`), R4-x1 (the notes file), and of R6/RH-05, which the
  hygiene report puts before the first tag, at least the release
  workflow: its actions pinned by commit, the third-party one first.
- Local gate: R1-x4, so the check CI runs can be run where the gate is.
- Then, in order: a candidate commit on which `CI`, `ARM64 hosts` and
  `Checkpoint` are green (D10) → a rehearsal of that commit, the first
  with the notices step (R4/CIR-07) → the tag → the draft reviewed and
  published by a person.

The hygiene report also puts the branch ruleset (R6/RH-04) before the
first tag. The road map asks only for tag protection there, and a branch
ruleset cannot come before a gate that answers (step 2).

**Step 2. A gate (`v0.2`: G1, G2, G3).** The workflow files are shared, so
the first four items go in one sequence; the rest run beside them.

1. R1/CIR-04 (remove the repeated shards and unfiltered runs) → R6/CIR-10
   with R6/RH-05 (pins, permissions, digests, images) → R6/CIR-02 or
   RH-12 (a fast lane on the pull request, the full matrix once per
   batch) → R6/CIR-03 (one aggregate job over both).
2. Then R6/CIR-01 with R6/RH-04: the branch ruleset. It goes last. A
   required check that takes a day closes the branch, and so does one that
   is red on the base.
3. Beside 1 and 2: R1/CIR-05 to consecutive green nightlies → R1/CIR-06
   (a red nightly files an issue).
4. Beside 1 and 2: the six small pieces of R1-x3 (the ledger), the guard
   of TI-09, the arm64 legs of C6 and H4; then the whole suite on a
   tier-1 host (TI-05; Q12 decides which host) and the emptying of the
   ledger's list.
5. Beside 1 and 2: R6/RH-10 (`AGENTS.md`) → R6/RH-11 (claims) → RH-16
   and R6/CIR-16 (branches).
6. B3/CIR-11 belongs to the prover's rows of `v0.2`. Q13 is decided
   before `v0.2` (the road map).

**Step 3. The rest of R (`v0.3` to `v0.5`).** Independent of one another
unless noted.

- `v0.3`: F6/CIR-12, after B3/CIR-11.
- `v0.5`: R2 (after Q12 and Q10), R3 (after Q10), R5 (after Q33), the
  evidence for G6; L10/CIR-13 and L10/RH-14 (with the freeze and the
  library cut); T7/CIR-14 → RH-13; what is left of R4/CIR-09 with RH-17,
  CIR-19, CIR-20 (after D4 and D5), CIR-18 if Q13 says so, CIR-17 as Q12
  decides, FE-6; R6/CIR-15; CIR-21, RH-15, RH-18, RH-19.

**Step 4. The candidate (`v1.0-rc`).** Appendix D of the `ci-release`
report as a checklist; a `release/1.x` branch. R-x1 is the owner's to
commission and is not placed here.

**After 1.0.** CIR-23, CIR-24.

**Critical path.** To the first tag: Q17 → the tree fit to publish
(R6/RH-07, E2/RH-02, Q18) and the red list at zero → a green candidate
(R1-x1, D10) → its rehearsal (R4/CIR-07) → the tag. To G1: D1 and D2 →
R6/CIR-02 → R6/CIR-03 → R6/CIR-01 → R1/CIR-05 and R1/CIR-06 → R1-x3 with
TI-05 → a week of commits that each have a verdict. By the sizes that
second chain is three M items, three S items and a week of observation:
at most about two months by the upper bounds of the sizes, if the
decisions are made now. It does not start without them.

**Total by size**, each piece of work counted once (an item both reports
have is one piece; the container rows R1 to R6 and P0 to P2 are not
counted, nor the other reports' items inside them):

| Size | Count | Which |
| --- | --- | --- |
| S | 27 | R1-x1, R1-x2, R1-x4, the six pieces of R1-x3, R1/CIR-04, R1/CIR-06, R4/CIR-07, R4/CIR-08, R4-x1, R4/RH-08 if the name stays, R4/RH-09, R6/CIR-01 with R6/RH-04, R6/CIR-03, R6/CIR-10 with R6/RH-05, R6/CIR-15, R6/RH-06, R6/CIR-16, RH-16, R6/RH-07, R6/RH-10, T7/CIR-14, E2/RH-02, E2/RH-03 if recorded, CIR-19, CIR-21, RH-18, RH-19 |
| M | 17 | R1/CIR-05, the emptying of R1-x3's list, R4/CIR-09 with RH-17, R6/CIR-02 with RH-12, R6/RH-11, B3/CIR-11, F6/CIR-12, L10/CIR-13, L10/RH-14, CIR-17, CIR-18, CIR-20, CIR-22, CIR-23, CIR-24, RH-13, RH-15 |
| L | 0, or 1 | R4/RH-08 if the project is renamed |
| XL | 0 | |
| Not sized | 1 | R-x1 |

Of the 17 M, three wait on a decision (CIR-17, CIR-18, CIR-22), four sit
under other streams' rows (B3/CIR-11, F6/CIR-12, L10/CIR-13, L10/RH-14)
and two are after 1.0 (CIR-23, CIR-24). The rows R2, R3 and R5 add three M
rows whose work is in the targets and Wasm reports.

## 5. Decisions needed

Road-map numbers where they exist; D numbers are this file's, with the
report's question beside them. The rows are in the order of how much each
blocks.

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| D1 | May sessions push to the default branch, push tags, publish releases and change settings? (`ci-release` question 1, `repo-hygiene` question 6) | (a) No: pull requests only, through a required check, and sessions get a credential limited to contents and pull requests. (b) As today. (c) A bypass for the owner | All of R6, and with it G1: a gate a push can go round gates nothing. 47 of the 171 commits of 2026-11-30 carry no pull-request number | (a), in two moves: the tag ruleset today, the branch ruleset the day a batch gets a verdict within the hour |
| Q17 | The name: Homebrew core, npm, crates.io, PyPI and JSR each have an `oak` | Keep the name and choose one distribution identifier; or rename, which is free only until the first tag | The first tag (module path, archive names, the extension's publisher), R4/RH-08, R4/RH-09, CIR-24 | The reviewers': keep the name; confirm who owns `oak-lang` before using it; record the decision in `docs/` |
| D2 | Runner capacity (`ci-release` question 2; CIR-22) | Keep the plan and cut demand; a larger macOS runner; a self-hosted Apple Silicon runner for the queue and the nightlies | The design of R6/CIR-02, R1/CIR-05, R1/CIR-06, TI-05 | Cut demand first (one batch run in place of 63 jobs for each push), then measure; a self-hosted runner only for batches and nightlies, never for pull requests from outside |
| D10 | What "qualified" means for `v0.1.0` while hosted CI answers a day late and for one commit in hundreds, and whether an `-rc` tag comes first | (a) A quiet window: pushes stop, the queue is freed, `CI`, `ARM64 hosts`, `Checkpoint` and a rehearsal run on the candidate. (b) The local gate and a hosted rehearsal of the same commit. (c) Wait for the merge queue | The first tag | (a): it needs no new code and it is the rule `RELEASING.md` already states. An `-rc.1` tag is a permanent Go module version too, so tag one only on a commit that would be acceptable as `v0.1.0` |
| D9 | Does the repository stay under a personal account? (`repo-hygiene` question 3) | Stay at `github.com/SCKelemen/oak`; move to an organization, which changes the module path and gives a second owner; a vanity import path that survives a move | The first tag; possibly the merge queue (section 8) | Decide with Q17; if a move is likely, adopt the vanity path before the tag |
| Q18 | The basis for the tables generated from Arm's XML | Record the facts-only position in `docs/third-party.md`; or regenerate from a redistributable source (E2) | The first tag (the road map), E2, the drift test that skips in CI | Record it now; look for the redistributable release under E2 |
| Q12 | Tiers and hosts | linux/amd64 tier 1 through the C lane with an archive (the road map); tier 2 (the `ci-release` report); out | CIR-17 and TI-05 (where the whole suite must run), targets T5, R2's tier policy | The road map's. It also discharges "the whole suite on a tier-1 host" with the lane that exists, and turns CIR-17 into "build and qualify one more archive" |
| Q13 | Signing and notarizing the macOS archives | Yes, with an Apple Developer ID; no, and the install guide says how to lift the quarantine | CIR-18, CIR-24 | Yes, for the release candidate, not for `v0.1.0`. The road map: decide before `v0.2` |
| D3 | Rename `specification` to `main` and cut releases from `release/1.x`? (`ci-release` question 8, `repo-hygiene` question 4) | Before the first tag; before the candidate; never | R6/CIR-16; every workflow trigger, the README, `RELEASING.md`, `CONTRIBUTING.md`, `docs/install.md` and each live session's remote | Decide before `v0.1.0`. If yes, do it in the quiet window of D10, when no session is pushing |
| D5 | The layout of an archive, and whether the cgo networking archive ships in it (`ci-release` question 7 and freeze risk; Q8) | `oak` with `oak-libs/` beside it, as today; `bin/oak` with `lib/oak/<os>_<arch>/`; the networking archive shipped apart | CIR-20, CIR-24, CIR-19 (the networking archive does not reproduce), every install script. `docs/install.md` already tells users to keep `oak`, `oak-libs/` and `solver.wasm` together | The report's: settle the layout before the first archive is published |
| D4 | Is `go install` of the module a supported channel, and are the Go packages an API? (`ci-release` questions 5, 6) | Supported; a development install only. Packages public; under `internal/` | CIR-20, T7/CIR-14, RH-13 | A development install only; packages under `internal/` before the candidate (the road map's T7) |
| D6 | The support window, where security reports go, a second owner (`ci-release` questions 9, 10; `repo-hygiene` questions 8, 9) | — | R6/CIR-15, the text of `SECURITY.md` | The reports': the newest minor only; GitHub private reporting, acknowledged within seven days; one more owner before 1.0 |
| D7 | How many green runs make G1 hold | Three nightlies (CIR-05); 14 nightlies (N-07); 20 consecutive pushes (TI-04) | The acceptance of R1 | The release commit and three nightlies for a 0.x tag; 14 nightlies for the candidate |
| D8 | Where the per-commit results are kept | Workflow artifacts joined by a final job; a notes ref in the repository; a file attached to the pull request | Piece 4 of R1-x3 | Artifacts in CI, and the same file attached to the pull request for a local lane; nothing in the tree |
| Q10 | Is `core/wasm32` in the promise? | The road map: no | What R3 pins and which lanes G1 requires on a WASI engine | The road map's |
| Q33 | Who owns processor names; ISA and ABI stated for every driver | The road map's text | R5 | The road map's |
| Q9 | Are hosted programs in the verified profile at 1.0? | The road map's text | What G6's evidence must show under `--link oak` | The road map's |

Settled or small: the editor extension's license field (`repo-hygiene`
question 7) is gone (`4a8afeb6b`); the history is not rewritten (question
5, the report's own answer); the TLC jar of `experiments/verification-poc`
(question 10) is decided with R6/RH-07.

## 6. Risks and unknowns

- **The queue is a day deep and demand refills it.** 49 runs are queued
  on the branch, 20 of them holding push slots, and the first hundred
  queued runs are pull requests ten minutes old. Each pull-request update
  asks for 67 jobs. Unless demand falls, every measure that needs a
  hosted verdict (D10, R1/CIR-05, R4/CIR-07) waits a day for it. The
  ceiling of 40 jobs is the review's inference; the token cannot read the
  plan.
- **A ruleset set too early closes the branch**, and one never set leaves
  the tag open: today any session that can push can create `v*`, and a
  pushed tag is a Go module version for good.
- **linux/arm64 is unobserved.** Its last verdict is the red nightly of
  2026-11-29. The local gate runs darwin/arm64 only, and nothing here
  runs a Linux or a WASI program. An archive for linux/arm64 cut from the
  tip would rest on a rehearsal alone.
- **The local gate is one machine.** The load average was between 40 and
  520 tonight; a build that timed out was written down as a refusal until
  the differential was taught to retry; free disk fell from 27 to 13 GiB
  in 45 minutes. It covers one session's merges.
- **The notices step has never run on a hosted runner.** `tools/notices`
  fails when a project ships no license file or when the archive holds a
  file it has no rule for, and it reads the module cache and the Zig
  installation of the runner. The first rehearsal that includes it is the
  one in the queue.
- **Third-party material before the first tag** (the road map's own
  risk): Q18 and E2/RH-02. Two points the report left open and nobody has
  examined since: the `lean-sail` patch, whose upstream revision has no
  license file, and whether `stdlib/float.oak` is a port of Go's
  `strconv`.
- **The exclusion in G3 may not empty.** `TestOakShellAgreesNative` needs
  the unrestricted native solver, whose workflow has never finished on a
  hosted runner (seven runs: one failed, six never started) and whose
  first subtest reached 11 GB on the owner's machine. That is workstream
  F's cost item (F5), not a CI item.
- **The prover gate has no stable number to pin.** With the default
  solver the reported effort of one theorem varied between 1,851 and
  60,578 nodes in twelve runs at the tip (B3/CIR-11).
- **The first ledger will list tests that pass on no lane.** Their number
  is unknown.
- **The rate.** 83, 437 and 171 commits reached the branch on 2026-11-28,
  29 and 30. The review sized its merge queue for 71 pushes a day.
- **No adversarial review of the toolchain was done** (R-x1). The
  hardening items here come from the other reports.
- **Two notes in the tree are behind.** The road map's G1 cell says
  `arm64-hosts.yml` "has no green run on `specification`" (there is one,
  on `8412ee9a4`); the production plan's CI policy assumes a started run
  gets runners.

## 7. Done since the review

One item is done as a whole. The other rows are parts that landed; the
item each belongs to is still in section 3. Of the hygiene report's
governance items, the direct push `c11b6402` landed a contributing guide,
a change log and banners on the legacy documents; the tracked binaries
and the issue tracker are as the review found them (R6/RH-07,
R6/RH-11).

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| R4/RH-01 | Third-party notices in every archive | #856 (`556cda11d`), `6c84be104` | Road map landed-log row "R, RH-01". In the tree: `tools/notices/main.go` and `main_test.go`; `build-release.sh:38-39` builds and runs it and fails the build on a file it has no rule for; `qualify-release.sh:27-51` asserts `THIRD-PARTY-NOTICES.txt`, the Go toolchain's license, a license directory for every module the compiler records, and compares the fdlibm and musl texts; `RELEASING.md` "Third-party notices". Not yet built on a hosted runner (section 2.2) |
| part of E2/RH-02 | The Sun and musl notices in `stdlib/math.oak` and `MathExtracted.lean` | #856, `6c84be104` | Read: `math.oak:1-37` carries the notices; `MathExtracted.lean:5-20` |
| part of R1/CIR-05 | Darwin host tests split in four shards; the BDD engine's memory bounded; the tampered-image test accepts a host that does not enforce signatures | `40d9417ec`, #827 (`1071dcbb1`), #825 (`0cdefebca`) | One green `ARM64 hosts` run on `8412ee9a4` (run 46201916427): the Darwin shards took 8 to 39 minutes where the unsharded job hit two hours |
| part of R1 (G2) | The lane matrix runs on both ARM64 hosts with `--require` | #830 (`86b546925`) | `arm64-hosts.yml` job `lanes`. It has not reached a verdict (section 2.1) |
| part of R1 (A18) | Sanitizers on both ARM64 hosts; the standard library under sanitizers nightly | #944 (`5b0e00f70`) | `sanitizers.yml`. Its only verdict is red and no night has run it |
| part of R1 | Front-end fuzzing on every push and nightly | #822 (`fa5117b12`) | `fuzz.yml`; green on `7f50ad29` |
| part of R1/CIR-06 | Every workflow has a nightly trigger | #819 (`7dde726e0`) | 21 of the 22 scheduled runs of 2026-11-29 concluded: 14 green, 7 red |
| part of R1/CIR-04 | Pushes that change only `docs/notes` start none of 12 workflows | `13524d1bb` | `paths-ignore` in those files; `ci.yml`, `formal.yml`, `fuzz.yml` and `golden.yml` have no such line |
| part of R1 (TI-09) | The test files the Go tool did not compile as tests are renamed | #831 (`2c9142b81`) | No file matches `*_test_*.go` without ending in `_test.go`. No check prevents a new one |
| part of G3 | The regression corpus has no known failure | #938 | Road map landed-log row "A18, the regression corpus"; `regressions/ledger.txt` has no entry at the snapshot |
| part of R4/CIR-07 | The release workflow passed as a rehearsal on both hosts, three times | runs 46201614182 (`9b5b5502`), 46215665770 (`28922ab9`), 46234878583 (`65de20dc1`) | `gh run list --workflow release.yml`. All three predate the notices change |
| part of R2, R5 | One function spells a processor for each C driver; `linux/riscv64` dispatch compiles | #1095 (`3154a6e7e`) | Road map landed-log row "R2, R5". Compiled and linked, not run |
| part of R2 (CB-12) | Build and test share one C dialect list | #868 (`284ae1265`) | Road map landed-log row "A18, G10" |
| part of R3 | `oak test` builds its harness for `wasip1/wasm32` | `bd1ccdcf` | Road map landed-log row "T1"; no test was run there |
| part of R6/RH-10 | A contributing guide: build, test tiers, the mechanical gates, a checklist | `c11b6402` (direct push, 2026-11-30) | `CONTRIBUTING.md`, 128 lines. It has no rule for agents, branches or direct pushes |
| part of L10/CIR-13, L10/RH-14 | A change log, and `STABILITY.md` now names it where it named a section that did not exist | `c11b6402` | `CHANGELOG.md` with `[Unreleased]`; `STABILITY.md:14-15`. No test or workflow names the file |
| part of CIR-20 | An install guide and a command manual held to the registered commands by a test | `c11b6402` | `docs/install.md`; `docs/cli/README.md`; `docs_cli_test.go` |
| part of RH-13 | Fifteen legacy root documents carry a "superseded" banner | `c11b6402` | The commit's file list. None was moved or deleted |
| part of RH-19 | The editor extension no longer declares a license | `4a8afeb6b` (2026-11-30) | `editors/vscode/package.json` has no `license` key. No lockfile |
| part of B3/CIR-11 | The Go prover's effort is the same on every run | `54119b81f` | `TestProverFiftyRunDeterminism` (`prove/soundness_battery_test.go:483`); my run: four runs of `oak prove --solver go` on `spec/oak/patterns.oak` print the same bytes |
| part of F6/CIR-12 | A machine-readable prover report with status, order and node count per theorem | `ce7731568` | `prove/json.go` (`schema_version`, `nodes`, `order`) |
| part of CIR-23 | A prebuilt WASI solver ships in the archive and is qualified | `703ef1e26` and earlier | `build-release.sh:33`; `qualify-release.sh:88-93` |

## 8. Not determined

- Targets T7 (the freestanding link contract), T9 (which registered
  targets are covered or pruned) and T10 (`oak-image` trap reporting):
  searched for in `90-backend.md` and the target registry only; the
  targets inventory holds them.
- The second half of CB-12 (a statement of supported C compilers):
  `90-backend.md` records compiler versions beside particular
  measurements; no supported set was found, and the search was not
  exhaustive.
- Whether a merge queue is available to a repository owned by a personal
  account. Neither reviewer confirmed it and no read-only call answers
  it.
- The account's concurrency ceiling, and whether the queued runs would
  get runners if nothing else were queued. Observed: no runner for 14 to
  49 hours.
- Whether the four tests that failed the last `ARM64 hosts` verdict pass
  on linux/arm64 now. They pass on darwin/arm64 in the fix effort's
  whole-package run at the tip.
- CIR-21: one reading of the cache, not a week.
- The name collisions behind Q17 (Homebrew, npm, crates.io, PyPI, JSR)
  and the public Go module proxy's view of the module were not queried
  again.
- Everything after `98c4b0fb3`: 22 commits had landed by 23:27, among
  them #1145 and #1180.
